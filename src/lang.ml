open Common

module T = Term
module V = Value

type term = T.t
type value = V.t

module FV = Term.FV

(** Names of the variables at levels [k-1], ..., [0] in an environment, made distinct by adding primes. The environment also contains definitions, which do not have a level, so that we look for the entries whose value is a variable. *)
let names k env =
  let a = Array.init k (fun i -> "x" ^ string_of_int i) in
  (* Go from the most recent entry to the oldest one, so that the binder of a variable wins over later definitions such as let y = x. *)
  List.iter (fun (x,v) -> match V.force v with V.Var (i, []) when 0 <= i && i < k -> a.(i) <- x | _ -> ()) env;
  T.fresh_names @@ List.rev @@ Array.to_list a

(** String representation of a value at level [k] in environment [env]. *)
let string_of_value k env v = V.to_string ~vars:(names k env) k v

(** String representation of an elaborated term in environment [env]: its variables are de Bruijn indices in [env]. *)
let string_of_term env t = T.to_string ~vars:(T.fresh_names @@ List.map fst env) t

let string_of_environment k env = List.map (fun (x,t) -> x ^ "=" ^ V.to_string k t) env |> String.concat ", "

type var = string

(** Contexts record the types of variables by their entry in the environment: their position counted from the oldest entry, which does not change when the environment is extended. Looking them up by name instead could give a variable the type of another one with the same name (e.g. when the most recent one is not available in the context, or is on the left of the older one in the bunch, see test/fail/crisp-shadow*.batt and test/fail/lax-shadow*.batt). These are not the de Bruijn levels [k]: environments also contain definitions (toplevel and let ones), which do not increase [k]. *)
type entry = int

module Entries = Set.Make(Int)

(** A crisp context. *)
type crisp = (var * entry * value) list

(** Operations on environments. *)
module Env = struct
  type t = V.environment

  (** Entry of the variable with given de Bruijn index in an environment (in particular, [entry_of_index env 0] is the entry of the most recent one). *)
  let entry_of_index (env:t) i : entry = List.length env - 1 - i

  (** De Bruijn index of the variable with given entry in an environment. *)
  let index_of_entry (env:t) (e:entry) = List.length env - 1 - e

  (** Entry of the [n]-th most recent variable of the environment ([lastn env 0] is the most recent one). *)
  let lastn env n = entry_of_index env n

  (** Last entry. *)
  let last env = lastn env 0

  (** Find the entry of the variable with given name. *)
  let find_opt (env:t) x =
    Option.map (entry_of_index env) (List.find_index (fun (y,_) -> x = y) env)

  (** Lookup the name and value of the variable at given entry. *)
  let lookup (env:t) (e:entry) = List.nth env (index_of_entry env e)

  (** Name of the variable at given entry. *)
  let name env e = fst @@ lookup env e

  (** Value of the variable at given entry. *)
  let value env e = snd @@ lookup env e
end

(** Operations on bunched contexts. *)
module Bunch = struct
  (** A bunched context. *)
  type t =
    | Empty
    | Decl of string * entry * value
    | Prod of t * t
    | Tens of t * t

  let rec to_string ?vars k = function
    | Empty -> "()"
    | Decl (x, _, a) -> Printf.sprintf "%s:%s" x (V.to_string ?vars k a)
    | Prod (l,r) -> Printf.sprintf "(%s,%s)" (to_string ?vars k l) (to_string ?vars k r)
    | Tens (l,r) -> Printf.sprintf "(%s⊗%s)" (to_string ?vars k l) (to_string ?vars k r)

  let ext ctx e x a = Prod (ctx,Decl(x,e,a))

  let tens ?(side=(Right:V.side)) b1 b2 =
    match side with
    | Left -> Tens (b2, b1)
    | Right -> Tens (b1, b2)
  
  let ext_tens ctx (s:V.side) e x (a:value) =
    let ext = Decl (x, e, a) in
    tens ~side:s ctx ext

  (** Find the type of a variable, given by its entry. *)
  let rec assoc_opt e = function
    | Empty -> None
    | Decl (_, e', a) -> if e = e' then Some a else None
    | Prod (b1, b2)
    | Tens (b1, b2) ->
      (
        match assoc_opt e b1 with
        | Some a -> Some a
        | None -> assoc_opt e b2
      )

  (** Domain of a bunch. *)
  let rec dom b =
    match b with
    | Empty -> Entries.empty
    | Decl (_, e, _) -> Entries.singleton e
    | Prod (b1, b2)
    | Tens (b1, b2) -> Entries.union (dom b1) (dom b2)

  (** Split a buch so that we have the given free variables (given by their entries, [name] gives their names for error messages). *)
  let split ?t ?vars ~name k fvl fvr (crisp:crisp) b =
    let module FV = struct include Entries let to_string fv = String.concat "," @@ List.map name @@ elements fv end in
    let failwith s =
      let pos = match t with Some t -> T.Position.to_string_comma t | None -> "" in
      failwith (pos ^ s)
    in
    let to_string = to_string ?vars k in
    if !Common.show_debug then debug "SPLIT %s as %s / %s\n" (to_string b) (FV.to_string fvl) (FV.to_string fvr);
    let fvc = FV.of_list @@ List.map (fun (_,e,_) -> e) crisp in
    let shared = FV.diff (FV.inter fvl fvr) fvc in
    if not (FV.is_empty shared) then failwith @@ Printf.sprintf "non-crisp variables used on both sides of a tensor: %s" (FV.to_string shared);
    let is_crisp fv = FV.subset fv fvc in
    (* Printf.printf "crisp: %s\n%!" @@ FV.to_string fvc; *)
    let rec aux fvl fvr b =
      (* Printf.printf "split %s as %s / %s\n%!" (to_string b) (FV.to_string fvl) (FV.to_string fvr); *)
      match b with
      | b when is_crisp fvl -> Empty, b
      | b when is_crisp fvr -> b, Empty
      | Empty -> Empty, Empty
      | Tens (b1, b2) ->
        let fv1 = FV.union fvc @@ dom b1 in
        let fv2 = FV.union fvc @@ dom b2 in
        if FV.subset fvl fv1 && FV.subset fvr fv2 then b1, b2
        else if FV.subset fvl fv1 then
          let b1', b1'' = aux fvl (FV.diff fvr fv2) b1 in
          b1', Tens (b1'', b2)
        else if FV.subset fvr fv2 then
          let b2', b2'' = aux (FV.diff fvl fv1) fvr b2 in
          Tens (b1, b2'), b2''
        else if not @@ FV.subset (FV.union fvl fvr) (FV.union fv1 fv2) then failwith @@ Printf.sprintf "split: undefined variables: %s" @@ FV.to_string (FV.diff (FV.union fvl fvr) (FV.union fv1 fv2))
        else failwith @@ Printf.sprintf "cannot split %s as %s / %s" (to_string b) (FV.to_string fvl) (FV.to_string fvr)
      | Prod (Empty, b)
      | Prod (b, Empty) -> aux fvl fvr b
      | Decl _ -> failwith @@ Printf.sprintf "trying to split %s as %s / %s" (to_string b) (FV.to_string fvl) (FV.to_string fvr)
      | Prod (b1, b2) ->
        (* Crisp variables are always available. *)
        let fv = FV.diff (FV.union fvl fvr) fvc in
        if FV.subset fv (dom b1) then aux fvl fvr b1
        else if FV.subset fv (dom b2) then aux fvl fvr b2
        else failwith @@ Printf.sprintf "cannot split %s as %s / %s" (to_string b) (FV.to_string fvl) (FV.to_string fvr)
    in
    aux fvl fvr b

  (*
  let split fvl fvr crisp b =
    let l, r = split fvl fvr crisp b in
    debug "SPLITED AS %s / %s\n" (to_string 0 l) (to_string 0 r);
    l, r
  *)
end

(** A bunched context. *)
type bunch = Bunch.t

(** Contexts. *)
module Context = struct
  type t = crisp * bunch

  let to_string ?(multiline=false) ?(crisp=true) ?vars k (cenv,benv) =
    let cenv = if crisp then cenv else [] in
    if multiline then
      let benv = Bunch.to_string ?vars k benv in
      String.concat "\n" @@ (List.rev_map (fun (x,_,a) -> Printf.sprintf "%s ∷ %s" x (V.to_string ?vars k a)) cenv @ [benv])
    else
      let cenv = String.concat ", " @@ List.rev_map (fun (x,_,a) -> Printf.sprintf "%s∷%s" x (V.to_string ?vars k a)) cenv in
      let benv = Bunch.to_string ?vars k benv in
      Printf.sprintf "%s / %s" cenv benv

  let empty : t = [],Bunch.Empty

  (** Extend a context with a variable [x], given the environment [env] extended with it (it is recorded by its entry in [env]). *)
  let ext ((cenv,benv):t) env x a : t = cenv, Bunch.ext benv (Env.last env) x a

  let ext_tens ((cenv,benv):t) s env x a = cenv, Bunch.ext_tens benv s (Env.last env) x a

  let ext_crisp ((cenv,benv):t) env x a : t = ((x,Env.last env,a)::cenv), benv

  let ext ctx ?(crispness=(Normal:V.crispness)) env x a =
    match crispness with
    | Normal -> ext ctx env x a
    | Crisp -> ext_crisp ctx env x a

  let crisp ((cenv,_):t) : t = cenv,Bunch.Empty

  let crisp ?(crispness=(Crisp:V.crispness)) ctx =
    match crispness with
    | Crisp -> crisp ctx
    | Normal -> ctx

  (** Type of a variable, given by its entry. *)
  let assoc_opt e ((cenv,benv):t) =
    match Bunch.assoc_opt e benv with
    | Some a -> Some a
    | None -> List.find_map (fun (_,e',a) -> if e = e' then Some a else None) cenv

  (** Split a context so that the left part contains the variables of [fvl] and the right one those of [fvr] (given by name, and looked up in the environment [env]). *)
  let split ?t ?vars ~env k fvl fvr ((cenv,benv):t) =
    let entries fv = T.FV.fold (fun x s -> match Env.find_opt env x with Some e -> Entries.add e s | None -> s) fv Entries.empty in
    let name = Env.name env in
    let l, r = Bunch.split ?t ?vars ~name k (entries fvl) (entries fvr) cenv benv in
    (cenv,l),(cenv,r)
end

(** A context. *)
type context = Context.t

(** Unification problems. *)
module Unification = struct
  (** Metavariables solved so far, most recent first (used to undo tentative unifications). *)
  let trail = ref ([] : V.meta list)

  (** A unification problem. *)
  type t = Pos.t option * int * value * value

  module IntMap = Map.Make(Int)
  module IntSet = Set.Make(Int)

  (** The deferred problems. There are often thousands of those, which are stuck because of unsolved metavariables, and we look for a solvable one after each unification: in order to avoid checking all of them each time, we only check the candidates, which are the problems that were not found stuck yet or that were stuck because of a metavariable which has been solved since. *)
  type state =
    {
      problems : t IntMap.t; (** deferred problems, indexed by their order of creation *)
      candidates : IntSet.t; (** problems which might be solvable (other ones are stuck) *)
      size : int; (** number of problems *)
      levels : t list; (** equations between universe levels which cannot be solved yet *)
    }

  let empty = { problems = IntMap.empty; candidates = IntSet.empty; size = 0; levels = [] }

  let state = ref empty

  (** Number of problems deferred so far, used to index them. *)
  let count = ref 0

  (** Problems stuck because of a metavariable, indexed by its identifier. This is only an over-approximation: the problems might have been solved since, or be stuck because of other metavariables. *)
  let waiting : (int, IntSet.t) Hashtbl.t = Hashtbl.create 100

  let set (m:V.meta) t =
    if !Common.show_debug then debug "META  %s <- %s\n%!" (V.Meta.to_string m) (T.to_string t);
    assert (m.value = None);
    let t = V.eval [] t in
    m.value <- Some t;
    trail := m :: !trail;
    (* The problems stuck because of the metavariable might be solvable now. We keep them in [waiting] because the metavariable might be unsolved by [restore]. *)
    match Hashtbl.find_opt waiting m.id with
    | Some w -> state := { !state with candidates = IntSet.union w !state.candidates }
    | None -> ()

  let is_empty () = IntMap.is_empty !state.problems

  (** Deferred problems, in order of creation. *)
  let deferred () = List.map snd @@ IntMap.bindings !state.problems

  (** Defer a unification problem. *)
  let defer pos k t u =
    let n = !count in
    incr count;
    state := { !state with problems = IntMap.add n (pos,k,t,u) !state.problems; candidates = IntSet.add n !state.candidates; size = !state.size + 1 };
    incr Stats.deferred;
    Stats.max_deferred := max !Stats.max_deferred !state.size

  (** Defer an equation between levels: those are only considered again at the end of the declaration. *)
  let defer_level pos k t u =
    state := { !state with levels = (pos,k,t,u) :: !state.levels }

  (** Remove the deferred equations between levels, and return them. *)
  let pop_levels () =
    let l = List.rev !state.levels in
    state := { !state with levels = [] };
    l

  (** Unsolved metavariable heading a value in weak head normal form. *)
  let head_meta : value -> V.meta option = function
    | Meta (m, _) -> Some m
    | _ -> None

  (** Metavariable blocking an eliminator (e.g. [?A] in [fst (?A x)]), for a value in weak head normal form. *)
  let blocking : value -> V.meta option = function
    | Pair_ind (_, l) | Tens_ind (_, l) | Flat_ind (_, l) | IndType_ind (_, _, l) -> (match List.rev l with Meta (m, _) :: _ -> Some m | _ -> None)
    | J (_, l) -> (match List.rev l with _ :: Meta (m, _) :: _ -> Some m | _ -> None)
    | _ -> None

  (** Whether a metavariable spine contains an unsolved metavariable, which prevents it from being a pattern for now. *)
  let flex_spine s =
    List.exists (fun t -> match V.force t with Meta _ -> true | _ -> false) s

  (** Whether a value is an eliminator blocked by an unsolved metavariable (e.g. [fst (?A x)]). *)
  let blocked t =
    Option.is_some (blocking (V.force t))

  (** Metavariables preventing a problem from being solved now, if any: the weak head normal forms, and thus the solvability, of the problem cannot change before one of those is solved. Those are the head metavariables and the ones in their spines, as well as the ones blocking eliminators. *)
  let blockers ((_,_,t,u) : t) =
    let elim v = Option.to_list (blocking v) in
    match V.force t, V.force u with
    | Meta (m, _), Meta (m', _) -> if m.id = m'.id then None else Some [m; m']
    | Meta (m, s), v | v, Meta (m, s) -> if flex_spine s then Some (m :: List.filter_map (fun t -> head_meta (V.force t)) s @ elim v) else None
    | t, u -> if blocking t = None && blocking u = None then None else Some (elim t @ elim u)

  (** Find the first deferred problem which can be solved, if any. The candidates found to be stuck are not candidates anymore. *)
  let find_solvable () =
    let rec find candidates =
      match IntSet.min_elt_opt candidates with
      | None -> None
      | Some n ->
        let candidates = IntSet.remove n candidates in
        let not_candidate () = state := { !state with candidates = IntSet.remove n !state.candidates } in
        match IntMap.find_opt n !state.problems with
        | None -> not_candidate (); find candidates
        | Some pb ->
          match blockers pb with
          | None -> Some n
          | Some l ->
            List.iter (fun (m:V.meta) -> Hashtbl.replace waiting m.id (IntSet.add n (Option.value ~default:IntSet.empty (Hashtbl.find_opt waiting m.id)))) l;
            not_candidate ();
            find candidates
    in
    find !state.candidates

  let has_solvable () =
    Option.is_some (find_solvable ())

  (** Find a unification problem to solve. *)
  let pop_opt () =
    Option.map
      (fun n ->
         let pb = IntMap.find n !state.problems in
         state := { !state with problems = IntMap.remove n !state.problems; candidates = IntSet.remove n !state.candidates; size = !state.size - 1 };
         pb
      ) (find_solvable ())

  let pop () =
    Option.get @@ pop_opt ()

  (** Save the state of unification. *)
  let save () = !trail, !state

  (** Restore a saved state of unification: metavariables solved since then are unsolved again. *)
  let restore (tr, s) =
    incr Stats.backtracks;
    while !trail != tr do
      (List.hd !trail : V.meta).value <- None;
      trail := List.tl !trail
    done;
    (* The problems which were stuck when saving are stuck again since the metavariables solved since then are not anymore. *)
    state := s

  (** Start again with no deferred problems: returns the current ones, which should be given back to [resume]. *)
  let suspend () =
    let s = !state in
    state := empty;
    s

  (** Add back the deferred problems returned by [suspend]. *)
  let resume s =
    state := { problems = IntMap.union (fun _ _ _ -> assert false) s.problems !state.problems; candidates = IntSet.union s.candidates !state.candidates; size = s.size + !state.size; levels = s.levels @ !state.levels }
end

exception Unification

module IntMap = Map.Make(Int)

(** Partial renaming of variables. *)
type partial_renaming =
  {
    dom : int; (** domain (a level) *)
    cod : int; (** codomain (a level) *)
    ren : int option IntMap.t; (** renaming function, from levels in the domain to levels in the codomain *)
  }

let error ?t fmt =
  let pos =
    match t with
    | Some t -> T.Position.to_string_comma t
    | None -> ""
  in
  Printf.ksprintf (fun s -> failwith (pos ^ s)) fmt

(** Universe levels, in normal form. *)
module Level = struct
  (** The maximum of a constant and of neutral values (or metavariables) to which we add a constant. *)
  type t = Omega | Max of int * (value * int) list

  let rec normalize ?(n=0) v =
    match V.force v with
    | V.LZero -> Max (n, [])
    | LSuc l -> normalize ~n:(n+1) l
    | LMax (l, m) ->
      (
        match normalize ~n l, normalize ~n m with
        | Max (c, l), Max (d, m) -> Max (max c d, l@m)
        | _ -> Omega
      )
    | LOmega -> Omega
    | v -> Max (n, [v, n])

  let rec add n v = if n = 0 then v else add (n-1) (V.LSuc v)

  let to_value = function
    | Omega -> V.LOmega
    | Max (c, l) ->
      let c = if List.exists (fun (_, n) -> n >= c) l then 0 else c in
      List.fold_left (fun l (v, n) -> V.level_max l (add n v)) (add c V.LZero) l

  let is_meta (v, _) = match v with V.Meta _ -> true | _ -> false

  (** Whether a value is known to be a level by looking at it. *)
  let is_level v =
    match V.force_meta v with
    | LZero | LSuc _ | LMax _ | LOmega -> true
    | Meta (m, _) -> V.force m.ty = V.Level
    | _ -> false

  (** Whether a level might depend on variable [k]. *)
  let depends k v =
    let rec aux v =
      match normalize v with
      | Omega -> false
      | Max (_, l) -> List.exists (fun (v, _) -> match v with V.Var (x, s) -> x = k || List.exists aux s | Meta (_, s) | Opaque (_, s) -> List.exists aux s | _ -> true) l
    in
    aux v
end

(** Typing environments: the types of variables, given by their level. *)
module Type_env = struct
  type t = V.level -> value

  (** Type of a variable. Raises [Unification] when it is not known. *)
  let find x (tenv : t) = tenv x

  (** Add a variable of level [k] and type [a]. *)
  let add k a (tenv : t) : t = fun x -> if x = k then a else tenv x

  (** Types of the variables available in a context. *)
  let of_context env ctx : t = fun x ->
    let ty i (_, v) = if V.force v = V.var x then Context.assoc_opt (Env.entry_of_index env i) ctx else None in
    match Seq.find_map Fun.id (Seq.mapi ty (List.to_seq env)) with
    | Some a -> a
    | None -> raise Unification
end

(** Unify two values. *)
let unify ~pos k (t:value) (u:value) =
  incr Stats.unifications;
  if !Common.show_debug then debug "UNIFY %s WITH %s\n%!" (V.to_string k t) (V.to_string k u);
  (* Make sure that metavariable m applied to spine s equals t. *)
  let solve_meta k m s t =
    if !Common.show_debug then debug "SOLVE %s =? %s\n" (V.to_string k (Meta (m, s))) (V.to_string k t);
    (* Construct the initial renaming. Note that we number variables x0, x1, etc so that the furthest variable is x0: this is to avoid having to shift all indices when lifting. *)
    let r =
      let rec aux = function
        | t::s ->
          let cod, r = aux s in
          (
            match V.force t with
            | Var (x, []) ->
              if IntMap.mem x r then
                (* NOTE: in case we have mutiple times the same variable, we simply associate None so that we refuse to disambiguate *)
                cod+1, IntMap.add x None r
              else
                cod+1, IntMap.add x (Some cod) r
            | _ ->
              raise Unification
              (* warning "\nignoring non-variable in meta spine\n"; *)
              (* cod+1, r *)
          )
        | [] -> 0, IntMap.empty
      in
      let cod, ren = aux s in
      { dom = k; cod; ren }
    in
    (* Add an extra variable to a renaming. *)
    let lift r = { dom = r.dom+1; cod = r.cod+1; ren = IntMap.add r.dom (Some r.cod) r.ren } in
    (* Apply a partial renaming to a value. Along the way, we also make sure that the metavariable does not occur in the term (occurs check). The result uses de Bruijn indices, so that binders can keep their original names. *)
    let rename (m:V.meta) (r:partial_renaming) (t:value) : term =
      let rec rename r t =
        (* The variable at level y in the codomain. *)
        let var y = T.Var' (r.cod - y - 1) in
        let spine l (t:term) = T.app_spine t (List.map (rename r) l) in
        match V.force_meta t with
        | Def (g, l, v) ->
          (* Definitions are closed and thus kept folded, unless their arguments cannot be renamed, in which case we try again with the unfolding. NOTE: we do not perform the occurs check in the body of the definition, which cannot contain unsolved metavariables (see [finalize]). *)
          (
            try spine l @@ Global (g.name, g.id)
            with Unification -> rename r (Lazy.force v)
          )
        | t ->
        let t = V.force t in
        match t with
        | Meta (m',l) ->
          if m'.id = m.id then (debug "OCCURS\n"; raise Unification); (* Occurs-check. *)
          (
            try spine l @@ Meta (`Generated m'.id)
            with Unification ->
              (* Pruning: m' is applied to variables some of which cannot be renamed, because m' was
                 created in a context where more variables are available than for m (e.g. a
                 non-crisp one when m is crisp, see fresh_meta). A solution of m' cannot depend on
                 them, so we solve m' with a fresh metavariable applied to the other variables only.
                 The p-th element of the spine l is the p-th argument from the last one, which is
                 bound by the p-th innermost abstraction of the solution (de Bruijn index p). *)
              let keep =
                List.map
                  (fun v ->
                     match V.force v with
                     | Var (x, []) -> (match IntMap.find_opt x r.ren with Some (Some _) -> true | _ -> false)
                     | _ -> raise Unification)
                  l
              in
              if List.for_all Fun.id keep then raise Unification;
              let n = List.length l in
              let m'' = V.Meta.fresh ?pos:m'.pos m'.ty in
              let args = List.rev @@ List.filter_map Fun.id @@ List.mapi (fun p b -> if b then Some (T.Var' p) else None) keep in
              let body = T.apps (T.Meta (`Generated m''.id)) args in
              if !Common.show_debug then debug "PRUNE %s\n" (V.Meta.to_string m');
              Unification.set m' @@ T.abss (List.init n (fun i -> "x" ^ string_of_int i)) body;
              rename r t
          )
        | Pi (i, c, a, ((x,_,_) as b)) ->
          let a = rename r a in
          let b = rename (lift r) @@ V.capp b (V.var r.dom) in
          Pi (i, c, x, a, b)
        | Arr (s, a, ((x,_,_) as b)) ->
          let a = rename r a in
          let b = rename (lift r) @@ V.capp b (V.var r.dom) in
          Arr (s, x, a, b)
        | Abs ((x,_,_) as t) ->
          let t = V.capp t (V.var r.dom) in
          Abs (Explicit, x, rename (lift r) t)
        | Sigma (a, ((x,_,_) as b)) ->
          let a = rename r a in
          let b = rename (lift r) @@ V.capp b (V.var r.dom) in
          Sigma (x, a, b)
        | Type l -> Type (rename r l)
        | Level -> Level
        | LZero -> LZero
        | LSuc l -> LSuc (rename r l)
        | LMax (l, m) -> LMax (rename r l, rename r m)
        | LOmega -> raise Unification (* This is not a level the user can quantify on. *)
        | IndType (i, l) -> IndType (i, List.map (rename r) l)
        | IndTerm (t, l) -> IndTerm (t, List.map (rename r) l)
        | IndType_ind (i, t, l) -> spine l @@ IndType_ind (i, List.map (rename r) t)
        | Pair (t, u) -> Pair (rename r t, rename r u)
        | Pair_ind ((x,y,_,_) as t, l) ->
          let k = r.dom in
          let t = V.capp2 t (V.var k) (V.var (k+1)) in
          let t = rename (lift (lift r)) t in
          spine l @@ Pair_ind (x, y, t)
        | Tens (a,b) -> Tens (rename r a, rename r b)
        | TensPair (t, u) -> TensPair (rename r t, rename r u)
        | Tens_ind ((x,y,_,_) as t, l) ->
          let k = r.dom in
          let t = V.capp2 t (V.var k) (V.var (k+1)) in
          let t = rename (lift (lift r)) t in
          spine l @@ Tens_ind (x, y, t)
        | Eq(a,t,u) -> Eq (rename r a, rename r t, rename r u)
        | Refl t -> Refl (rename r t)
        | J (t, l) -> spine l @@ J (rename r t)
        | Flat a -> Flat (rename r a)
        | Flatten t -> Flatten (rename r t)
        | Flat_ind ((x,_,_) as t, l) ->
          let t = V.capp t (V.var r.dom) in
          let t = rename (lift r) t in
          spine l @@ Flat_ind (x, t)
        | Hole (pos, l) -> spine l @@ Hole pos
        | Var (x, l) ->
          (* x is a level in the domain and y a level in the codomain. *)
          spine l @@
          (
            match IntMap.find_opt x r.ren with
            | Some (Some y) -> var y
            | Some None ->
              if !Common.show_debug then debug "DUPLICATE %s\n" (V.to_string k (V.var x));
              raise Unification
            | None ->
              if !Common.show_debug then debug "ESCAPED %s\n" (V.to_string k (V.var x));
              raise Unification
          )
        | Opaque (o, l) ->
          spine l @@ Opaque (Some o)
        | I -> I
        | I0 -> I0
        | I1 -> I1
        | Iv (i, j) -> Iv (rename r i, rename r j)
        | Iw (i, j) -> Iw (rename r i, rename r j)
        | t -> failwith @@ Printf.sprintf "TODO: rename %s" (V.to_string k t)
      in
      rename r t
    in
    let t = rename m r t in
    let t =
      (* TODO: correctly handle side... *)
      T.abss (List.init r.cod (fun i -> "x" ^ string_of_int i)) t
    in
    Unification.set m t
  in
  (* We only unify values which have the same type, up to the level of universes, so that the solutions of metavariables are well-typed, excepting that their universe might be too large: this is checked afterward by [check_metas]. This is not the case for the arguments of stuck eliminators, whose motives might differ: those are compared without solving metavariables ([solve] is false).

     Definitions are unfolded lazily. When the same definition occurs on both sides, we try to unify the arguments before unfolding it: this avoids costly unfoldings, and metavariables could often not be solved anymore if the definition unfolds to a stuck eliminator. NOTE: the definition might not be injective, in which case the solution might not be the most general one. *)
  let rec unify ?(solve=true) k t u =
    let unfold = function V.Def (_, _, v) -> Lazy.force v | t -> t in
    match V.force_meta t, V.force_meta u with
    | t, u when Level.is_level t || Level.is_level u -> unify_level ~solve k t u
    | (Def (g, l, _) as t), (Def (g', l', _) as u) when g.id = g'.id && List.length l = List.length l' ->
      let s = Unification.save () in
      (
        try List.iter2 (unify ~solve k) l l'
        with Unification -> Unification.restore s; unify ~solve k (unfold t) (unfold u)
      )
    (* Metavariables are solved with folded definitions. *)
    | (Meta _ as t), u | t, (Meta _ as u) -> unify_whnf ~solve k t u
    (* Unfold the most recent definition first, since it might unfold to the other one. *)
    | (Def (g, _, _) as t), (Def (g', _, _) as u) ->
      if g.id > g'.id then unify ~solve k (unfold t) u else unify ~solve k t (unfold u)
    | (Def _ as t), u -> unify ~solve k (unfold t) u
    | t, (Def _ as u) -> unify ~solve k t (unfold u)
    | t, u -> unify_whnf ~solve k t u
  (* Unify values in weak head normal form (except for definitions opposite to a metavariable). *)
  and unify_whnf ~solve k t u =
    let unify = unify ~solve in
    (* Values which are not functions: eta-expansion fails for those (they can occur when unifying ill-typed values, e.g. arguments of a definition after a previous argument failed to unify). *)
    let not_function : V.t -> bool = function
      | Type _ | Level | LZero | LSuc _ | LMax _ | LOmega | IndType _ | IndTerm _ | Pi _ | Sigma _ | Pair _ | Arr _ | Tens _ | TensPair _ | Flat _ | Flatten _ | Eq _ | Refl _ | RecordType _ | Record _ | I | I0 | I1 | Iv _ | Iw _ -> true
      | _ -> false
    in
    let spine k l l' =
      if List.length l <> List.length l' then raise Unification;
      List.iter2 (unify k) l l'
    in
    match t, u with
    (* The arguments of stuck eliminators might have different types: do not solve metavariables there (see test/fail/meta-ill-typed.batt). *)
    | t, u when solve && V.is_applied_eliminator t && V.is_applied_eliminator u ->
      (
        try unify_whnf ~solve:false k t u
        with Unification when Unification.blocked t || Unification.blocked u -> Unification.defer pos k t u
      )
    | Type l, Type l' -> unify_level ~solve k l l'
    | Level, Level -> ()
    | IndType (i, l), IndType (i', l') ->
      if i <> i' then raise Unification;
      spine k l l'
    | IndTerm (t, l), IndTerm (t', l') ->
      if t <> t' then raise Unification;
      spine k l l'
    | IndType_ind (i, t, l), IndType_ind (i', t', l') ->
      if i <> i' then raise Unification;
      spine k t t'; (* NOTE: this is not a spine but ok *)
      spine k l l'
    | Pi (i, s, a, b), Pi (i', s', a', b') ->
      if i <> i' then raise Unification;
      if s <> s' then raise Unification;
      unify k a a';
      unify (k+1) (V.capp b (V.var k)) (V.capp b' (V.var k))
    | Abs t, Abs t' ->
      unify (k+1) (V.capp t (V.var k)) (V.capp t' (V.var k))
    (* eta-expansion *)
    | (Abs _ as t), u
    | t, (Abs _ as u) ->
      if not_function t || not_function u then raise Unification;
      let x = V.var k in
      unify (k+1) (V.app t x) (V.app u x)
    | Meta (m, s), Meta (m', s') when m.id = m'.id ->
      if List.length s <> List.length s' then raise Unification;
      List.iter2 (unify k) s s'
    | Sigma (a, b), Sigma (a', b') ->
      unify k a a';
      unify (k+1) (V.capp b (V.var k)) (V.capp b' (V.var k))
    | Tens (a, b), Tens (a', b') ->
      unify k a a';
      unify k b b'
    | Pair (t, u), Pair (t', u')
    | TensPair (t, u), TensPair (t', u') ->
      unify k t t';
      unify k u u'
    | Eq (a, t, u), Eq (a', t', u') ->
      unify k a a';
      unify k t t';
      unify k u u'
    | Pair_ind (t, l), Pair_ind (t', l')
    | Tens_ind (t, l), Tens_ind (t', l') ->
      unify (k+2) (V.capp2 t (V.var k) (V.var (k+1))) (V.capp2 t' (V.var k) (V.var (k+1)));
      spine k l l'
    | Arr (s, a, b), Arr (s', a', b') ->
      if s <> s' then raise Unification;
      unify k a a';
      unify (k+1) (V.capp b (V.var k)) (V.capp b' (V.var k))
    | Flat a, Flat a' -> unify k a a'
    | Flatten t, Flatten t' -> unify k t t'
    | Flat_ind (t, l), Flat_ind (t', l') ->
      unify (k+1) (V.capp t (V.var k)) (V.capp t' (V.var k));
      spine k l l'
    | Refl t, Refl t' ->
      unify k t t'
    | J (r, l), J (r', l') ->
      unify k r r';
      spine k l l'
    | Opaque (o, l), Opaque (o', l') ->
      if o <> o' then raise Unification;
      spine k l l'
    | Var (x, l), Var (x', l') ->
      if x <> x' then raise Unification;
      spine k l l'
    | Hole (pos, l), Hole (pos', l') ->
      if pos <> pos' then raise Unification;
      spine k l l'
    | I, I | I0, I0 | I1, I1 -> ()
    | (Iv _ | Iw _), _ | _, (Iv _ | Iw _) when interval_le k t u && interval_le k u t -> ()
    (* The two are not equal yet, but might be if we solve metavariables. *)
    | Iv (i, j), Iv (i', j')
    | Iw (i, j), Iw (i', j') ->
      unify k i i';
      unify k j j'
    | Meta _, _ | _, Meta _ when not solve -> raise Unification
    | Meta _, Meta _ -> Unification.defer pos k t u
    (* The spine is not a pattern because of a metavariable, which might be solved later on (e.g. ?A ?x against A x, with ?A and ?x determined by the expected type): postpone. *)
    | Meta (_, l), _ | _, Meta (_, l) when Unification.flex_spine l -> Unification.defer pos k t u
    | Meta (m, l), t -> solve_meta k m l t
    | t, Meta (m, l) -> solve_meta k m l t
    (* eta-expansion (needs to be after meta-variables, otherwise the spine might contain a pair and not be a pattern *)
    (* only for unapplied eliminators: an applied one is stuck (neutral) and applying it to a pair would only grow its spine, looping forever *)
    | (Pair_ind (_, []) as t), u
    | t, (Pair_ind (_, []) as u) ->
      if not_function t || not_function u then raise Unification;
      let x = V.var k in
      let y = V.var (k+1) in
      let p = V.Pair (x,y) in
      unify (k+2) (V.app t p) (V.app u p)
    (* The η-rule for functions out of a tensor is not vanilla (it fails in the intended homotopical models). *)
    | (Tens_ind (_, []) as t), u
    | t, (Tens_ind (_, []) as u) when !Common.unsafe_eta ->
      if not_function t || not_function u then raise Unification;
      let x = V.var k in
      let y = V.var (k+1) in
      let p = V.TensPair (x,y) in
      unify (k+2) (V.app t p) (V.app u p)
    (* The eliminator might compute once the metavariable is solved: postpone. *)
    | t, u when solve && (Unification.blocked t || Unification.blocked u) -> Unification.defer pos k t u
    | t, u ->
      if !Common.show_debug then debug "CLASH %s VS %s \n%!" (V.to_string k t) (V.to_string k u);
      raise Unification
  (* Unify universe levels. *)
  and unify_level ~solve k t u =
    let equal a b = try unify ~solve:false k a b; true with Unification -> false in
    match Level.normalize t, Level.normalize u with
    | Omega, Omega -> ()
    | Omega, _ | _, Omega -> raise Unification
    | Max (c, l), Max (c', l') ->
      let le (c, l) (c', l') =
        (c <= c' || List.exists (fun (_, n) -> c <= n) l')
        && List.for_all (fun (v, n) -> List.exists (fun (v', n') -> n <= n' && atom_equal ~equal v v') l') l
      in
      if not (le (c, l) (c', l') && le (c', l') (c, l)) then
        (
          if not solve || not (List.exists Level.is_meta l || List.exists Level.is_meta l') then raise Unification;
          (* Solve ?m + n = max (c, l). *)
          let solve_atom (m : V.meta) s n (c, l) =
            let occurs (v, _) = match v with V.Meta (m', _) -> m'.id = m.id | _ -> false in
            if List.exists occurs l || Unification.flex_spine s then Unification.defer_level pos k t u
            else if List.exists (fun a -> snd a < n && not (Level.is_meta a)) l || (l = [] && c < n) then raise Unification
            else if List.exists (fun (_, i) -> i < n) l then Unification.defer_level pos k t u
            else solve_meta k m s (Level.to_value (Max (max 0 (c-n), List.map (fun (v, i) -> v, i-n) l)))
          in
          match (c, l), (c', l') with
          | (c, [V.Meta (m, s), n]), b when c <= n -> solve_atom m s n b
          | b, (c, [V.Meta (m, s), n]) when c <= n -> solve_atom m s n b
          (* A maximum is zero when all its members are. *)
          | (0, []), (0, l) | (0, l), (0, []) ->
            List.iter (function (V.Meta (m, s), 0) when not (Unification.flex_spine s) -> if m.value = None then solve_meta k m s LZero | (V.Meta _, 0) -> Unification.defer_level pos k t u | _ -> raise Unification) l
          | _ -> Unification.defer_level pos k t u
        )
  (* Atoms of levels are neutral values: calling [unify] on metavariables would loop. *)
  and atom_equal ~equal v v' =
    match v, v' with
    | V.Meta (m, s), V.Meta (m', s') -> m.id = m'.id && List.length s = List.length s' && List.for_all2 equal s s'
    | Meta _, _ | _, Meta _ -> false
    | _ -> equal v v'
  (* Whether [t] is below [u] in the free distributive lattice on atoms (values which are not lattice operations), which are compared up to conversion. *)
  and interval_le k t u =
    let equal a b = try unify ~solve:false k a b; true with Unification -> false in
    (* Proof search in sequent calculus: a sequent l ⊢ r means that the meet of l is below the join of r. We first decompose the values on the left, and then those on the right, accumulating atoms. All the rules are invertible, so that there is no need for backtracking. *)
    let rec left atoms = function
      | [] -> right atoms [] [u]
      | i::l ->
        match V.force i with
        | I0 -> true
        | I1 -> left atoms l
        | Iw (i, j) -> left atoms (i::j::l)
        | Iv (i, j) -> left atoms (i::l) && left atoms (j::l)
        | _ -> left (i::atoms) l
    and right l atoms = function
      | [] -> List.exists (fun a -> List.exists (equal a) atoms) l
      | i::r ->
        match V.force i with
        | I1 -> true
        | I0 -> right l atoms r
        | Iv (i, j) -> right l atoms (i::j::r)
        | Iw (i, j) -> right l atoms (i::r) && right l atoms (j::r)
        | _ -> right l (i::atoms) r
    in
    left [] [t]
  in
  unify k t u;
  while Unification.has_solvable () do
    let _pos, k, t, u = Unification.pop () in
    unify k t u
  done

(** Solve the deferred unification problems and make sure that there are none left. *)
let finalize_unify () =
  while Unification.has_solvable () do
    let pos, k, t, u = Unification.pop () in
    unify ~pos k t u
  done;
  if not @@ Unification.is_empty () then
    let pb =
      List.rev (Unification.deferred ())
      |> List.map (fun (pos,k,t,u) -> Printf.sprintf "- %s: %s vs %s" (Pos.opt_to_string pos) (V.to_string k t) (V.to_string k u))
      |> String.concat "\n"
    in
    failwith @@ Printf.sprintf "%d unsolved unification problems:\n%s" (List.length (Unification.deferred ())) pb

let unify_base = unify

let unify k env t a b =
  try unify ~pos:(T.Position.find_opt t) k a b
  with Unification -> error ~t "term has type %s but %s expected" (string_of_value k env a) (string_of_value k env b)

(** Level of the universe of a type (supposed to be well-typed), in a context of level [k], [tenv] being the types of its variables. Raises [Unification] when the level cannot be determined. *)
let rec level k tenv v : value =
  let universe a = match V.force a with V.Type l -> l | _ -> raise Unification in
  (* Type of a value of given type applied to a spine. *)
  let app =
    List.fold_right
      (fun u a ->
         match V.force a with
         | V.Pi (_, _, _, b) | Arr (_, _, b) -> V.capp b u
         | Type _ as a -> a (* recursive call to a family of types, see below *)
         | _ -> raise Unification)
  in
  match V.force_meta v with
  | Def (g, l, u) -> (try universe (app l (Lazy.force g.ty)) with Unification -> level k tenv (Lazy.force u))
  | Var (x, l) -> universe (app l (Type_env.find x tenv))
  | Opaque ((`Postulate (_, n) | `Abstract (_, n)), l) -> universe (app l (V.Opaque.ty n))
  | Type l -> LSuc l
  (* All the branches of a type defined by elimination should have the same level: there, the variable k is the recursive call, and k+1 stands for the other arguments. The latter is deliberately not given a type, so that we fail if the level depends on it. *)
  | IndType_ind (i, t::ts, (_::_ as l)) ->
    let l = List.tl (List.rev l) in
    let n = level k tenv (V.apps t l) in
    let x, r = V.var (k+1), V.var k in
    let args = match i with `Nat -> [x; r] | `List -> [x; x; r] | _ -> [] in
    List.iter (fun t -> unify_base ~pos:None (k+2) (level (k+2) (Type_env.add k (V.Type n) tenv) (V.apps t (args @ l))) n) ts;
    n
  | IndType (`List, [a]) -> level k tenv a
  | IndType _ | I | Level -> LZero
  | Flat a | Eq (a, _, _) -> level k tenv a
  | Tens (a, b) -> V.level_max (level k tenv a) (level k tenv b)
  | Pi (_, _, a, b) | Arr (_, a, b) | Sigma (a, b) ->
    let lb = level (k+1) (Type_env.add k a tenv) (V.capp b (V.var k)) in
    if Level.depends k lb then raise Unification;
    V.level_max (level k tenv a) lb
  | _ -> raise Unification

(** Check that a value of type [a], up to universe levels, really has this type. *)
let rec check_level ~pos k tenv a v =
  match V.force a with
  | V.Type l -> unify_base ~pos k (level k tenv v) l
  | Pi (_, _, a, b) | Arr (_, a, b) -> check_level ~pos (k+1) (Type_env.add k a tenv) (V.capp b (V.var k)) (V.app v (V.var k))
  | _ -> ()

(** Metavariables created during elaboration, most recent first, along with a function checking the universe levels of their solution (which raises [Unification] when those are too large): those should all be solved in the end. When an elaboration is discarded (some terms are elaborated twice), this should be set back to its previous value, because the metavariables of the discarded elaboration might never be solved. *)
let metas = ref ([] : (V.meta * (value -> unit)) list)

(** Make sure that all the registered metavariables are solved, as well as those occurring in the given terms, and that the universes of their solutions are not too large (see test/fail/meta-universe*.batt). *)
let check_metas terms =
  let visited = Hashtbl.create 100 in
  let unsolved = ref [] in
  (* We have to look into solutions, because they might contain metavariables which are not registered: those created by pruning, or those of a discarded elaboration (whose type is used afterward). [pos] is the position of the registered metavariable. *)
  let is_level (m:V.meta) = V.force m.ty = V.Level in
  let rec check pos (m:V.meta) =
    if not (Hashtbl.mem visited m.id) then
      (
        Hashtbl.add visited m.id ();
        let pos = if m.pos <> None then m.pos else pos in
        match m.value with
        | Some v -> check_term pos (V.readback 0 v)
        | None when is_level m -> ()
        | None -> unsolved := Printf.sprintf "- %s: %s" (Pos.opt_to_string pos) (V.Meta.to_string m) :: !unsolved
      )
  and check_term pos = function
    | T.Meta (`Generated id) -> check pos (V.Meta.get id)
    | t -> T.iter (check_term pos) t
  in
  let metas = List.rev !metas in
  List.iter (fun (m, _) -> check None m) metas;
  List.iter (check_term None) terms;
  if !unsolved <> [] then failwith @@ "unsolved metavariables:\n" ^ String.concat "\n" (List.rev !unsolved);
  let error (m:V.meta) = failwith @@ Printf.sprintf "%s: the universe of %s is not the expected one or cannot be determined" (Pos.opt_to_string m.pos) (V.to_string 0 (Option.get m.value)) in
  (* The levels can only be computed when everything (excepting levels) is solved. We do not have to consider the metavariables which are not registered: those created by pruning are part of the solutions of other ones, and those of discarded elaborations do not occur in terms. *)
  List.iter (fun ((m:V.meta), check_level) -> if not (is_level m) then try check_level (Option.get m.value) with Unification -> error m) metas;
  (* Solve the remaining equations between levels, as long as we progress. *)
  let level_error (pos,k,t,u) = failwith @@ Printf.sprintf "%s: universe level %s expected to be %s" (Pos.opt_to_string pos) (V.to_string k t) (V.to_string k u) in
  let rec solve () =
    let trail = !Unification.trail in
    let l = Unification.pop_levels () in
    List.iter (fun (pos,k,t,u) -> try unify_base ~pos k t u with Unification -> level_error (pos,k,t,u)) l;
    if !Unification.trail != trail then solve ()
  in
  solve ();
  (* The remaining levels are not determined: take the lowest ones. *)
  let set_zero (m:V.meta) n = if m.value = None then Unification.set m (T.abss (List.init n (fun i -> "x" ^ string_of_int i)) T.LZero) in
  let rec default n = function
    | T.App (t, _, u) -> default (n+1) t; default 0 u
    | T.Meta (`Generated id) ->
      let m = V.Meta.get id in
      if m.value = None && is_level m then set_zero m n
    | t -> T.iter (default 0) t
  in
  List.iter (fun (_,k,t,u) -> incr Stats.level_defaults; default 0 (V.readback k t); default 0 (V.readback k u)) !Unification.state.levels;
  solve ();
  List.iter (fun ((m:V.meta), _) -> match m.value with Some v -> default 0 (V.readback 0 v) | None -> ()) metas;
  List.iter (default 0) terms;
  List.iter level_error (Unification.pop_levels ())

(** Make sure that there are no unification problems or unsolved metavariables left, neither registered nor in the given terms. This is called for each declaration before creating the corresponding constant, so that constants never contain unsolved metavariables: otherwise, those could be solved with the constant itself, from which we could prove ⊥ (see test/fail/meta-scope*.batt). *)
let finalize terms =
  finalize_unify ();
  check_metas terms;
  metas := []

(** Generate a fresh metavariable in the context [ctx]: it may only depend on the variables available
    in this context (e.g. only on crisp variables in a crisp context, such as the one of an implicit
    crisp argument {A ∷ U}, see test/fail/crisp-implicit.batt). By default, it is a type, in a universe whose level is also a metavariable. *)
let rec fresh_meta ~ctx ?pos ?ty env =
  (* Variables are looked up by entry, so that a variable is not mistaken for another one with the
     same name. *)
  let ty = match ty with Some ty -> ty | None -> V.Type (V.eval env @@ fresh_meta ~ctx ?pos ~ty:V.Level env) in
  let is_level = V.force ty = V.Level in
  let available i =
    match Context.assoc_opt (Env.entry_of_index env i) ctx with
    (* Levels are only supposed to depend on levels: this avoids having the level of the codomain of a function type depend on its argument. *)
    | Some a -> not is_level || V.force a = V.Level
    | None -> false
  in
  (* We only keep variables, each one once, so that the metavariable is applied to a pattern: the
     values of let-bound names which are not variables (e.g. applications f x) are expressed in
     terms of the variables, and let-bound aliases of variables would repeat them. Variables which
     are not available in the context are not kept either, so that the metavariable cannot be solved
     with a term using them (pattern unification fails to rename them, see the pruning in
     solve_meta). Here, i is a de Bruijn index in env. *)
  let rec aux seen i = function
    | [] -> []
    | (_x,v)::l ->
      match V.force v with
      | Var (n, []) when not (List.mem n seen) && available i -> (T.Var' i)::(aux (n::seen) (i+1) l)
      | _ -> aux seen (i+1) l
  in
  let vars = aux [] 0 env in
  let m = V.Meta.fresh ?pos ty in
  (* The level only has to be larger than the one of all the variables in env, which are at most as many as its entries. *)
  let check_level v = check_level ~pos (List.length env) (Type_env.of_context env ctx) ty (V.apps v (List.map (V.eval env) vars)) in
  metas := (m, check_level) :: !metas;
  T.apps (T.Meta (`Generated m.id)) vars

let fresh_level ~ctx ?pos env = V.eval env @@ fresh_meta ~ctx ?pos ~ty:V.Level env

(** Level of a function type, where the level [lb] of the codomain is given in the context extended with the argument (of level [k]). When it depends on it, the type is not in a universe of finite level. *)
let level_pi ~ctx ?pos k env la lb =
  let lb =
    if not (Level.depends k lb) then lb else
      let s = Unification.save () in
      let l = fresh_level ~ctx ?pos env in
      try unify_base ~pos (k+1) l lb; l
      with Unification -> Unification.restore s; V.LOmega
  in
  V.level_max la lb

(** Toplevel environment and context, which contain the builtins. *)
let toplevel =
  let toplevel = lazy (
    let env = ref ([] : V.environment) in
    let ctx = ref Context.empty in
    let add ?(crispness=T.Crisp) x a t =
      (* Builtins are inlined global definitions, so that they can be referred to directly (and not by looking them up in the environment). *)
      let g = V.Global.fresh ~inline:true x (Lazy.from_val a) (Lazy.from_val t) in
      env := (x, V.Def (g, [], g.value)) :: !env;
      ctx := Context.ext ~crispness !ctx !env x a
    in
    let current = !V.Origin.current in
    V.Origin.current := "";
    if !Common.builtins then
      (
        let type_ n = V.eval [] (Type (T.level n)) in
        let type0 = type_ 0 in
        (* add "Type" type1 type0; *)
        (* add "U" type1 type0; *)
        add "TYPE" (type_ 2) (type_ 1);
        add "Level" type0 V.Level;
        add "lzero" V.Level V.LZero;
        add "lsuc" (V.eval [] @@ Pi (Explicit, Normal, "_", Level, Level)) (V.eval [] @@ Abs (Explicit, "l", LSuc (Var "l")));
        add "lmax" (V.eval [] @@ Pi (Explicit, Normal, "_", Level, Pi (Explicit, Normal, "_", Level, Level))) (V.eval [] @@ T.abss ["l"; "m"] (LMax (Var "l", Var "m")));
        let empty = V.IndType (`Empty, []) in
        add "empty" type0 empty;
        let unit = V.IndType (`Unit, []) in
        add "unit" type0 unit;
        let bool = V.IndType (`Bool, []) in
        add "bool" type0 bool;
        let nat = V.IndType (`Nat, []) in
        add "nat" type0 nat;
        (* The successor function (constructors are always fully applied, so we eta-expand). *)
        add "succ" (V.Pi (Explicit, Normal, IndType (`Nat, []), ("_", IndType (`Nat, []), []))) (V.eval [] @@ Abs (Explicit, "n", IndTerm (`Succ, [Var "n"])));
        (* Lists. *)
        let list a = T.IndType (`List, [a]) in
        add "list" (V.eval [] @@ Pi (Implicit, Normal, "l", Level, Pi (Explicit, Normal, "_", Type (Var "l"), Type (Var "l")))) (V.eval [] @@ Abs (Implicit, "l", Abs (Explicit, "A", list (Var "A"))));
        add "cons"
          (V.eval [] @@ Pi (Implicit, Normal, "l", Level, Pi (Implicit, Normal, "A", Type (Var "l"), Pi (Explicit, Normal, "_", Var "A", Pi (Explicit, Normal, "_", list (Var "A"), list (Var "A"))))))
          (V.eval [] @@ T.abss ["l"; "A"; "x"; "l"] (IndTerm (`Cons, [Var "x"; Var "l"])));
      );
    V.Origin.current := current;
    !env, !ctx
  )
  in
  fun () -> Lazy.force toplevel

(** A module loaded in the current session. *)
type modul =
  {
    global : V.global; (** the global definition of the module *)
    ty : value; (** its type *)
    digest : string; (** digest of its source *)
    dependencies : string list; (** modules it depends on (transitively, in loading order) *)
  }

(** Modules loaded in the current session. *)
let modules : (string, modul) Hashtbl.t = Hashtbl.create 100

(** Modules currently being imported, most recent first (used to detect cyclic imports). *)
let importing = ref ([] : string list)

(** Dependencies of the module being imported, most recent first. *)
let dependencies = ref ([] : string list)

(** Crispness of a let with given qualifiers (other qualifiers only make sense for declarations). *)
let let_crispness ~t q =
  if List.exists (fun q -> q <> (T.Crisp : T.qualifier)) q then error ~t "qualifier not supported in let";
  T.crispness_of_qualifiers q

(** Crispness of the induction hypothesis when eliminating an argument of crispness [c] in context [ctx]. Even when the argument is crisp, the hypothesis is the result of the elimination, which might depend on the non-crisp variables of the context, so that it is only crisp when there are none (otherwise, we could show that every type is discrete, see test/fail/crisp-nat-hypothesis.batt). *)
let ih_crispness (c:V.crispness) ((_,b):context) : V.crispness =
  if c = Crisp && b = Bunch.Empty then Crisp else Normal

(** Check that term has given type and elaborate it. Here, [k] is the current level (the number of bound variables, which is the length of [env] minus the number of definitions), values use de Bruijn levels and the elaborated terms use de Bruijn indices in [env]. *)
let rec check k env ctx (t:term) (a:value) : term =
  if !Common.show_debug then debug "CHECK %s : %s\n%!" (string_of_term env t) (string_of_value k env a);
  (* let cenv, benv = ctx in *)
  (* Printf.printf "      %s\n%!" (Context.to_string k ctx); *)
  let t0 = t in
  let pos = T.Position.find_opt t in
  (* The elaborated term inherits the position of the original one. *)
  T.Position.transfer t0 @@
  match t, V.force a with
  | Abs (i, x, t), Pi (i', c, a, b) when i = i' ->
    let xv = V.var k in
    let k = k+1 in
    let env = (x,xv)::env in
    let ctx = Context.ext ~crispness:c ctx env x a in
    let t = check k env ctx t (V.capp b xv) in
    Abs (i, x, t)
  | Abs (i, x, t), Arr (s, a, b) ->
    assert (i = Explicit);
    let xv = V.var k in
    let k = k+1 in
    let env = (x,xv)::env in
    let ctx = Context.ext_tens ctx s env x a in
    let t = check k env ctx t (V.capp b xv) in
    Abs (i, x, t)
  | Let (q, x, a, t, u), b ->
    let c = let_crispness ~t:t0 q in
    let a, _level = check_type k env (Context.crisp ~crispness:c ctx) a in
    let av = V.eval env a in
    let t = check k env (Context.crisp ~crispness:c ctx) t av in
    let env = (x, V.eval env t)::env in
    let ctx = Context.ext ~crispness:c ctx env x av in
    let u = check k env ctx u b in
    Let (q, x, a, t, u)
  | Pair (t, u), Sigma (a, b) ->
    let t = check k env ctx t a in
    let u =
      let t = V.eval env t in
      check k env ctx u (V.capp b t)
    in
    Pair (t, u)
  | Pair_ind (x, y, t), Pi (Explicit, c, a, b) ->
    (
      match V.force a with
      | Sigma (a1, a2) ->
        let x1 = V.var k in
        let x2 = V.var (k+1) in
        let k = k+2 in
        let env = (x,x1)::env in
        let ctx = Context.ext ~crispness:c ctx env x a1 in
        let env = (y,x2)::env in
        let ctx = Context.ext ~crispness:c ctx env y (V.capp a2 x1) in
        let t = check k env ctx t (V.capp b (Pair (x1, x2))) in
        Pair_ind (x, y, t)
      | _ -> failwith "pair_ind: type of argument is expected to be a Sigma type"
    )
  | Pair_ind (x, y, t), Arr (side, a, b) ->
    (* Rules Σ-Elim^lax and Σ-Elim^oplax: the body is checked in (x:A, y:B) ⊗ Γ (lax) or Γ ⊗ (x:A, y:B) (oplax). *)
    let a1, a2 =
      match V.force a with
      | Sigma (a1, a2) -> a1, a2
      | _ -> error ~t:t0 "Σ-type expected for the argument of the arrow"
    in
    let x' = V.var k in
    let y' = V.var (k+1) in
    let k = k+2 in
    let env = (y,y')::(x,x')::env in
    let ctx =
      let cctx, bctx = ctx in
      let bctx = Bunch.tens ~side bctx (Bunch.Prod (Bunch.Decl (x, Env.lastn env 1, a1), Bunch.Decl (y, Env.last env, V.capp a2 x'))) in
      cctx, bctx
    in
    let t = check k env ctx t (V.capp b (Pair (x', y'))) in
    Pair_ind (x, y, t)
  | TensPair (t, u), Tens (a, b) ->
    let ctxa, ctxb = Context.split ~t:t0 ~vars:(names k env) ~env k (FV.term t) (FV.term u) ctx in
    let t = check k env ctxa t a in
    let u = check k env ctxb u b in
    TensPair (t, u)
  | Tens_ind (x, y, t), Pi (Explicit, c, a, b) ->
    (
      match V.force a with
      | Tens (a1, a2) ->
        let x' = V.var k in
        let y' = V.var (k+1) in
        let k = k+2 in
        let ctx =
          match c with
          | Normal ->
            let env = (y,y')::(x,x')::env in
            let cctx, bctx = ctx in
            let bctx = Bunch.Prod (bctx, Bunch.Tens (Bunch.Decl (x, Env.lastn env 1, a1), Bunch.Decl (y, Env.last env, a2))) in
            cctx, bctx
          | Crisp ->
            let env = (x,x')::env in
            let ctx = Context.ext_crisp ctx env x a1 in
            let env = (y,y')::env in
            Context.ext_crisp ctx env y a2
        in
        let env = (y,y')::(x,x')::env in
        let t = check k env ctx t (V.capp b (TensPair (x', y'))) in
        Tens_ind (x, y, t)
      | _ -> failwith "tens_ind"
    )
  | Tens_ind (x, y, t), Arr (side, a, b) ->
    let a1, a2 =
      match V.force a with
      | Tens (a1, a2) -> a1, a2
      | _ -> error ~t:t0 "tensor expected for the argument of the arrow"
    in
    let x' = V.var k in
    let y' = V.var (k+1) in
    let k = k+2 in
    let env = (y,y')::(x,x')::env in
    let ctx =
      let cctx, bctx = ctx in
      let bctx = Bunch.tens ~side bctx (Bunch.Tens (Bunch.Decl (x, Env.lastn env 1, a1), Bunch.Decl (y, Env.last env, a2))) in
      cctx, bctx
    in
    let t = check k env ctx t (V.capp b (TensPair (x', y'))) in
    Tens_ind (x, y, t)
  | IndType_ind (`Empty, []), Pi (Explicit, _, a, _)
  | IndType_ind (`Empty, []), Arr (_, a, _) ->
    unify k env t a (IndType (`Empty, []));
    IndType_ind (`Empty, [])
  | IndType_ind (`Unit, [t]), Pi (Explicit, _, a, b) ->
    unify k env t a (IndType (`Unit, []));
    let t = check k env ctx t (V.capp b (IndTerm (`Unit, []))) in
    IndType_ind (`Unit, [t])
  | IndType_ind (`Unit, [t]), Arr (_, a, b) ->
    unify k env t a (IndType (`Unit, []));
    let t = check k env ctx t (V.capp b (IndTerm (`Unit, []))) in
    IndType_ind (`Unit, [t])    
  | IndType_ind (`Bool, [tf;tt]), Pi (Explicit, _, a, b) ->
    unify k env t a (IndType (`Bool, []));
    let tf = check k env ctx tf (V.capp b (IndTerm (`Bool false, []))) in
    let tt = check k env ctx tt (V.capp b (IndTerm (`Bool true, []))) in
    IndType_ind (`Bool, [tf;tt])
  | IndType_ind (`Bool, [tf;tt]), Arr (_, a, b) ->
    unify k env t a (IndType (`Bool, []));
    let tf = check k env ctx tf (V.capp b (IndTerm (`Bool false, []))) in
    let tt = check k env ctx tt (V.capp b (IndTerm (`Bool true, []))) in
    IndType_ind (`Bool, [tf;tt])
  | IndType_ind (`Nat, [tz;ts]), Pi (Explicit, c, a, b) ->
    unify k env t a (IndType (`Nat, []));
    let tz = check k env ctx tz (V.capp b (IndTerm (`Zero, []))) in
    (* The type (n : ℕ) → C n → C (succ n) of the step. *)
    let s =
      let env = ["C", V.Abs b] in
      V.eval env @@ T.Pi (Explicit, c, "n", IndType (`Nat, []), T.Pi (Explicit, ih_crispness c ctx, "_", T.app (Var "C") (Var "n"), T.app (Var "C") (IndTerm (`Succ, [Var "n"]))))
    in
    let ts = check k env ctx ts s in
    IndType_ind (`Nat, [tz;ts])
  | IndType_ind (`Nat, _), Arr _ -> error ~t "induction on natural numbers is not supported for lax arrows"
  | IndType_ind (`List, [tn;tc]), Pi (Explicit, c, a, b) ->
    (* The type of the elements. *)
    let ea =
      match V.force a with
      | IndType (`List, [ea]) -> ea
      | _ ->
        let ea = V.eval env @@ fresh_meta ~ctx ?pos env in
        unify k env t a (IndType (`List, [ea]));
        ea
    in
    let tn = check k env ctx tn (V.capp b (IndTerm (`Nil, []))) in
    (* The type (x : A) → (l : List A) → C l → C (cons x l) of the step. *)
    let s =
      let env = ["C", V.Abs b; "A", ea] in
      V.eval env @@
      T.Pi (Explicit, c, "x", Var "A",
            T.Pi (Explicit, c, "l", IndType (`List, [Var "A"]),
                  T.Pi (Explicit, ih_crispness c ctx, "_", T.app (Var "C") (Var "l"), T.app (Var "C") (IndTerm (`Cons, [Var "x"; Var "l"])))))
    in
    let tc = check k env ctx tc s in
    IndType_ind (`List, [tn;tc])
  | IndType_ind (`List, _), Arr _ -> error ~t "induction on lists is not supported for lax arrows"
  | Flatten t, Flat a ->
    let t = check k env (Context.crisp ctx) t a in
    Flatten t
  | Flat_ind (x, t), Pi (Explicit, _, a, b) ->
    let a =
      match V.force a with
      | Flat a -> a
      | _ -> error ~t "flat type expected"
    in
    let xv = V.var k in
    let k = k+1 in
    let env = (x,xv)::env in
    let t = check k env (Context.ext_crisp ctx env x a) t (V.capp b (Flatten xv)) in
    Flat_ind (x, t)
  | Flat_ind (x, t), Arr (_, a, b) ->
    let a =
      match V.force a with
      | Flat a -> a
      | _ -> error ~t:t0 "flat type expected for the argument of the arrow"
    in
    let xv = V.var k in
    let k = k+1 in
    let env = (x,xv)::env in
    let t = check k env (Context.ext_crisp ctx env x a) t (V.capp b (Flatten xv)) in
    Flat_ind (x, t)
  | Refl t, Eq (a, u, u') ->
    let t = check k env ctx t a in
    (
      let t = V.eval env t in
      try
        unify_base ~pos k t u;
        unify_base ~pos k t u'
      with Unification ->
        error ~t:t0 "reflexivity cannot prove %s ≡ %s" (string_of_value k env u) (string_of_value k env u')
    );
    Refl t
  | J r, Pi (_, cy, a, b) ->
    (* The type should be of the form {y : a} (p : x ≡ y) → P[y,p], where x does not depend on y, and p is crisp when y is. *)
    let unpi ?icit k a =
      let a0 = a in
      match V.force a with
      | Pi (icit', c, a, b) when icit = None || Some icit' = icit -> c, a, b
      | _ -> error ~t "got %s but function type expected" (string_of_value k env a0)
    in
    let x =
      let y, k' = V.var k, k+1 in
      let cp, b', _ = unpi k' (V.capp b y) in
      match b' with
      | Eq (a', x, y') when y' = y ->
        (* Otherwise, every path between crisp points would be crisp (see test/fail/crisp-path-induction.batt). *)
        if cy = Crisp && cp = Normal then error ~t:t0 "the path has to be crisp in order to match on it, since its endpoint is crisp";
        unify_base ~pos k' a a';
        (* Make sure that x does not depend on y, by unifying it with a metavariable applied to the other variables only (otherwise, we could prove axiom K, see test/fail/path-induction-loop.batt). *)
        let x0 = V.Meta (V.Meta.fresh a, List.init k (fun i -> V.var (k-1-i))) in
        (try unify_base ~pos k' x0 x
         with Unification -> error ~t:t0 "cannot match on a path whose two endpoints depend on the matched variable");
        x0
      | _ -> error ~t "identity type expected"
    in
    let c = V.capp (let _, _, p = unpi ~icit:Explicit k @@ V.capp b x in p) (Refl x) in
    let r = check k env ctx r c in
    J r
  | Opaque (Some o), a ->
    (* This is before implicit abstraction insertion so that the postulate gets its full type. *)
    important "\nPOSTULATE %s %s\n%!" (T.string_of_opaque o) (string_of_value k env a);
    Opaque (Some o)
  | _, Pi (Implicit, _, _, (x, _, _)) ->
    (* Insert implicit abstraction. Its variable is in scope in t (so that implicit binders of the
       signature can be used in the definition), unless it would shadow a variable used in t. *)
    let fv = try T.FV.term t with _ -> T.FV.of_list (List.map fst env) in
    let x = T.fresh_name (fun y -> List.mem_assoc y env && T.FV.mem y fv) x in
    check k env ctx (Abs (Implicit, x, t)) a
  | Meta (`Fresh pos), a ->
    fresh_meta ~ctx ?pos ~ty:a env
  | Pi _, Type m
  | Sigma _, Type m
  | Arr _, Type m
  | Tens _, Type m
  | Flat _, Type m ->
    let t, l = check_type k env ctx t in
    (try unify_base ~pos k l m with Unification -> error ~t:t0 "universe level %s but %s expected" (string_of_value k env l) (string_of_value k env m));
    t
  | Hole pos, a ->
    important "\nHOLE %s : %s IN\n%s\n%!" (Pos.to_string pos) (string_of_value k env a) (Context.to_string ~multiline:true ~crisp:false ~vars:(names k env) k ctx);
    Hole pos
  | t, _ ->
    (* The expected type [a] is not forced, so that definitions are unfolded only when needed by unification. *)
    let t0 = t in
    let previous_metas = !metas in
    let t, a' = infer k env ctx t in
    (
      match V.force a', V.force a with
      | Pi (Implicit, _, _, _), (Pi (Explicit, _, _, _) | Arr _) ->
        let pos = T.Position.find_opt t in
        (* The elaboration of t is discarded. *)
        metas := previous_metas;
        check k env ctx (T.mk ?pos (T.app ~icit:Implicit t0 (Meta (`Fresh pos)))) a
      | _ ->
        try unify k env t0 a' a; t
        with Unification -> error ~t:t0 "%s has type %s but %s expected" (string_of_term env t) (string_of_value k env a') (string_of_value k env a)
    )

(** Check that a term is a type; returns the elaborated term and its universe level. *)
and check_type k env ctx a : term * value =
  if !Common.show_debug then debug "CHECK TYPE %s\n%!" (string_of_term env a);
  (*
  match a with
  | Hole pos -> Hole pos, 0
  | _ ->
    match infer k env ctx a with
    | a, Type l -> a, l
    | _, b -> error ~t:a "%s has type %s by type expected" (T.to_string a) (V.to_string k b)
  *)
  let a, b = infer k env ctx a in
  match V.force b with
  | Type l -> a, l
  | _ ->
    let l = fresh_level ~ctx ?pos:(T.Position.find_opt a) env in
    unify k env a b (Type l);
    a, l
(* error ~t:a "%s has type %s by type expected" (T.to_string a) (V.to_string k b) *)

(** Infer the type of a term. *)
and infer k env ctx (t:term) : term * value =
  if !Common.show_debug then debug "INFER %s\n%!" (string_of_term env t);
  (* Printf.printf "ctx: %s\n%!" (Context.to_string k ctx); *)
  let t0 = t in
  (* let cenv, benv = ctx in *)
  let (t : term), (a : value) =
  match t with
  | Type l ->
    let l = check k env ctx l Level in
    Type l, Type (LSuc (V.eval env l))
  | Level -> Level, Type LZero
  | LZero -> LZero, Level
  | LSuc l -> LSuc (check k env ctx l Level), Level
  | IndType (`List, [a]) ->
    let a, l = check_type k env ctx a in
    IndType (`List, [a]), Type l
  | IndType (ind, []) -> IndType (ind, []), Type LZero
  | IndType _ -> error ~t "inductive type applied to the wrong number of arguments"
  | IndTerm (`Unit, []) -> IndTerm (`Unit, []), IndType (`Unit, [])
  | IndTerm (`Bool b, []) -> IndTerm (`Bool b, []), IndType (`Bool, [])
  | IndTerm (`Zero, []) -> IndTerm (`Zero, []), IndType (`Nat, [])
  | IndTerm (`Succ, [n]) ->
    let n = check k env ctx n (IndType (`Nat, [])) in
    IndTerm (`Succ, [n]), IndType (`Nat, [])
  | IndTerm (`Nil, []) ->
    let a = V.eval env @@ fresh_meta ~ctx ?pos:(T.Position.find_opt t) env in
    IndTerm (`Nil, []), IndType (`List, [a])
  | IndTerm (`Cons, [x; l]) ->
    let x, a = infer k env ctx x in
    let l = check k env ctx l (IndType (`List, [a])) in
    IndTerm (`Cons, [x; l]), IndType (`List, [a])
  | IndTerm _ -> error ~t "constructor applied to the wrong number of arguments"
  | Pi (i, Crisp, x, a, b)  ->
    let level_pi = level_pi ~ctx ?pos:(T.Position.find_opt t0) k env in
    let a, la = check_type k env (Context.crisp ctx) a in
    let xv = V.var k in
    let k = k+1 in
    let av = V.eval env a in
    let env = (x,xv)::env in
    let ctx = Context.ext_crisp ctx env x av in
    let b, lb = check_type k env ctx b in
    Pi (i, Crisp, x, a, b), Type (level_pi la lb)
  | Pi (i, Normal, x, a, b)  ->
    let level_pi = level_pi ~ctx ?pos:(T.Position.find_opt t0) k env in
    let a, la = check_type k env ctx a in
    let xv = V.var k in
    let k = k+1 in
    let av = V.eval env a in
    let env = (x,xv)::env in
    let ctx = Context.ext ctx env x av in
    let b, lb = check_type k env ctx b in
    Pi (i, Normal, x, a, b), Type (level_pi la lb)
  | Sigma (x, a, b)  ->
    let level_pi = level_pi ~ctx ?pos:(T.Position.find_opt t0) k env in
    let a, la = check_type k env ctx a in
    let xv = V.var k in
    let k = k+1 in
    let av = V.eval env a in
    let env = (x,xv)::env in
    let ctx = Context.ext ctx env x av in
    let b, lb = check_type k env ctx b in
    Sigma (x, a, b), Type (level_pi la lb)
  | Tens (a, b) ->
    let a, la = check_type k env (Context.crisp ctx) a in
    let b, lb = check_type k env (Context.crisp ctx) b in
    Tens (a, b), Type (V.level_max la lb)
  | Arr (s, x, a, b)  ->
    let level_pi = level_pi ~ctx ?pos:(T.Position.find_opt t0) k env in
    let a, la = check_type k env (Context.crisp ctx) a in
    let av = V.eval env a in
    let xv = V.var k in
    let k = k+1 in
    let env = (x,xv)::env in
    let ctx = if !Common.crisp_arr_target then Context.crisp ctx else ctx in
    let ctx = Context.ext_tens ctx s env x av in
    let b, lb = check_type k env ctx b in
    Arr (s, x, a, b), Type (level_pi la lb)
  | Flat a ->
    let a, la = check_type k env (Context.crisp ctx) a in
    Flat a, Type la
  | Flatten t ->
    let t, a = infer k env (Context.crisp ctx) t in
    Flatten t, Flat a
  | Eq (a, t, u) ->
    (* The type is usually left implicit, in which case its universe is only known once the terms are checked. *)
    let a = match a with Meta (`Fresh pos) -> fresh_meta ~ctx ?pos env | _ -> fst @@ check_type k env ctx a in
    let av = V.eval env a in
    let t = check k env ctx t av in
    let u = check k env ctx u av in
    let l =
      try level k (Type_env.of_context env ctx) av
      with Unification ->
        (* The level is not known yet: it will be determined by [finalize]. *)
        let pos = T.Position.find_opt t0 in
        let l = fresh_level ~ctx ?pos env in
        unify k env t0 (V.eval env @@ fresh_meta ~ctx ?pos ~ty:(V.Type l) env) av;
        l
    in
    Eq (a, t, u), Type l
  | App (t, icit, u) ->
    (
      let rec insert_implicits t a =
        match V.force a with
        | Pi (Implicit, c, a, b) ->
          (* The position is only recorded in the metavariable, the term is not registered in [T.Position]: this would make lookups slow. *)
          let m = check k env (Context.crisp ~crispness:c ctx) (Meta (`Fresh (T.Position.find_opt t0))) a in
          let mv = V.eval env m in
          insert_implicits (T.App (t, Implicit, m)) (V.capp b mv)
        | _ -> t, a
      in
      let t1 = t in
      let previous_metas = !metas in
      let t, a = infer k env ctx t in
      let t, a = if icit = Explicit then insert_implicits t a else t, a in
      (
        match V.force a with
        | Pi (icit', c, a, b) ->
          if icit <> icit' then error ~t:t0 "got an implicit argument where an explicit one was expected";
          let u = check k env (Context.crisp ~crispness:c ctx) u a in
          App (t, icit, u), V.capp b (V.eval env u)
        | Arr (s, a, b) ->
          (* The elaboration of t is discarded: we elaborate it again below, in the right context. *)
          metas := previous_metas;
          let ctxt, ctxu =
            match s with
            | Left -> let ctxu, ctxt = Context.split ~t:t0 ~vars:(names k env) ~env k (FV.term u) (FV.term t1) ctx in ctxt, ctxu
            | Right -> Context.split ~t:t0 ~vars:(names k env) ~env k (FV.term t1) (FV.term u) ctx
          in
          let t = check k env ctxt t1 (Arr (s, a, b)) in
          let u = check k env ctxu u a in
          App (t, Explicit, u), V.capp b (V.eval env u)
        | a -> error ~t:t0 "%s is applied to %s but has type %s, which is not a function type" (string_of_term env t1) (string_of_term env u) (string_of_value k env a)
      )
    )
  | Var x ->
    let e = match Env.find_opt env x with Some e -> e | None -> error ~t "undefined variable %s" x in
    let a = match Context.assoc_opt e ctx with Some a -> a | None -> error ~t "variable %s is not crisp and cannot be used here (e.g. in a crisp definition, such as one without a type)" x in
    (
      (* Global definitions and opaque constants are referred to directly, which avoids looking them up in the environment during evaluation (and makes toplevel definitions closed terms). *)
      match Env.value env e with
      | Def (g, [], _) -> Global (g.name, g.id)
      | Opaque (o, []) -> Opaque (Some o)
      | _ -> Var' (Env.index_of_entry env e)
    ), a
  | Meta (`Fresh pos) ->
    let a = V.eval env @@ fresh_meta ~ctx ?pos env in
    let t = fresh_meta ~ctx ?pos ~ty:a env in
    t, a
  | Import m ->
    if List.mem m !importing then error ~t "cyclic import of module %s (%s)" m (String.concat " -> " (List.rev (m :: !importing)));
    let md = import_module ?pos:(T.Position.find_opt t) m in
    T.Global (m, md.global.id), md.ty
  | RecordDecls decls ->
    let _,tm,ty = check_decls k env ctx decls in
    T.Record (`Recursive, tm), V.RecordType ty
  | Let (q, x, a, t, u) ->
    let c = let_crispness ~t:t0 q in
    let a, _level = check_type k env (Context.crisp ~crispness:c ctx) a in
    let av = V.eval env a in
    let t = check k env (Context.crisp ~crispness:c ctx) t av in
    let env = (x, V.eval env t)::env in
    let ctx = Context.ext ~crispness:c ctx env x av in
    let u, b = infer k env ctx u in
    Let (q, x, a, t, u), b
  | RecordField (t, x) ->
    let t0 = t in
    let t, a = infer k env ctx t in
    let l =
      match V.force a with
      | RecordType l -> l
      | _ -> error ~t:t0 "record type expected but got %s" (string_of_value k env a)
    in
    let a =
      (* When a field occurs multiple times, the last one shadows the others. *)
      match List.find_opt (fun (y,_,_) -> y = x) (List.rev l) with
      | Some (_,_,a) -> a
      | None -> error ~t:t0 "no field %s in %s" x (string_of_value k env a);
    in
    RecordField (t, x), a
  | I -> I, Type LZero
  | I0 -> I0, I
  | I1 -> I1, I
  | Iv (i, j) ->
    let i = check k env ctx i I in
    let j = check k env ctx j I in
    Iv (i, j), I
  | Iw (i, j) ->
    let i = check k env ctx i I in
    let j = check k env ctx j I in
    Iw (i, j), I
  | _ -> error ~t "cannot infer type"
  in
  (* The elaborated term inherits the position of the original one. *)
  T.Position.transfer t0 t, a

and check_decls k env ctx (decls:T.decls) =
  let tm = ref [] in
  let ty = ref [] in
  let env = ref env in
  let ctx = ref ctx in
  (* The declarations added by [open] below are not counted. *)
  Stats.declarations := !Stats.declarations + List.length (List.filter (function T.Def _ -> true | _ -> false) decls);
  let decls = ref decls in
  while !decls <> [] do
    let decl = List.hd !decls in
    decls := List.tl !decls;
    match decl with
    | T.Def (x,q,a,t) ->
      let postulate = match t with T.Opaque None -> true | _ -> false in
      let declared_crisp = T.crispness_of_qualifiers q = T.Crisp in
      (* Declarations are always crisp when there are no non-crisp variables, in particular at toplevel. *)
      let c = if snd !ctx = Bunch.Empty then T.Crisp else T.crispness_of_qualifiers q in
      let q = T.qualifiers_of_crispness c @ List.filter (fun (q : T.qualifier) -> q <> T.Crisp) q in
      (* The constants are not applied to the variables of the context, so that they cannot depend on those (see test/fail/record-context-*.batt). *)
      if k <> 0 && (List.mem T.Abstract q || postulate) then
        error ~t "%s: postulates and abstract definitions are not allowed in records depending on variables" x;
      if postulate && not declared_crisp then
        error ~t "%s: only crisp postulates are supported for now, use ∷ instead of :" x;
      (* Variables bound by a let are not counted in k, so that there can still be non-crisp ones here. Metavariables are not applied to constants: those have to be crisp, otherwise they could be used to solve crisp metavariables (see test/fail/record-let-abstract.batt). *)
      if List.mem T.Abstract q && c <> T.Crisp then
        error ~t "%s: abstract definitions have to be crisp in the scope of non-crisp variables, use ∷ instead of :" x;
      let qs =
        q
        |> List.filter (fun (q : T.qualifier) -> q <> T.Crisp)
        |> List.map T.string_of_qualifier
        |> String.concat " "
      in
      Common.print "\nDECL %s %s = %s%s\n%!" qs x (T.to_string t) (match a with Some a -> " " ^ T.crispy_colon c ^ " " ^ T.to_string a | None -> "");
      (* We also compute the terms in which metavariables should be looked for. *)
      let t, a, terms =
        match a with
        | Some a ->
          (* The type of a crisp declaration has to be crisp too (see test/fail/crisp-field-type.batt). *)
          let a, _ = check_type k !env (Context.crisp ~crispness:c !ctx) a in
          let ta = a in
          let a = V.eval !env a in
          (* Postulates are named after their declaration. *)
          let t = if postulate then T.Opaque (Some (`Postulate (x, V.Opaque.fresh (Lazy.from_val a)))) else t in
          let t = check k !env (Context.crisp ~crispness:c !ctx) t a in
          t, a, [t; ta]
        | None ->
          let t, a = infer k !env (Context.crisp ~crispness:c !ctx) t in
          (
            match t with
            (* Aliases of constants, such as opened fields, have already been checked: reading back their types would be costly. *)
            | Global _ | Opaque _ | RecordField (Global _, _) -> t, a, []
            | _ -> t, a, (if k = 0 then [t; V.readback k a] else [])
          )
      in
      (* In a record nested in a term, this includes the metavariables of the surrounding term, since the declarations can refer to them through the variables bound by a let (see test/fail/meta-scope-record*.batt). When k <> 0, no constant is created. *)
      if k = 0 then finalize terms;
      let t =
        if List.mem T.Abstract q then
          (
            (* The definition is elaborated to a fresh opaque constant so that it does not reduce, including when imported from another module. *)
            T.Opaque (Some (`Abstract (x, V.Opaque.fresh (Lazy.from_val a))))
          )
        else
          match t with
          | Var' _ | RecordField _ | Global _ | Opaque _ -> t
          | _ when k <> 0 -> t
          | _ ->
            (* Toplevel definitions are elaborated to global definitions, which are only unfolded when needed. *)
            let env = !env in
            let g = V.Global.fresh x (Lazy.from_val a) (lazy (V.eval env t)) in
            Cache.register g t;
            T.Global (x, g.id)
      in
      tm := (x,t) :: !tm;
      env := (x, V.eval !env t) :: !env;
      ctx := Context.ext ~crispness:c !ctx !env x a;
      (* Private declarations are kept in the record (later fields might refer to them) but not in its type, so that they cannot be accessed. *)
      (* Shadowed fields are removed from the type: they cannot be accessed anyway, and otherwise modules re-exporting opened modules accumulate them (and [open] declares each of them again). *)
      if not (List.mem T.Private q) then ty := (x,q,a) :: List.filter (fun (y,_,_) -> y <> x) !ty
    | Open t ->
      let t0 = t in
      let t, a = infer k !env !ctx t in
      if k = 0 then finalize [t];
      let l =
        match V.force a with
        | RecordType l -> l
        | _ -> error ~t:t0 "record type expected but got %s" (string_of_value k !env a)
      in
      (* Fields which are already bound to the very same value (typically because the module was already opened) are not declared again: otherwise, modules re-exporting opened modules make the number of declarations blow up. *)
      let already_bound =
        match V.force (V.eval !env t) with
        | Record r ->
          fun x ->
            (
              match List.assoc_opt x !env, List.assoc_opt x (List.rev r) with
              | Some v, Some v' -> V.same_head v v'
              | _ -> false
            )
        | _ -> fun _ -> false
      in
      (* Local fields are not brought in scope. *)
      let l = List.filter (fun (x,q,_) -> not (List.mem T.Local q) && not (already_bound x)) l in
      let pos = T.Position.find_opt t0 in
      (* The opened fields are aliases for the fields of the record: they only inherit their crispness (in particular, an abstract field must not produce a fresh opaque constant). *)
      List.iter (fun (x,q,_) -> decls := (Def (x,List.filter (( = ) (T.Crisp : T.qualifier)) q,None,T.mk ?pos @@ RecordField(t0, x)) :: !decls)) (List.rev l)
  done;
  let tm = List.rev !tm in
  let ty = List.rev !ty in
  (!env,!ctx),tm,ty

(** Type of a module loaded in the current session. *)
and module_type m = (Hashtbl.find modules m).ty

(** Import a module: it is loaded from the cache when possible, and checked (in the toplevel environment) otherwise. *)
and import_module ?pos m =
  let md =
    match Hashtbl.find_opt modules m with
    | Some md -> md
    | None ->
      if List.mem m !importing then failwith @@ Printf.sprintf "%s: cyclic import of module %s (%s)" (Pos.opt_to_string pos) m (String.concat " -> " (List.rev (m :: !importing)));
      (* Cached modules may refer to builtins. *)
      ignore (toplevel ());
      let fname = Module.find ?pos m in
      let digest = Cache.digest fname in
      let cache = Cache.filename fname in
      let parent_dependencies = !dependencies in
      importing := m :: !importing;
      dependencies := [];
      let md =
        Fun.protect ~finally:(fun () -> importing := List.tl !importing; dependencies := parent_dependencies)
          (fun () ->
             let cached =
               if not !Common.cache then None else
                 match Cache.read cache with
                 | Some (h, payload) when h.digest = digest ->
                   (* The modules we depend on are imported (and thus validated) first. *)
                   if List.for_all (fun (m', d) -> (import_module m').digest = d) h.dependencies then
                     try
                       let global, ty = Cache.load ~module_type m (Lazy.force payload) in
                       Common.print "Load %s\n%!" cache;
                       incr Stats.modules_loaded;
                       Some { global; ty; digest; dependencies = List.map fst h.dependencies }
                     with e -> debug "Could not load %s: %s\n" cache (Printexc.to_string e); None
                   else None
                 | _ -> None
             in
             match cached with
             | Some md -> md
             | None ->
               Common.print "Include %s...\n%!" fname;
               incr Stats.modules_checked;
               let decls = Module.parse_file fname in
               let env, ctx = toplevel () in
               let current = !V.Origin.current in
               let deferred = Unification.suspend () in
               let parent_metas = !metas in
               metas := [];
               V.Origin.current := m;
               Fun.protect ~finally:(fun () -> V.Origin.current := current; Unification.resume deferred)
                 (fun () ->
                    let _,tm,ty = check_decls 0 env ctx decls in
                    if List.mem_assoc m tm then failwith @@ Printf.sprintf "%s: module %s contains a field %s, this is expected to cause problems" (Pos.opt_to_string pos) m m;
                    metas := parent_metas;
                    let record = T.Record (`Recursive, tm) in
                    let ty = V.RecordType ty in
                    let global = V.Global.fresh m (Lazy.from_val ty) (lazy (V.eval env record)) in
                    let dependencies = List.rev !dependencies in
                    if !Common.cache then
                      (
                        let h : Cache.header = { source = fname; digest; dependencies = List.map (fun m -> m, (Hashtbl.find modules m).digest) dependencies } in
                        try Cache.save ~module_type cache h m global ty with
                        | Cache.Not_cacheable s -> warning "\nNot caching module %s: %s\n" m s
                        | Sys_error s -> debug "Could not write %s: %s\n" cache s
                        | e -> warning "\nNot caching module %s: %s\n" m (Printexc.to_string e)
                      );
                    Cache.forget m;
                    { global; ty; digest; dependencies }
                 )
          )
      in
      Hashtbl.add modules m md;
      md
  in
  (* Record the dependencies of the module being imported. *)
  List.iter (fun m -> if not (List.mem m !dependencies) then dependencies := m :: !dependencies) (md.dependencies @ [m]);
  md

(** Check declarations. There are no unification problems or unsolved metavariables left afterward (see [finalize]). *)
let check_decls_toplevel decls =
  let env, ctx = toplevel () in
  (* Forget about what remains of a previous run which failed (this can happen on the webpage). *)
  ignore @@ Unification.suspend ();
  metas := [];
  ignore @@ check_decls 0 env ctx decls

(** Display statistics about the run. *)
let print_stats () =
  let metas = V.Meta.Dynarray.to_list V.Meta.variables in
  Stats.print ~metas:(List.length metas) ~solved:(List.length (List.filter (fun (m:V.meta) -> m.value <> None) metas)) ~globals:(V.Meta.Dynarray.length V.Global.definitions)
