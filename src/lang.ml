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
    }

  let state = ref { problems = IntMap.empty; candidates = IntSet.empty; size = 0 }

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
    state := { problems = IntMap.add n (pos,k,t,u) !state.problems; candidates = IntSet.add n !state.candidates; size = !state.size + 1 };
    incr Stats.deferred;
    Stats.max_deferred := max !Stats.max_deferred !state.size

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
         state := { problems = IntMap.remove n !state.problems; candidates = IntSet.remove n !state.candidates; size = !state.size - 1 };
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
    state := { problems = IntMap.empty; candidates = IntSet.empty; size = 0 };
    s

  (** Add back the deferred problems returned by [suspend]. *)
  let resume s =
    state := { problems = IntMap.union (fun _ _ _ -> assert false) s.problems !state.problems; candidates = IntSet.union s.candidates !state.candidates; size = s.size + !state.size }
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
          (* Definitions are closed and thus kept folded, unless their arguments cannot be renamed, in which case we try again with the unfolding. NOTE: we do not perform the occurs check in the body of the definition, which could only contain metavariables created before the definition. *)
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
              let m'' = V.Meta.fresh ?pos:m'.pos () in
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
        | Type n -> Type n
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
  (* Definitions are unfolded lazily. When the same definition occurs on both sides, we try to unify the arguments before unfolding it:
     1. first without unfolding any definition ([flex] mode), as in smalltt,
     2. then with unfolding, but without solving metavariables ([solve] is false): arguments often only agree after unfolding (e.g. [union-ext (a , r)] and [union-ext3 a b c]), whereas unfolding the definition is costly; we do not solve metavariables there, because the definition might not be injective and we would thus commit to a solution which is not the most general one,
     3. and finally unfold the definition if this fails. *)
  let rec unify ?(flex=false) ?(solve=true) k t u =
    let unfold = function V.Def (_, _, v) -> Lazy.force v | t -> t in
    match V.force_meta t, V.force_meta u with
    | (Def (g, l, _) as t), (Def (g', l', _) as u) when g.id = g'.id && List.length l = List.length l' ->
      let args ~flex ~solve = List.iter2 (unify ~flex ~solve k) l l' in
      if flex then args ~flex ~solve else
        (
          try
            if not solve then raise Unification;
            let s = Unification.save () in
            try args ~flex:true ~solve
            with Unification -> Unification.restore s; raise Unification
          with Unification ->
            try args ~flex:false ~solve:false
            with Unification ->
              if !Common.show_debug then debug "UNFOLD %s\n" g.name;
              unify ~solve k (unfold t) (unfold u)
        )
    (* Metavariables are solved with folded definitions. *)
    | (Meta _ as t), u | t, (Meta _ as u) -> unify_whnf ~flex ~solve k t u
    | Def _, _ | _, Def _ when flex ->
      if !Common.show_debug then debug "FLEX %s VS %s\n" (V.to_string k t) (V.to_string k u);
      raise Unification
    (* Unfold the most recent definition first, since it might unfold to the other one. *)
    | (Def (g, _, _) as t), (Def (g', _, _) as u) ->
      if g.id > g'.id then unify ~solve k (unfold t) u else unify ~solve k t (unfold u)
    | (Def _ as t), u -> unify ~solve k (unfold t) u
    | t, (Def _ as u) -> unify ~solve k t (unfold u)
    | t, u -> unify_whnf ~flex ~solve k t u
  (* Unify values in weak head normal form (except for definitions opposite to a metavariable). *)
  and unify_whnf ~flex ~solve k t u =
    let unify = unify ~flex ~solve in
    (* Values which are not functions: eta-expansion fails for those (they can occur when unifying ill-typed values, e.g. arguments of a definition after a previous argument failed to unify). *)
    let not_function : V.t -> bool = function
      | Type _ | IndType _ | IndTerm _ | Pi _ | Sigma _ | Pair _ | Arr _ | Tens _ | TensPair _ | Flat _ | Flatten _ | Eq _ | Refl _ | RecordType _ | Record _ | I | I0 | I1 | Iv _ | Iw _ -> true
      | _ -> false
    in
    let spine k l l' =
      if List.length l <> List.length l' then raise Unification;
      List.iter2 (unify k) l l'
    in
    match t, u with
    | Type l, Type l' ->
      if l <> l' then raise Unification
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
    | t, u when solve && not flex && (Unification.blocked t || Unification.blocked u) -> Unification.defer pos k t u
    | t, u ->
      if !Common.show_debug then debug "CLASH %s VS %s \n%!" (V.to_string k t) (V.to_string k u);
      raise Unification
  in
  unify k t u;
  while Unification.has_solvable () do
    let _pos, k, t, u = Unification.pop () in
    unify k t u
  done

(** Solve the deferred unification problems which can be. *)
let solve_deferred () =
  while Unification.has_solvable () do
    let pos, k, t, u = Unification.pop () in
    unify ~pos k t u
  done

(** Make sure that there are no unification problems left. *)
let finalize_unify () =
  solve_deferred ();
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

(** Solutions of metavariables. Unification does not take types in account, so that we have to check that the solutions have the expected type (see [check_solutions]). *)
module Solution = struct
  (** Sets of toplevel declarations, given by the identifier of their global definition or opaque constant. *)
  module Declarations = Set.Make(struct type t = [`Global | `Opaque] * int let compare = compare end)

  (** The expected type of a metavariable. *)
  type t =
    {
      meta : V.meta; (** the metavariable *)
      term : term; (** the metavariable applied to the variables it depends on, in [env] *)
      k : int; (** the level where it was created *)
      env : V.environment; (** the environment where it was created *)
      ctx : context; (** the context where it was created *)
      ty : value option; (** the expected type ([None] means that it should be a type, in any universe) *)
      normal : Declarations.t; (** the non-crisp toplevel declarations in scope where it was created *)
      loc : Pos.t option; (** position, only used for errors *)
    }

  (** Non-crisp toplevel declarations currently in scope. The ones of records and modules are forgotten once those are checked: they can then only be accessed as fields, which can be used in crisp positions (records are crisp). *)
  let normal = ref Declarations.empty

  (** Metavariables whose solution was not checked yet, most recent first. *)
  let pending = ref ([] : t list)

  (** Whether we are currently checking a solution, as opposed to a term given by the user. Solutions are obtained by reification of values, and are thus normal forms where applications to implicit arguments are explicit, but not marked as such. *)
  let checking = ref false

  (** Raised when the type of a solution cannot be determined because of a hole or an unsolved metavariable. *)
  exception Unknown

  (** Name for the variable at given level in solutions (this cannot be the name of a variable of the user). *)
  let name k = "#" ^ string_of_int k

  (** Name for a global definition or an opaque constant which is a non-crisp declaration in scope: those have to be considered as variables. *)
  let name_normal normal o =
    if not (Declarations.mem o normal) then None else
      match o with
      | `Global, id -> Some ("#global" ^ string_of_int id)
      | `Opaque, id -> Some ("#opaque" ^ string_of_int id)

  (** Reify a value as a solution. *)
  let reify ?(normal=Declarations.empty) k v =
    let t = V.reify (`Level name) k v in
    if Declarations.is_empty normal then t else
      let var o = Option.map (fun x -> T.Var x) (name_normal normal o) in
      T.map (function
          | Global (_, id) -> var (`Global, id)
          | Opaque (Some (`Postulate id | `Abstract (_, id))) -> var (`Opaque, id)
          | _ -> None) t

  (** The environment and the context for checking a solution: we only keep the variables it can depend on, which are named as in [reify]. Keeping other ones (in particular, all the toplevel declarations) would be correct but slow. *)
  let context s =
    let vars =
      let rec aux = function
        | T.App (t, _, Var' i) -> i :: aux t
        | _ -> []
      in
      aux s.term
    in
    (* Kept variables with their entry in the original environment, most recent first. *)
    let kept =
      let length = List.length s.env in
      let normal = not (Declarations.is_empty s.normal) in
      let last = List.fold_left max (-1) vars in
      let rec aux i = function
        | (_, v)::env when normal || i <= last ->
          let x =
            if List.mem i vars then
              match V.force v with Var (n, []) -> Some (name n) | _ -> assert false
            else
              match v with
              | V.Def (g, [], _) -> name_normal s.normal (`Global, g.id)
              | Opaque ((`Postulate id | `Abstract (_, id)), []) -> name_normal s.normal (`Opaque, id)
              | _ -> None
          in
          let l = aux (i+1) env in
          (match x with Some x -> (length - 1 - i, (x, v)) :: l | None -> l)
        | _ -> []
      in
      aux 0 s.env
    in
    let env = List.map snd kept in
    let entries =
      let n = List.length kept in
      List.mapi (fun i (e, (x, _)) -> e, (n - 1 - i, x)) kept
    in
    let cenv, benv = s.ctx in
    let cenv = List.filter_map (fun (_, e, a) -> Option.map (fun (e, x) -> x, e, a) (List.assoc_opt e entries)) cenv in
    let rec bunch : Bunch.t -> Bunch.t = function
      | Empty -> Empty
      | Decl (_, e, a) -> (match List.assoc_opt e entries with Some (e, x) -> Decl (x, e, a) | None -> Empty)
      | Prod (b, b') -> (match bunch b, bunch b' with Empty, b | b, Empty -> b | b, b' -> Prod (b, b'))
      | Tens (b, b') -> (match bunch b, bunch b' with Empty, b | b, Empty -> b | b, b' -> Tens (b, b'))
    in
    env, (cenv, bunch benv)
end

(** Generate a fresh metavariable in the context [ctx]: it may only depend on the variables available
    in this context (e.g. only on crisp variables in a crisp context, such as the one of an implicit
    crisp argument {A ∷ U}, see test/fail/crisp-implicit.batt). *)
let fresh_meta ~ctx ~k ?pos ?loc ~ty env =
  let m = V.Meta.fresh ?pos () in
  (* Variables are looked up by entry, so that a variable is not mistaken for another one with the
     same name. *)
  let available i = Context.assoc_opt (Env.entry_of_index env i) ctx <> None in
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
  let t = T.apps (T.Meta (`Generated m.id)) vars in
  Solution.pending := { meta = m; term = t; k; env; ctx; ty; normal = !Solution.normal; loc = (if pos <> None then pos else loc) } :: !Solution.pending;
  t

(** Toplevel environment and context, which contain the builtins. *)
let toplevel =
  let toplevel = lazy (
    let env = ref ([] : V.environment) in
    let ctx = ref Context.empty in
    let add ?(crispness=T.Crisp) x a t =
      (* Builtins are inlined global definitions, so that they can be referred to directly (and not by looking them up in the environment). *)
      let g = V.Global.fresh ~inline:true x (Lazy.from_val t) in
      env := (x, V.Def (g, [], g.value)) :: !env;
      ctx := Context.ext ~crispness !ctx !env x a
    in
    let current = !V.Origin.current in
    V.Origin.current := "";
    if !Common.builtins then
      (
        let type0 = V.Type 0 in
        (* add "Type" type1 type0; *)
        (* add "U" type1 type0; *)
        add "TYPE" (V.Type 2) (V.Type 1);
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
        add "list" (V.eval [] @@ Pi (Explicit, Normal, "_", Type 0, Type 0)) (V.eval [] @@ Abs (Explicit, "A", list (Var "A")));
        add "cons"
          (V.eval [] @@ Pi (Implicit, Normal, "A", Type 0, Pi (Explicit, Normal, "_", Var "A", Pi (Explicit, Normal, "_", list (Var "A"), list (Var "A")))))
          (V.eval [] @@ Abs (Implicit, "A", T.abss ["x"; "l"] (IndTerm (`Cons, [Var "x"; Var "l"]))));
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

(** Split the context of the application of a term [t] to a term [u], with a lax arrow on given side. *)
let split_app ?t:t0 ?vars ~env k (s:V.side) t u ctx =
  match s with
  | Left -> let ctxu, ctxt = Context.split ?t:t0 ?vars ~env k (FV.term u) (FV.term t) ctx in ctxt, ctxu
  | Right -> Context.split ?t:t0 ?vars ~env k (FV.term t) (FV.term u) ctx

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
  | Abs (i, x, t), Pi (i', c, a, b) when i = i' || !Solution.checking ->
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
        let ea = V.eval env @@ fresh_meta ~ctx ~k ?loc:pos ~ty:None env in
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
        let x0 = V.Meta (V.Meta.fresh (), List.init k (fun i -> V.var (k-1-i))) in
        (try unify_base ~pos k' x0 x
         with Unification -> error ~t:t0 "cannot match on a path whose two endpoints depend on the matched variable");
        x0
      | _ -> error ~t "identity type expected"
    in
    let c = V.capp (let _, _, p = unpi ~icit:Explicit k @@ V.capp b x in p) (Refl x) in
    let r = check k env ctx r c in
    J r
  | Opaque None, a ->
    (* This is before implicit abstraction insertion so that the postulate gets its full type. *)
    let o = `Postulate (V.Opaque.fresh ()) in
    important "\nPOSTULATE %s %s\n%!" (T.string_of_opaque o) (string_of_value k env a);
    Opaque (Some o)
  | _, Pi (Implicit, _, _, (x, _, _)) when not !Solution.checking ->
    (* Insert implicit abstraction. Its variable is in scope in t (so that implicit binders of the
       signature can be used in the definition), unless it would shadow a variable used in t. *)
    let fv = try T.FV.term t with _ -> T.FV.of_list (List.map fst env) in
    let x = T.fresh_name (fun y -> List.mem_assoc y env && T.FV.mem y fv) x in
    check k env ctx (Abs (Implicit, x, t)) a
  | Meta (`Fresh pos'), a ->
    fresh_meta ~ctx ~k ?pos:pos' ?loc:pos ~ty:(Some a) env
  | IndTerm (`Nil, []), IndType (`List, [_]) ->
    IndTerm (`Nil, [])
  | IndTerm (`Cons, [x; l]), (IndType (`List, [b]) as a) ->
    let x = check k env ctx x b in
    let l = check k env ctx l a in
    IndTerm (`Cons, [x; l])
  | App _, a when !Solution.checking && is_elim t -> ignore @@ check_elim k env ctx t (Some a); t
  | Hole _, _ when !Solution.checking -> raise Solution.Unknown
  | Pi _, Type m
  | Sigma _, Type m
  | Arr _, Type m
  | Tens _, Type m
  | Flat _, Type m ->
    let t, level = check_type k env ctx t in
    if level > m then error ~t:t0 "universe level %d but at most %d expected" level m;
    t
  | Hole pos, a ->
    important "\nHOLE %s : %s IN\n%s\n%!" (Pos.to_string pos) (string_of_value k env a) (Context.to_string ~multiline:true ~crisp:false ~vars:(names k env) k ctx);
    Hole pos
  | t, _ ->
    (* The expected type [a] is not forced, so that definitions are unfolded only when needed by unification. *)
    let t0 = t in
    let t, a' = infer k env ctx t in
    (
      match V.force a', V.force a with
      | Type n, Type m when n <= m -> t  (* cumulativity *)
      | Pi (Implicit, _, _, _), Pi (Explicit, _, _, _) when not !Solution.checking ->
        let pos = T.Position.find_opt t in
        check k env ctx (T.mk ?pos (T.app ~icit:Implicit t0 (Meta (`Fresh None)))) a
      | _ ->
        try unify k env t0 a' a; t
        with Unification -> error ~t:t0 "%s has type %s but %s expected" (string_of_term env t) (string_of_value k env a') (string_of_value k env a)
    )

(** Check that a term is a type; returns the elaborated term and its universe level. *)
and check_type k env ctx a : term * int =
  if !Common.show_debug then debug "CHECK TYPE %s\n%!" (string_of_term env a);
  (*
  match a with
  | Hole pos -> Hole pos, 0
  | _ ->
    match infer k env ctx a with
    | a, Type l -> a, l
    | _, b -> error ~t:a "%s has type %s by type expected" (T.to_string a) (V.to_string k b)
  *)
  if !Solution.checking && is_elim a then
    (* The type of an eliminator can often not be inferred, so that we have to guess its universe. *)
    let rec aux l =
      let s = Unification.save () in
      try check k env ctx a (Type l), l
      with Failure _ when l < 2 -> Unification.restore s; aux (l+1)
    in
    aux 0
  else
  let a, b = infer k env ctx a in
  match V.force b with
  | Type l -> a, l
  | _ -> unify k env a b (Type 0); a, 0
(* error ~t:a "%s has type %s by type expected" (T.to_string a) (V.to_string k b) *)

(** Infer the type of a term. *)
and infer k env ctx (t:term) : term * value =
  if !Common.show_debug then debug "INFER %s\n%!" (string_of_term env t);
  (* Printf.printf "ctx: %s\n%!" (Context.to_string k ctx); *)
  let t0 = t in
  (* let cenv, benv = ctx in *)
  let (t : term), (a : value) =
  match t with
  | Type n -> Type n, Type (n + 1)
  | IndType (`List, [a]) ->
    let a, l = check_type k env ctx a in
    IndType (`List, [a]), Type l
  | IndType (ind, []) -> IndType (ind, []), Type 0
  | IndType _ -> error ~t "inductive type applied to the wrong number of arguments"
  | IndTerm (`Unit, []) -> IndTerm (`Unit, []), IndType (`Unit, [])
  | IndTerm (`Bool b, []) -> IndTerm (`Bool b, []), IndType (`Bool, [])
  | IndTerm (`Zero, []) -> IndTerm (`Zero, []), IndType (`Nat, [])
  | IndTerm (`Succ, [n]) ->
    let n = check k env ctx n (IndType (`Nat, [])) in
    IndTerm (`Succ, [n]), IndType (`Nat, [])
  | IndTerm (`Nil, []) ->
    let a = V.eval env @@ fresh_meta ~ctx ~k ?loc:(T.Position.find_opt t) ~ty:None env in
    IndTerm (`Nil, []), IndType (`List, [a])
  | IndTerm (`Cons, [x; l]) ->
    let x, a = infer k env ctx x in
    let l = check k env ctx l (IndType (`List, [a])) in
    IndTerm (`Cons, [x; l]), IndType (`List, [a])
  | IndTerm _ -> error ~t "constructor applied to the wrong number of arguments"
  | Pi (i, Crisp, x, a, b) ->
    let a, la = check_type k env (Context.crisp ctx) a in
    let xv = V.var k in
    let k = k+1 in
    let av = V.eval env a in
    let env = (x,xv)::env in
    let ctx = Context.ext_crisp ctx env x av in
    let b, lb = check_type k env ctx b in
    Pi (i, Crisp, x, a, b), Type (max la lb)
  | Pi (i, Normal, x, a, b) ->
    let a, la = check_type k env ctx a in
    let xv = V.var k in
    let k = k+1 in
    let av = V.eval env a in
    let env = (x,xv)::env in
    let ctx = Context.ext ctx env x av in
    let b, lb = check_type k env ctx b in
    Pi (i, Normal, x, a, b), Type (max la lb)
  | Sigma (x, a, b) ->
    let a, la = check_type k env ctx a in
    let xv = V.var k in
    let k = k+1 in
    let av = V.eval env a in
    let env = (x,xv)::env in
    let ctx = Context.ext ctx env x av in
    let b, lb = check_type k env ctx b in
    Sigma (x, a, b), Type (max la lb)
  | Tens (a, b) ->
    let a, la = check_type k env (Context.crisp ctx) a in
    let b, lb = check_type k env (Context.crisp ctx) b in
    Tens (a, b), Type (max la lb)
  | Arr (s, x, a, b) ->
    let a, la = check_type k env (Context.crisp ctx) a in
    let av = V.eval env a in
    let xv = V.var k in
    let k = k+1 in
    let env = (x,xv)::env in
    let ctx = if !Common.crisp_arr_target then Context.crisp ctx else ctx in
    let ctx = Context.ext_tens ctx s env x av in
    let b, lb = check_type k env ctx b in
    Arr (s, x, a, b), Type (max la lb)
  | Flat a ->
    let a, la = check_type k env (Context.crisp ctx) a in
    Flat a, Type la
  | Flatten t ->
    let t, a = infer k env (Context.crisp ctx) t in
    Flatten t, Flat a
  | Eq (Meta (`Fresh pos), t, u) ->
    (* The type is usually left implicit, in which case its universe is only known once the terms are checked: it is not always the smallest one (e.g. for an equality between types). *)
    let a = fresh_meta ~ctx ~k ?pos ?loc:(T.Position.find_opt t0) ~ty:None env in
    let av = V.eval env a in
    let t = check k env ctx t av in
    let u = check k env ctx u av in
    let s = List.find (fun (s:Solution.t) -> s.term == a) !Solution.pending in
    let l =
      match if s.meta.value = None then None else solution_level s with
      | Some l -> l
      | None ->
        (* We do not know the type yet: suppose that it is in the smallest universe. *)
        Solution.pending := { s with ty = Some (Type 0) } :: !Solution.pending;
        0
    in
    Eq (a, t, u), Type l
  | Eq (a, t, u) ->
    let a, l = check_type k env ctx a in
    let t, u =
      let a = V.eval env a in
      let t = check k env ctx t a in
      let u = check k env ctx u a in
      t, u
    in
    Eq (a, t, u), Type l
  | App (T.App (J _, _, _), _, _) when !Solution.checking -> t, check_elim k env ctx t None
  | App ((Pair_ind _ | Tens_ind _ | Flat_ind _ | IndType_ind _), _, _) when !Solution.checking -> t, check_elim k env ctx t None
  | App (t, icit, u) ->
    (
      let rec insert_implicits t a =
        match V.force a with
        | Pi (Implicit, c, a, b) ->
          let m =
            let ctx = Context.crisp ~crispness:c ctx in
            match V.force a with
            (* The metavariable is not given a position: those would all be registered under the same key (see [T.Position]), making lookups linear. *)
            | Pi (Implicit, _, _, _) -> check k env ctx (Meta (`Fresh None)) a
            | _ -> fresh_meta ~ctx ~k ?loc:(T.Position.find_opt t0) ~ty:(Some a) env
          in
          let mv = V.eval env m in
          insert_implicits (T.App (t, Implicit, m)) (V.capp b mv)
        | _ -> t, a
      in
      let t1 = t in
      let t, a = infer k env ctx t in
      let t, a = if icit = Explicit && not !Solution.checking then insert_implicits t a else t, a in
      (
        match V.force a with
        | Pi (icit', c, a, b) ->
          if icit <> icit' && not !Solution.checking then error ~t:t0 "got an implicit argument where an explicit one was expected";
          let u = check k env (Context.crisp ~crispness:c ctx) u a in
          App (t, icit, u), V.capp b (V.eval env u)
        | Arr (s, a, b) ->
          let ctxt, ctxu = split_app ~t:t0 ~vars:(names k env) ~env k s t1 u ctx in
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
    let loc = T.Position.find_opt t in
    let a = V.eval env @@ fresh_meta ~ctx ~k ?loc ~ty:None env in
    let t = fresh_meta ~ctx ~k ?pos ?loc ~ty:(Some a) env in
    t, a
  | Refl t when !Solution.checking ->
    let t, a = infer k env ctx t in
    let v = V.eval env t in
    Refl t, Eq (a, v, v)
  | Global (x, id) when !Solution.checking ->
    (
      match Hashtbl.find_opt V.Global.types id with
      | Some a -> t, Lazy.force a
      | None -> error "the type of %s is not known" x
    )
  | Opaque (Some ((`Postulate id | `Abstract (_, id)) as o)) when !Solution.checking ->
    (
      match Hashtbl.find_opt V.Opaque.types id with
      | Some a -> t, Lazy.force a
      | None -> error "the type of %s is not known" (T.string_of_opaque o)
    )
  | (Meta (`Generated _) | Hole _) when !Solution.checking -> raise Solution.Unknown
  | Import m ->
    if List.mem m !importing then error ~t "cyclic import of module %s (%s)" m (String.concat " -> " (List.rev (m :: !importing)));
    let md = import_module ?pos:(T.Position.find_opt t) m in
    T.Global (m, md.global.id), md.ty
  | RecordDecls decls ->
    let normal = !Solution.normal in
    let _,tm,ty = check_decls k env ctx decls in
    Solution.normal := normal;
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
  | I -> I, Type 0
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

(** Whether a term is an eliminator applied to at least its argument. *)
and is_elim : term -> bool = function
  | App (T.App (J _, _, _), _, _) | App ((Pair_ind _ | Tens_ind _ | Flat_ind _ | IndType_ind _), _, _) -> true
  | App (t, _, _) -> is_elim t
  | _ -> false

(** Type of an eliminator applied to its argument, in a solution, given its expected type if there is one. The motive is not recorded in terms and thus has to be guessed. *)
and check_elim k env ctx (t:term) (a:value option) : value =
  let attempts l =
    let rec aux = function
      | [] -> error "could not find a type for %s" (string_of_term env t)
      | f::l ->
        let s = Unification.save () in
        let pending = !Solution.pending in
        try f () with Failure _ | Unification -> Unification.restore s; Solution.pending := pending; aux l
    in
    aux l
  in
  (* Name of a variable, if the term is one. *)
  let name t = match V.force (V.eval env t) with Var (n, []) -> Solution.name n | _ -> "_" in
  match t with
  | App (App (J r, _, y), _, p) ->
    let _, e = infer k env ctx p in
    let a0, x =
      match V.force e with
      | Eq (a0, x, y') -> unify k env y (V.eval env y) y'; a0, x
      | _ -> error "identity type expected"
    in
    let motive c ny np b () =
      (* Beware of the case where the motive depends on y but p is not a variable. *)
      let y0 = "#y" in
      let e = T.Eq (Solution.reify k a0, Solution.reify k x, Var y0) in
      let b = T.map (function Var z when z = ny -> Some (T.Var y0) | _ -> None) b in
      let pi = T.Pi (Explicit, c, y0, Solution.reify k a0, T.Pi (Explicit, c, np, e, b)) in
      (* Abstracting variables in a type does not necessarily give a type, since the types of other variables might depend on them. *)
      if ny <> "_" || np <> "_" then ignore @@ check_type k env ctx pi;
      let ctxc = Context.crisp ~crispness:c ctx in
      ignore @@ check k env ctxc y a0;
      ignore @@ infer k env ctxc p;
      ignore @@ check k env ctx (J r) (V.eval env pi);
      V.eval ((np, V.eval env p)::(y0, V.eval env y)::env) b
    in
    (
      match a with
      | Some a ->
        let b = Solution.reify k a in
        attempts (List.concat_map (fun c -> [motive c (name y) (name p) b; motive c "_" "_" b]) T.[Normal; Crisp])
      | None ->
        let _, b = infer k env ctx r in
        let b = Solution.reify k b in
        attempts [motive Normal "_" "_" b; motive Crisp "_" "_" b]
    )
  | App (T.App _ as e, _, u) ->
    (* An eliminator applied to more arguments. *)
    let a = match a with Some a -> a | None -> error "could not infer the type of %s" (string_of_term env t) in
    let inferred () =
      let _, a' = infer k env ctx t in
      unify k env t a' a
    in
    (* When the type of the function cannot be inferred, we suppose that it does not depend on the argument. *)
    let pi c () =
      let ctxu = Context.crisp ~crispness:c ctx in
      let _, au = infer k env ctxu u in
      ignore @@ check k env ctx e (Pi (Explicit, c, au, ("_", Solution.reify k a, env)))
    in
    let arr s () =
      let ctxe, ctxu = split_app ~env k s e u ctx in
      let _, au = infer k env ctxu u in
      ignore @@ check k env ctxe e (Arr (s, au, ("_", Solution.reify k a, env)))
    in
    attempts [inferred; pi Normal; pi Crisp; arr Left; arr Right];
    a
  | App (e, _, u) ->
    let _, au = infer k env ctx u in
    let au = V.force au in
    (* Try to type the eliminator with codomain [b], depending on the variable [x]. *)
    let motive x b () =
      let pi c () =
        ignore @@ check k env (Context.crisp ~crispness:c ctx) u au;
        if x <> "_" then ignore @@ check_type k env ctx (Pi (Explicit, c, x, Solution.reify k au, b));
        ignore @@ check k env ctx e (Pi (Explicit, c, au, (x, b, env)));
        V.eval ((x, V.eval env u)::env) b
      in
      let arr s () =
        let ctxe, ctxu = split_app ~env k s e u ctx in
        ignore @@ check k env ctxu u au;
        if x <> "_" then ignore @@ check_type k env ctx (Arr (s, x, Solution.reify k au, b));
        ignore @@ check k env ctxe e (Arr (s, au, (x, b, env)));
        V.eval ((x, V.eval env u)::env) b
      in
      attempts [pi Normal; pi Crisp; arr Left; arr Right]
    in
    (
      match a with
      | Some a ->
        let b = Solution.reify k a in
        let x = name u in
        attempts (if x = "_" then [motive "_" b] else [motive x b; motive "_" b])
      | None ->
        (* Infer the type of a branch, in a context extended with given variables. *)
        let branch l t =
          let k, env, ctx =
            List.fold_left
              (fun (k, env, ctx) (crispness, a) ->
                 let x = Solution.name k in
                 let env = (x, V.var k)::env in
                 k+1, env, Context.ext ~crispness ctx env x (a k)
              ) (k, env, ctx) l
          in
          let _, a = infer k env ctx t in
          Solution.reify k a
        in
        match e, au with
        | Pair_ind (_, _, t), Sigma (a1, a2) ->
          let b = branch [Normal, (fun _ -> a1); Normal, (fun k -> V.capp a2 (V.var (k-1)))] t in
          (* When the type depends on the components, we use the projections of the argument. *)
          let x, y, z = Solution.name k, Solution.name (k+1), "#z" in
          let proj i = T.App (Pair_ind (x, y, Var i), Explicit, Var z) in
          if T.FV.mem x (T.FV.term b) || T.FV.mem y (T.FV.term b) then
            motive z (T.map (function Var i when i = x || i = y -> Some (proj i) | _ -> None) b) ()
          else motive "_" b ()
        | Tens_ind (_, _, t), Tens (a1, a2) -> motive "_" (branch [Normal, (fun _ -> a1); Normal, (fun _ -> a2)] t) ()
        | Flat_ind (_, t), Flat a -> motive "_" (branch [Crisp, (fun _ -> a)] t) ()
        | IndType_ind ((`Unit | `Bool | `Nat | `List), t::_), _ -> motive "_" (branch [] t) ()
        | _ -> error "could not infer the type of %s" (string_of_term env t)
    )
  | _ -> assert false

(** Check that the solutions of metavariables found so far have the expected type. This has to be called before considering that a module is correct: unification does not take types in account and could thus solve a metavariable with an ill-typed term (see test/fail/meta-*.batt). *)
and check_solutions () =
  solve_deferred ();
  (* When there are unification problems left, those will be reported by [finalize_unify]. *)
  if Unification.is_empty () then
    let solved, unsolved = List.partition (fun (s:Solution.t) -> s.meta.value <> None) !Solution.pending in
    Solution.pending := unsolved;
    if solved <> [] then
      (
        List.iter check_solution (List.rev solved);
        (* Checking might have solved other metavariables. *)
        check_solutions ()
      )

(** Apply a function to the level, the environment, the context and the solution of a metavariable, for checking it. *)
and with_solution : 'a. Solution.t -> (int -> V.environment -> context -> term -> 'a) -> 'a = fun s f ->
  let env, ctx = Solution.context s in
  let t = Solution.reify ~normal:s.normal s.k (V.eval s.env s.term) in
  let checking = !Solution.checking and enabled = !T.Position.enabled in
  Solution.checking := true;
  T.Position.enabled := false;
  Fun.protect ~finally:(fun () -> Solution.checking := checking; T.Position.enabled := enabled)
    (fun () -> f s.k env ctx t)

(** Universe level of the solution of a metavariable standing for a type, if it can be determined. *)
and solution_level s =
  let state = Unification.save () in
  try Some (with_solution s (fun k env ctx t -> snd @@ check_type k env ctx t))
  with Solution.Unknown | Failure _ -> Unification.restore state; None

(** Check that the solution of a metavariable has the expected type. *)
and check_solution s =
  try
    with_solution s
      (fun k env ctx t ->
         match s.ty with
         | Some a -> ignore @@ check k env ctx t a
         | None -> ignore @@ check_type k env ctx t
      )
  with
  | Solution.Unknown -> ()
  | Failure e ->
    let ty = match s.ty with Some a -> Printf.sprintf "of type %s" (string_of_value s.k s.env a) | None -> "standing for a type" in
    failwith @@ Printf.sprintf "%s: incorrect value %s for an argument %s: %s" (Pos.opt_to_string s.loc) (V.to_string ~vars:(names s.k s.env) s.k (V.eval s.env s.term)) ty e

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
      let c = T.crispness_of_qualifiers q in
      let qs =
        q
        |> List.filter (fun (q : T.qualifier) -> q <> T.Crisp)
        |> List.map T.string_of_qualifier
        |> String.concat " "
      in
      Common.print "\nDECL %s %s = %s%s\n%!" qs x (T.to_string t) (match a with Some a -> " " ^ T.crispy_colon c ^ " " ^ T.to_string a | None -> "");
      let t, a =
        match a with
        | Some a ->
          (* The type of a crisp declaration has to be crisp too (see test/fail/crisp-decl-type.batt). *)
          let a, _ = check_type k !env (Context.crisp ~crispness:c !ctx) a in
          let a = V.eval !env a in
          let t = check k !env (Context.crisp ~crispness:c !ctx) t a in
          t, a
        | None ->
          infer k !env (Context.crisp ~crispness:c !ctx) t
      in
      let t =
        if List.mem T.Abstract q then
          (
            (* The definition is elaborated to a fresh opaque constant so that it does not reduce, including when imported from another module. *)
            T.Opaque (Some (`Abstract (x, V.Opaque.fresh ())))
          )
        else
          match t with
          | Var' _ | RecordField _ | Global _ | Opaque _ -> t
          | _ when k <> 0 -> t
          | _ ->
            (* Toplevel definitions are elaborated to global definitions, which are only unfolded when needed. *)
            let env = !env in
            let g = V.Global.fresh x (lazy (V.eval env t)) in
            Cache.register g t;
            T.Global (x, g.id)
      in
      (* Remember the type of toplevel definitions and constants, which is needed in order to check solutions. *)
      if k = 0 then
        (
          let add types o =
            if not (Hashtbl.mem types (snd o)) then
              (
                Hashtbl.add types (snd o) (Lazy.from_val a);
                if c = Normal then Solution.normal := Solution.Declarations.add o !Solution.normal
              )
          in
          match t with
          | T.Global (_, id) -> add V.Global.types (`Global, id)
          | Opaque (Some (`Postulate id | `Abstract (_, id))) -> add V.Opaque.types (`Opaque, id)
          | _ -> ()
        );
      tm := (x,t) :: !tm;
      env := (x, V.eval !env t) :: !env;
      ctx := Context.ext ~crispness:c !ctx !env x a;
      (* Private declarations are kept in the record (later fields might refer to them) but not in its type, so that they cannot be accessed. *)
      (* Shadowed fields are removed from the type: they cannot be accessed anyway, and otherwise modules re-exporting opened modules accumulate them (and [open] declares each of them again). *)
      if not (List.mem T.Private q) then ty := (x,q,a) :: List.filter (fun (y,_,_) -> y <> x) !ty
    | Open t ->
      let t0 = t in
      let t, a = infer k !env !ctx t in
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
               let normal = !Solution.normal in
               V.Origin.current := m;
               Solution.normal := Solution.Declarations.empty;
               Fun.protect ~finally:(fun () -> V.Origin.current := current; Solution.normal := normal; Unification.resume deferred)
                 (fun () ->
                    let _,tm,ty = check_decls 0 env ctx decls in
                    if List.mem_assoc m tm then failwith @@ Printf.sprintf "%s: module %s contains a field %s, this is expected to cause problems" (Pos.opt_to_string pos) m m;
                    check_solutions ();
                    let record = T.Record (`Recursive, tm) in
                    let global = V.Global.fresh m (lazy (V.eval env record)) in
                    let ty = V.RecordType ty in
                    Hashtbl.replace V.Global.types global.id (Lazy.from_val ty);
                    let dependencies = List.rev !dependencies in
                    if !Common.cache then
                      (
                        if not (Unification.is_empty ()) then warning "\nNot caching module %s: unsolved unification problems\n" m
                        else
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

let check_decls_toplevel decls =
  let env, ctx = toplevel () in
  Solution.normal := Solution.Declarations.empty;
  try
    ignore @@ check_decls 0 env ctx decls;
    check_solutions ()
  with e -> Solution.pending := []; raise e

(** Display statistics about the run. *)
let print_stats () =
  let metas = V.Meta.Dynarray.to_list V.Meta.variables in
  Stats.print ~metas:(List.length metas) ~solved:(List.length (List.filter (fun (m:V.meta) -> m.value <> None) metas)) ~globals:(V.Meta.Dynarray.length V.Global.definitions)

let check_meta () =
  let m =
    V.Meta.variables
    |> V.Meta.Dynarray.to_list
    |> List.filter (fun (m:V.meta) -> m.value = None && m.pos <> None)
    |> List.map (fun m -> "- " ^ V.Meta.to_string m ^ " at " ^ Pos.to_string (Option.get m.pos))
    |> String.concat "\n"
  in
  if m <> "" then important "\nUNSOLVED META\n%s\n%!" m
