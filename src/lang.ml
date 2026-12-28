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

module IntMap = Map.Make(Int)
module IntSet = Set.Make(Int)

(** Scopes record the type of variables, given by their level, and how they are bound with respect to the older ones. Contrarily to contexts, variables are never removed from those (e.g. when checking a crisp term, or when splitting the context), so that they are suitable for computing with values, in which we can find any variable. *)
module Scope = struct
  (** The way a non-crisp variable [x] is bound with respect to an older one [z]. *)
  type relation =
    | Cartesian (** z , x *)
    | Tensor of T.side (** a tensor, the side being the one of [x]: x ⊗ z for [Left], and z ⊗ x for [Right] *)
    | Unrelated (** they are not in the same context *)

  type binding =
    {
      ty : V.ty; (** the type, when it is known *)
      crisp : bool; (** whether the variable is crisp *)
      relation : V.level -> relation; (** relation with the older variables (only relevant for non-crisp variables) *)
    }

  type t =
    {
      vars : binding IntMap.t;
      visible : IntSet.t Lazy.t; (** non-crisp variables of the current context *)
    }

  let empty = { vars = IntMap.empty; visible = Lazy.from_val IntSet.empty }

  let find x sc = IntMap.find_opt x sc.vars

  let add_crisp x ty sc =
    { sc with vars = IntMap.add x { ty; crisp = true; relation = fun _ -> Unrelated } sc.vars }

  (** Add a non-crisp variable [x]. Its relation with the variables of the context is [relation], excepting for those in [except]. *)
  let add ?(relation=Cartesian) ?(except=[]) x ty sc =
    let visible = sc.visible in
    let relation z =
      match List.assoc_opt z except with
      | Some r -> r
      | None -> if IntSet.mem z (Lazy.force visible) then relation else Unrelated
    in
    { vars = IntMap.add x { ty; crisp = false; relation } sc.vars; visible = lazy (IntSet.add x (Lazy.force visible)) }

  let add_binder (c : V.crispness) x ty sc =
    match c with
    | Crisp -> add_crisp x ty sc
    | Normal -> add x ty sc

  (** Relation between two distinct variables, the first one being considered as the older one. *)
  let relation sc z x =
    let find z x = match find x sc with Some b -> b.relation z | None -> Unrelated in
    if z < x then find z x else
      match find x z with
      | Tensor Left -> Tensor Right
      | Tensor Right -> Tensor Left
      | r -> r
end

(** Contexts. *)
module Context = struct
  (** A context consists of crisp variables, a bunch of non-crisp ones, and the variables in scope (including those which are not available anymore). *)
  type t = crisp * bunch * Scope.binding IntMap.t

  let to_string ?(multiline=false) ?(crisp=true) ?vars k (cenv,benv,_) =
    let cenv = if crisp then cenv else [] in
    if multiline then
      let benv = Bunch.to_string ?vars k benv in
      String.concat "\n" @@ (List.rev_map (fun (x,_,a) -> Printf.sprintf "%s ∷ %s" x (V.to_string ?vars k a)) cenv @ [benv])
    else
      let cenv = String.concat ", " @@ List.rev_map (fun (x,_,a) -> Printf.sprintf "%s∷%s" x (V.to_string ?vars k a)) cenv in
      let benv = Bunch.to_string ?vars k benv in
      Printf.sprintf "%s / %s" cenv benv

  let empty : t = [],Bunch.Empty,IntMap.empty

  (** Scope for conversion, given the environment. *)
  let scope (env:Env.t) ((_,benv,vars):t) : Scope.t =
    let visible = lazy (
      Entries.fold (fun e s -> match Env.value env e with V.Var (x, []) -> IntSet.add x s | _ -> s) (Bunch.dom benv) IntSet.empty
    ) in
    { vars; visible }

  (** Add the most recent variable of [env] to the scope using [add]. We do nothing for the names which are not new variables, i.e. those which are bound by a [let] or a declaration. *)
  let bind add (env:Env.t) a (ctx:t) =
    let _, _, vars = ctx in
    match env with
    | (_, V.Var (x, []))::env when not (IntMap.mem x vars) -> (add x (Some (Lazy.from_val a)) (scope env ctx) : Scope.t).vars
    | _ -> vars

  (** Extend a context with a variable [x], given the environment [env] extended with it (it is recorded by its entry in [env]). *)
  let ext ((cenv,benv,_) as ctx:t) env x a : t = cenv, Bunch.ext benv (Env.last env) x a, bind Scope.add env a ctx

  let ext_tens ((cenv,benv,_) as ctx:t) s env x a : t = cenv, Bunch.ext_tens benv s (Env.last env) x a, bind (Scope.add ~relation:(Tensor s)) env a ctx

  let ext_crisp ((cenv,benv,_) as ctx:t) env x a : t = ((x,Env.last env,a)::cenv), benv, bind Scope.add_crisp env a ctx

  (** Extend a context with two variables [x] and [y], which are the two last ones of [env], [y] having given relation with [x]. They are added in a tensor when the side is specified, and in a product otherwise. *)
  let ext_pair ((cenv,benv,_) as ctx:t) ?side env x a y b (relation:Scope.relation) : t =
    let dx = Bunch.Decl (x, Env.lastn env 1, a) in
    let dy = Bunch.Decl (y, Env.last env, b) in
    let p = match relation with Tensor _ -> Bunch.Tens (dx, dy) | _ -> Bunch.Prod (dx, dy) in
    let benv = match side with Some side -> Bunch.tens ~side benv p | None -> Bunch.Prod (benv, p) in
    let older = match side with Some side -> Scope.Tensor side | None -> Cartesian in
    let vars =
      match env with
      | (_, V.Var (y, []))::(_, V.Var (x, []))::env ->
        let ty a = Some (Lazy.from_val a) in
        (Scope.add ~relation:older ~except:[x, relation] y (ty b) @@ Scope.add ~relation:older x (ty a) @@ scope env ctx).vars
      | _ -> assert false
    in
    cenv, benv, vars

  (** The bunch of non-crisp variables. *)
  let bunch ((_,benv,_):t) = benv

  let ext ctx ?(crispness=(Normal:V.crispness)) env x a =
    match crispness with
    | Normal -> ext ctx env x a
    | Crisp -> ext_crisp ctx env x a

  let crisp ((cenv,_,vars):t) : t = cenv,Bunch.Empty,vars

  let crisp ?(crispness=(Crisp:V.crispness)) ctx =
    match crispness with
    | Crisp -> crisp ctx
    | Normal -> ctx

  (** Type of a variable, given by its entry. *)
  let assoc_opt e ((cenv,benv,_):t) =
    match Bunch.assoc_opt e benv with
    | Some a -> Some a
    | None -> List.find_map (fun (_,e',a) -> if e = e' then Some a else None) cenv

  (** Split a context so that the left part contains the variables of [fvl] and the right one those of [fvr] (given by name, and looked up in the environment [env]). *)
  let split ?t ?vars ~env k fvl fvr ((cenv,benv,scope):t) : t * t =
    let entries fv = T.FV.fold (fun x s -> match Env.find_opt env x with Some e -> Entries.add e s | None -> s) fv Entries.empty in
    let name = Env.name env in
    let l, r = Bunch.split ?t ?vars ~name k (entries fvl) (entries fvr) cenv benv in
    (cenv,l,scope),(cenv,r,scope)
end

(** A context. *)
type context = Context.t

(** Unification problems. *)
module Unification = struct
  (** Metavariables solved so far, most recent first (used to undo tentative unifications). *)
  let trail = ref ([] : V.meta list)

  (** A unification problem. *)
  type t =
    {
      pos : Pos.t option;
      k : int; (** level *)
      scope : Scope.t; (** variables in scope *)
      ty : V.ty; (** common type of the values, when it is known *)
      wait : V.meta option; (** a metavariable which has to be solved before considering the problem *)
      t : value;
      u : value;
    }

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
  let defer ?wait pos k scope ty t u =
    let n = !count in
    incr count;
    state := { problems = IntMap.add n { pos; k; scope; ty; wait; t; u } !state.problems; candidates = IntSet.add n !state.candidates; size = !state.size + 1 };
    incr Stats.deferred;
    Stats.max_deferred := max !Stats.max_deferred !state.size

  (** Unsolved metavariable heading a value in weak head normal form. *)
  let head_meta : value -> V.meta option = function
    | Meta (m, _) -> Some m
    | _ -> None

  (** Metavariable blocking an eliminator (e.g. [?A] in [fst (?A x)]), for a value in weak head normal form. *)
  let blocking : value -> V.meta option = function
    | Pair_ind (_, _, l) | Tens_ind (_, _, l) | Flat_ind (_, _, l) | IndType_ind (_, _, _, l) -> (match List.rev l with Meta (m, _) :: _ -> Some m | _ -> None)
    | J (_, _, l) -> (match List.rev l with _ :: Meta (m, _) :: _ -> Some m | _ -> None)
    | _ -> None

  (** Whether a metavariable spine contains an unsolved metavariable, which prevents it from being a pattern for now. *)
  let flex_spine s =
    List.exists (fun t -> match V.force t with Meta _ -> true | _ -> false) s

  (** Whether a value is an eliminator blocked by an unsolved metavariable (e.g. [fst (?A x)]). *)
  let blocked t =
    Option.is_some (blocking (V.force t))

  (** Metavariables preventing a problem from being solved now, if any: the weak head normal forms, and thus the solvability, of the problem cannot change before one of those is solved. Those are the head metavariables and the ones in their spines, as well as the ones blocking eliminators. *)
  let blockers { wait; t; u; _ } =
    let elim v = Option.to_list (blocking v) in
    match wait with
    | Some m when m.value = None -> Some [m]
    | _ ->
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

(** Raised when we have to wait for a metavariable to be solved. *)
exception Blocked of V.meta

(** Weak head normal form of a type, if it is known. *)
let view (ty:V.ty) =
  match ty with
  | None -> None
  | Some a -> (try Some (V.force (Lazy.force a)) with Unification -> None)

(** A type which is computed on demand, and is not known when the computation raises [Unification]. *)
let delay f : V.ty = Some (lazy (f ()))

(** Component of a type [ty] given by the function [f] (which can fail by raising [Unification]). *)
let component ty f : V.ty =
  delay (fun () -> match view ty with Some a -> f a | None -> raise Unification)

(** The type of types. Conversion does not take universe levels in account. *)
let universe : V.ty = Some (Lazy.from_val (V.Type Level.unknown))

(** Level of the universe of a type, which is a value of level [k] in given scope. Raises [Unification] when the level cannot be determined. *)
let rec level k (sc:Scope.t) v : Level.t =
  (* Level of an element of a type applied to a spine. *)
  let app ty l =
    let a =
      List.fold_right
        (fun u a ->
           match V.force a with
           | V.Pi (_, _, _, b) | Arr (_, _, b) -> V.capp b u
           | _ -> raise Unification) l ty
    in
    match V.force a with V.Type n -> n | _ -> raise Unification
  in
  let app_ty (ty:V.ty) l = match ty with Some a -> app (Lazy.force a) l | None -> raise Unification in
  match V.force_meta v with
  | Def (g, l, _) -> app (Lazy.force g.ty) l
  | Var (x, l) -> (match Scope.find x sc with Some b -> app_ty b.ty l | None -> raise Unification)
  | Opaque ((`Postulate (_, n) | `Abstract (_, n)), l) -> app (V.Opaque.ty n) l
  | IndType_ind (_, _, ty, l) | Pair_ind (_, ty, l) | Tens_ind (_, ty, l) | Flat_ind (_, ty, l) | J (_, ty, l) -> app_ty ty l
  | Type n -> Level.succ n
  | IndType (_, l) -> List.fold_left (fun n a -> Level.max n (level k sc a)) Level.zero l
  | I -> Level.zero
  | Flat a | Eq (a, _, _) -> level k sc a
  | Tens (a, b) -> Level.max (level k sc a) (level k sc b)
  | Pi (_, _, a, b) | Arr (_, a, b) | Sigma (a, b) ->
    Level.max (level k sc a) (level (k+1) (Scope.add k (Some (Lazy.from_val a)) sc) (V.capp b (V.var k)))
  | Meta (m, _) ->
    let rec codomain a =
      match V.force a with
      | V.Pi (_, _, _, b) | Arr (_, _, b) -> codomain (V.capp b (V.var 0))
      | Type n when n <> Level.unknown -> n
      | _ -> raise Unification
    in
    codomain m.ty
  | Hole _ -> Level.zero
  | _ -> raise Unification

(** Check that a value of type [a], up to universe levels, really has this type. *)
let rec check_level k sc a v =
  match V.force a with
  | V.Type n when n <> Level.unknown -> if not (Level.leq (level k sc v) n) then raise Unification
  | Pi (_, _, a, b) | Arr (_, a, b) -> check_level (k+1) (Scope.add k (Some (Lazy.from_val a)) sc) (V.capp b (V.var k)) (V.app v (V.var k))
  | _ -> ()

(** The way the arguments of a metavariable are bound in its type. *)
module Arguments = struct
  type argument =
    | Variable of V.level (** a variable of the context where the metavariable was created *)
    | Extra of int (** an argument of the metavariable once applied to the variables of the context, given by its index *)

  type t =
    {
      scope : Scope.t; (** scope where the metavariable was created *)
      arguments : argument list; (** first arguments *)
      extra : int; (** the arguments which come after [arguments] are [Extra extra], [Extra (extra+1)], etc. *)
    }

  module Metas = Ephemeron.K1.Make(struct type t = V.meta let equal = (==) let hash (m:V.meta) = m.id end)

  (** Arguments of the metavariables. They are forgotten along with the metavariable. *)
  let metas : t Metas.t = Metas.create 1000

  let find m =
    match Metas.find_opt metas m with
    | Some args -> args
    | None -> assert false (* all the metavariables have to be registered *)

  (** Register a metavariable created in given scope and applied to given variables. *)
  let register (m:V.meta) scope vars =
    Metas.replace metas m { scope; arguments = List.map (fun x -> Variable x) vars; extra = 0 }

  (** The [n] first arguments. *)
  let get args n =
    let l = List.length args.arguments in
    List.init n (fun i -> if i < l then List.nth args.arguments i else Extra (args.extra + i - l))

  (** Register a metavariable obtained from another one by only keeping some of its arguments. *)
  let register_pruned (m:V.meta) (m':V.meta) keep =
    let args = find m in
    let n = List.length keep in
    let arguments = List.filter_map (fun (a, b) -> if b then Some a else None) (List.combine (get args n) keep) in
    let extra = args.extra + max 0 (n - List.length args.arguments) in
    Metas.replace metas m' { args with arguments; extra }

  (** Raise [Blocked] if a value is a metavariable, or is blocked by one. *)
  let check_blocked a =
    match a with
    | V.Meta (m, _) -> raise (Blocked m)
    | a -> Option.iter (fun m -> raise (Blocked m)) (Unification.blocking a)

  (** Crispness, relation with the older arguments and type of an extra argument, given its index and the type of the metavariable. *)
  let binder e ty =
    let rec aux i a =
      match V.force a with
      | V.Pi (_, c, a, b) -> if i = e then c = Crisp, Scope.Cartesian, a else aux (i+1) (V.capp b (V.var (max_int - 1 - i)))
      | Arr (s, a, b) -> if i = e then false, Scope.Tensor s, a else aux (i+1) (V.capp b (V.var (max_int - 1 - i)))
      | a -> check_blocked a; raise Unification
    in
    aux 0 ty

  (** In order to solve [m x1 ... xn = t] by the abstraction of [t] over the variables, those have to be bound in the type of [m] in a way which is at least as permissive as in the equation, whose scope is [sc]. We only have to consider the arguments which are used in [t], which are given by their position. Raises [Unification] when this is not the case, and [Blocked] when we do not know yet. *)
  let check (m:V.meta) vars sc used =
    let args = find m in
    let vars = Array.of_list vars in
    let bound = Array.of_list @@ get args (Array.length vars) in
    (* Whether this is the variable for which the metavariable was created. *)
    let same i =
      match bound.(i) with
      | Extra _ -> false
      | Variable x ->
        x = vars.(i) &&
        match Scope.find x args.scope, Scope.find x sc with
        | Some b, Some b' -> b == b'
        | _ -> false
    in
    if not (List.for_all same used) then
      let expected =
        List.map
          (fun i ->
             match bound.(i) with
             | Extra e -> let c, r, a = binder e m.ty in i, (c, r, Some (Lazy.from_val a))
             | Variable x ->
               match Scope.find x args.scope with
               | Some b -> i, (b.crisp, Unrelated, b.ty)
               | None -> raise Unification
          ) used
      in
      let relation i j =
        match bound.(i), bound.(j) with
        | Variable x, Variable y -> Scope.relation args.scope x y
        | _ -> let _, r, _ = List.assoc j expected in r
      in
      List.iter
        (fun (j, (crisp, _, ty)) ->
           if not (same j) then
             (
               let actual = match Scope.find vars.(j) sc with Some b -> b | None -> raise Unification in
               if actual.crisp && not crisp then raise Unification;
               (* By cumulativity, the types can only differ by the level of a universe. *)
               match view ty, view actual.ty with
               | Some (V.Type m), Some (V.Type n) -> if not (Level.leq m n) then raise Unification
               | Some (Type _), Some a | Some a, Some (Type _) -> check_blocked a; raise Unification
               | Some _, Some _ -> ()
               | _ -> raise Unification
             );
           if not crisp then
             List.iter
               (fun (i, (crisp, _, _)) ->
                  if i < j && not crisp && not (same i && same j) then
                    match Scope.relation sc vars.(i) vars.(j) with
                    | Cartesian -> ()
                    | r -> if r <> relation i j then raise Unification
               ) expected
        ) expected
end

(** Unify two values of given type. *)
let unify ~pos k (sc:Scope.t) (ty:V.ty) (t:value) (u:value) =
  incr Stats.unifications;
  if !Common.show_debug then debug "UNIFY %s WITH %s\n%!" (V.to_string k t) (V.to_string k u);
  (* Make sure that metavariable m applied to spine s equals t. *)
  let solve_meta k sc m s t =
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
        (* Eliminators are annotated by their type, which is dropped when it cannot be renamed. *)
        let elim ty l t =
          spine l @@
          match ty with
          | None -> t
          | Some a ->
            let s = Unification.save () in
            try T.Ann (t, rename r (Lazy.force a)) with Unification -> Unification.restore s; t
        in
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
              Arguments.register_pruned m' m'' (List.rev keep);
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
        | IndType_ind (i, t, ty, l) -> elim ty l @@ IndType_ind (i, List.map (rename r) t)
        | Pair (t, u) -> Pair (rename r t, rename r u)
        | Pair_ind ((x,y,_,_) as t, ty, l) ->
          let k = r.dom in
          let t = V.capp2 t (V.var k) (V.var (k+1)) in
          let t = rename (lift (lift r)) t in
          elim ty l @@ Pair_ind (x, y, t)
        | Tens (a,b) -> Tens (rename r a, rename r b)
        | TensPair (t, u) -> TensPair (rename r t, rename r u)
        | Tens_ind ((x,y,_,_) as t, ty, l) ->
          let k = r.dom in
          let t = V.capp2 t (V.var k) (V.var (k+1)) in
          let t = rename (lift (lift r)) t in
          elim ty l @@ Tens_ind (x, y, t)
        | Eq(a,t,u) -> Eq (rename r a, rename r t, rename r u)
        | Refl t -> Refl (rename r t)
        | J (t, ty, l) -> elim ty l @@ J (rename r t)
        | Flat a -> Flat (rename r a)
        | Flatten t -> Flatten (rename r t)
        | Flat_ind ((x,_,_) as t, ty, l) ->
          let t = V.capp t (V.var r.dom) in
          let t = rename (lift r) t in
          elim ty l @@ Flat_ind (x, t)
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
    (* Make sure that the solution is well-typed. *)
    (
      let vars = List.rev_map (fun t -> match V.force t with V.Var (x, []) -> x | _ -> assert false) s in
      let used = List.map (fun i -> r.cod - 1 - i) @@ T.Indices.elements @@ T.indices t in
      Arguments.check m vars sc used
    );
    Unification.set m @@ T.abss (List.init r.cod (fun i -> "x" ^ string_of_int i)) t
  in
  (* Extend a scope with the argument of a function of type [ty], which is a variable of level [k]. Also returns the type of the function applied to this argument. When the type is not known, we make the most pessimistic assumption about the variable: metavariables cannot be solved with it. *)
  let binder k sc ty =
    match view ty with
    | Some (V.Pi (_, c, a, b)) -> Scope.add_binder c k (Some (Lazy.from_val a)) sc, delay (fun () -> V.capp b (V.var k))
    | Some (Arr (s, a, b)) -> Scope.add ~relation:(Tensor s) k (Some (Lazy.from_val a)) sc, delay (fun () -> V.capp b (V.var k))
    | _ -> Scope.add_crisp k None sc, None
  in
  (* Same as above for a function whose argument is a pair or a pure tensor. *)
  let binder2 k sc ty =
    let x, y = k, k+1 in
    let components a =
      match V.force a with
      | V.Sigma (a, b) -> a, V.capp b (V.var x), Scope.Cartesian, V.Pair (V.var x, V.var y)
      | Tens (a, b) -> a, b, Tensor Right, TensPair (V.var x, V.var y)
      | _ -> raise Unification
    in
    let add ?relation a b r sc =
      let ty a = Some (Lazy.from_val a) in
      Scope.add ?relation ~except:[x, r] y (ty b) @@ Scope.add ?relation x (ty a) sc
    in
    match view ty with
    | Some (V.Pi (_, c, a, c')) ->
      let a, b, r, p = components a in
      let sc =
        match c with
        | Normal -> add a b r sc
        | Crisp -> Scope.add_crisp y (Some (Lazy.from_val b)) @@ Scope.add_crisp x (Some (Lazy.from_val a)) sc
      in
      sc, delay (fun () -> V.capp c' p)
    | Some (Arr (s, a, c')) ->
      let a, b, r, p = components a in
      add ~relation:(Tensor s) a b r sc, delay (fun () -> V.capp c' p)
    | _ -> Scope.add_crisp y None @@ Scope.add_crisp x None sc, None
  in
  (* Types of the branches of the eliminator of an inductive type. *)
  let branches (i:V.inductive_type) ty : V.ty list =
    let domain = function V.Pi (_, c, a, b) -> c, a, b | Arr (_, a, b) -> Normal, a, b | _ -> raise Unification in
    let case v = component ty (fun a -> let _, _, b = domain a in V.capp b v) in
    (* Type of the step of an induction. The induction hypothesis might not be crisp even when the argument is (see [ih_crispness]), but it is safe to suppose so. *)
    let step f = component ty (fun a -> let c, a, b = domain a in f c a b) in
    match i with
    | `Empty -> []
    | `Unit -> [case (IndTerm (`Unit, []))]
    | `Bool -> [case (IndTerm (`Bool false, [])); case (IndTerm (`Bool true, []))]
    | `Nat ->
      [
        case (IndTerm (`Zero, []));
        step (fun c _ b ->
            V.eval ["C", V.Abs b] @@
            T.Pi (Explicit, c, "n", IndType (`Nat, []), T.Pi (Explicit, c, "_", T.app (Var "C") (Var "n"), T.app (Var "C") (IndTerm (`Succ, [Var "n"])))))
      ]
    | `List ->
      [
        case (IndTerm (`Nil, []));
        step (fun c a b ->
            let a = match V.force a with IndType (`List, [a]) -> a | _ -> raise Unification in
            V.eval ["C", V.Abs b; "A", a] @@
            T.Pi (Explicit, c, "x", Var "A",
                  T.Pi (Explicit, c, "l", IndType (`List, [Var "A"]),
                        T.Pi (Explicit, c, "_", T.app (Var "C") (Var "l"), T.app (Var "C") (IndTerm (`Cons, [Var "x"; Var "l"]))))))
      ]
  in
  (* We only unify values which have the same type (up to the level of universes), given by [ty], under the assumption that the problems which are deferred have a solution. In some situations, this type is not known: it is only used in order to know how variables are bound and to apply some of the η-rules.

     The types of stuck eliminators are recorded in values, so that we can check whether they have the same type before unifying their arguments. When this is not the case, they might still be convertible: they are compared without solving metavariables ([solve] is false).

     Definitions are unfolded lazily. When the same definition occurs on both sides, we try to unify the arguments before unfolding it: this avoids costly unfoldings, and metavariables could often not be solved anymore if the definition unfolds to a stuck eliminator. NOTE: the definition might not be injective, in which case the solution might not be the most general one. *)
  let rec unify ?(solve=true) k sc (ty:V.ty) t u =
    let unfold = function V.Def (_, _, v) -> Lazy.force v | t -> t in
    match V.force_meta t, V.force_meta u with
    | t, u when t == u -> ()
    | (Def (g, l, _) as t), (Def (g', l', _) as u) when g.id = g'.id && List.length l = List.length l' ->
      let s = Unification.save () in
      (
        try spine ~solve k sc (Some g.ty) l l'
        with Unification -> Unification.restore s; unify ~solve k sc ty (unfold t) (unfold u)
      )
    (* Metavariables are solved with folded definitions. *)
    | (Meta _ as t), u | t, (Meta _ as u) -> unify_whnf ~solve k sc ty t u
    (* Unfold the most recent definition first, since it might unfold to the other one. *)
    | (Def (g, _, _) as t), (Def (g', _, _) as u) ->
      if g.id > g'.id then unify ~solve k sc ty (unfold t) u else unify ~solve k sc ty t (unfold u)
    | (Def _ as t), u -> unify ~solve k sc ty (unfold t) u
    | t, (Def _ as u) -> unify ~solve k sc ty t (unfold u)
    | t, u -> unify_whnf ~solve k sc ty t u
  (* Unify the arguments of a function of type [ty], starting from the first one. *)
  and spine ~solve k sc ty l l' =
    if List.length l <> List.length l' then raise Unification;
    let rec aux ty = function
      | u::l, u'::l' ->
        let a = component ty (function V.Pi (_, _, a, _) | Arr (_, a, _) -> a | _ -> raise Unification) in
        unify ~solve k sc a u u';
        aux (component ty (function V.Pi (_, _, _, b) | Arr (_, _, b) -> V.capp b u | _ -> raise Unification)) (l, l')
      | _ -> ()
    in
    aux ty (List.rev l, List.rev l')
  (* Unify values in weak head normal form (except for definitions opposite to a metavariable). *)
  and unify_whnf ~solve k sc ty t u =
    let s = Unification.save () in
    try unify_structural ~solve k sc ty t u
    with Unification ->
      (* The η-rule for the unit type: all its elements are convertible, and thus also the functions with values in it (by η for functions). *)
      let rec is_unit k ty =
        match view ty with
        | Some (V.IndType (`Unit, [])) -> true
        | Some (Pi (_, _, _, b) | Arr (_, _, b)) -> is_unit (k+1) (delay (fun () -> V.capp b (V.var k)))
        | _ -> false
      in
      if is_unit k ty then Unification.restore s else raise Unification
  (* Unify two eliminators of the same kind. *)
  and eliminators ~solve k sc t u =
    (* Type of both eliminators. When we are not solving metavariables, the types might differ, in which case we consider that the type is not known, so that we do not apply η-rules for one of the types to elements of the other one. *)
    let common_type (a:V.ty) (a':V.ty) l : V.ty =
      match a, a' with
      | Some b, Some b' when b == b' -> a
      (* The type of an eliminator which is not applied is the one of the equation. *)
      | _ when l = [] -> a
      | Some b, Some b' ->
        if solve then (unify ~solve k sc universe (Lazy.force b) (Lazy.force b'); a)
        else
          let s = Unification.save () in
          (try unify ~solve k sc universe (Lazy.force b) (Lazy.force b'); a with Unification -> Unification.restore s; None)
      | _ -> if solve then raise Unification else None
    in
    match t, u with
    | V.IndType_ind (i, t, ty, l), V.IndType_ind (i', t', ty', l') ->
      if i <> i' || List.length l <> List.length l' then raise Unification;
      let ty = common_type ty ty' l in
      List.iter2 (fun a (t, t') -> unify ~solve k sc a t t') (branches i ty) (List.combine t t');
      spine ~solve k sc ty l l'
    | Pair_ind (t, ty, l), Pair_ind (t', ty', l')
    | Tens_ind (t, ty, l), Tens_ind (t', ty', l') ->
      if List.length l <> List.length l' then raise Unification;
      let ty = common_type ty ty' l in
      let sc', a = binder2 k sc ty in
      unify ~solve (k+2) sc' a (V.capp2 t (V.var k) (V.var (k+1))) (V.capp2 t' (V.var k) (V.var (k+1)));
      spine ~solve k sc ty l l'
    | Flat_ind (t, ty, l), Flat_ind (t', ty', l') ->
      if List.length l <> List.length l' then raise Unification;
      let ty = common_type ty ty' l in
      let x = V.var k in
      let flat = function V.Pi (_, _, a, b) | Arr (_, a, b) -> (match V.force a with Flat a -> a, V.capp b (Flatten x) | _ -> raise Unification) | _ -> raise Unification in
      let sc' = Scope.add_crisp k (component ty (fun a -> fst @@ flat a)) sc in
      unify ~solve (k+1) sc' (component ty (fun a -> snd @@ flat a)) (V.capp t x) (V.capp t' x);
      spine ~solve k sc ty l l'
    | J (r, ty, l), J (r', ty', l') ->
      if List.length l <> List.length l' then raise Unification;
      let ty = common_type ty ty' l in
      let pi a = match V.force a with V.Pi (_, _, a, b) -> a, b | _ -> raise Unification in
      let a =
        component ty (fun a ->
            let _, b = pi a in
            (* The other endpoint does not depend on y. *)
            let e, _ = pi (V.capp b (V.var k)) in
            let x = match V.force e with Eq (_, x, _) -> x | _ -> raise Unification in
            let _, c = pi (V.capp b x) in
            V.capp c (Refl x))
      in
      unify ~solve k sc a r r';
      spine ~solve k sc ty l l'
    | _ -> raise Unification
  and unify_structural ~solve k sc ty t u =
    let defer ?wait () = Unification.defer ?wait pos k sc ty t u in
    (* Values which are not functions: eta-expansion fails for those (they can occur when unifying ill-typed values, e.g. arguments of a definition after a previous argument failed to unify). *)
    let not_function : V.t -> bool = function
      | Type _ | IndType _ | IndTerm _ | Pi _ | Sigma _ | Pair _ | Arr _ | Tens _ | TensPair _ | Flat _ | Flatten _ | Eq _ | Refl _ | RecordType _ | Record _ | I | I0 | I1 | Iv _ | Iw _ -> true
      | _ -> false
    in
    (* Metavariable which has to be solved in order to know the type, if any. *)
    let blocked_type () =
      match view ty with
      | Some (V.Meta (m, _)) -> Some m
      | Some a -> Unification.blocking a
      | None -> None
    in
    let types k sc a a' = unify ~solve k sc universe a a' in
    let ty_of a : V.ty = Some (Lazy.from_val a) in
    let unify = unify ~solve in
    let spine = spine ~solve in
    match t, u with
    | t, u when solve && V.is_applied_eliminator t && V.is_applied_eliminator u ->
      (
        try unify_structural ~solve:false k sc ty t u
        with Unification ->
          (* The eliminator might compute once the metavariable is solved: postpone. *)
          if Unification.blocked t || Unification.blocked u then defer ()
          else eliminators ~solve k sc t u
      )
    | Type l, Type l' ->
      if l <> l' then raise Unification
    | IndType (i, l), IndType (i', l') ->
      if i <> i' || List.length l <> List.length l' then raise Unification;
      List.iter2 (types k sc) l l'
    | IndTerm (`Cons, [x; l]), IndTerm (`Cons, [x'; l']) ->
      unify k sc (component ty (function V.IndType (`List, [a]) -> a | _ -> raise Unification)) x x';
      unify k sc ty l l'
    | IndTerm (t, l), IndTerm (t', l') ->
      if t <> t' || List.length l <> List.length l' then raise Unification;
      List.iter2 (unify k sc ty) l l'
    | IndType_ind _, IndType_ind _ | Pair_ind _, Pair_ind _ | Tens_ind _, Tens_ind _ | Flat_ind _, Flat_ind _ | J _, J _ ->
      eliminators ~solve k sc t u
    | Pi (i, s, a, b), Pi (i', s', a', b') ->
      if i <> i' then raise Unification;
      if s <> s' then raise Unification;
      types k sc a a';
      types (k+1) (Scope.add_binder s k (ty_of a) sc) (V.capp b (V.var k)) (V.capp b' (V.var k))
    (* The kind of variable which is abstracted is not known yet. *)
    | Abs _, _ | _, Abs _ when solve && blocked_type () <> None -> defer ?wait:(blocked_type ()) ()
    | Abs t, Abs t' ->
      let sc, a = binder k sc ty in
      unify (k+1) sc a (V.capp t (V.var k)) (V.capp t' (V.var k))
    (* eta-expansion *)
    | (Abs _ as t), u
    | t, (Abs _ as u) ->
      if not_function t || not_function u then raise Unification;
      let x = V.var k in
      let sc, a = binder k sc ty in
      unify (k+1) sc a (V.app t x) (V.app u x)
    | Meta (m, s), Meta (m', s') when m.id = m'.id ->
      spine k sc None s s'
    | Sigma (a, b), Sigma (a', b') ->
      types k sc a a';
      types (k+1) (Scope.add k (ty_of a) sc) (V.capp b (V.var k)) (V.capp b' (V.var k))
    | Tens (a, b), Tens (a', b') ->
      types k sc a a';
      types k sc b b'
    | Pair (t, u), Pair (t', u') ->
      unify k sc (component ty (function V.Sigma (a, _) -> a | _ -> raise Unification)) t t';
      unify k sc (component ty (function V.Sigma (_, b) -> V.capp b t | _ -> raise Unification)) u u'
    | TensPair (t, u), TensPair (t', u') ->
      unify k sc (component ty (function V.Tens (a, _) -> a | _ -> raise Unification)) t t';
      unify k sc (component ty (function V.Tens (_, b) -> b | _ -> raise Unification)) u u'
    | Eq (a, t, u), Eq (a', t', u') ->
      types k sc a a';
      unify k sc (ty_of a) t t';
      unify k sc (ty_of a) u u'
    | Arr (s, a, b), Arr (s', a', b') ->
      if s <> s' then raise Unification;
      types k sc a a';
      types (k+1) (Scope.add ~relation:(Tensor s) k (ty_of a) sc) (V.capp b (V.var k)) (V.capp b' (V.var k))
    | Flat a, Flat a' -> types k sc a a'
    | Flatten t, Flatten t' -> unify k sc (component ty (function V.Flat a -> a | _ -> raise Unification)) t t'
    | Refl t, Refl t' ->
      unify k sc (component ty (function V.Eq (a, _, _) -> a | _ -> raise Unification)) t t'
    | Opaque (o, l), Opaque (o', l') ->
      if o <> o' then raise Unification;
      let ty = match o with `Postulate (_, n) | `Abstract (_, n) -> delay (fun () -> V.Opaque.ty n) in
      spine k sc ty l l'
    | Var (x, l), Var (x', l') ->
      if x <> x' then raise Unification;
      spine k sc (Option.bind (Scope.find x sc) (fun b -> b.ty)) l l'
    | Hole (pos, l), Hole (pos', l') ->
      if pos <> pos' then raise Unification;
      spine k sc None l l'
    | I, I | I0, I0 | I1, I1 -> ()
    | (Iv _ | Iw _), _ | _, (Iv _ | Iw _) when interval_le k sc t u && interval_le k sc u t -> ()
    (* The two are not equal yet, but might be if we solve metavariables. *)
    | Iv (i, j), Iv (i', j')
    | Iw (i, j), Iw (i', j') ->
      unify k sc (ty_of V.I) i i';
      unify k sc (ty_of V.I) j j'
    | Meta _, _ | _, Meta _ when not solve -> raise Unification
    | Meta _, Meta _ -> defer ()
    (* The spine is not a pattern because of a metavariable, which might be solved later on (e.g. ?A ?x against A x, with ?A and ?x determined by the expected type): postpone. *)
    | Meta (_, l), _ | _, Meta (_, l) when Unification.flex_spine l -> defer ()
    | Meta (m, l), t | t, Meta (m, l) -> (try solve_meta k sc m l t with Blocked wait -> defer ~wait ())
    (* eta-expansion (needs to be after meta-variables, otherwise the spine might contain a pair and not be a pattern *)
    (* only for unapplied eliminators: an applied one is stuck (neutral) and applying it to a pair would only grow its spine, looping forever *)
    | (Pair_ind (_, _, []) as t), u
    | t, (Pair_ind (_, _, []) as u) ->
      if not_function t || not_function u then raise Unification;
      let p = V.Pair (V.var k, V.var (k+1)) in
      let sc, a = binder2 k sc ty in
      unify (k+2) sc a (V.app t p) (V.app u p)
    (* The η-rule for functions out of a tensor is not vanilla (it fails in the intended homotopical models). *)
    | (Tens_ind (_, _, []) as t), u
    | t, (Tens_ind (_, _, []) as u) when !Common.unsafe_eta ->
      if not_function t || not_function u then raise Unification;
      let p = V.TensPair (V.var k, V.var (k+1)) in
      let sc, a = binder2 k sc ty in
      unify (k+2) sc a (V.app t p) (V.app u p)
    (* The eliminator might compute once the metavariable is solved: postpone. *)
    | t, u when solve && (Unification.blocked t || Unification.blocked u) -> defer ()
    | t, u ->
      if !Common.show_debug then debug "CLASH %s VS %s \n%!" (V.to_string k t) (V.to_string k u);
      raise Unification
  (* Whether [t] is below [u] in the free distributive lattice on atoms (values which are not lattice operations), which are compared up to conversion. *)
  and interval_le k sc t u =
    let equal a b = try unify ~solve:false k sc (Some (Lazy.from_val V.I)) a b; true with Unification -> false in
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
  unify k sc ty t u;
  while Unification.has_solvable () do
    let { k; scope; ty; t; u; _ } : Unification.t = Unification.pop () in
    unify k scope ty t u
  done

(** Solve the deferred unification problems and make sure that there are none left. *)
let finalize_unify () =
  while Unification.has_solvable () do
    let { pos; k; scope; ty; t; u; _ } : Unification.t = Unification.pop () in
    unify ~pos k scope ty t u
  done;
  if not @@ Unification.is_empty () then
    let pb =
      List.rev (Unification.deferred ())
      |> List.map (fun ({ pos; k; t; u; _ } : Unification.t) -> Printf.sprintf "- %s: %s vs %s" (Pos.opt_to_string pos) (V.to_string k t) (V.to_string k u))
      |> String.concat "\n"
    in
    failwith @@ Printf.sprintf "%d unsolved unification problems:\n%s" (List.length (Unification.deferred ())) pb

let unify_base = unify

let unify k env ctx t a b =
  try unify ~pos:(T.Position.find_opt t) k (Context.scope env ctx) universe a b
  with Unification -> error ~t "term has type %s but %s expected" (string_of_value k env a) (string_of_value k env b)

(** Metavariables created during elaboration, most recent first, along with a function checking the universe levels of their solution (which raises [Unification] when those are too large): those should all be solved in the end. When an elaboration is discarded (some terms are elaborated twice), this should be set back to its previous value, because the metavariables of the discarded elaboration might never be solved. *)
let metas = ref ([] : (V.meta * (value -> unit)) list)

(** Make sure that all the registered metavariables are solved, as well as those occurring in the given terms, and that the universes of their solutions are not too large (see test/fail/meta-universe*.batt). *)
let check_metas terms =
  let visited = Hashtbl.create 100 in
  let unsolved = ref [] in
  (* We have to look into solutions, because they might contain metavariables which are not registered: those created by pruning, or those of a discarded elaboration (whose type is used afterward). [pos] is the position of the registered metavariable. *)
  let rec check pos (m:V.meta) =
    if not (Hashtbl.mem visited m.id) then
      (
        Hashtbl.add visited m.id ();
        let pos = if m.pos <> None then m.pos else pos in
        match m.value with
        | Some v -> check_term pos (V.readback 0 v)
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
  (* The levels can only be computed when everything is solved. We do not have to consider the metavariables which are not registered: those created by pruning are part of the solutions of other ones, and those of discarded elaborations do not occur in terms. *)
  List.iter
    (fun ((m:V.meta), check_level) ->
       let v = Option.get m.value in
       try check_level v
       with Unification -> failwith @@ Printf.sprintf "%s: the universe of %s is too large or cannot be determined" (Pos.opt_to_string m.pos) (V.to_string 0 v)
    ) metas

(** Make sure that there are no unification problems or unsolved metavariables left, neither registered nor in the given terms. This is called for each declaration before creating the corresponding constant, so that constants never contain unsolved metavariables: otherwise, those could be solved with the constant itself, from which we could prove ⊥ (see test/fail/meta-scope*.batt). *)
let finalize terms =
  finalize_unify ();
  check_metas terms;
  metas := []

(** Generate a fresh metavariable in the context [ctx]: it may only depend on the variables available
    in this context (e.g. only on crisp variables in a crisp context, such as the one of an implicit
    crisp argument {A ∷ U}, see test/fail/crisp-implicit.batt). By default, it is a type in an unknown universe. *)
let fresh_meta ~ctx ?pos ?(ty=V.Type Level.unknown) env =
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
  let m = V.Meta.fresh ?pos ty in
  (* The level only has to be larger than the one of all the variables in env, which are at most as many as its entries. *)
  let scope = Context.scope env ctx in
  let values = List.map (V.eval env) vars in
  Arguments.register m scope (List.map (fun v -> match V.force v with V.Var (x, []) -> x | _ -> assert false) values);
  let check_level v = check_level (List.length env) scope ty (V.apps v values) in
  metas := (m, check_level) :: !metas;
  T.apps (T.Meta (`Generated m.id)) vars

(** Annotate an elaborated eliminator of level [k] with its type, which is a value: we have to convert its variables to indices in [env]. *)
let annotate k env (t:term) a : term =
  match t with
  | IndType_ind _ | Pair_ind _ | Tens_ind _ | Flat_ind _ | J _ ->
    let index = Array.make k (-1) in
    let rec fill n i = function
      | (_, V.Var (x, []))::env when index.(x) < 0 -> index.(x) <- i; if n > 1 then fill (n-1) (i+1) env
      | _::env -> fill n (i+1) env
      | [] -> ()
    in
    if k > 0 then fill k 0 env;
    Ann (t, V.reify (fun k' x -> if x >= k then k' - x - 1 else index.(x) + k' - k) k a)
  | t -> t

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
        let type0 = V.Type Level.zero in
        (* add "Type" type1 type0; *)
        (* add "U" type1 type0; *)
        add "TYPE" (V.Type (Level.of_int 2)) (V.Type (Level.of_int 1));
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
        add "list" (V.eval [] @@ Pi (Explicit, Normal, "_", Type Level.zero, Type Level.zero)) (V.eval [] @@ Abs (Explicit, "A", list (Var "A")));
        add "cons"
          (V.eval [] @@ Pi (Implicit, Normal, "A", Type Level.zero, Pi (Explicit, Normal, "_", Var "A", Pi (Explicit, Normal, "_", list (Var "A"), list (Var "A")))))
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

(** Crispness of the induction hypothesis when eliminating an argument of crispness [c] in context [ctx]. Even when the argument is crisp, the hypothesis is the result of the elimination, which might depend on the non-crisp variables of the context, so that it is only crisp when there are none (otherwise, we could show that every type is discrete, see test/fail/crisp-nat-hypothesis.batt). *)
let ih_crispness (c:V.crispness) ctx : V.crispness =
  if c = Crisp && Context.bunch ctx = Bunch.Empty then Crisp else Normal

(** Check that term has given type and elaborate it. Here, [k] is the current level (the number of bound variables, which is the length of [env] minus the number of definitions), values use de Bruijn levels and the elaborated terms use de Bruijn indices in [env]. *)
let rec check k env ctx (t:term) (a:value) : term =
  if !Common.show_debug then debug "CHECK %s : %s\n%!" (string_of_term env t) (string_of_value k env a);
  (* let cenv, benv = ctx in *)
  (* Printf.printf "      %s\n%!" (Context.to_string k ctx); *)
  let t0 = t in
  let pos = T.Position.find_opt t in
  (* The elaborated term inherits the position of the original one. *)
  T.Position.transfer t0 @@
  annotate k env (match t, V.force a with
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
      Context.ext_pair ctx ~side env x a1 y (V.capp a2 x') Cartesian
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
            Context.ext_pair ctx env x a1 y a2 (Tensor Right)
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
      Context.ext_pair ctx ~side env x a1 y a2 (Tensor Right)
    in
    let t = check k env ctx t (V.capp b (TensPair (x', y'))) in
    Tens_ind (x, y, t)
  | IndType_ind (`Empty, []), Pi (Explicit, _, a, _)
  | IndType_ind (`Empty, []), Arr (_, a, _) ->
    unify k env ctx t a (IndType (`Empty, []));
    IndType_ind (`Empty, [])
  | IndType_ind (`Unit, [t]), Pi (Explicit, _, a, b) ->
    unify k env ctx t a (IndType (`Unit, []));
    let t = check k env ctx t (V.capp b (IndTerm (`Unit, []))) in
    IndType_ind (`Unit, [t])
  | IndType_ind (`Unit, [t]), Arr (_, a, b) ->
    unify k env ctx t a (IndType (`Unit, []));
    let t = check k env ctx t (V.capp b (IndTerm (`Unit, []))) in
    IndType_ind (`Unit, [t])    
  | IndType_ind (`Bool, [tf;tt]), Pi (Explicit, _, a, b) ->
    unify k env ctx t a (IndType (`Bool, []));
    let tf = check k env ctx tf (V.capp b (IndTerm (`Bool false, []))) in
    let tt = check k env ctx tt (V.capp b (IndTerm (`Bool true, []))) in
    IndType_ind (`Bool, [tf;tt])
  | IndType_ind (`Bool, [tf;tt]), Arr (_, a, b) ->
    unify k env ctx t a (IndType (`Bool, []));
    let tf = check k env ctx tf (V.capp b (IndTerm (`Bool false, []))) in
    let tt = check k env ctx tt (V.capp b (IndTerm (`Bool true, []))) in
    IndType_ind (`Bool, [tf;tt])
  | IndType_ind (`Nat, [tz;ts]), Pi (Explicit, c, a, b) ->
    unify k env ctx t a (IndType (`Nat, []));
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
        unify k env ctx t a (IndType (`List, [ea]));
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
        let sc = Context.scope env ctx in
        let ty = Some (Lazy.from_val a) in
        unify_base ~pos k sc ty t u;
        unify_base ~pos k sc ty t u'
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
        let sc = Scope.add k (Some (Lazy.from_val a)) @@ Context.scope env ctx in
        unify_base ~pos k' sc universe a a';
        (* Make sure that x does not depend on y, by unifying it with a metavariable applied to the other variables only (otherwise, we could prove axiom K, see test/fail/path-induction-loop.batt). *)
        let m = V.Meta.fresh a in
        Arguments.register m (Context.scope env ctx) (List.init k Fun.id);
        let x0 = V.Meta (m, List.init k (fun i -> V.var (k-1-i))) in
        (try unify_base ~pos k' sc (Some (Lazy.from_val a)) x0 x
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
    let t, level = check_type k env ctx t in
    if not (Level.leq level m) then error ~t:t0 "universe level %s but at most %s expected" (Level.to_string level) (Level.to_string m);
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
      | Type n, Type m when Level.leq n m -> t  (* cumulativity *)
      | Pi (Implicit, _, _, _), (Pi (Explicit, _, _, _) | Arr _) ->
        let pos = T.Position.find_opt t in
        (* The elaboration of t is discarded. *)
        metas := previous_metas;
        check k env ctx (T.mk ?pos (T.app ~icit:Implicit t0 (Meta (`Fresh pos)))) a
      | _ ->
        try unify k env ctx t0 a' a; t
        with Unification -> error ~t:t0 "%s has type %s but %s expected" (string_of_term env t) (string_of_value k env a') (string_of_value k env a)
    )) a

(** Check that a term is a type; returns the elaborated term and its universe level. *)
and check_type k env ctx a : term * Level.t =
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
  | _ -> unify k env ctx a b (Type Level.zero); a, Level.zero
(* error ~t:a "%s has type %s by type expected" (T.to_string a) (V.to_string k b) *)

(** Infer the type of a term. *)
and infer k env ctx (t:term) : term * value =
  if !Common.show_debug then debug "INFER %s\n%!" (string_of_term env t);
  (* Printf.printf "ctx: %s\n%!" (Context.to_string k ctx); *)
  let t0 = t in
  (* let cenv, benv = ctx in *)
  let (t : term), (a : value) =
  match t with
  | Type n -> Type n, Type (Level.succ n)
  | IndType (`List, [a]) ->
    let a, l = check_type k env ctx a in
    IndType (`List, [a]), Type l
  | IndType (ind, []) -> IndType (ind, []), Type Level.zero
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
  | Pi (i, Crisp, x, a, b) ->
    let a, la = check_type k env (Context.crisp ctx) a in
    let xv = V.var k in
    let k = k+1 in
    let av = V.eval env a in
    let env = (x,xv)::env in
    let ctx = Context.ext_crisp ctx env x av in
    let b, lb = check_type k env ctx b in
    Pi (i, Crisp, x, a, b), Type (Level.max la lb)
  | Pi (i, Normal, x, a, b) ->
    let a, la = check_type k env ctx a in
    let xv = V.var k in
    let k = k+1 in
    let av = V.eval env a in
    let env = (x,xv)::env in
    let ctx = Context.ext ctx env x av in
    let b, lb = check_type k env ctx b in
    Pi (i, Normal, x, a, b), Type (Level.max la lb)
  | Sigma (x, a, b) ->
    let a, la = check_type k env ctx a in
    let xv = V.var k in
    let k = k+1 in
    let av = V.eval env a in
    let env = (x,xv)::env in
    let ctx = Context.ext ctx env x av in
    let b, lb = check_type k env ctx b in
    Sigma (x, a, b), Type (Level.max la lb)
  | Tens (a, b) ->
    let a, la = check_type k env (Context.crisp ctx) a in
    let b, lb = check_type k env (Context.crisp ctx) b in
    Tens (a, b), Type (Level.max la lb)
  | Arr (s, x, a, b) ->
    let a, la = check_type k env (Context.crisp ctx) a in
    let av = V.eval env a in
    let xv = V.var k in
    let k = k+1 in
    let env = (x,xv)::env in
    let ctx = if !Common.crisp_arr_target then Context.crisp ctx else ctx in
    let ctx = Context.ext_tens ctx s env x av in
    let b, lb = check_type k env ctx b in
    Arr (s, x, a, b), Type (Level.max la lb)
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
      try level k (Context.scope env ctx) av
      with Unification ->
        (* The level is not known yet: we suppose that the type is in U, which is checked by [finalize]. *)
        unify k env ctx t0 (V.eval env @@ fresh_meta ~ctx ?pos:(T.Position.find_opt t0) ~ty:(V.Type Level.zero) env) av;
        Level.zero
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
  | I -> I, Type Level.zero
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
      let c = if Context.bunch !ctx = Bunch.Empty then T.Crisp else T.crispness_of_qualifiers q in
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
            T.Global (x, g.id)
      in
      tm := (x,t) :: !tm;
      env := (x, V.eval !env t) :: !env;
      ctx := Context.ext ~crispness:c !ctx !env x a;
      (* Private declarations are kept in the record (later fields might refer to them) but not in its type, so that they cannot be accessed. *)
      (* Shadowed fields are removed from the type: they cannot be accessed anyway, and otherwise modules re-exporting opened modules accumulate them (and [open] declares each of them again). *)
      (* This also applies when the new declaration is private: the value of the field is the last one, which might not have the type of the shadowed one (see test/fail/record-private-shadow.batt). *)
      ty := List.filter (fun (y,_,_) -> y <> x) !ty;
      if not (List.mem T.Private q) then ty := (x,q,a) :: !ty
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
