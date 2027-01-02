type inductive_type = Term.inductive_type
[@@deriving show]
type inductive_term = Term.inductive_term
[@@deriving show]
type icit = Term.icit
[@@deriving show]
type crispness = Term.crispness
[@@deriving show]
type side = Term.side
[@@deriving show]
type term = Term.t
type var = string
[@@deriving show]
type level = int
[@@deriving show]

(** A value. *)
type t =
  (* The optional value in eliminators ([IndType_ind], [Pair_ind], [Tens_ind], [Flat_ind] and [J]) is their type, before being applied to the spine. It is only used to check the solutions of metavariables, and is in particular ignored by conversion. It is not known when it uses variables which are not available, see [rename] in lang.ml. *)
  | Type of Level.t
  | IndType of inductive_type * t list
  | IndTerm of inductive_term * t list
  | IndType_ind of inductive_type * t list * t option * spine
  | Pi of icit * crispness * t * closure
  | Abs of closure
  | Sigma of t * closure
  | Pair of t * t
  | Pair_ind of closure2 * t option * spine
  | Arr of side * t * closure
  | Tens of t * t
  | TensPair of t * t
  | Tens_ind of closure2 * t option * spine
  | Flat of t
  | Flatten of t
  | Flat_ind of closure * t option * spine
  | Eq of t * t * t
  | Refl of t
  | J of t * t option * spine
  | Meta of meta * spine
  | Var of level * spine (** a variable given by its de Bruijn level (0 is the outermost variable) *)
  | Hole of (Pos.t [@opaque]) * spine
  | Opaque of Term.abstract * spine
  | Def of (global [@opaque]) * spine * (t Lazy.t [@opaque]) (** a global definition applied to a spine, along with its unfolding (computed on demand) *)
  | RecordType of (string * Term.qualifier list * t) list
  | Record of (string * t) list
  | RecordField of string * spine
  | I | I0 | I1 | Iv of t * t | Iw of t * t
[@@deriving show]

(** A global definition. *)
and global =
  {
    id : int; (** unique identifier *)
    name : string; (** name, only used for printing *)
    ty : t Lazy.t; (** type of the definition *)
    value : t Lazy.t; (** value of the definition *)
    inline : bool; (** whether the definition is always unfolded (used for builtins) *)
    origin : origin; (** where the definition was created *)
  }

(** The origin of a global definition or an opaque constant: the module where it was created along with its index among the ones of the module. Contrarily to identifiers, it does not depend on the session, which is used for separate compilation. *)
and origin = string * int

(** A closure. *)
and closure = var * (term[@opaque]) * (environment[@opaque])

(** A binary closure. *)
and closure2 = var * var * (term[@opaque]) * (environment[@opaque])

(** An environment: the most recent entry comes first, so that it is indexed by de Bruijn indices (see [Var'] in [eval]). *)
and environment = (var * t) list

(** A metavariable. *)
and meta =
  {
    id : int;
    pos : Pos.t option [@opaque];
    mutable value : t option;
    mutable ty : t; (** type, in the context where the metavariable was created (it is only modified when its universe becomes known) *)
  }

(** A list of arguments: first in the list, last to be applied. *)
and spine = t list

(** Metavariables. *)
module Meta = struct
  type t = meta

  (* Backward compatibility. *)
  module Dynarray = struct
    (* The array is doubled when full, so that adding is constant time amortized. *)
    type 'a t = { mutable data : 'a array; mutable length : int }
    let create () : 'a t = { data = [||]; length = 0 }
    let length (a : 'a t) = a.length
    let to_list (a : 'a t) = List.init a.length (Array.get a.data)
    let add_last (a : 'a t) x =
      if a.length = Array.length a.data then
        a.data <- Array.init (max 16 (2 * a.length)) (fun i -> if i < a.length then a.data.(i) else x);
      a.data.(a.length) <- x;
      a.length <- a.length + 1
    let get (a : 'a t) i = assert (i < a.length); Array.get a.data i
  end

  let variables = Dynarray.create ()

  let to_string (m:t) = "?" ^ string_of_int m.id

  (** Generate a fresh metavariable. *)
  let fresh ?pos ty =
    let m : t = { id = Dynarray.length variables; pos; value = None; ty } in
    Dynarray.add_last variables m;
    m

  (** Get metavariable with given id. *)
  let get id =
    Dynarray.get variables id
end

(** Origins. *)
module Origin = struct
  type t = origin

  (** Module currently being checked (the empty string for builtins and files given on the command line). *)
  let current = ref ""

  (** Number of global definitions and opaque constants created so far in each module. *)
  let counters : ([`Global | `Opaque] * string, int) Hashtbl.t = Hashtbl.create 100

  (** Origin for a new global definition or opaque constant in the current module. *)
  let fresh kind : t =
    let m = !current in
    let n = Option.value ~default:0 @@ Hashtbl.find_opt counters (kind, m) in
    Hashtbl.replace counters (kind, m) (n+1);
    m, n

  (** Start numbering again the global definitions and opaque constants of a module (the ones created before are thus shadowed). *)
  let reset m =
    Hashtbl.remove counters (`Global, m);
    Hashtbl.remove counters (`Opaque, m)

  (** Number of global definitions or opaque constants created so far in a module. *)
  let count kind m =
    Option.value ~default:0 @@ Hashtbl.find_opt counters (kind, m)
end

(** Global definitions. *)
module Global = struct
  type t = global

  let definitions = Meta.Dynarray.create ()

  (** Identifiers of global definitions given by their origin. *)
  let origins : (origin, int) Hashtbl.t = Hashtbl.create 100

  (** Register a new global definition. *)
  let fresh ?(inline=false) name ty value =
    let origin = Origin.fresh `Global in
    let g = { id = Meta.Dynarray.length definitions; name; ty; value; inline; origin } in
    Meta.Dynarray.add_last definitions g;
    Hashtbl.add origins origin g.id;
    g

  (** Get global definition with given id. *)
  let get id =
    Meta.Dynarray.get definitions id

  (** Get the identifier of the global definition with given origin. *)
  let of_origin o =
    Hashtbl.find origins o
end

(** Opaque constants (postulates and abstract definitions). *)
module Opaque = struct
  (** Origins of the opaque constants, indexed by their identifier. *)
  let origin = Meta.Dynarray.create ()

  (** Types of the opaque constants. *)
  let types = Meta.Dynarray.create ()

  (** Identifiers of opaque constants given by their origin. *)
  let origins : (origin, int) Hashtbl.t = Hashtbl.create 100

  (** Identifier for a new opaque constant of given type. *)
  let fresh (ty : t Lazy.t) =
    let o = Origin.fresh `Opaque in
    let n = Meta.Dynarray.length origin in
    Meta.Dynarray.add_last origin o;
    Meta.Dynarray.add_last types ty;
    Hashtbl.add origins o n;
    n

  (** Get the origin of the opaque constant with given identifier. *)
  let origin n = Meta.Dynarray.get origin n

  (** Get the type of the opaque constant with given identifier. *)
  let ty n = Lazy.force @@ Meta.Dynarray.get types n

  (** Get the identifier of the opaque constant with given origin. *)
  let of_origin o =
    Hashtbl.find origins o
end

(** Evaluate a term to a value. *)
let rec eval (env:environment) : Term.t -> t = function
  | Type n -> Type n
  | IndType (a, l) -> IndType (a, List.map (eval env) l)
  | IndTerm (t,l) -> IndTerm (t, List.map (eval env) l)
  | IndType_ind (ind, args) -> IndType_ind (ind, List.map (eval env) args, None, [])
  | Pi (i, c, x, a, b) -> Pi (i, c, eval env a, (x, b, env))
  | Abs (_, x, t) -> Abs (x, t, env)
  | App (t, _, u) -> app (eval env t) (eval env u)
  | Sigma (x, a, t) -> Sigma (eval env a, (x, t, env))
  | Pair (t, u) -> Pair (eval env t, eval env u)
  | Pair_ind (x, y, t) -> Pair_ind ((x, y, t, env), None, [])
  | Arr (s, x, a, b) -> Arr (s, eval env a, (x, b, env))
  | Tens (a, b) -> Tens (eval env a, eval env b)
  | TensPair (t, u) -> TensPair (eval env t, eval env u)
  | Tens_ind (x, y, t) -> Tens_ind ((x, y, t, env), None, [])
  | Flat t -> Flat (eval env t)
  | Flatten t -> Flatten (eval env t)
  | Flat_ind (x, t) -> Flat_ind ((x, t, env), None, [])
  | Eq (a, t, u) -> Eq (eval env a, eval env t, eval env u)
  | Refl t -> Refl (eval env t)
  | J r -> J (eval env r, None, [])
  | Cast (t, a) ->
    let a = Some (eval env a) in
    (
      match eval env t with
      | IndType_ind (i, t, _, l) -> IndType_ind (i, t, a, l)
      | Pair_ind (t, _, l) -> Pair_ind (t, a, l)
      | Tens_ind (t, _, l) -> Tens_ind (t, a, l)
      | Flat_ind (t, _, l) -> Flat_ind (t, a, l)
      | J (r, _, l) -> J (r, a, l)
      | _ -> assert false
    )
  | Var x ->
    (
      match List.assoc_opt x env with
      | Some v -> v
      | None -> failwith @@ Printf.sprintf "eval: could not find %s" x
    )
  | Var' n -> snd @@ List.nth env n (* n is a de Bruijn index *)
  | Let (_c,x,_a,t,u) ->
    eval env (Term.app (Abs(Explicit, x, u)) t)
  | Opaque (Some n) -> Opaque (n, [])
  | Opaque None -> assert false
  | Global (_, id) ->
    let g = Global.get id in
    if g.inline then Lazy.force g.value else Def (g, [], g.value)
  | Hole pos -> Hole (pos, [])
  | Meta (`Fresh _) -> assert false
  | Meta (`Generated id) -> Meta (Meta.get id, [])
  | Import _ -> assert false
  | RecordDecls _ -> assert false
  | Record (`NonRecursive, l) ->
    Record (List.map (fun (x,t) -> x, eval env t) l)
  | Record (`Recursive, l) ->
    let _, l =
      List.fold_left_map
        (fun env (x,t) ->
           let t = eval env t in
           let env = (x,t)::env in
           env, (x,t)
        ) env l
    in
    Record l
  | RecordType l ->
    let l = List.map (fun (x, c, a) -> x, c, eval env a) l in
    RecordType l
  | RecordField (t, x) ->
    app (RecordField (x, [])) (eval env t)
  | I -> I
  | I0 -> I0
  | I1 -> I1
  | Iv (i, j) -> interval_sup (eval env i) (eval env j)
  | Iw (i, j) -> interval_inf (eval env i) (eval env j)

(** Make a variable with given de Bruijn level. *)
and var k = Var (k, [])

(** Apply a value to another. *)
and app t u =
  match force_meta t with
  | Def (g, l, v) -> Def (g, u::l, lazy (app (Lazy.force v) u))
  | _ ->
    (* The argument is only forced when it has to be inspected: otherwise, definitions are kept folded. *)
    match force t with
    | Abs f -> capp f u
    | IndType_ind (ind, args, a, []) as t ->
      (
        match ind, args, force u with
        | `Unit, [t], IndTerm (`Unit, []) -> t
        | `Bool, [tf;_tt], IndTerm (`Bool false, []) -> tf
        | `Bool, [_tf;tt], IndTerm (`Bool true, []) -> tt
        | `Nat, [tz;_ts], IndTerm (`Zero, []) -> tz
        | `Nat, [_tz;ts], IndTerm (`Succ, [n]) -> apps ts [n; app t n]
        | `List, [tn;_tc], IndTerm (`Nil, []) -> tn
        | `List, [_tn;tc], IndTerm (`Cons, [x; l]) -> apps tc [x; l; app t l]
        | _ -> IndType_ind (ind, args, a, [u])
      )
    | IndType_ind (ind, t, a, l) -> IndType_ind (ind, t, a, u::l)
    | Pair_ind (t, a, []) -> (match force u with Pair (u, v) -> capp2 t u v | _ -> Pair_ind (t, a, [u]))
    | Pair_ind (t, a, l) -> Pair_ind (t, a, u::l)
    | Tens_ind (t, a, []) -> (match force u with TensPair (u, v) -> capp2 t u v | _ -> Tens_ind (t, a, [u]))
    | Tens_ind (t, a, l) -> Tens_ind (t, a, u::l)
    | Flat_ind (t, a, []) -> (match force u with Flatten u -> capp t u | _ -> Flat_ind (t, a, [u]))
    | Flat_ind (t, a, l) -> Flat_ind (t, a, u::l)
    | J (r, a, ([_] as l)) -> (match force u with Refl _ -> r | _ -> J (r, a, u::l))
    | J (r, a, l) -> J (r, a, u::l)
    | Var (x, l) -> Var (x, u::l)
    | Meta (m, l) -> Meta (m, u::l)
    | Hole (pos, l) -> Hole (pos, u::l)
    | Opaque (n, l) -> Opaque (n, u::l)
    | RecordField (x, []) as t ->
      (
        match force u with
        (* When a field occurs multiple times, the last one shadows the others. *)
        | Record l -> List.assoc x (List.rev l)
        | _ -> failwith @@ Printf.sprintf "vapp: %s vs %s" (show t) (show u)
      )
    | t -> failwith @@ Printf.sprintf "vapp: %s vs %s" (show t) (show u)

(** Apply a value to a list of values. *)
and apps t = function
  | u::uu -> apps (app t u) uu
  | [] -> t

(** Apply a value to a spine of values. *)
and app_spine t = function
  | u::uu -> app (app_spine t uu) u
  | [] -> t

(** Instantiate a closure with a value. *)
and capp ((x,t,env):closure) (v:t) =
  eval ((x,v)::env) t

and capp2 ((x,y,t,env):closure2) (u:t) (v:t) =
  eval ((y,v)::(x,u)::env) t

(** Compute the weak head normal form: solved metavariables and definitions are unfolded. *)
and force t =
  match t with
  | Meta (m, s) when m.value <> None -> force @@ app_spine (Option.get m.value) s
  | Def (_, _, v) -> force (Lazy.force v)
  | t -> Option.fold ~none:t ~some:force (unblock t)

(** Unfold solved metavariables, but not definitions. *)
and force_meta t =
  match t with
  | Meta (m, s) when m.value <> None -> force_meta @@ app_spine (Option.get m.value) s
  | t -> Option.fold ~none:t ~some:force_meta (unblock t)

(** Recompute an eliminator whose main argument is a metavariable which has been solved (e.g. [fst (?A x)] once [?A] is solved). *)
and unblock t =
  let elim e l n =
    let l = List.rev l in
    match List.nth_opt l n with
    | Some (Meta (m, _) as u) when m.value <> None -> Some (apps e (List.mapi (fun i v -> if i = n then force_meta u else v) l))
    | _ -> None
  in
  match t with
  | Pair_ind (c, a, l) -> elim (Pair_ind (c, a, [])) l 0
  | Tens_ind (c, a, l) -> elim (Tens_ind (c, a, [])) l 0
  | Flat_ind (c, a, l) -> elim (Flat_ind (c, a, [])) l 0
  | IndType_ind (i, t, a, l) -> elim (IndType_ind (i, t, a, [])) l 0
  | J (r, a, l) -> elim (J (r, a, [])) l 1
  | _ -> None

(** Join and meet of interval values. Only the laws for the constants are applied here, the other ones being handled during conversion (see [interval_le] in lang.ml). *)
and interval_sup i j =
  match force i, force j with
  | I0, _ -> j
  | _, I0 -> i
  | I1, _ | _, I1 -> I1
  | _ -> Iv (i, j)

and interval_inf i j =
  match force i, force j with
  | I1, _ -> j
  | _, I1 -> i
  | I0, _ | _, I0 -> I0
  | _ -> Iw (i, j)

(** Read back a value as a term, [k] being the current level: value variables are levels, whereas term variables are de Bruijn indices. The index of the variable of level [i], at level [k], is given by [index k i]: by default, we suppose that the environment of the resulting term consists of the variables at levels [k-1], ..., [0] (see [readback_in] in lang.ml for other ones). *)
let rec readback ?(index=fun k i -> k - i - 1) k v : Term.t =
  let readback = readback ~index in
  (* Binders keep the name of the original variable (Term.to_string takes care of avoiding clashes). *)
  let spine l t = Term.app_spine t (List.map (readback k) l) in
  let elim a l t = spine l (match a with Some a -> Term.Cast (t, readback k a) | None -> t) in
  match force_meta v with
  | Def (g, l, _) -> spine l @@ Global (g.name, g.id)
  | Type n -> Type n
  | IndType (ind, l) -> IndType (ind, List.map (readback k) l)
  | IndType_ind (ind, args, a, l) -> elim a l @@ IndType_ind (ind, List.map (readback k) args)
  | IndTerm (t, l) -> IndTerm (t, List.map (readback k) l)
  | Pi (i, c, a, ((x,_,_) as b)) -> Pi (i, c, x, readback k a, readback (k+1) (capp b (var k)))
  | Abs ((x,_,_) as f) -> Abs (Explicit, x, readback (k+1) (capp f (var k)))
  | Sigma (a, ((x,_,_) as b)) -> Sigma (x, readback k a, readback (k+1) (capp b (var k)))
  | Pair (t, u) -> Pair (readback k t, readback k u)
  | Pair_ind ((x,y,_,_) as t, a, l) -> elim a l @@ Pair_ind (x, y, readback (k+2) @@ capp2 t (var k) (var (k+1)))
  | Arr (s, a, ((x,_,_) as b)) -> Arr (s, x, readback k a, readback (k+1) (capp b (var k)))
  | Tens (a, b) -> Tens (readback k a, readback k b)
  | TensPair (t, u) -> TensPair (readback k t, readback k u)
  | Tens_ind ((x,y,_,_) as t, a, l) -> elim a l @@ Tens_ind (x, y, readback (k+2) @@ capp2 t (var k) (var (k+1)))
  | Flat a -> Flat (readback k a)
  | Flatten t -> Flatten (readback k t)
  | Flat_ind ((x,_,_) as t, a, l) -> elim a l @@ Flat_ind (x, readback (k+1) (capp t (var k)))
  | Eq (a, t, u) -> Eq (readback k a, readback k t, readback k u)
  | Refl t -> Refl (readback k t)
  | J (r, a, l) -> elim a l @@ J (readback k r)
  | Meta (m, l) -> spine l @@ Meta (`Generated m.id)
  | Var (i, l) -> spine l @@ Var' (index k i)
  | Opaque (n, l) -> spine l @@ Opaque (Some n)
  | Hole (pos, l) -> spine l @@ Hole pos
  | RecordType l -> RecordType (List.map (fun (x, c, a) -> x, c, readback k a) l)
  | Record l -> Record (`NonRecursive, List.map (fun (x, t) -> x, readback k t) l)
  | RecordField (x, l) ->
    assert (l <> []);
    let t, l =
      let l = List.rev l in
      List.hd l, List.rev @@ List.tl l
    in
    spine l @@ RecordField (readback k t, x)
  | I -> I
  | I0 -> I0
  | I1 -> I1
  | Iv (i, j) -> Iv (readback k i, readback k j)
  | Iw (i, j) -> Iw (readback k i, readback k j)

(** String representation of a value at level [k]: [vars] are the names of the variables at levels [k-1], ..., [0]. *)
let to_string ?vars k v = Term.to_string ?vars @@ readback k v

(** Whether a value (in weak head normal form) is an eliminator applied to at least one argument. The type of such a value does not determine the motive of the eliminator, contrarily to the one of an unapplied eliminator. Note that this includes [J] applied to the endpoint only, even though it still expects a path: its motive is only determined at this endpoint (see test/fail/meta-ill-typed-path.batt). *)
let is_applied_eliminator = function
  | IndType_ind (_, _, _, l) | Pair_ind (_, _, l) | Tens_ind (_, _, l) | Flat_ind (_, _, l) | J (_, _, l) -> l <> []
  | _ -> false

(** Whether two values are the same global definition or opaque constant, or physically equal. *)
let same_head t u =
  match t, u with
  | Def (g, [], _), Def (g', [], _) -> g.id = g'.id
  | Opaque (o, []), Opaque (o', []) -> o = o'
  | _ -> t == u
