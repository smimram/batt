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
  | Type of int (** universe level *)
  | IndType of inductive_type * t list
  | IndTerm of inductive_term * t list
  | IndType_ind of inductive_type * t list * ty * spine
  | Pi of icit * crispness * t * closure
  | Abs of closure
  | Sigma of t * closure
  | Pair of t * t
  | Pair_ind of closure2 * ty * spine
  | Arr of side * t * closure
  | Tens of t * t
  | TensPair of t * t
  | Tens_ind of closure2 * ty * spine
  | Flat of t
  | Flatten of t
  | Flat_ind of closure * ty * spine
  | Eq of t * t * t
  | Refl of t
  | J of t * ty * spine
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

(** The type of an eliminator (before being applied to its spine), which is only used to infer its type and is ignored by conversion. *)
and ty = (t Lazy.t [@opaque]) option

(** A global definition. *)
and global =
  {
    id : int; (** unique identifier *)
    name : string; (** name, only used for printing *)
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
  let fresh ?pos () =
    let m : t = { id = Dynarray.length variables; pos; value = None } in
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
  type value = t

  type t = global

  let definitions = Meta.Dynarray.create ()

  (** Identifiers of global definitions given by their origin. *)
  let origins : (origin, int) Hashtbl.t = Hashtbl.create 100

  (** Register a new global definition. *)
  let fresh ?(inline=false) name value =
    let origin = Origin.fresh `Global in
    let g = { id = Meta.Dynarray.length definitions; name; value; inline; origin } in
    Meta.Dynarray.add_last definitions g;
    Hashtbl.add origins origin g.id;
    g

  (** Types of global definitions, indexed by their identifier. *)
  let types : (int, value Lazy.t) Hashtbl.t = Hashtbl.create 100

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

  (** Identifiers of opaque constants given by their origin. *)
  let origins : (origin, int) Hashtbl.t = Hashtbl.create 100

  (** Types of opaque constants, indexed by their identifier. *)
  let types : (int, t Lazy.t) Hashtbl.t = Hashtbl.create 100

  (** Identifier for a new opaque constant. *)
  let fresh () =
    let o = Origin.fresh `Opaque in
    let n = Meta.Dynarray.length origin in
    Meta.Dynarray.add_last origin o;
    Hashtbl.add origins o n;
    n

  (** Get the origin of the opaque constant with given identifier. *)
  let origin n = Meta.Dynarray.get origin n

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
  | Ann (t, a) ->
    let a = Some (lazy (eval env a)) in
    (
      match eval env t with
      | Pair_ind (t, _, l) -> Pair_ind (t, a, l)
      | Tens_ind (t, _, l) -> Tens_ind (t, a, l)
      | Flat_ind (t, _, l) -> Flat_ind (t, a, l)
      | IndType_ind (i, t, _, l) -> IndType_ind (i, t, a, l)
      | J (r, _, l) -> J (r, a, l)
      | t -> t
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
  | Iv (i, j) -> interval @@ Iv (eval env i, eval env j)
  | Iw (i, j) -> interval @@ Iw (eval env i, eval env j)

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
  | Pair_ind (c, ty, l) -> elim (Pair_ind (c, ty, [])) l 0
  | Tens_ind (c, ty, l) -> elim (Tens_ind (c, ty, [])) l 0
  | Flat_ind (c, ty, l) -> elim (Flat_ind (c, ty, [])) l 0
  | IndType_ind (i, a, ty, l) -> elim (IndType_ind (i, a, ty, [])) l 0
  | J (r, ty, l) -> elim (J (r, ty, [])) l 1
  | _ -> None

(** Put an interval value in canonical conjunctive normal form: a meet of joins
    of atoms, with atoms sorted and deduplicated in each join, and absorbed
    joins removed. *)
and interval i =
  (* Atoms are compared through their readback and not directly as values: these contain closures, whose environments depend on how the value was obtained. We do not know the current level, but any level which is greater than those of the variables is suitable (with a smaller one, such as 0, free variables could be confused with bound ones, see test/fail/interval-atoms.batt). *)
  let canonical a = reify `Erase (max_int / 2) a in
  let compare (k,_) (k',_) = compare k k' in
  let subset c c' = List.for_all (fun a -> List.exists (fun a' -> compare a a' = 0) c') c in
  let rec cnf i : (Term.t * t) list list =
    match force i with
    | I0 -> [[]]
    | I1 -> []
    | Iv (i, j) ->
      let j = cnf j in
      List.concat_map (fun c -> List.map (fun c' -> c @ c') j) (cnf i)
    | Iw (i, j) -> cnf i @ cnf j
    | a -> [[canonical a, a]]
  in
  let clauses = List.map (List.sort_uniq compare) (cnf i) in
  (* Absorption: remove joins containing another one. *)
  let clauses = List.stable_sort (fun c c' -> Int.compare (List.length c) (List.length c')) clauses in
  let clauses = List.fold_left (fun kept c -> if List.exists (fun c' -> subset c' c) kept then kept else c::kept) [] clauses in
  let clauses = List.sort (List.compare compare) clauses in
  let rec sup = function
    | [] -> I0
    | [_,i] -> i
    | (_,i)::l -> Iv (i, sup l)
  in
  let rec inf = function
    | [] -> I1
    | [i] -> i
    | i::l -> Iw (i, inf l)
  in
  inf @@ List.map sup clauses

(** Reify a value as a term, [k] being the current level: value variables are levels, whereas term variables are de Bruijn indices. *)
and readback k v : Term.t = reify `Keep k v

(** Same as [readback], but the way variables are named can be chosen:
    - [`Keep]: bound variables keep their name,
    - [`Erase]: names of bound variables are erased, so that α-convertible values are reified as the same term,
    - [`Index f]: bound variables keep their name and the index of the variable of level [i], at level [k], is [f k i],
    - [`Level f]: variables are named (as opposed to being de Bruijn indices) by applying [f] to their level. *)
and reify names k v : Term.t =
  let readback = reify names in
  (* Binders keep the name of the original variable (Term.to_string takes care of avoiding clashes). *)
  let bind x k = match names with `Keep | `Index _ -> x | `Erase -> "_" | `Level f -> f k in
  let spine l t = Term.app_spine t (List.map (readback k) l) in
  (* Eliminators are annotated by their type (which is not relevant when comparing terms). *)
  let elim ty l t = spine l (match ty, names with None, _ | _, `Erase -> t | Some a, _ -> Term.Ann (t, readback k (Lazy.force a))) in
  match force_meta v with
  | Def (g, l, _) -> spine l @@ Global (g.name, g.id)
  | Type n -> Type n
  | IndType (ind, l) -> IndType (ind, List.map (readback k) l)
  | IndType_ind (ind, args, ty, l) -> elim ty l @@ IndType_ind (ind, List.map (readback k) args)
  | IndTerm (t, l) -> IndTerm (t, List.map (readback k) l)
  | Pi (i, c, a, ((x,_,_) as b)) -> Pi (i, c, bind x k, readback k a, readback (k+1) (capp b (var k)))
  | Abs ((x,_,_) as f) -> Abs (Explicit, bind x k, readback (k+1) (capp f (var k)))
  | Sigma (a, ((x,_,_) as b)) -> Sigma (bind x k, readback k a, readback (k+1) (capp b (var k)))
  | Pair (t, u) -> Pair (readback k t, readback k u)
  | Pair_ind ((x,y,_,_) as t, ty, l) -> elim ty l @@ Pair_ind (bind x k, bind y (k+1), readback (k+2) @@ capp2 t (var k) (var (k+1)))
  | Arr (s, a, ((x,_,_) as b)) -> Arr (s, bind x k, readback k a, readback (k+1) (capp b (var k)))
  | Tens (a, b) -> Tens (readback k a, readback k b)
  | TensPair (t, u) -> TensPair (readback k t, readback k u)
  | Tens_ind ((x,y,_,_) as t, ty, l) -> elim ty l @@ Tens_ind (bind x k, bind y (k+1), readback (k+2) @@ capp2 t (var k) (var (k+1)))
  | Flat a -> Flat (readback k a)
  | Flatten t -> Flatten (readback k t)
  | Flat_ind ((x,_,_) as t, ty, l) -> elim ty l @@ Flat_ind (bind x k, readback (k+1) (capp t (var k)))
  | Eq (a, t, u) -> Eq (readback k a, readback k t, readback k u)
  | Refl t -> Refl (readback k t)
  | J (r, ty, l) -> elim ty l @@ J (readback k r)
  | Meta (m, l) -> spine l @@ Meta (`Generated m.id)
  | Var (i, l) -> spine l @@ (match names with `Level f -> Var (f i) | `Index f -> Var' (f k i) | _ -> Var' (k - i - 1)) (* convert the level i into an index *)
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

(** Whether two values are the same global definition or opaque constant, or physically equal. *)
let same_head t u =
  match t, u with
  | Def (g, [], _), Def (g', [], _) -> g.id = g'.id
  | Opaque (o, []), Opaque (o', []) -> o = o'
  | _ -> t == u
