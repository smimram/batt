type var = string

(** Basic inductive types. *)
type inductive_type = [`Empty | `Unit | `Bool | `Nat | `List]
[@@deriving show]

let string_of_inductive_type = function
  | `Empty -> "Empty"
  | `Unit -> "Unit"
  | `Bool -> "bool"
  | `Nat -> "nat"
  | `List -> "list"

(** Basic inductive terms. *)
type inductive_term = [`Unit | `Bool of bool | `Zero | `Succ | `Nil | `Cons]
[@@deriving show]

(** Side for lax arrows. *)
type side = Left | Right
[@@deriving show]

let string_of_side = function
  | Left -> "ₗ"
  | Right -> "ᵣ"

let string_of_opt_side s =
  Option.value ~default:"" @@ Option.map string_of_side s

type icit = Explicit | Implicit
[@@deriving show]

(** Opaque constants, which do not reduce: postulates and abstract definitions (the name is only used for printing, the integer is a unique identifier). *)
type abstract = [`Postulate of string * int | `Abstract of string * int]
[@@deriving show]

let string_of_opaque = function
  | `Postulate (x, _) | `Abstract (x, _) -> x

(** Qualifiers of a declaration. *)
type qualifier =
  | Abstract (** the definition does not reduce *)
  | Crisp (** the declaration is crisp *)
  | Private (** the declaration is not exported in the record of the module *)
  | Local (** the declaration is not brought in scope when opening the record of the module (but can still be accessed as a field) *)
[@@deriving show]

type crispness = Normal | Crisp
[@@deriving show]

(** A term. *)
type t =
  | Type of Level.t
  | IndType of inductive_type * t list (** inductive type with its parameters *)
  | IndType_ind of inductive_type * t list
  | IndTerm of inductive_term * t list (* Constructors are always applied to arguments (use an eta-expansion if needed) *)
  | Pi of icit * crispness * string * t * t (** pi-type *)
  | Abs of icit * string * t
  | App of t * icit * t
  | Sigma of string * t * t
  | Pair of t * t
  | Pair_ind of string * string * t
  | Arr of side * string * t * t (** lax arrow type *)
  | Tens of t * t
  | TensPair of t * t
  | Tens_ind of string * string * t
  | Flat of t
  | Flatten of t
  | Flat_ind of string * t
  | Eq of t * t * t
  | Refl of t
  | J of t
  | Cast of t * t (** an elaborated eliminator along with its type, which gives its motive *)
  | Var of var
  | Var' of int (** a variable given de Bruijn index *) (* TODO: it would be much better to have preterms (strings) and terms (de Bruijn) *)
  | Let of qualifier list * string * t * t * t (** local definition, with the qualifiers of the declaration *)
  | Opaque of abstract option (** an opaque constant ([None] for a postulate which has not been checked yet) *)
  | Global of string * int (** a global definition, unfolded on demand, with its name (only used for printing) and its identifier *)
  | Hole of Pos.t
  | Meta of [`Fresh of Pos.t option | `Generated of int] (** metavariable with given internal identifier *)
  | Import of string (** import a module *)
  | RecordType of (string * qualifier list * t) list (** record type, the fields come with the qualifiers of their declaration *)
  | Record of [`Recursive | `NonRecursive] * (string * t) list
  | RecordDecls of decls (** record given by declarations, as written in the source (elaborated to a recursive [Record]) *)
  | RecordField of t * string
  | I | I0 | I1 | Iv of t * t | Iw of t * t

(** A declaration. *)
and decl =
  | Def of (string * qualifier list * t option * t) (** a definition with its qualifiers, its type (if specified) and its body *)
  | Open of t

(** A list of declarations. *)
and decls = decl list

let rec abss l t =
  match l with
  | x::l -> Abs (Explicit, x, abss l t)
  | [] -> t

let app ?(icit=Explicit) t u =
  App (t, icit, u)

(* Apply a term to a list (not a spine!) of values. *)
let rec apps t = function
  | u::uu -> apps (App (t, Explicit, u)) uu
  | [] -> t

let rec app_spine ?icit t = function
  | u::uu -> app ?icit (app_spine t uu) u
  | [] -> t

(** Metavariable (given by its identifier) at the head of a term. *)
let rec head_meta = function
  | App (t, _, _) -> head_meta t
  | Meta (`Generated id) -> Some id
  | _ -> None

(** Crispness of a declaration with given qualifiers. *)
let crispness_of_qualifiers q : crispness = if List.mem (Crisp : qualifier) q then Crisp else Normal

(** Qualifiers corresponding to a crispness. *)
let qualifiers_of_crispness : crispness -> qualifier list = function
  | Normal -> []
  | Crisp -> [Crisp]

module Position = struct
  module E = Ephemeron.K1.Make(struct type nonrec t = t let equal = (==) let hash = Hashtbl.hash end)
  let (cache : Pos.t E.t) = E.create 100
  let register t pos = E.add cache t pos

  (** Whether positions are looked up: this is slow, and useless for terms which do not come from the source. *)
  let enabled = ref true

  let find_opt t = if !enabled then E.find_opt cache t else None

  (** Give [u] the position of [t], unless it already has one, and return [u]. *)
  let transfer t u =
    (
      match find_opt t with
      | Some pos when find_opt u = None -> register u pos
      | _ -> ()
    );
    u

  let to_string_comma t =
    match find_opt t with
    | Some pos -> Pos.to_string pos ^ ", "
    | None -> ""
end

let mk ?pos t =
  (match pos with Some pos -> Position.register t pos | None -> ());
  t

(** Replace the maximal subterms on which [f] is defined. This does not take binders in account and is used to rename identifiers. *)
let rec map f t =
  match f t with
  | Some t -> t
  | None ->
    let map = map f in
    match t with
    | Type _ | Var _ | Var' _ | Opaque _ | Global _ | Hole _ | Meta _ | Import _ | I | I0 | I1 -> t
    | IndType (a, l) -> IndType (a, List.map map l)
    | IndType_ind (a, l) -> IndType_ind (a, List.map map l)
    | IndTerm (c, l) -> IndTerm (c, List.map map l)
    | Pi (i, c, x, a, b) -> Pi (i, c, x, map a, map b)
    | Abs (i, x, t) -> Abs (i, x, map t)
    | App (t, i, u) -> App (map t, i, map u)
    | Sigma (x, a, b) -> Sigma (x, map a, map b)
    | Pair (t, u) -> Pair (map t, map u)
    | Pair_ind (x, y, t) -> Pair_ind (x, y, map t)
    | Arr (s, x, a, b) -> Arr (s, x, map a, map b)
    | Tens (a, b) -> Tens (map a, map b)
    | TensPair (t, u) -> TensPair (map t, map u)
    | Tens_ind (x, y, t) -> Tens_ind (x, y, map t)
    | Flat a -> Flat (map a)
    | Flatten t -> Flatten (map t)
    | Flat_ind (x, t) -> Flat_ind (x, map t)
    | Eq (a, t, u) -> Eq (map a, map t, map u)
    | Refl t -> Refl (map t)
    | J r -> J (map r)
    | Cast (t, a) -> Cast (map t, map a)
    | Let (q, x, a, t, u) -> Let (q, x, map a, map t, map u)
    | RecordType l -> RecordType (List.map (fun (x, q, a) -> x, q, map a) l)
    | Record (r, l) -> Record (r, List.map (fun (x, t) -> x, map t) l)
    | RecordDecls _ -> assert false
    | RecordField (t, x) -> RecordField (map t, x)
    | Iv (i, j) -> Iv (map i, map j)
    | Iw (i, j) -> Iw (map i, map j)

(** Apply a function to all the immediate subterms (in an unspecified order). *)
let iter f t =
  (* The function is not defined on [t] itself, so that we go exactly one level down. *)
  ignore @@ map (fun u -> if u == t then None else (f u; Some u)) t

(** Whether a term contains a hole. *)
let rec has_hole = function
  | Hole _ -> true
  | t -> let b = ref false in iter (fun u -> b := !b || has_hole u) t; !b

module FV = struct
  include Set.Make(String)

  let to_string fv = String.concat "," @@ List.of_seq @@ to_seq fv

  let rec term t =
    let list l = List.fold_left (fun fv t -> union fv (term t)) empty l in
    match t with
    | Type _ -> empty
    | IndType (_, l) -> list l
    | IndType_ind (_, l) -> list l
    | IndTerm (_, l) -> list l
    | Pi (_, _, x, a, b)
    | Sigma (x, a, b)
    | Arr (_, x, a, b) -> union (term a) (remove x (term b))
    | Abs (_, x, t) -> remove x (term t)
    | App (t, _, u)
    | Pair (t, u) -> union (term t) (term u)
    | Pair_ind (x, y, t) -> remove x (remove y (term t))
    | Tens (a, b) -> union (term a) (term b)
    | TensPair (t, u) -> union (term t) (term u)
    | Tens_ind (x, y, t) -> remove x (remove y (term t))
    | Flat a -> term a
    | Flatten t -> term t
    | Flat_ind (x, t) -> remove x (term t)
    | Eq (a, t, u) -> union (term a) @@ union (term t) (term u)
    | Refl t -> term t
    | J r -> term r
    | Cast (t, a) -> union (term t) (term a)
    | Var x -> singleton x
    | Var' _ -> assert false
    | Let (_c, x, a, t, u) -> union (term a) @@ union (term t) (remove x (term u))
    | Opaque _ -> empty
    | Global _ -> empty
    | Hole _ -> empty
    | Meta _ -> empty
    | Import _ -> assert false
    | Record _ | RecordDecls _ -> failwith "TODO"
    | RecordType l -> List.fold_left (fun fv (_x, _c, a) -> union fv (term a)) empty l
    | RecordField (t, _x) -> term t
    | I | I0 | I1 -> empty
    | Iv (i, j) | Iw (i, j) -> union (term i) (term j)
end

let crispy_colon = function
  | Normal -> ":"
  | Crisp -> "∷"

let string_of_qualifier = function
  | Abstract -> "abstract"
  | Private -> "private"
  | Local -> "local"
  | Crisp -> "crisp"

module StringSet = Set.Make(String)

(** A variant of the name [x] which is not [used], obtained by adding primes. *)
let rec fresh_name used x =
  if x = "_" || not (used x) then x else fresh_name used (x ^ "'")

(** Make the names of a list of variables (most recent first) distinct, by adding primes to the ones shadowing older ones. *)
let fresh_names vars =
  snd @@ List.fold_left (fun (used, vars) x -> let x = fresh_name (fun x -> StringSet.mem x used) x in StringSet.add x used, x::vars) (StringSet.empty, []) (List.rev vars)

(** Convert an elaborated term, obtained by reading back a value, to a preterm: variables are given by their name instead of their index. Here, [vars] are the (distinct) names of the free variables, and the bound ones are renamed in order to be distinct from those. *)
let rec to_preterm vars t =
  let bind vars x = fresh_name (fun y -> List.mem y vars) (if x = "_" then "x" else x) in
  let under x t = let x = bind vars x in x, to_preterm (x::vars) t in
  let under2 x y t = let x = bind vars x in let y = bind (x::vars) y in x, y, to_preterm (y::x::vars) t in
  let rec aux t =
    match t with
    | Var' n -> Var (List.nth vars n)
    | Pi (i, c, x, a, b) -> let x, b = under x b in Pi (i, c, x, aux a, b)
    | Sigma (x, a, b) -> let x, b = under x b in Sigma (x, aux a, b)
    | Arr (s, x, a, b) -> let x, b = under x b in Arr (s, x, aux a, b)
    | Abs (i, x, t) -> let x, t = under x t in Abs (i, x, t)
    | Flat_ind (x, t) -> let x, t = under x t in Flat_ind (x, t)
    | Pair_ind (x, y, t) -> let x, y, t = under2 x y t in Pair_ind (x, y, t)
    | Tens_ind (x, y, t) -> let x, y, t = under2 x y t in Tens_ind (x, y, t)
    | Let _ | Record (`Recursive, _) -> assert false (* not produced by readback *)
    | t -> map (fun u -> if u == t then None else Some (aux u)) t
  in
  aux t

(** String representation of a term. The list [vars] gives the (distinct) names of the variables, indexed by de Bruijn indices. A bound variable whose name is already in [vars] is renamed by adding primes: [ren] records those renamings, which are used for named variables [Var x]. *)
let rec to_string ?(vars=[]) ?(ren=[]) t =
  let fresh vars x = fresh_name (fun x -> List.mem x vars) x in
  let bind x t = let x' = fresh vars x in x', to_string ~vars:(x'::vars) ~ren:((x,x')::ren) t in
  let bind2 x y t =
    let x' = fresh vars x in
    let y' = fresh (x'::vars) y in
    x', y', to_string ~vars:(y'::x'::vars) ~ren:((y,y')::(x,x')::ren) t
  in
  let to_string t = to_string ~vars ~ren t in
  let colon = crispy_colon in
  (* The domain of a non-dependent arrow. *)
  let domain a = match a with Pi _ | Arr _ -> "(" ^ to_string a ^ ")" | _ -> to_string a in
  match t with
  | Type n when n = Level.zero -> "Type"
  | Type n -> Printf.sprintf "Type %s" (Level.to_string n)
  | IndType (ind, []) -> string_of_inductive_type ind
  | IndType (ind, args) -> Printf.sprintf "(%s %s)" (string_of_inductive_type ind) (String.concat " " @@ List.map to_string args)
  | IndType_ind (ind, args) -> Printf.sprintf "%s_ind(%s)" (string_of_inductive_type ind) (String.concat "," @@ List.map to_string args)
  | IndTerm (`Unit, []) -> "tt"
  | IndTerm (`Bool b, []) ->  string_of_bool b
  | IndTerm (`Zero, []) -> "0"
  | IndTerm (`Succ, [n]) ->
    (* Print closed natural numbers as numerals. *)
    let rec numeral k = function
      | IndTerm (`Zero, []) -> Some k
      | IndTerm (`Succ, [n]) -> numeral (k+1) n
      | _ -> None
    in
    (
      match numeral 1 n with
      | Some k -> string_of_int k
      | None -> Printf.sprintf "succ(%s)" @@ to_string n
    )
  | IndTerm (`Nil, []) -> "nil"
  | IndTerm (`Cons, [x; l]) -> Printf.sprintf "(cons %s %s)" (to_string x) (to_string l)
  | IndTerm _ -> assert false
  | Pi (Explicit, Normal, "_", a, t) -> Printf.sprintf "%s → %s" (domain a) (snd @@ bind "_" t)
  | Pi (i, c, x, a, t) ->
    let x, t = bind x t in
    (
      match i with
      | Explicit -> Printf.sprintf "(%s %s %s) → %s" x (colon c) (to_string a) t
      | Implicit -> Printf.sprintf "{%s %s %s} → %s" x (colon c) (to_string a) t
    )
  | Abs (i, x, t) ->
    let x, t = bind x t in
    (
      match i with
      | Explicit -> Printf.sprintf "λ%s.%s" x t
      | Implicit -> Printf.sprintf "λ{%s}.%s" x t
    )
  | App (t, i, u) ->
    (
      match i with
      | Explicit -> Printf.sprintf "(%s %s)" (to_string t) (to_string u)
      | Implicit -> Printf.sprintf "(%s {%s})" (to_string t) (to_string u)
    )
  | Sigma (x, a, t) -> let x, t = bind x t in Printf.sprintf "(Σ(%s : %s).%s)" x (to_string a) t
  | Pair (t, u) -> Printf.sprintf "(%s, %s)" (to_string t) (to_string u)
  | Pair_ind (x, y, t) -> let x, y, t = bind2 x y t in Printf.sprintf "(λ(%s,%s).%s)" x y t
  | Arr (s, "_", a, b) -> Printf.sprintf "%s →%s %s" (domain a) (string_of_side s) (snd @@ bind "_" b)
  | Arr (s, x, a, b) -> let x, b = bind x b in Printf.sprintf "(%s : %s) →%s %s" x (to_string a) (string_of_side s) b
  | Tens (a, b) -> Printf.sprintf "(%s ⨂ %s)" (to_string a) (to_string b)
  | TensPair (t, u) -> Printf.sprintf "(%s ⊗ %s)" (to_string t) (to_string u)
  | Tens_ind (x, y, t) -> let x, y, t = bind2 x y t in Printf.sprintf "(λ(%s⊗%s).%s)" x y t
  | Flat t -> Printf.sprintf "♭%s" (to_string t)
  | Flatten t -> Printf.sprintf "𝄫%s" (to_string t)
  | Flat_ind (x,t) -> let x, t = bind x t in Printf.sprintf "♭_ind(%s,%s)" x t
  | Eq (_,t,u) -> Printf.sprintf "%s ≡ %s" (to_string t) (to_string u)
  | Refl t -> Printf.sprintf "refl(%s)" (to_string t)
  | J r -> Printf.sprintf "J(%s)" (to_string r)
  | Cast (t, _) -> to_string t
  | Var x -> Option.value ~default:x @@ List.assoc_opt x ren
  | Var' n when 0 <= n && n < List.length vars && not !Common.de_bruijn -> List.nth vars n
  | Var' n -> Printf.sprintf "x-%d" n
  | Let (q,x,a,t,u) -> let x, u = bind x u in Printf.sprintf "let %s %s %s = %s in %s" x (colon (crispness_of_qualifiers q)) (to_string a) (to_string t) u
  | Opaque n -> (match n with Some n -> string_of_opaque n | None -> "postulate")
  | Global (x, _) -> x
  | Hole _ -> "?"
  | Meta (`Fresh _) -> "_"

  | Meta (`Generated n) -> Printf.sprintf "?%d" n
  | Import m -> "import " ^ m
  | Record _ | RecordDecls _ -> "record"
  | RecordType l ->
    let l = String.concat "; " @@ List.map (fun (x,q,a) -> x ^ " " ^ crispy_colon (crispness_of_qualifiers q) ^ " " ^ to_string a) l in
    Printf.sprintf "{ %s }" l
  | RecordField (t,x) -> Printf.sprintf "%s.%s" (to_string t) x
  | I -> "𝕀"
  | I0 -> "𝕀0"
  | I1 -> "𝕀1"
  | Iv (i, j) -> Printf.sprintf "%s 𝕀∨ %s" (to_string i) (to_string j)
  | Iw (i, j) -> Printf.sprintf "%s 𝕀∧ %s" (to_string i) (to_string j)
