(** Helper functions for the parser. *)

open Term

let abs ~pos ?(icit=Explicit) x t = mk ~pos @@ Abs(icit, x, t)

let app ~pos ?(icit=Explicit) t u = mk ~pos @@ App(t, icit, u)

(** A natural number numeral, as iterated successors of zero. *)
let rec nat ~pos n =
  assert (n >= 0);
  if n = 0 then mk ~pos @@ IndTerm (`Zero, [])
  else mk ~pos @@ IndTerm (`Succ, [nat ~pos (n-1)])

(** Multiple abstractions. *)
let rec abss ~pos l t =
  match l with
  | [] -> t
  | x::l -> abs ~pos x (abss ~pos l t)

let abs_pattern ~pos x t =
  mk ~pos
    (
      match x with
      | `Var (icit, x) -> Abs (icit, x, t)
      | `Unit -> IndType_ind (`Unit, [t])
      | `Pair (x, y) -> Pair_ind (x, y, t)
      | `Tens (x, y) -> Tens_ind (x, y, t)
      | `Flatten x -> Flat_ind (x, t)
      | `Refl -> J t
      | `Bool _ -> failwith @@ Printf.sprintf "%s: boolean pattern not allowed here" (Pos.to_string pos)
      | `Nat _ -> failwith @@ Printf.sprintf "%s: natural number pattern not allowed here" (Pos.to_string pos)
      | `List _ -> failwith @@ Printf.sprintf "%s: list pattern not allowed here" (Pos.to_string pos)
    )

let rec abss_pattern ~pos l t =
  match l with
  | [] -> t
  | x::l -> abs_pattern ~pos x (abss_pattern ~pos l t)

(** Multiple pi abstractions. *)
let rec pis ~pos l b =
  (* Multiple pi abstractions of the same type. *)
  let rec pis' i c l a b =
    match l with
    | [] -> b
    | x::l -> mk ~pos @@ Pi (i, c, x, a, pis' i c l a b)
  in
  match l with
  | [] -> b
  | (i,c,x,a)::l -> pis' i c x a (pis ~pos l b)

(** Multiple lax arrows. *)
let arrs ~pos s l b =
  List.fold_right
    (fun (i,c,x,a) b ->
       if i <> Explicit then failwith @@ Printf.sprintf "%s: lax arrows cannot have implicit arguments" (Pos.to_string pos);
       if c <> Normal then failwith @@ Printf.sprintf "%s: lax arrows cannot have crisp arguments" (Pos.to_string pos);
       List.fold_right (fun x b -> mk ~pos @@ Arr (s, x, a, b)) x b
    ) l b


(** Variables bound by a pattern. *)
let pattern_variables = function
  | `Var (_, x) | `Flatten x | `Nat (Some x) -> [x]
  | `Pair (x, y) | `Tens (x, y) | `List (Some (x, y)) -> [x; y]
  | `Unit | `Refl | `Bool _ | `Nat None | `List None -> []

(** Compile a definition by multiple clauses, each consisting of a list of patterns and a body. *)
let rec compile_clauses ~pos rows =
  let error fmt = Printf.ksprintf (fun s -> failwith @@ Printf.sprintf "%s: %s" (Pos.to_string pos) s) fmt in
  match rows with
  | [] -> error "missing case in definition"
  | ([], t)::_ -> t
  | _ ->
    let heads = List.map (function (p::_, _) -> p | [], _ -> error "clauses have different numbers of arguments") rows in
    let rows = List.map (fun (l, t) -> List.tl l, t) rows in
    (* Name for a variable which is not given by the user. The number of remaining arguments ensures that it is not captured when matching on those. *)
    let hidden x = Printf.sprintf "_%s%d" x (List.length (fst (List.hd rows))) in
    (* Name for an argument of a constructor, given the names used for it in the clauses: we can only use those when they all agree, otherwise the name of a clause could capture variables of other ones, or be captured by their patterns. *)
    let common x names =
      match List.sort_uniq compare names with
      | [y] when y <> "_" -> y
      | _ -> hidden x
    in
    (* Bind x to (a part of) the matched argument in a clause, unless it is hidden by a variable of the remaining patterns. *)
    let bind x a v (l, t) =
      if x = "_" || v = Var x || List.exists (fun p -> List.mem x (pattern_variables p)) l then (l, t)
      else (l, mk ~pos @@ Let ([Matched], x, a, v, t))
    in
    if List.exists (function `Bool _ -> true | _ -> false) heads then
      let branch b =
        List.filter_map
          (fun (p, (l, t)) ->
             match p with
             | `Bool b' -> if b = b' then Some (l, t) else None
             | `Var (Explicit, "_") -> Some (l, t)
             | `Var (Explicit, x) -> Some (l, mk ~pos @@ Let ([Crisp], x, IndType (`Bool, []), IndTerm (`Bool b, []), t))
             | _ -> error "unsupported pattern in boolean matching"
          ) (List.combine heads rows)
      in
      mk ~pos @@ IndType_ind (`Bool, [compile_clauses ~pos (branch false); compile_clauses ~pos (branch true)])
    else if List.exists (function `Nat _ -> true | _ -> false) heads then
      (* Case analysis on natural numbers: in the successor case, the result of the recursive call is bound to rec. *)
      let n = common "n" @@ List.filter_map (function `Nat None -> None | `Nat (Some x) -> Some x | _ -> Some "_") heads in
      let branch zero =
        List.filter_map
          (fun (p, row) ->
             match p with
             | `Nat None -> if zero then Some row else None
             | `Nat (Some x) -> if zero then None else Some (bind x (IndType (`Nat, [])) (Var n) row)
             | `Var (Explicit, x) ->
               let v = if zero then IndTerm (`Zero, []) else IndTerm (`Succ, [Var n]) in
               Some (bind x (IndType (`Nat, [])) v row)
             | _ -> error "unsupported pattern in natural number matching"
          ) (List.combine heads rows)
      in
      let tz = compile_clauses ~pos (branch true) in
      let ts = abss ~pos [n; "rec"] (compile_clauses ~pos (branch false)) in
      mk ~pos @@ IndType_ind (`Nat, [tz; ts])
    else if List.exists (function `List _ -> true | _ -> false) heads then
      (* Case analysis on lists: in the cons case, the result of the recursive call on the tail is bound to rec. *)
      let name f x = common x @@ List.filter_map (function `List None -> None | `List (Some xl) -> Some (f xl) | _ -> Some "_") heads in
      let x = name fst "x" in
      let tl = name snd "l" in
      let nil = hidden "nil" in
      let list = IndType (`List, [Meta (`Fresh None)]) in
      let branch is_nil =
        List.filter_map
          (fun (p, row) ->
             match p with
             | `List None -> if is_nil then Some row else None
             | `List (Some (x', tl')) -> if is_nil then None else Some (bind x' (Meta (`Fresh None)) (Var x) (bind tl' list (Var tl) row))
             | `Var (Explicit, y) ->
               let v = if is_nil then Var nil else IndTerm (`Cons, [Var x; Var tl]) in
               Some (bind y list v row)
             | _ -> error "unsupported pattern in list matching"
          ) (List.combine heads rows)
      in
      let tn = compile_clauses ~pos (branch true) in
      (* The empty list does not determine the type of its elements, nor whether it is crisp: we bind it at the beginning of the branch, where both are known when checking. *)
      let tn =
        if List.exists (function `Var (_, y) -> y <> "_" | _ -> false) heads then mk ~pos @@ Let ([Matched], nil, list, IndTerm (`Nil, []), tn)
        else tn
      in
      let tc = abss ~pos [x; tl; "rec"] (compile_clauses ~pos (branch false)) in
      mk ~pos @@ IndType_ind (`List, [tn; tc])
    else if List.for_all (function `Var _ -> true | _ -> false) heads then
      let icit = match List.hd heads with `Var (i, _) -> i | _ -> assert false in
      let names = List.filter_map (function `Var (i, x) -> if i <> icit then error "implicit and explicit arguments mixed in clauses" else if x = "_" then None else Some x | _ -> assert false) heads in
      let names = List.sort_uniq compare names in
      let z = match names with [] -> "_" | [x] -> x | _ -> error "clauses should use the same variable name for the same argument" in
      abs ~pos ~icit z (compile_clauses ~pos rows)
    else
      let p = List.hd heads in
      if List.exists (fun p' -> p' <> p) heads then error "unsupported pattern in multi-clause definition";
      abs_pattern ~pos p (compile_clauses ~pos rows)

(** A toplevel item, before grouping clauses. *)
type item =
  | Sig of Pos.t * qualifier list * string * t (** type signature with the qualifiers of the definition *)
  | Clause of Pos.t * string * pattern list * t (** defining clause *)
  | Decls of decls (** other declarations *)

and pattern = [`Var of icit * string | `Unit | `Pair of string * string | `Tens of string * string | `Flatten of string | `Refl | `Bool of bool | `Nat of string option | `List of (string * string) option]

(** Group signatures with their defining clauses. *)
let rec group_decls items =
  (* Gather the clauses for x at the head of the items. *)
  let clauses x items =
    let rec aux = function
      | Clause (pos, y, l, t) :: items when y = x -> let cl, items = aux items in (pos, (l, t)) :: cl, items
      | items -> [], items
    in
    let cl, items = aux items in
    let t = lazy (
      let pos = List.fold_left (fun pos (pos', _) -> Pos.union pos pos') (fst (List.hd cl)) cl in
      compile_clauses ~pos (List.map snd cl)
    ) in
    cl, t, items
  in
  match items with
  | [] -> []
  | Decls d :: items -> d @ group_decls items
  | Clause (_, x, _, _) :: _ ->
    (* Definition without type: its type is inferred. *)
    let _, t, items = clauses x items in
    Def (x, [Crisp], None, Lazy.force t) :: group_decls items
  | Sig (pos, q, x, a) :: items ->
    let cl, t, items = clauses x items in
    (
      match cl, items with
      | [], Clause (pos, _, _, _) :: _ -> failwith (Pos.to_string pos ^ ", function name should be the same as in type declaration")
      | [], _ -> failwith @@ Printf.sprintf "%s: missing definition for %s" (Pos.to_string pos) x
      | _ -> ()
    );
    Def (x, q, Some a, Lazy.force t) :: group_decls items
