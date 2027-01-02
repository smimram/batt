(** Tests for reading back values as terms in a given environment ([Lang.readback_in]), or as preterms ([Term.to_preterm] and [Lang.Context.variables]). *)

module T = Term
module V = Value

let x0, x1, x2 = V.var 0, V.var 1, V.var 2
let tt = V.IndTerm (`Unit, [])
let unit = V.IndType (`Unit, [])

let failures = ref 0

let check name b =
  if not b then
    (
      incr failures;
      Printf.printf "FAILED: %s\n%!" name
    )

(** The variables of levels [k-1], ..., [0], without any other name. *)
let variables k = List.init k (fun i -> Printf.sprintf "x%d" (k-1-i), V.var (k-1-i))

(** Whether evaluating the term obtained by reading back [v] gives [v]. Here, [V.readback] is used in order to compare values. *)
let roundtrip k env v =
  V.readback k (V.eval env (Lang.readback_in k env v)) = V.readback k v

(** Check that [v] is read back as [t]. *)
let test name k env v t =
  check name (Lang.readback_in k env v = t);
  check (name ^ " (roundtrip)") (roundtrip k env v)

let () =
  (* We have the same result as with V.readback when there are only variables. *)
  let v = V.Pair (x0, V.Pair (x1, x2)) in
  test "variables" 3 (variables 3) v (V.readback 3 v);
  test "closed" 0 [] unit (IndType (`Unit, []));
  test "closed with definitions" 0 ["y", tt] unit (IndType (`Unit, []));
  (* Names which are not variables are skipped, wherever they are. *)
  test "let after" 1 ["y", tt; "x", x0] x0 (Var' 1);
  test "let before" 1 ["x", x0; "y", tt] x0 (Var' 0);
  let env = ["c", tt; "x1", x1; "b", tt; "a", unit; "x0", x0; "builtin", unit] in
  test "let between" 2 env (V.Pair (x0, x1)) (Pair (Var' 4, Var' 1));
  (* The position matters, not the name. *)
  test "shadowed" 1 ["x", tt; "x", x0] x0 (Var' 1);
  (* Only the names which are exactly a variable can stand for it. *)
  test "let with a variable" 1 ["y", V.Pair (x0, x0); "x", x0] x0 (Var' 1);
  test "applied variable" 1 ["y", V.app x0 tt; "x", x0] (V.app x0 tt) (T.app (Var' 1) (IndTerm (`Unit, [])));
  (* When a variable has multiple names, we take the oldest one. *)
  test "alias" 1 ["y", x0; "x", x0] x0 (Var' 1);
  test "aliases" 2 ["z", x0; "x1", x1; "y", x0; "x0", x0] (V.Pair (x0, x1)) (Pair (Var' 3, Var' 1));
  (* Indices are shifted under binders, excepting those of the bound variables. *)
  let env = ["y", tt; "x", x0] in
  let t : T.t = Abs (Explicit, "z", Pair (Var' 2, Var' 0)) in
  test "binder" 1 env (V.eval env t) t;
  let t : T.t = Pi (Explicit, Normal, "z", Var' 1, Sigma ("w", Var' 2, Eq (Var' 3, Var' 1, Var' 0))) in
  test "nested binders" 1 env (V.eval env t) t;
  let t : T.t = Pair_ind ("z", "w", Pair (Var' 3, Pair (Var' 1, Var' 0))) in
  test "double binder" 1 env (V.eval env t) t;
  (* The type of an eliminator is read back too. *)
  let t : T.t = Cast (Pair_ind ("z", "w", Var' 1), Pi (Explicit, Normal, "p", Sigma ("z", Var' 1, Var' 2), Var' 2)) in
  test "cast" 1 env (V.eval env t) t;
  test "applied cast" 1 env (V.app (V.eval env t) x0) (T.app t (Var' 1));
  (* A variable which is not in the environment is an error, as opposed to giving another variable. *)
  let fails k env v = match Lang.readback_in k env v with _ -> false | exception Failure _ -> true in
  check "missing variable" (fails 2 ["y", tt; "x1", x1] x0);
  check "missing variable under a binder" (fails 2 ["y", tt; "x1", x1] (V.Abs ("z", Var' 1, ["a", x0])));
  check "missing variable which is not used" (not (fails 2 ["y", tt; "x1", x1] x1))

(** Forget the names of bound variables. *)
let rec nameless t =
  let bind (t : T.t) = Some (nameless t) in
  T.map
    (function
      | T.Pi (i, c, x, a, b) when x <> "" -> bind (Pi (i, c, "", a, b))
      | Arr (s, x, a, b) when x <> "" -> bind (Arr (s, "", a, b))
      | Sigma (x, a, b) when x <> "" -> bind (Sigma ("", a, b))
      | Abs (i, x, t) when x <> "" -> bind (Abs (i, "", t))
      | Flat_ind (x, t) when x <> "" -> bind (Flat_ind ("", t))
      | Pair_ind (x, y, t) when x <> "" || y <> "" -> bind (Pair_ind ("", "", t))
      | _ -> None) t

(** Whether evaluating the preterm obtained from [v] gives [v], the names of the variables being the ones of [env]. *)
let roundtrip_preterm env v =
  let k = List.length env in
  let t = V.readback k v in
  nameless (V.readback k (V.eval env (T.to_preterm (List.map fst env) t))) = nameless t

let () =
  let preterm vars t t' = check (T.to_string t') (T.to_preterm vars t = t') in
  preterm ["y"; "x"] (Pair (Var' 0, Var' 1)) (Pair (Var "y", Var "x"));
  (* Bound variables are renamed when they would hide another one. *)
  preterm ["x"] (Abs (Explicit, "x", Pair (Var' 0, Var' 1))) (Abs (Explicit, "x'", Pair (Var "x'", Var "x")));
  preterm [] (Pair_ind ("x", "x", Pair (Var' 1, Var' 0))) (Pair_ind ("x", "x'", Pair (Var "x", Var "x'")));
  preterm [] (Pi (Explicit, Crisp, "x", I, Abs (Explicit, "x", Var' 1))) (Pi (Explicit, Crisp, "x", I, Abs (Explicit, "x'", Var "x")));
  (* The domain is not under the binder. *)
  preterm ["x"] (Sigma ("x", Var' 0, Var' 0)) (Sigma ("x'", Var "x", Var "x'"));
  (* Variables have to be named. *)
  preterm [] (Abs (Explicit, "_", Var' 0)) (Abs (Explicit, "x", Var "x"))

let () =
  let module C = Lang.Context in
  let variables env ctx = C.variables env ctx in
  (* Extend an environment and a context with a variable. *)
  let add ext (env, ctx) x v = let env = (x, v)::env in env, ext ctx env x unit in
  let crisp = add C.ext_crisp and normal = add (fun ctx env -> C.ext ctx env) in
  let available (_, ctx) e = C.assoc_opt e ctx <> None in
  let start = ["builtin", unit], C.empty in
  (* Other names are removed, and entries become levels. *)
  let env, ctx = normal (normal (crisp start "x" x0) "d" tt) "y" x1 in
  let env', _ as r = variables env ctx in
  check "variables" (env' = ["y", x1; "x", x0]);
  check "variables are available" (available r 0 && available r 1);
  let _, ctx' = r in
  check "crispness" (let r = env', C.crisp ctx' in available r 0 && not (available r 1));
  (* Aliases are removed, including when they have another crispness. *)
  let env, ctx = normal (crisp start "x" x0) "y" x0 in
  let env', ctx' = variables env ctx in
  check "alias" (env' = ["x", x0] && available (env', C.crisp ctx') 0);
  (* A variable which is not in the context is still in the environment. *)
  let env, ctx = normal start "x" x0 in
  let env', _ as r = variables env (C.crisp ctx) in
  check "not available" (env' = ["x", x0] && not (available r 0));
  (* Names are made distinct. *)
  let env, ctx = normal (normal start "x" x0) "x" x1 in
  check "distinct names" (fst (variables env ctx) = ["x'", x1; "x", x0])

(** Random environment with [k] variables, most recent first, along with other names. *)
let random_env k =
  let rec definitions n env =
    if n = 0 then env else
      let previous () = snd @@ List.nth env (Random.int (List.length env)) in
      let v =
        match Random.int 3 with
        | 0 when env <> [] -> previous () (* an alias *)
        | 1 when env <> [] -> V.Pair (previous (), tt)
        | _ -> tt
      in
      definitions (n-1) (("d", v)::env)
  in
  let rec aux i env = if i = k then env else aux (i+1) (definitions (Random.int 3) (("x", V.var i)::env)) in
  aux 0 (definitions (Random.int 3) [])

(** Random term with [n] variables in the environment. *)
let rec random_term size n : T.t =
  let x () = List.nth ["_"; "x0"; "x1"; "z"] (Random.int 4) in
  let t = random_term (size-1) in
  if size = 0 then (if n = 0 || Random.int 5 = 0 then IndTerm (`Unit, []) else Var' (Random.int n)) else
    match Random.int 9 with
    | 0 -> Pi (Explicit, Normal, x (), t n, t (n+1))
    | 1 -> Arr (Left, x (), t n, t (n+1))
    | 2 -> Sigma (x (), t n, t (n+1))
    | 3 -> Abs (Explicit, x (), t (n+1))
    | 4 -> Pair (t n, t n)
    | 5 -> Eq (t n, t n, t n)
    | 6 -> Cast (Pair_ind (x (), x (), t (n+2)), t n)
    | 7 -> Cast (Flat_ind (x (), t (n+1)), t n)
    | _ -> Cast (IndType_ind (`Bool, [t n; t n]), t n)

let () =
  Random.init 42;
  for i = 1 to 10000 do
    let k = Random.int 5 in
    let env = random_env k in
    let v = V.eval env @@ random_term (Random.int 5) (List.length env) in
    check (Printf.sprintf "random %d" i) (roundtrip k env v);
    check (Printf.sprintf "random preterm %d" i) (roundtrip_preterm (variables k) v)
  done

let () = if !failures > 0 then (Printf.printf "%d failures\n" !failures; exit 1)
