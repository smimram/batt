# Implementation notes

Notes for people working on the code of BATT. The language itself is described in
[doc/language.md](doc/language.md).

## Type theory

### Crisp variables

### Metavariables

### Universes

There is a hierarchy of universes `Type n`, with `Type n : Type (n+1)`. In the
syntax, `U` and `Type` are `Type 0`, and `TYPE` is a builtin which unfolds to
`Type 1`. Levels are integers (see `src/level.mli`): there are no level variables or
constraints, and thus no universe polymorphism. A definition needed at two levels
has to be duplicated (e.g. `Bool.rec` and `Bool.REC`).

**Level of a type.** `check_type` elaborates a type and returns its level. The
level of Π, Σ, lax arrows and tensors is the maximum of those of their components
(there is no impredicativity), `♭A`, `list A` and `x ≡{A} y` have the level of
`A`, and the other inductive types and the interval are in `U`. For instance,
`A ≡ B` with `A` and `B` in `U` is an equality in `U`, and is thus in `TYPE`.
Records do not have a universe. Note that the builtin `list` has type `U → U`, so
that `list U` is rejected.

**Cumulativity.** A type in `Type n` is accepted where one in `Type m` is
expected when `n ≤ m`. This is not a subtyping relation: it is only handled by
`check`, when the inferred and expected types are both universes. It does not go
under type formers: given `F ∷ U → U`, we have to write `λ A . F A` and not `F`
in order to obtain a function `U → TYPE`. In `unify`, universes are only equal
when their levels are.

**Levels of values.** Because of cumulativity, two types can be unified without
being in the same universe, so that the levels of the solutions of metavariables
have to be checked. With `id ∷ {X : U} → X → X`, this is what prevents `id A`, for
`A : U`, from being accepted by taking `U` for `X`. This is not done by `unify`,
but at the end of each declaration, once all the metavariables are solved
(`check_level`, called by `check_metas`). In particular, a level which is too
large does not make unification backtrack. At this point, we only have a value,
whose level is computed by `level`:

- for variables, definitions and opaque constants, it is read off their type,
  which is why those are recorded (`Type_env`, `global.ty`, `Opaque.ty`);
- for type formers, it is computed as above;
- for a type defined by induction, it is the maximum of those of the branches.

Motives are not recorded in values, so that the level of the other stuck
eliminators is not known, in which case `level` fails and the solution is
rejected. This is the case for a type obtained by a local projection
`λ (X , x) . X`. The workaround is to define the projection at toplevel, since
its level is then given by its type.

**Unknown levels.** A metavariable records the type against which it is checked.
When there is none (`_` is inferred), this type is itself a metavariable, whose
universe is not known: it has type `Type Level.unknown`, which accepts solutions
at any level. This level cannot be written by the user (`Level.of_int` rejects it,
see [fail/universe-overflow](test/fail/universe-overflow.batt)).

There are two situations where a type is commonly left implicit:

- in `x ≡ y`, the level of the type is computed after checking `x` and `y`, which
  usually determine it. If it is still not known then, we suppose that the type is
  in `U`, by unifying it with a metavariable of type `U`: this is checked at the
  end of the declaration, as for other metavariables. For instance,
  `let p : _ ≡ _ = q in tt` is rejected when `q` has type `U ≡ U`;
- a `_` given where a type is expected (e.g. `y ∷ _`) always stands for a type in
  `U`, because `check_type` unifies its type with `Type 0`.

See also the [corresponding invariant](#metavariables-and-unification).

## Invariants

Properties which the code relies on, and has to preserve. For each one, we give
the place where it is enforced, the reason why it is needed, and the tests which
should break when it does not hold (files in `test/` have to be accepted, those
in `test/fail/` have to be rejected). Places are given by function names, in
`src/lang.ml` unless specified otherwise.

When adding an invariant, please also add a test for it. The ones which are known
not to be fully satisfied are marked with ⚠.

### Declarations and crispness

- **Toplevel declarations are crisp**, whether they are declared with `:` or `∷`.
  More generally, a declaration is crisp when the context contains no non-crisp
  variable.
  - _Where:_ `check_decls`.
  - _Why:_ metavariables are not applied to constants, so that nothing would
    prevent a crisp metavariable from being solved with a non-crisp constant.
  - _Tests:_ [crisp-toplevel](test/crisp-toplevel.batt).

- **Constants are crisp**: postulates have to be declared with `∷`, and so do
  abstract definitions when there are non-crisp variables (which can only be
  bound by a `let`, see below).
  - _Where:_ `check_decls`.
  - _Why:_ same as above. For postulates, this is an error even at toplevel
    because silently making them crisp would assume more than what was written.
  - _Tests:_ [record-let-abstract](test/record-let-abstract.batt),
    [fail/postulate-normal](test/fail/postulate-normal.batt),
    [fail/record-let-abstract](test/fail/record-let-abstract.batt).

- **Constants do not depend on variables**: postulates and abstract definitions
  are rejected in records depending on variables.
  - _Where:_ `check_decls` (the test on `k`, which does not count the variables
    bound by a `let`: those have a fixed value).
  - _Why:_ the constant is the same for all the instances of the variables, from
    which we could prove `⊥`.
  - _Tests:_ [fail/record-context-abstract](test/fail/record-context-abstract.batt),
    [fail/record-context-postulate](test/fail/record-context-postulate.batt).

- **The type of a crisp declaration is crisp**.
  - _Where:_ `check_decls` and the `Let` cases of `check` and `infer`, which check
    the type in the same context as the body.
  - _Tests:_ [fail/crisp-field-type](test/fail/crisp-field-type.batt).

### Variables and contexts

- **Scoping is decided by the environment only**. Contexts record variables by
  their _entry_ (their position in `env`, counted from the oldest one) and never
  by name. The functions `Context.ext*` expect an environment which is already
  extended with the new variable.
  - _Where:_ `Env`, `Context`, the `Var` case of `infer`.
  - _Why:_ a variable could otherwise get the type of another one with the same
    name.
  - _Tests:_ [crisp-shadow](test/crisp-shadow.batt),
    [lax-shadow](test/lax-shadow.batt), [let-shadow](test/let-shadow.batt),
    [fail/crisp-shadow](test/fail/crisp-shadow.batt),
    [fail/crisp-shadow-app](test/fail/crisp-shadow-app.batt),
    [fail/crisp-shadow-bunch](test/fail/crisp-shadow-bunch.batt),
    [fail/crisp-shadow-flat](test/fail/crisp-shadow-flat.batt),
    [fail/lax-shadow](test/fail/lax-shadow.batt),
    [fail/lax-shadow-tens](test/fail/lax-shadow-tens.batt).

- **There are three ways of numbering variables**, which should not be mixed:
  values use de Bruijn _levels_ (`V.Var`), elaborated terms use de Bruijn
  _indices_ in `env` (`T.Var'`), and contexts use _entries_. The level `k` only
  counts the variables, whereas indices and entries also count the definitions
  of `env` (declarations, `let`s and builtins).
  - _Where:_ `Env.entry_of_index` and `Env.index_of_entry` convert between indices
    and entries, `V.readback` converts levels to indices.
  - _Tests:_ none specifically.

### Terms and values

- **Elaborated terms contain no preterm constructions**: `Import`, `RecordDecls`,
  ``Meta (`Fresh _)`` and `Opaque None` only occur in the input of `check` and
  `infer`.
  - _Where:_ `check`, `infer`; asserted by `V.eval` and `Cache.save`.
  - _Tests:_ none specifically.

- **Constructors of inductive types are fully applied** (`IndTerm`): the functions
  `succ` and `cons` are η-expanded builtins.
  - _Where:_ `toplevel`.
  - _Tests:_ none specifically.

- **Spines are reversed**: the first element of the list is the last argument.
  - _Where:_ `V.app`, `V.app_spine`, `T.app_spine` (whereas `V.apps` and `T.apps`
    take arguments in the usual order).
  - _Tests:_ none specifically.

- **The values of global definitions are closed**, but not always their elaborated
  terms: those mostly refer to the other definitions through `Global` and
  `Opaque`, but can also refer through the environment to variables bound by a
  `let`, or to fields which are not global definitions. This is why cached modules
  contain the readback of the values.
  - _Where:_ `check_decls` (global definitions are only created when `k = 0`),
    `Cache.save`.
  - _Why:_ definitions are evaluated in the empty environment when a module is
    loaded from its cache (`Cache.load`).
  - _Tests:_ [cache/let-record](test/cache/let-record.batt).

### Metavariables and unification

- **`unify` is only called on values of the same type**. In particular, the
  arguments of stuck eliminators, whose motives might differ, are compared
  without solving metavariables (`~solve:false`).
  - _Where:_ `unify`; any new rule has to preserve this.
  - _Why:_ unification does not take types into account, so that metavariables
    could otherwise be given ill-typed solutions, from which we could prove `⊥`.
  - _Tests:_ [fail/meta-ill-typed](test/fail/meta-ill-typed.batt),
    [fail/meta-ill-typed-list](test/fail/meta-ill-typed-list.batt),
    [fail/meta-ill-typed-path](test/fail/meta-ill-typed-path.batt),
    [fail/meta-blocked](test/fail/meta-blocked.batt),
    [fail/meta-import](test/fail/meta-import.batt).

- **Solutions of metavariables are in the expected universe**. Because of
  cumulativity, `unify` is only called on values of the same type up to universe
  levels, so that the levels of solutions are checked at the end of each
  declaration, before creating the corresponding constant. For this,
  metavariables, global definitions and opaque constants record their type. A
  metavariable standing for a type in a universe which is not known yet has type
  `Type Level.unknown`. The context of a metavariable is not recorded in it, but
  in the function checking its solution, which is registered in `metas`. All the
  metavariables occurring in elaborated terms thus have to be registered, i.e.
  created with `fresh_meta`. Other ones (created by pruning, or for path
  induction) only occur in values, and are checked as part of the solutions
  containing them.
  - _Where:_ `fresh_meta` registers the check, which is performed by
    `check_metas` (called by `finalize`). It uses `check_level` and `level` (the
    latter fails when the level cannot be determined).
  - _Why:_ with `id ∷ {A : U} → A → A`, the term `id U` would otherwise be
    accepted although its implicit argument is not in `U`.
  - _Tests:_ [meta-solutions](test/meta-solutions.batt),
    [fail/eq-universe](test/fail/eq-universe.batt),
    [fail/eq-universe-later](test/fail/eq-universe-later.batt),
    [fail/meta-universe](test/fail/meta-universe.batt),
    [fail/meta-universe-family](test/fail/meta-universe-family.batt),
    [fail/meta-universe-later](test/fail/meta-universe-later.batt),
    [fail/meta-universe-pair](test/fail/meta-universe-pair.batt),
    [fail/meta-universe-rec](test/fail/meta-universe-rec.batt).

- **Metavariables are only applied to the variables available in their context**,
  each one occurring once. Since solutions can only use those, a crisp
  metavariable cannot be solved with a non-crisp variable.
  - _Where:_ `fresh_meta`; `solve_meta` prunes the metavariables of solutions
    accordingly.
  - _Tests:_ [fail/crisp-implicit](test/fail/crisp-implicit.batt),
    [fail/crisp-implicit-tensor](test/fail/crisp-implicit-tensor.batt),
    [meta-pruning](test/meta-pruning.batt), [let-meta](test/let-meta.batt).

- **Constants do not contain unsolved metavariables**. All the metavariables and
  unification problems of a declaration are solved before the corresponding
  constant is created, and thus cannot be solved by later declarations. In a
  record nested in a term, this includes the ones of the surrounding term, to
  which the declarations can refer through the variables bound by a `let`.
  - _Where:_ `finalize`, called by `check_decls` when `k = 0` (no constant is
    created otherwise). When an elaboration is discarded, `metas` has to be set
    back to its previous value; since its type might still be used, `finalize`
    also looks for metavariables in the term and the type of the declaration.
    This is skipped for aliases of constants (such as opened fields), whose types
    have already been checked and are costly to read back.
  - _Why:_ the occurs check relies on it, see below. Moreover, an unsolved
    metavariable might have an empty type.
  - _Tests:_ [meta-scope](test/meta-scope.batt),
    [fail/meta-scope](test/fail/meta-scope.batt),
    [fail/meta-scope-later](test/fail/meta-scope-later.batt),
    [fail/meta-scope-record](test/fail/meta-scope-record.batt),
    [fail/meta-scope-record-abstract](test/fail/meta-scope-record-abstract.batt),
    [fail/unsolved-meta](test/fail/unsolved-meta.batt),
    [fail/unsolved-implicit](test/fail/unsolved-implicit.batt),
    [fail/unsolved-type](test/fail/unsolved-type.batt),
    [fail/unsolved-abstract](test/fail/unsolved-abstract.batt),
    [unsolved-discarded](test/unsolved-discarded.batt).

- **Solutions of metavariables are not cyclic**. The occurs check does not look
  into the body of definitions which are kept folded: by the previous invariant,
  those cannot contain the metavariable.
  - _Where:_ the occurs check in `solve_meta`.
  - _Why:_ we could otherwise have `n ≡ succ n` for some `n`, from which we could
    prove `⊥`.
  - _Tests:_ [fail/meta-cyclic](test/fail/meta-cyclic.batt),
    [fail/meta-scope-cyclic](test/fail/meta-scope-cyclic.batt).

- **Metavariables are only solved through `Unification.set`**, which records them
  in the trail.
  - _Where:_ `Unification`.
  - _Why:_ `Unification.restore` could otherwise not undo tentative unifications.
  - _Tests:_ none specifically.

- **Stuck eliminators are not η-expanded**: the η-rules only apply to eliminators
  with an empty spine.
  - _Where:_ `unify_whnf`.
  - _Why:_ unification would loop.
  - _Tests:_ [fail/eta-stuck-eliminator](test/fail/eta-stuck-eliminator.batt),
    [fail/eta-stuck-eliminator-hole](test/fail/eta-stuck-eliminator-hole.batt),
    [fail/eta-stuck-eliminator-sigma](test/fail/eta-stuck-eliminator-sigma.batt).

### Records and modules

- **Private fields are in the value of a record but not in its type**, since later
  fields might refer to them.
  - _Where:_ `check_decls`.
  - _Tests:_ [qualifiers](test/qualifiers.batt),
    [record-qualifiers](test/record-qualifiers.batt),
    [fail/private](test/fail/private.batt),
    [fail/private-open](test/fail/private-open.batt),
    [fail/record-private](test/fail/record-private.batt).

- **The type of a record only contains the last declaration of each field**. In
  particular, a field shadowed by a private one is not accessible anymore.
  - _Where:_ `check_decls`.
  - _Why:_ projections compute to the last field with the given name (`V.app`).
    Otherwise, a field could get the type of another one, from which we could prove
    `⊥`.
  - _Tests:_ [record-shadow](test/record-shadow.batt),
    [fail/record-private-shadow](test/fail/record-private-shadow.batt),
    [fail/private-shadow](test/fail/private-shadow.batt).

- **`open` does not create constants**: the opened fields are aliases, and the
  ones already bound to the same value are not declared again.
  - _Where:_ the `Open` case of `check_decls`, `V.same_head`.
  - _Why:_ the number of declarations would otherwise blow up along imports.
  - _Tests:_ [open-opaque](test/open-opaque.batt) (which has to be checked by
    hand, see the instructions there).

- **Options which change what is accepted are recorded in cached modules**.
  - _Where:_ `Cache.options`, to be updated when adding such an option.
  - _Why:_ a module checked with other options could otherwise be reused.
  - _Tests:_ none.
