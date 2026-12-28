Notes for people working on the code of BATT. The language itself is described in
[doc/language.md](doc/language.md).

# Type theory

## Crisp variables

A context (`Context.t`) has two parts: a list of crisp variables, declared with
`∷`, and a bunch (`Bunch.t`) of normal ones, declared with `:`. A term is _crisp_
when it can be typed with an empty bunch, i.e. when it only uses crisp variables.
There is no separate judgment for this: when a term has to be crisp, it is checked
in the context where the bunch has been emptied (`Context.crisp`). Its normal
variables are still in the environment, but have no type in the context, so that
using them is an error ("variable x is not crisp and cannot be used here").

**Where crispness is required.** The bunch is emptied when checking

- the argument of a function `(x ∷ A) → B`, as well as the type `A`;
- the body and the type of a crisp `let` or declaration;
- `A` in `♭A` and `t` in `𝄫t`;
- `A` and `B` in `A ⨂ B`;
- `A` in the lax arrows `(x : A) →ₗ B` and `(x : A) →ᵣ B`. With the option
  `--crisp-arrow-target`, `B` cannot use the normal variables either, apart from
  `x`.

In particular, the type of a crisp variable is always crisp, so that it still makes
sense once the bunch is emptied.

**Where crisp variables come from.** They are bound by the abstractions of type
`(x ∷ A) → B`, by the crisp `let`s and declarations, and by the pattern `𝄫x`. The
crispness is recorded in Π-types (`V.Pi`), but not in abstractions: `λ x . t` binds
a crisp variable or not depending on the type against which it is checked.
Crispness is never guessed: with `x` crisp, `let z : B = x in 𝄫z` is rejected, and
`z` has to be declared with `∷`. The exception is for declarations, which are crisp
as soon as the bunch is empty, and thus always at toplevel.

**Function types.** The types `(x : A) → B` and `(x ∷ A) → B` are not convertible,
and there is no subtyping between them. Given `f : A → B`, we have to write
`λ x . f x` in order to obtain a function of type `(x ∷ A) → B`.

**Elimination of crisp arguments.** When a function `(x ∷ A) → B` is defined by
matching on its argument, the variables of the pattern are crisp too, e.g. `a` and
`b` in `(a , b)` or `(a ⊗ b)`. There are two subtleties, without which we could
show that types are discrete:

- an induction hypothesis (`rec`) is the result of the elimination, and can thus
  depend on the normal variables of the context, even if the argument is crisp. It
  is only crisp when the bunch is empty (`ih_crispness`), see
  [fail/crisp-nat-hypothesis](test/fail/crisp-nat-hypothesis.batt) and
  [fail/crisp-list-hypothesis](test/fail/crisp-list-hypothesis.batt);
- in a path induction, if the endpoint `y` is crisp then the path `p : x ≡ y` has to
  be crisp too, see
  [fail/crisp-path-induction](test/fail/crisp-path-induction.batt). The forms which
  are accepted are in [crisp-induction](test/crisp-induction.batt).

**Tensors.** In order to check `t ⊗ u`, or the application of a lax function, the
bunch is split in two parts according to the variables used on each side
(`Context.split`, see [below](#bunched-contexts)). Crisp variables are ignored there: they are kept on both sides,
and can thus be used by both `t` and `u`. This is computed on the terms before they
are elaborated, where a `_` does not use any variable: if `t` is `_`, it is checked
with an empty bunch and can only be solved with a crisp term. For instance,
`_ ⊗ y ≡ x ⊗ y` can be proved by `refl` when `x` is crisp, but not otherwise.

**Metavariables.** Values do not record whether variables are crisp, so that
unification cannot check it. Instead, a metavariable created in a context whose
bunch was emptied is only applied to the crisp variables, and its solution cannot
use other ones, see [below](#metavariables-and-unification). Constants are not
arguments of metavariables, which is why they all have to be crisp.

See also the [corresponding invariants](#declarations-and-crispness).

## Bunched contexts

The normal variables of a context form a tree (`Bunch.t`), whose leaves are
declarations and whose nodes are either cartesian, `Γ , Δ` (`Prod`), or tensors,
`Γ ⊗ Δ` (`Tens`). In both cases, all the variables can be used: the type of a
variable is looked up in the whole tree (`Bunch.assoc_opt`), and unused variables are
simply ignored, since the theory is affine. The structure only matters when the
context has to be split, as explained below. It is ordered: `Γ ⊗ Δ` and `Δ ⊗ Γ`
are different.

**Extending the bunch.** With `Γ` the current bunch, the new variables are added as
follows:

| Term | Type | Bunch |
|------|------|-------|
| `λ x . t` | `(x : A) → B` | `Γ , x : A` |
| `λ x . t` | `(x : A) →ᵣ B` | `Γ ⊗ x : A` |
| `λ x . t` | `(x : A) →ₗ B` | `x : A ⊗ Γ` |
| `λ (x , y) . t` | `A × B → C` | `(Γ , x : A) , y : B` |
| `λ (x , y) . t` | `A × B →ᵣ C` | `Γ ⊗ (x : A , y : B)` |
| `λ (x ⊗ y) . t` | `A ⨂ B → C` | `Γ , (x : A ⊗ y : B)` |
| `λ (x ⊗ y) . t` | `A ⨂ B →ᵣ C` | `Γ ⊗ (x : A ⊗ y : B)` |

and symmetrically for the other patterns with `→ₗ`. The variables bound by a (normal)
`let`, a declaration or a Σ-type are added as in the first line. The bodies of types
`(x : A) →ᵣ B` and `(x : A) →ₗ B` are checked in the same bunch as the ones of the
corresponding abstractions.

**Splitting.** A term `t ⊗ u` is typed in `Γ` when there are `Γ₁` and `Γ₂` such
that `t` is typed in `Γ₁`, `u` in `Γ₂`, and `Γ` can be turned into `Γ₁ ⊗ Γ₂` by
using associativity, units and weakening. In particular, `Γ , Δ` cannot be turned
into `Γ ⊗ Δ`. Those are computed by `Bunch.split`, from the variables used in `t`
and `u`:

- a normal variable cannot be used by both `t` and `u`;
- if one of them uses no normal variable, the other one gets the whole bunch;
- in `Δ₁ ⊗ Δ₂`, if `t` only uses `Δ₁` and `u` only uses `Δ₂`, we have found the two
  parts. Otherwise, one of the two components is used by both `t` and `u`: it is
  split recursively, and the other one is given to the corresponding side, by
  associativity;
- in `Δ₁ , Δ₂`, all the variables have to be in the same component, in which we
  look for the splitting. The other component is discarded.

Tests can be found in [split](test/split.batt),
[split-crisp](test/split-crisp.batt),
[fail/diag-tens](test/fail/diag-tens.batt),
[fail/swap-tens](test/fail/swap-tens.batt) and
[fail/prod-to-tens](test/fail/prod-to-tens.batt).

Since variables are the only thing considered, splitting does not see that a
variable bound by a `let` comes from one side of a tensor. For instance, after
matching on `x ⊗ y`, the term `let z : A = x in z ⊗ y` is rejected, because its
bunch is `(x : A ⊗ y : B) , z : A`. For the same reason, a component of a tensor
cannot be generalized with a cartesian binder: a lax arrow has to be used instead,
see [tens-elim-curry](test/tens-elim-curry.batt) and
[fail/tens-elim-shadow](test/fail/tens-elim-shadow.batt).

**Lax functions.** Applying `f : A →ᵣ B` to `a` splits the bunch, with `f` on the
left and `a` on the right (the other way round for `→ₗ`). A cartesian variable `f`
can thus not be applied to another one:

```
app ∷ {A B ∷ U} (f : A →ᵣ B) → A → B
app f x = f x     -- rejected: f and x are not separated
```

This is accepted if `f` is crisp, or if the second arrow is `→ᵣ`.

We only know that a function is lax once its type is inferred, which is done in the
whole context. The function is thus elaborated twice (see the `App` case of
`infer`): the first elaboration is discarded, along with its metavariables, and the
function is checked again in its part of the context. The time needed to check
`f a₁ … aₙ`, where `f` is a lax function with `n` arguments, is thus exponential in
`n`: the number of calls to `unify` doubles with each argument.

## Metavariables and unification

A metavariable stands for a term which has to be found by the type checker. It
comes from a `_`, from an implicit argument, or from a type which is not given
(e.g. the one of `x ≡ y`, or of the elements of `nil`). They are solved by
unification: `unify` compares two values, and instantiates metavariables in order
to make them equal. A hole `?` is not a metavariable: it is never solved, and
is only equal to itself.

**Representation.** A metavariable (`V.meta`) has a type and a mutable `value`,
which is empty until it is solved. `fresh_meta` applies it to the variables
available in the context where it is created, and its solution is a closed term,
which abstracts over those. For instance, in the context `x : A, y : B`, a `_` is
elaborated to `?0 x y`, and solving it with `f y` sets `?0` to `λ x0 x1 . f x1`.
Only variables are kept: names bound by a `let` are expressed in terms of them.
Solutions are not substituted in terms: `V.force` and `V.force_meta` unfold them
when a value is inspected, and also resume the eliminators which were blocked by
the metavariable (`V.unblock`).

**Implicit arguments.** The type checker inserts a `_` for each implicit argument
of a function which is applied to an explicit one, and when a function with
implicit arguments is given where an explicit function is expected. This is not
done otherwise: given `e ∷ {A : U} → list A`, we have to write `e {_}` and not `e`
where a `list ⊤` is expected. Conversely, implicit abstractions are added when
checking against an implicit function type.

**Solving.** In order to solve `?0 x y = t`, the arguments of the metavariable have
to be distinct variables (this is Miller's _pattern unification_), in which case
the only solution is `λ x y . t`. This is performed by `solve_meta`, which
computes the renaming from the arguments to the variables of the solution, and
applies it to `t`. While doing so,

- it fails if `t` contains `?0` (_occurs check_), or a variable which is not among
  the arguments (a variable occurring multiple times in the arguments is accepted
  as long as `t` does not contain it);
- if `t` contains another metavariable applied to such a variable, the latter is
  removed from its arguments, by solving it with a new metavariable applied to the
  other ones only (_pruning_);
- definitions are kept folded, unless their arguments cannot be renamed.

**Deferred problems.** A problem which cannot be solved yet is put aside
(`Unification.defer`) when solving other metavariables might help:

- both sides are distinct metavariables, as in `?0 x = ?1 y`;
- an argument is itself a metavariable, as in `?0 ?1 = t`;
- an eliminator is blocked by a metavariable, as in `fst ?0 = t`, and the two sides
  are not already equal.

When both sides are the same metavariable, we simply unify the arguments: `?0 x = ?0 y`
fails, although `?0` could be a constant function.

After each unification, `unify` solves the deferred problems which are not stuck
anymore. Since there can be thousands of those, `Unification` records the
metavariables on which each one is waiting, and only considers it again once one
of them is solved. At the end of each declaration, `finalize` checks that no
problem and no unsolved metavariable is left. While a module is imported, the
problems of the importing one are set aside (`Unification.suspend` and `resume`).

When a deferred problem turns out to have no solution, the error is reported at
the term being checked at this point, and not at the one it comes from. This can
give messages such as `term has type P a but P a expected`.

**Definitions.** Unfolding definitions is costly, and loses information: `?0` can
be found from `f ?0 = f x`, but often not once `f` is unfolded. When both sides are
the same definition, `unify` thus begins with the arguments. If this fails, the
metavariables solved in between are reset (`Unification.save` and `restore`), and
the definitions are unfolded. If the definitions are different, the most recent
one is unfolded first, since it might be defined from the other one. A
metavariable is solved with the folded definition.

This is only a heuristic when the definition is not injective. With `const x y = x`,
the problem `const a ?0 = const a b` is solved by taking `b` for `?0`, although any
other value would do. We do not come back on this choice if it makes a later
problem fail, or if the unification of the arguments was deferred and fails
afterward.

**Types.** Unification is directed by types: `unify` takes as argument the common type
of the two values, and computes the ones of their components while going through
them. This is what allows for the η-rule of the unit type, and gives the way
variables are bound (see below). For the arguments of a variable or a constant, we use
the type of the latter. For those of a stuck eliminator, we need to know its motive:
when elaborating an eliminator, `check` annotates it with its type (`T.Ann`, see
`annotate`), which is kept in values (the argument of type `V.ty`) and in cached
modules. The types are computed lazily, because they are most often not needed.

The type is sometimes not known (it is `None`), e.g. for the arguments of a
metavariable or a hole, or when the annotation of an eliminator was dropped because it
uses variables which are not available in the solution of a metavariable. We are then
pessimistic: the η-rule for the unit type is not applied, and the variables which are
bound cannot be used in solutions.

The types of two stuck eliminators might differ, even when they are applied to the
same arguments. We first compare them without solving metavariables
(`~solve:false`). If this fails, the problem is deferred when it is blocked by a
metavariable (`fst z = fst ?0` does not imply that `?0` is `z`). Otherwise, we
unify their types, and then their arguments.

**Bound variables.** In order to solve `?F x = t` with `λ x . t`, the variable `x`
has to be bound in the type of `?F` as it is in the equation: `x` might be crisp in
the latter and not in the former (which would give a function `A → ♭A`), be on
another side of a tensor, or have a type in a smaller universe. For this, `unify`
maintains a _scope_ (`Scope`), which records for each variable its type, whether it is
crisp, and its relation with older variables: `Cartesian` for `z , x`, `Tensor` for
`z ⊗ x` or `x ⊗ z`, and `Unrelated` when they are not in a same context. As opposed to
contexts, variables are never removed from scopes. The scope of the context where a
metavariable was created is recorded in `Arguments.metas`, and `Arguments.check`
compares it, along with the type of the metavariable, with the scope of the equation:

- a crisp variable has to be crisp in the metavariable;
- when the type of a variable is a universe, it cannot be smaller in the equation
  than in the metavariable (`Arguments.check` supposes that the types are otherwise
  equal, since both sides of the equation are well-typed);
- two non-crisp variables have to be in the same relation, unless they are in a
  product in the equation (which is the most restrictive one).

Only the variables which are used in the solution are considered. This also applies
to the variables of the context of the metavariable, since those can be replaced: with
`F = λ x . ?0 x`, the problem `F y = t` amounts to `?0 y = t`. When the type of
the metavariable is itself blocked by a metavariable, the problem is deferred until
the latter is solved (`Blocked`).

**Conversion.** `unify` is also what decides whether two types are equal, there is
no separate function for this. In addition to computation, it handles the η-rules
for functions, for functions out of Σ (as well as those out of tensors with
`--unsafe-eta`) and for the unit type, and the laws of the interval, which is a
distributive lattice (`interval_le`). By the η-rule of the unit type, two values of
type `⊤` are always equal, as well as two functions with values in `⊤`: this is only
tried after comparing the values, because the type has to be computed. For the same
reason, the eliminator of `⊤` computes on any argument (see `V.app`), and not only on
`tt`. There is no η-rule for pairs, so that two variables of type `A × ⊤` are not
equal when their first projections are.

**Debugging.** The `--debug` option shows each unification (`UNIFY`) and solution
(`META`), as well as the reasons for failures (`CLASH`, `OCCURS`, `ESCAPED`,
`DUPLICATE`). The number of metavariables, deferred problems and backtracks is
displayed in the final statistics.

See also the [corresponding invariants](#metavariables-and-unification-1).

## Universes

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

- for variables, definitions, opaque constants and stuck eliminators, it is read off
  their type, which is why those are recorded (`Scope`, `global.ty`, `Opaque.ty` and
  the annotations of eliminators);
- for type formers, it is computed as above.

For instance, the level of a type defined by induction is the one of its motive,
whatever the branches are. When the type of an eliminator is not known (see
[above](#metavariables-and-unification)), `level` fails and the solution is rejected.

**Unknown levels.** A metavariable records the type against which it is checked.
When there is none (`_` is inferred), this type is itself a metavariable, whose
universe is not known: it has type `Type Level.unknown`, which accepts solutions
at any level. This level cannot be written by the user (`Level.of_int` rejects it,
see [fail/universe-overflow](test/fail/universe-overflow.batt)), nor reached from
below: `Level.succ` fails instead (see
[fail/universe-succ](test/fail/universe-succ.batt) and
[fail/universe-succ-eq](test/fail/universe-succ-eq.batt)). Otherwise, the universe
above the largest one would contain itself.

There are two situations where a type is commonly left implicit:

- in `x ≡ y`, the level of the type is computed after checking `x` and `y`, which
  usually determine it. If it is still not known then, we suppose that the type is
  in `U`, by unifying it with a metavariable of type `U`: this is checked at the
  end of the declaration, as for other metavariables. For instance,
  `let p : _ ≡ _ = q in tt` is rejected when `q` has type `U ≡ U`;
- a `_` given where a type is expected (e.g. `y ∷ _`) always stands for a type in
  `U`, because `check_type` unifies its type with `Type 0`.

See also the [corresponding invariant](#metavariables-and-unification-1).

# Invariants

Properties which the code relies on, and has to preserve. For each one, we give
the place where it is enforced, the reason why it is needed, and the tests which
should break when it does not hold (files in `test/` have to be accepted, those
in `test/fail/` have to be rejected). Places are given by function names, in
`src/lang.ml` unless specified otherwise.

When adding an invariant, please also add a test for it. The ones which are known
not to be fully satisfied are marked with ⚠.

## Declarations and crispness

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

## Variables and contexts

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

## Terms and values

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

## Metavariables and unification

- **`unify` is only called on values of the same type**, which is the one given as
  argument (or `None` if it is not known). The arguments of stuck eliminators are
  compared without solving metavariables (`~solve:false`), unless the types of the
  eliminators were unified before.
  - _Where:_ `unify`, `eliminators`; any new rule has to preserve this.
  - _Why:_ metavariables could otherwise be given ill-typed solutions, from which we
    could prove `⊥`. The η-rule for the unit type would also identify any two values
    if they were given with the wrong type.
  - _Tests:_ [meta-stuck](test/meta-stuck.batt),
    [eta-unit](test/eta-unit.batt),
    [fail/eta-unit-list](test/fail/eta-unit-list.batt),
    [fail/eta-unit-fun](test/fail/eta-unit-fun.batt),
    [fail/meta-ill-typed](test/fail/meta-ill-typed.batt),
    [fail/meta-ill-typed-list](test/fail/meta-ill-typed-list.batt),
    [fail/meta-ill-typed-path](test/fail/meta-ill-typed-path.batt),
    [fail/meta-blocked](test/fail/meta-blocked.batt),
    [fail/meta-import](test/fail/meta-import.batt).

- **Variables used in solutions are bound in the same way in the metavariable and in
  the equation**, or in a more permissive way in the metavariable. Every rule of
  `unify` going under a binder thus has to extend the scope accordingly, and every
  metavariable has to be registered along with its scope.
  - _Where:_ `Arguments.check`, called by `solve_meta`; `Scope`, which is maintained by
    `Context` and `unify` (`binder`, `binder2`); `Arguments.register`, called by
    `fresh_meta` and for path induction, and `Arguments.register_pruned`. `solve_meta` fails with an
    assertion if a metavariable is not registered.
  - _Why:_ we could otherwise define `A → ♭A`, `A → A ⨂ A`, or embed `U` into a type in
    `U` (from which we can prove `⊥` by Hurkens' paradox).
  - _Tests:_ [meta-solutions](test/meta-solutions.batt),
    [fail/meta-binder-universe](test/fail/meta-binder-universe.batt),
    [fail/meta-binder-hurkens](test/fail/meta-binder-hurkens.batt),
    [fail/meta-binder-crisp](test/fail/meta-binder-crisp.batt),
    [fail/meta-binder-tensor](test/fail/meta-binder-tensor.batt),
    [fail/meta-binder-lax](test/fail/meta-binder-lax.batt),
    [fail/meta-binder-side](test/fail/meta-binder-side.batt),
    [fail/meta-context-crisp](test/fail/meta-context-crisp.batt),
    [fail/meta-context-universe](test/fail/meta-context-universe.batt).

- **Elaborated eliminators are annotated with their type**.
  - _Where:_ `annotate`, called by `check`; `V.eval`, `V.reify` and `solve_meta`
    preserve annotations.
  - _Why:_ the arguments of stuck eliminators could otherwise not be unified, and
    their level would not be known.
  - _Tests:_ [meta-stuck](test/meta-stuck.batt),
    [meta-solutions](test/meta-solutions.batt).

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
    [fail/meta-universe-rec](test/fail/meta-universe-rec.batt),
    [fail/meta-universe-rec-app](test/fail/meta-universe-rec-app.batt).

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

## Records and modules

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
