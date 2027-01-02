# TODO

## Separate preterms, elaborated terms and terms

The type `Term.t` is currently used for three different things:

- **preterms**, given by the user: variables are names, implicit arguments can be
  omitted, and there can be holes, clauses, etc.
- **elaborated terms**, produced by `check` and `infer`: variables are de Bruijn
  indices, implicit arguments are inserted, constants are resolved (`Global`,
  `Opaque`), eliminators are annotated with their type (`Cast`), and there can be
  metavariables which are not solved yet,
- **terms**, obtained by reading back the solutions of metavariables in order to check
  them: these are elaborated terms without metavariables.

Having one type for each would be cleaner: the types would ensure that we do not mix
them up, whereas we currently rely on conventions (e.g. `check` is not supposed to be
given a `Var'`).

In particular, solutions of metavariables (see "Checking solutions" in
[IMPLEMENTATION.md](IMPLEMENTATION.md)) could be checked directly as terms, instead of
being disguised as preterms in order to be given to `check`. We could thus remove

- `Term.to_preterm`, which gives names back to variables,
- the flag `rechecking`, which disables the insertion of implicit arguments,
- the flag `Term.Position.enabled`, since terms would have no position to look up,
- the rules of `check` and `infer` for constructions which cannot be written by the
  user (`Cast`, `Global`, etc.).

The drawback is that we would essentially have to implement type checking and inference
twice: once for preterms (elaboration), and once for terms. The second one would be
simpler (no implicit arguments, metavariables, or clauses), and could share contexts,
evaluation and conversion with the first one. However, each typing rule would still have
to be written twice, including the delicate parts (splitting of contexts, crispness,
universe levels), and both versions would have to be kept in sync.

On the other hand, the checker for terms could be used on whole declarations, and not
only on the solutions of metavariables: we would then not have to trust elaboration
anymore.
