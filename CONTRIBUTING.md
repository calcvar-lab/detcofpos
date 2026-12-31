# Contributing

This repository accompanies the paper *Lower semicontinuity and relaxation under the
positive determinant constraint in dimension three* by O. Anza Hafsa and J.-P. Mandallena. The Lean statements follow the version of the paper in [`paper/`](paper/). We welcome:

* reports of errors in the paper, in the Lean statements or in the correspondence given by
  [`lean/REGISTRY.md`](lean/REGISTRY.md);
* reports of build failures (please give the output of `lake build` and your platform);
* proposals that simplify a proof or follow a change of Mathlib.

Please open an issue on GitHub before preparing a pull request, so that we can discuss the change.

## Rules for the Lean code

* Use the Lean version and the Mathlib revision pinned by `lean/lean-toolchain` and
  `lean/lake-manifest.json`.
* Never use `sorry`, `admit`, `native_decide` or new `axiom` declarations.
* Do not change a statement that formalizes a result of the paper unless it differs from the
  paper; in that case, explain the difference in the issue.
* Do not add an unproved hypothesis to a final statement.
* For every new or changed declaration, update its row in `lean/REGISTRY.md`.
* State in the docstring what is not proved when a lemma is only a partial step.

## Checks

Run from the `lean/` folder:

```sh
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
```

Each line printed by the last command must list only the axioms `propext`, `Classical.choice`
and `Quot.sound`.
The continuous integration (`.github/workflows/lean_action_ci.yml`) runs the same checks and
rejects any `sorry`, `admit` or `native_decide`, and any `axiom` declaration, in the sources.
