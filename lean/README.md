# DetCofPos: Lean 4 formalization

Formalization of the theorems of “Lower semicontinuity and relaxation under the positive determinant
constraint in dimension three” and of the results on which they rest. The correspondence with the article, statement
by statement, is in [`REGISTRY.md`](REGISTRY.md).

| Article | Declaration | File |
|---|---|---|
| Theorem 1 (i) | `corollary_relB` | [`Final.lean`](DetCofPos/Final.lean) |
| Theorem 1 (ii) | `corollary_lsc` | [`Final.lean`](DetCofPos/Final.lean) |
| Theorem 1 (iii) | `Paper.lsc_iff` | [`Paper/Necessity.lean`](DetCofPos/Paper/Necessity.lean) |
| Corollary 1 (i) | `Paper.exists_minimizer` | [`Paper/Existence.lean`](DetCofPos/Paper/Existence.lean) |
| Corollary 1 (ii) | `Paper.det_pos_of_minimizer` | [`Paper/Existence.lean`](DetCofPos/Paper/Existence.lean) |
| Corollary 2 | `Paper.envelope` | [`Paper/Envelope.lean`](DetCofPos/Paper/Envelope.lean) |
| Corollary 3 (i) | `Paper.strong_liminf` | [`Paper/Strong.lean`](DetCofPos/Paper/Strong.lean) |
| Corollary 3 (ii) | `Paper.relaxed_min` | [`Paper/Strong.lean`](DetCofPos/Paper/Strong.lean) |
| Example 2 | `Paper.exists_nonpolyconvex` | [`Paper/Nonpoly.lean`](DetCofPos/Paper/Nonpoly.lean) |
| Example 3 | `Paper.exists_frameIndifferent_of` | [`Paper/Objective.lean`](DetCofPos/Paper/Objective.lean) |
| Theorem 2 | `Paper.relax` | [`Paper/Relax.lean`](DetCofPos/Paper/Relax.lean) |
| Theorem 3 | `rtFilling` | [`RT/Theorem.lean`](DetCofPos/RT/Theorem.lean) |
| Theorem 4 | `corollary_iSup` | [`Final.lean`](DetCofPos/Final.lean) |
| Proposition 1 | `lsc_of_relB_eq` | [`Lsc.lean`](DetCofPos/Lsc.lean) |
| Remark 3 | `Paper.cellB_eq_iff_lsc` | [`Paper/General.lean`](DetCofPos/Paper/General.lean) |

Remark 1 (approximation by diffeomorphisms), Remark 2 (boundary values prescribed on a part of the boundary),
Remark 4 (local Lipschitz continuity of `Z_p W` without the condition `2/s + 1/q < 1`) and Remark 5 (a map of the class `V(T, δ₀)` which is constant on a segment, for `3/s + 2/q > 1` and `6/p + 2/q > 1`) of the article are not formalized.
Under the condition `2/s + 1/q < 1` the local Lipschitz continuity is proved (`Paper.cellZ_locLip`).
Proposition 6 (`Paper.exists_chart`) is proved in Lean by another method than in the article. The statements of the
appendices are not formalized. The library also contains results of an earlier version of the article, on subsets of the
lattice and on surfaces made of bricks (`GridTop.exists_net`, `Paper.exists_net`, `Paper.exists_solid`,
`Paper.prop_sphere`, `Paper.lem_alex`). They are proved, and they have no corresponding statement in the present article
(see [`REGISTRY.md`](REGISTRY.md)).

**The condition on the exponents.** The article assumes `p > 3`, `q > 0` and `2/s + 1/q < 1` (`WeakRegime`,
[`Weak/Regime.lean`](DetCofPos/Weak/Regime.lean)). The extension estimate is `exists_fillJ_le_weak` ([`Weak/Fill.lean`](DetCofPos/Weak/Fill.lean)).
Example 3 has the additional hypothesis `q (1 - 2/p) > 2/3`. The library also contains the proof of an earlier version of the article, under the
stronger condition `3/s + 2/q < 1` (`Regime`, `Regime.weak`), where the inverse map is continuous: `fillJ_le_of_hypG`, `Paper.shell_inverse`,
`Paper.exists_select`, `Paper.exists_system` and `Paper.exists_frameIndifferent`.

**The case without the cofactor term.** [`Paper/NoCof.lean`](DetCofPos/Paper/NoCof.lean) states and proves the results for the
growth `|F|^p + (det F)^{-q}` under the condition `4/p + 1/q < 1`. They follow from the results above with `s = p/2`
(`Paper.boundsDet_iff`, `Paper.regimeDet_iff`).

| Article, without the term in `cof F` | Declaration |
|---|---|
| Theorem 1 (i), (ii), (iii) | `Paper.det_relB`, `Paper.det_lsc`, `Paper.det_lsc_iff` |
| Theorem 2 | `Paper.det_relax` |
| Theorem 3 | `Paper.det_rtFilling` |
| Theorem 4 | `Paper.det_iSup` |
| Proposition 1 | `Paper.det_lsc_of_relB_eq` |
| Corollary 1 (i), (ii) | `Paper.det_exists_minimizer`, `Paper.det_pos_of_minimizer_det` |
| Corollary 2 | `Paper.det_envelope` |
| Corollary 3 (i), (ii) | `Paper.det_strong_liminf`, `Paper.det_relaxed_min` |
| Examples 1, 2, 3 | `Paper.cellZ_HDet`, `Paper.det_exists_nonpolyconvex`, `Paper.det_exists_frameIndifferent` |

## Contents

* `Density.lean`, `Filling.lean`: the definitions of the article (`H`, `Z_p W`, `B W`, the class `V(T, δ)`, `J`, `Φ_N`).
* `RT/`: the immersion of the solid torus with holes and the gluing (Sections 6 to 8 and 10 of the article).
* `CT/`: the contraction, and the inverse map for `3/s + 2/q < 1`.
* `Sel/`: the lattice and the polyhedral surface (Section 14), and the choice of the spheres for `3/s + 2/q < 1`.
* `Brick/`: the bijection between the paving by bricks and the dual cells of the Kuhn triangulation (results of an earlier version of the article).
* `Alexander/`, `Disc/`, `Constructible.lean`: charts of the ball bounded by a triangulated sphere (Section 14).
* `Paper/`: the lemmas and propositions in the form of the article, the relaxation theorem (Section 9),
  the necessity of the quasiconvexity, the existence of minimizers, Corollaries 2 and 3 and Examples 2 and 3 (Sections 2, 3, 5 and 9).
* `Weak/`: the extension estimate (Sections 11 to 13): the inverse map almost everywhere and the connected inverse images
  (`WeakInverse.lean`), the continuity of the inverse on spheres (`Section*.lean`), the polyhedra in the source (`Source*.lean`) and the
  filling (`Reverse*.lean`, `Fill.lean`).
* `Annulus/`, `Compat.lean`: charts of the annuli (Section 15).
* `Analysis/`, `Common/`, `External/`: analysis, and files which come from other projects (see [`NOTICE`](NOTICE)).

## Names used in the comments

Some comments refer to the working notes which preceded the article. These notes are not distributed. Their
numbering is not the numbering of the article.

| Tag | Subject | Sections of the article |
|---|---|---|
| `[RT]` | immersion with holes and gluing | 6 to 8, 10 |
| `[CT]` | contraction, systems of spheres, compatibility of the charts | 11, 12, 15 |
| `[v2]` | choice of the spheres, triangulations, charts of the annuli | 13 to 15 |
| `[Alex]` | charts of the ball bounded by a triangulated sphere | 14 |

A comment which says that a hypothesis “is not proved here” concerns the file or the lemma where it stands. The theorems
listed above have no such hypothesis.

## Commands

    lake exe cache get
    lake build
    lake env lean scripts/CheckAxioms.lean
    scripts/check_nanoda.sh <lean4export> <nanoda_bin>

The versions of Lean and Mathlib (v4.33.0) are pinned by `lean-toolchain` and `lake-manifest.json`.

License: Apache 2.0 (`LICENSE`, copyright notice and provenance in `NOTICE`).
