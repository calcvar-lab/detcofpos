# Lower semicontinuity and relaxation under the positive determinant constraint in dimension three

O. Anza Hafsa and J.-P. Mandallena.

Article, Lean 4 formalization and visual paper. The article considers, in dimension three, Borel energy densities
comparable to `|F|^p + |cof F|^s + (det F)^{-q}` if `det F > 0` and equal to `+∞` otherwise, where `p > 3`,
`s, q > 0` and `2/s + 1/q < 1`, for example `s = 3` and `q > 3`. It proves that the energy is sequentially weakly lower semicontinuous in `W^{1,p}` on every bounded
open set if and only if the density is `W^{1,p}`-quasiconvex. This gives the existence of minimizers for boundary data
of finite energy, and a partial answer to a problem of Ball. Without quasiconvexity, the relaxed energy is the integral
of the Dirichlet cell value of the density.

| Folder | Content |
|---|---|
| [`paper/`](paper/) | The article, [`detcofpos.pdf`](paper/detcofpos.pdf) |
| [`lean/`](lean/) | Lean 4 / Mathlib formalization, library `DetCofPos` (see [`lean/README.md`](lean/README.md)) |
| [`visual-paper/`](visual-paper/) | Interactive reading of the article: the text at three depths, previews of the cross-references, interactive figures, the dependency atlas and the Lean status of each result. Open [`visual-paper/index.html`](visual-paper/index.html) in a browser |

[`lean/REGISTRY.md`](lean/REGISTRY.md) gives the correspondence between the article and the Lean declarations,
[`formalization.yaml`](formalization.yaml) the metadata of the formalization, and
[`CONTRIBUTING.md`](CONTRIBUTING.md) explains how to report errors. The visual paper links to the Lean sources
through the relative path `../lean/`: the folders should stay side by side.

## What is verified in Lean, and what is not

All the theorems of the article are proved in Lean, without admitted statements: the characterization of weak lower semicontinuity (Theorem 1), the relaxation theorem (Theorem 2), the reduction to an extension estimate (Theorem 3) and the extension theorem (Theorem 4). The existence of minimizers (Corollary 1), the description of the cell value (Corollary 2), the relaxation for the strong convergence and with forces (Corollary 3), the density which is not polyconvex (Example 2) and the frame-indifferent density (Example 3) are also proved in Lean. The proofs use only the three standard axioms of Lean, `propext`, `Classical.choice` and `Quot.sound`. The other numbered statements of Sections 1 to 15 are also proved in Lean, except the remarks. Remark 3, on the equivalence without growth or coercivity, is proved in Lean.

**Two proofs of Proposition 6.** Under its hypotheses, this proposition gives a polyhedral sphere close to a given topological sphere, and a chart of the region that it bounds, with constant `exp(C M^e)`. The integer `M` is explicit, and `C` and `e` are absolute constants. The proposition has two proofs.

| | Surface | Main steps |
| --- | --- | --- |
| Lean | subdivided Kuhn triangulation | shear with integral coefficients, removal of cones, cuts by discs |
| Article | faces of cubes | approximation theorem of Bing, cuts by discs, then balls glued along a tree |

The proof in the article was chosen because it is easier to read. It does not use the formalization.

**The statements of the appendices are not formalized.** They are used only in the written proof of Proposition 6. An error in one of them could affect this written proof, but none of the theorems verified in Lean.

Remark 1, on the approximation by diffeomorphisms, Remark 2, on boundary values prescribed on a part of the boundary, and Remark 4, on the local Lipschitz continuity of `Z_p W` without the condition `2/s + 1/q < 1`, are not formalized.

The theorems concern densities with the two-sided growth of the article, for `2/s + 1/q < 1`. Parts (i) and (ii) of Theorem 1 and Corollary 1 assume `Z_p W = W`. They are a partial answer to Ball's question, and do not answer it in general.

The proof of Theorem 4 uses the inverse map almost everywhere, in `W^{1,σ}` with `σ > 2`, and its continuity on almost every sphere. Its Lean
version is in [`lean/DetCofPos/Weak`](lean/DetCofPos/Weak). Example 3 also assumes `q (1 - 2/p) > 2/3`, which holds for `q ≥ 2`. The library also
contains the proof of an earlier version of the article, under the stronger condition `3/s + 2/q < 1`, where the inverse map is continuous.

Remark 5 gives, for `3/s + 2/q > 1` and `6/p + 2/q > 1`, a map of the class `V(T, δ₀)` which is constant on a segment. It is not formalized.

## The case without the cofactor term

A density with the growth `|F|^p + (det F)^{-q}` satisfies the growth condition of the article with `s = p/2`, and
`2/s + 1/q < 1` is then `4/p + 1/q < 1`.

This is proved in Lean, in [`lean/DetCofPos/Paper/NoCof.lean`](lean/DetCofPos/Paper/NoCof.lean): the two growth conditions
are equivalent for `s = p/2` (`Paper.boundsDet_iff`), and Theorems 1 to 4, Proposition 1, Corollaries 1 to 3 and
Examples 1 to 3 are stated and proved for the growth `|F|^p + (det F)^{-q}` under the condition `4/p + 1/q < 1`. Theorem 3,
Proposition 1, Examples 1 and 2 and part (ii) of Corollary 1 assume only `p > 3` (and `q > 0`). Example 3 also
assumes `q (1 - 2/p) > 2/3`.

## Check the Lean formalization

Requires [elan](https://github.com/leanprover/elan). The toolchain and Mathlib (`v4.33.0`) are pinned in
`lean/lean-toolchain` and `lean/lake-manifest.json`.

```sh
cd lean
lake exe cache get        # downloads the compiled Mathlib
lake build
lake env lean scripts/CheckAxioms.lean
```

Each line printed by the last command must list only the axioms `propext`, `Classical.choice` and `Quot.sound`.

### Independent check with nanoda

The script [`lean/scripts/check_nanoda.sh`](lean/scripts/check_nanoda.sh) exports the declarations listed in
`lean/scripts/CheckAxioms.lean` and all their dependencies (Mathlib included) with
[lean4export](https://github.com/leanprover/lean4export) (tag `v4.33.0`), and checks the export with the external
type checker [nanoda](https://github.com/ammkrn/nanoda_lib), allowing only the three axioms above:

```sh
cd lean
scripts/check_nanoda.sh <path to lean4export> <path to nanoda_bin>
```

Result on 31 December 2026: the 228 declarations of `CheckAxioms.lean` and their dependencies, 83816 declarations in
all, are accepted with no error, with only the three axioms above.

## Use of AI

This work was supported in part by Anthropic's AI for Science program.

We used Claude (Anthropic; models Fable 5.2 and Opus 5.6) to search for proofs, to draft and revise parts of the text
and the figures, and to write the Lean code. We directed the models through successive exchanges, proposing
intermediate steps, pointing out gaps, and rejecting approaches that led to dead ends. We take full responsibility for
the content of the paper.

## Licenses

| Folder | License |
|---|---|
| `paper/` | CC BY 4.0 ([`paper/LICENSE`](paper/LICENSE)) |
| `lean/` | Apache License 2.0 ([`lean/LICENSE`](lean/LICENSE)); provenance of the files in [`lean/NOTICE`](lean/NOTICE) |
| `visual-paper/` | CC BY 4.0 ([`visual-paper/LICENSE`](visual-paper/LICENSE)); the copy of KaTeX in `visual-paper/vendor/` keeps its MIT license |
