# Registry of the Lean formalization

This registry maps the numbered statements of the article *Lower semicontinuity and relaxation under the
positive determinant constraint in dimension three* to the Lean declarations of this directory. It is read by
`visual-paper/build/build.py`.

**Status.**

* `proved`: the listed declarations prove the statement of the article under its hypotheses.
* `not formalized`: the statement is proved in the article, and no Lean declaration states it.

In Sections 1 to 15, every theorem, proposition, corollary, lemma and example has the status `proved`.
The statements of the appendices are not formalized. The remarks are not
in the table. `rem:general` (the equivalence without growth or coercivity) is proved, for `p > 1`:
`DetCofPos.Paper.cellB_eq_iff_lsc` is the equivalence, `DetCofPos.Paper.cellB_eq_relB` compares the two cell values, and
`DetCofPos.Paper.cellB_eq_top` is the case of a nonpositive determinant ([`General.lean`](DetCofPos/Paper/General.lean)).
`rem:approx` (approximation by diffeomorphisms), `rem:partial` (boundary values prescribed on a part of the boundary) and
`rem:loclip` (local Lipschitz continuity of `Z_p W` without the condition `2/s + 1/q < 1`) are not formalized. `rem:sharp` (a map of the class `V(T, δ₀)` which is constant on
a segment, for `3/s + 2/q > 1` and `6/p + 2/q > 1`) is not formalized. Under the condition `2/s + 1/q < 1`
the local Lipschitz continuity is proved: `DetCofPos.Paper.cellZ_locLip` ([`Envelope.lean`](DetCofPos/Paper/Envelope.lean)).

**The exponent `s`.** In Lean the exponent of the term `|cof F|^s` is `sc : CofExp`, a real number with `sc ≥ 1`. The
condition on the exponents is `WeakRegime p sc q`, which is `3 < p`, `0 < q` and `2/sc + 1/q < 1`
([`Weak/Regime.lean`](DetCofPos/Weak/Regime.lean)).

**An earlier proof.** The library also contains the proof of an earlier version of the article, under the stronger condition
`DetCofPos.Regime p sc q`, which is `3 < p`, `0 < q` and `3/sc + 2/q < 1` (`DetCofPos.Regime.weak` is the implication). The inverse map is then
continuous. These declarations are `DetCofPos.Paper.shell_inverse`, `DetCofPos.Paper.exists_select`, `DetCofPos.Paper.exists_system`,
`DetCofPos.fillJ_le_of_hypG` and `DetCofPos.Paper.exists_frameIndifferent`. The main theorems do not assume this condition.

**Scope.** The statements with the status `proved` are proved in Lean without any unproved
statement as hypothesis. This includes the main theorems, and no Lean proof uses a statement which is not formalized. The theorems concern densities with the two-sided growth condition of the article and, for the
main theorem, with `Z_p W = W`, for `2/s + 1/q < 1`.
Several proofs of the article differ from the Lean proofs. The article does not use the formalization in its proofs.

**The case without the cofactor term.** [`NoCof.lean`](DetCofPos/Paper/NoCof.lean) proves the results for the growth
`|F|^p + (det F)^{-q}` under the condition `4/p + 1/q < 1` (`DetCofPos.Paper.RegimeDet`), from the results of the table with `s = p/2`. The article
states this case in Section 2, without a number. The equivalence of the two growth conditions is
`DetCofPos.Paper.boundsDet_iff`. The constants of the growth condition for `Z_p W` in `DetCofPos.Paper.det_relax` are those
of `W`. `DetCofPos.Paper.det_exists_nonpolyconvex` states the existence of the density, without its formula.

**Declarations without a statement in the article.** `DetCofPos.Paper.exists_net`, `DetCofPos.Paper.exists_solid`
([`Net.lean`](DetCofPos/Paper/Net.lean)), `DetCofPos.Paper.prop_sphere`, `DetCofPos.Paper.lem_alex`
([`Bricks.lean`](DetCofPos/Paper/Bricks.lean)) and `DetCofPos.GridTop.exists_net` ([`GridSep.lean`](DetCofPos/Sel/GridSep.lean))
state results of an earlier version of the article, on subsets of the lattice and on surfaces made of bricks. They are
proved. The labels `lem:net`, `lem:solid`, `prop:sphere` and `lem:alex` in the comments of the Lean files refer to that
version. In the present article `lem:solid` and `lem:alex` are the labels of other statements, on unions of cubes.

**Conventions.** The norm of `Fin 3 → ℝ` in Lean is the maximum norm, and `eN` is the Euclidean norm. The norm of
matrices in `H` is the Frobenius norm. A map of `W^{1,p}` is a pair formed by a function and its weak gradient. The
energies are Lebesgue integrals with values in `[0,∞]`.

All the declarations listed here use only the axioms `propext`, `Classical.choice` and `Quot.sound`
(`lake env lean scripts/CheckAxioms.lean`).

| LaTeX label | Lean declaration / location | Status | Note | Cost |
|---|---|---|---|---|
| `th:mainBall` | `DetCofPos.corollary_relB`, `DetCofPos.corollary_lsc`, `DetCofPos.Paper.lsc_iff`, `DetCofPos.Paper.cellZ_eq_of_lsc` — [`Final.lean`](DetCofPos/Final.lean), [`Necessity.lean`](DetCofPos/Paper/Necessity.lean) | proved | Part (i) is `corollary_relB`, part (ii) is `corollary_lsc`, part (iii) is `lsc_iff`. The converse in part (iii) is `cellZ_eq_of_lsc`. It assumes only `p > 3` and the lower semicontinuity on the unit cube, and has neither the growth condition nor the condition on the exponents as hypothesis. | — |
| `co:existence` | `DetCofPos.Paper.exists_minimizer`, `DetCofPos.Paper.det_pos_of_minimizer`, `DetCofPos.Paper.total` — [`Existence.lean`](DetCofPos/Paper/Existence.lean), [`WeakCompact.lean`](DetCofPos/Paper/WeakCompact.lean) | proved | Part (i) is `exists_minimizer`, part (ii) is `det_pos_of_minimizer`. `total` is the functional `E_f`, with values in the extended reals. The weak compactness is `DetCofPos.Paper.exists_limit`: the Lean proof uses Morrey's inequality and the Arzelà–Ascoli theorem, the article the Poincaré inequality and the reflexivity of `W^{1,p}`. | — |
| `co:envelope` | `DetCofPos.Paper.envelope`, `DetCofPos.Paper.relB_eq_cellZ`, `DetCofPos.Paper.cellZ_locLip`, `DetCofPos.Paper.cellZ_lsc`, `DetCofPos.Paper.le_cellZ`, `DetCofPos.Paper.cellZ_convex_col` — [`Envelope.lean`](DetCofPos/Paper/Envelope.lean), [`Laminate.lean`](DetCofPos/Paper/Laminate.lean) | proved | `envelope` contains the three parts. Part (iii) does not assume that `g` is measurable. For part (ii) the proof differs from the article: the convexity of `Z_p W` along the columns (`cellZ_convex_col`) follows from oscillating maps and from the weak lower semicontinuity of the relaxed energy, without a truncation. | — |
| `co:strong` | `DetCofPos.Paper.strong_liminf`, `DetCofPos.Paper.relaxed_min`, `DetCofPos.Paper.relaxedTotal`, `DetCofPos.Paper.total`, `DetCofPos.Paper.exists_sobolev_limit` — [`Strong.lean`](DetCofPos/Paper/Strong.lean) | proved | Part (i) is `strong_liminf`, part (ii) is `relaxed_min`. `total` and `relaxedTotal` are the functionals with the force, with values in the extended reals. | — |
| `th:relax` | `DetCofPos.Paper.relax`, `DetCofPos.Paper.relaxed`, `DetCofPos.Paper.WeaklyLsc`, `DetCofPos.Paper.InAffine` — [`Relax.lean`](DetCofPos/Paper/Relax.lean), [`Recovery.lean`](DetCofPos/Paper/Recovery.lean) | proved | The last part of `relax` is part (iii) of `th:mainBall`, and the other parts are the statement of the article. `relaxed` is the relaxed functional, `WeaklyLsc` the sequential weak lower semicontinuity on one open set, and `InAffine u v` means `v ∈ u + W^{1,p}_0(Ω)`. The main steps are `DetCofPos.Paper.cellZ_cellZ`, `DetCofPos.Paper.relaxed_eq`, `DetCofPos.Paper.exists_recovery_sequence`. | — |
| `th:lsc` | `DetCofPos.lsc_of_relB_eq` — [`Lsc.lean`](DetCofPos/Lsc.lean) | proved | Same statement. | — |
| `th:rt` | `DetCofPos.rtFilling`, `DetCofPos.RTFillingStatement` — [`Theorem.lean`](DetCofPos/RT/Theorem.lean), [`Statements.lean`](DetCofPos/Statements.lean) | proved | Same statement. The equality `Z_p W(F) = W(F)` is written as the inequality for every map of `W^{1,p}_0(Q)`. | — |
| `th:fill` | `DetCofPos.corollary_iSup`, `DetCofPos.exists_fillJ_le_weak` — [`Final.lean`](DetCofPos/Final.lean), [`Fill.lean`](DetCofPos/Weak/Fill.lean) | proved | Same statement, in `corollary_iSup`. `exists_fillJ_le_weak` is the bound for a given `T`. | — |
| `lem:delta` | `DetCofPos.exists_delta_of_lt_relB` — [`Relaxation.lean`](DetCofPos/Relaxation.lean) | proved | Same statement, for `p > 1`. | — |
| `lem:blow` | `DetCofPos.Paper.blow`, `DetCofPos.Paper.lebesgueSet` — [`FreeCell.lean`](DetCofPos/Paper/FreeCell.lean) | proved | Same statement. `lebesgueSet` is the set of full measure of the article. The main steps are `DetCofPos.ae_eventually_le`, `DetCofPos.blowUp`, `DetCofPos.energyAt_blowUp`, `DetCofPos.ae_lebesgue_point`. | — |
| `lem:sum` | `DetCofPos.lintegral_le_liminf_of_local`, `DetCofPos.tsum_liminf_le` — [`Lsc.lean`](DetCofPos/Lsc.lean) | proved | The local hypothesis is written with integrals in place of averages. The functions `e_j` need not be measurable. | — |
| `lem:pos` | `DetCofPos.ae_det_pos_of_bounded`, `DetCofPos.closure_det_pos` — [`Lsc.lean`](DetCofPos/Lsc.lean), [`ClosureDet.lean`](DetCofPos/External/ClosureDet.lean) | proved | Same statement. | — |
| `ex:model` | `DetCofPos.cellZ_H`, `DetCofPos.corollary_hypotheses_H`, `DetCofPos.integral_of_isW1p0` — [`Polyconvex.lean`](DetCofPos/Polyconvex.lean) | proved | Same statement. `corollary_hypotheses_H` adds that `H` satisfies the hypotheses of Theorem 1. | — |
| `ex:nonpoly` | `DetCofPos.Paper.exists_nonpolyconvex`, `DetCofPos.Paper.Polyconvex`, `DetCofPos.Paper.quadP`, `DetCofPos.Paper.nonW`, `DetCofPos.Paper.integral_quadP_nonneg`, `DetCofPos.Paper.not_polyconvex` — [`Nonpoly.lean`](DetCofPos/Paper/Nonpoly.lean), [`Plancherel.lean`](DetCofPos/Paper/Plancherel.lean) | proved | Same statement. `Polyconvex` allows a convex function with values in `]-∞,∞]`. The article averages over sixteen matrices, which take each value twice, and the Lean proof over eight. | — |
| `ex:objective` | `DetCofPos.Paper.exists_frameIndifferent_of`, `DetCofPos.Paper.not_polyconvex_of_not_sum`, `DetCofPos.Paper.PolyconvexE`, `DetCofPos.Paper.objW`, `DetCofPos.Paper.psi`, `DetCofPos.Paper.wr_lower`, `DetCofPos.Paper.cellZ_ge` — [`Objective.lean`](DetCofPos/Paper/Objective.lean), [`ObjectiveDensity.lean`](DetCofPos/Paper/ObjectiveDensity.lean), [`Prestress.lean`](DetCofPos/Paper/Prestress.lean), [`WeightedForm.lean`](DetCofPos/Paper/WeightedForm.lean) | proved | Same statement, in `exists_frameIndifferent_of`. The condition `q (1 - 2/p) > 2/3` is written `0 < ex p q`. `not_polyconvex_of_not_sum` is the case `f = 0`. `PolyconvexE` is the polyconvexity for functions with values in `]-∞,∞]`. The proof is that of the article, with eight matrices in place of sixteen, `t_n = 100^{-n}`, and an argument on the diagonal entries of a rotation in place of its axis. | — |
| `prop:dist` | `DetCofPos.Paper.dist_lower`, `DetCofPos.Paper.dist_upper` — [`FreeCell.lean`](DetCofPos/Paper/FreeCell.lean) | proved | Part (i) is `dist_lower`, part (ii) is `dist_upper`. The main steps are `DetCofPos.eventually_energy_le`, `DetCofPos.relB_comp`, `DetCofPos.bounds_comp`. | — |
| `prop:data` | `DetCofPos.Paper.exists_data` — [`FreeCell.lean`](DetCofPos/Paper/FreeCell.lean) | proved | Same statement. The main steps are `DetCofPos.exists_udata`, `DetCofPos.UData`, `DetCofPos.exists_sequence`, `DetCofPos.exists_uniform`, `DetCofPos.eventually_energy_le`. | — |
| `lem:gam` | `DetCofPos.exists_gam`, `DetCofPos.Gam`, `DetCofPos.NearLin` — [`Immersion.lean`](DetCofPos/RT/Immersion.lean), [`NearLin.lean`](DetCofPos/RT/NearLin.lean) | proved | `(L, α, λ, β)` is `(C₀, c₀, r₀, B)` in Lean. | — |
| `lem:inv` | `DetCofPos.Paper.local_inverse` — [`Inverse.lean`](DetCofPos/Paper/Inverse.lean) | proved | Same statement. The main steps are `DetCofPos.NearLin.lower`, `DetCofPos.NearLin.upper`, `DetCofPos.NearLin.surj`, `DetCofPos.NearLin.pair`. | — |
| `lem:average` | `DetCofPos.lintegral_le_of_balls`, `DetCofPos.RTSet.energy_le` — [`Average.lean`](DetCofPos/RT/Average.lean), [`Holes.lean`](DetCofPos/RT/Holes.lean) | proved | The Lean statement is more general: the Lipschitz condition on `r` is replaced by a comparison of `r(x)` and `r(y)` for close points. | — |
| `lem:local` | `DetCofPos.Paper.exists_local` — [`Local.lean`](DetCofPos/Paper/Local.lean) | proved | Same statement. `nbd s` is the set where the depth `d` satisfies `|d| < s`, and `col s` the set where `0 < d < s`. | — |
| `lem:reverse` | `DetCofPos.Paper.exists_reverse`, `DetCofPos.Paper.Glued`, `DetCofPos.Paper.ZeroMap` — [`Reverse.lean`](DetCofPos/Paper/Reverse.lean), [`Trace.lean`](DetCofPos/Paper/Trace.lean) | proved | Same statement. The map `g_j` is written `v_j + ζ`, where `ζ` is the continuous representative of an element of `W^{1,p}_0(Q)`. The equality `g_j = Id` on the closed solid torus holds everywhere for the continuous representative of `v_j`. The main steps are `DetCofPos.Paper.exists_reverse_one`, `DetCofPos.Paper.exists_theta_bounds`. | — |
| `lem:usc` | `DetCofPos.Paper.usc_cellZ` — [`Usc.lean`](DetCofPos/Paper/Usc.lean) | proved | Same statement. The value `+∞` of `Z_p W` on the matrices with nonpositive determinant is a convention in the article and a consequence of the growth condition in Lean. | — |
| `prop:recovery` | `DetCofPos.Paper.recovery`, `DetCofPos.Paper.InAffine` — [`Recovery.lean`](DetCofPos/Paper/Recovery.lean) | proved | Same statement. The main steps are `DetCofPos.Paper.ae_goodPoint`, `DetCofPos.Paper.exists_fill`, `DetCofPos.Paper.exists_filled`. | — |
| `lem:chain` | `DetCofPos.Paper.exists_chain` — [`Chain.lean`](DetCofPos/Paper/Chain.lean) | proved | Same statement, for every enumeration of the centres. The main steps are `DetCofPos.chain`, `DetCofPos.chain_step`, `DetCofPos.immersion_extend`, `DetCofPos.Adm`. | — |
| `lem:shellinverse` | `DetCofPos.ReverseFilling.weakInverse` — [`WeakInverse.lean`](DetCofPos/Weak/WeakInverse.lean) | proved | Same statement. In Lean `w` is an element of `W^{1,σ}(Y)`, hence measurable up to a negligible set. The statement adds the bound of `w - Id`, which follows from `v (w (y)) = y`. | — |
| `lem:connected` | `DetCofPos.ReverseFilling.connectedPreimage` — [`WeakInverse.lean`](DetCofPos/Weak/WeakInverse.lean) | proved | Same statement. | — |
| `prop:system` | `DetCofPos.Paper.exists_source_system`, `DetCofPos.Paper.IsSourceSystem` — [`SourceSteps.lean`](DetCofPos/Paper/SourceSteps.lean) | proved | Same statement. The main steps are `DetCofPos.ReverseFilling.systems`, `DetCofPos.ReverseFilling.Placed`, `DetCofPos.ReverseFilling.charts_of_grid`, `DetCofPos.exists_compatible_charts`. | — |
| `lem:select` | `DetCofPos.Paper.exists_source_select`, `DetCofPos.Paper.edgeSet` — [`SourceSteps.lean`](DetCofPos/Paper/SourceSteps.lean), [`Select.lean`](DetCofPos/Paper/Select.lean) | proved | Same statement. The topological sphere is written as the image of a Euclidean sphere under a continuous injective map. The article chooses the translation with the area formula, and the Lean proof with coverings by small balls. The main steps are `DetCofPos.ReverseFilling.exists_section`, `DetCofPos.ReverseFilling.grid_of_sections`, `DetCofPos.exists_translation`. | — |
| `prop:chart` | `DetCofPos.Paper.exists_chart` — [`Chart.lean`](DetCofPos/Paper/Chart.lean) | proved | Same statement, proved by another method. The surface of the Lean proof is built from the Kuhn triangulation, and its chart from rational linear changes of variables. The article uses a surface made of faces of cubes. The main steps are `DetCofPos.exists_grid_chart`, `DetCofPos.IsBallChart`, `DetCofPos.Paper.exists_alexander`. | — |
| `lem:ring` | `DetCofPos.Paper.exists_ring`, `DetCofPos.Paper.IsPolySphere`, `DetCofPos.Paper.AffineCover`, `DetCofPos.Paper.IsChart` — [`Ring.lean`](DetCofPos/Paper/Ring.lean) | proved | Same statement. The main steps are `DetCofPos.exists_annulusChart`, `DetCofPos.exists_gapChart_ball`, `DetCofPos.exists_exteriorChart_ball`. | — |
| `a:level` | — | not formalized | Auxiliary statement of Appendix A. No Lean declaration is attached to it. | — |
| `a:discs` | — | not formalized | Auxiliary statement of Appendix A. No Lean declaration is attached to it. | — |
| `a:few` | — | not formalized | Auxiliary statement of Appendix A. No Lean declaration is attached to it. | — |
| `a:surgery` | — | not formalized | Auxiliary statement of Appendix A. No Lean declaration is attached to it. | — |
| `a:cross` | — | not formalized | Auxiliary statement of Appendix A. No Lean declaration is attached to it. | — |
| `a:model` | — | not formalized | Auxiliary statement of Appendix A. No Lean declaration is attached to it. | — |
| `lem:solid` | — | not formalized | Used only in the written proof of `prop:chart`. The Lean proof of `prop:chart` does not use this statement. | — |
| `lem:alex` | — | not formalized | Used only in the written proof of `prop:chart`. The Lean proof of `prop:chart` uses the chart `DetCofPos.Paper.exists_alexander` of a surface of the Kuhn triangulation in its place. | — |
| `c:T` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:contr` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:dist` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:cone` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:disc` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:collar` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:homology` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:bdry` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:union` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:remove` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:theta` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:cyl` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:cut` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:two` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:DT` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:pockets` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:tree` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:princ` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:interval` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:lip` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
| `c:f0` | — | not formalized | Auxiliary statement of Appendix B. No Lean declaration is attached to it. | — |
