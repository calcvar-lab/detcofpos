import DetCofPos.Sel.Margin

/-!
# The inverse on an interior shell

`shell_inverse` is `lem:shellinverse` for the condition `3/s + 2/q < 1` of an earlier version of the
article. The present
form is `ReverseFilling.weakInverse` (`Weak/WeakInverse.lean`). The inverse map is an element of
`W^{1,σ}(Y)`. The declaration `VClass.lemma_inverse` gives the gradient of the inverse in
`L^σ_loc(Y)` and the bound of its integral on `Y`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos.Paper

/-- The set `Y` of the article is open. -/
theorem isOpen_shellY : IsOpen shellY :=
  isOpen_Ioo.preimage continuous_eN

/-- The set `Y` of the article has finite measure. -/
theorem volume_shellY_ne_top : volume shellY ≠ ⊤ := by
  refine ((isBounded_ball (x := (0 : Sp 3)) (r := 1)).subset fun y hy => ?_).measure_lt_top.ne
  rw [mem_ball_zero_iff]
  exact (norm_le_eN y).trans_lt (hy.2.trans (by norm_num))

/-- `lem:shellinverse` for `3/s + 2/q < 1`. Let `v` be a map of the class `V(T, 1/1000)`. The set `O_v` contains
the shell `{3/4 + 3δ₀ < |x| < 1 - 3δ₀}`, `v` is a homeomorphism from `O_v` onto `Y`, its inverse
`w` is an element of `W^{1,σ}(Y)` with `∫_Y |∇w|^σ ≤ T`, and the preimage in `O_v` of a negligible
set is negligible. -/
theorem shell_inverse {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : Regime p sc q) {T : ℝ≥0}
    {v : W1p 3 3 (ENNReal.ofReal p) shellC} (hv : v ∈ VClass p sc q T (1 / 1000)) :
    {x | 753 / 1000 < eN x ∧ eN x < 997 / 1000} ⊆ shellO v.toFun ∧
    ∃ w : W1p 3 3 (ENNReal.ofReal (sigmaC p sc q)) shellY,
      BijOn v.toFun (shellO v.toFun) shellY ∧ ContinuousOn v.toFun (shellO v.toFun) ∧
      ContinuousOn w.toFun shellY ∧ InvOn w.toFun v.toFun (shellO v.toFun) shellY ∧
      ∫⁻ y in shellY, ENNReal.ofReal (frob (gradM w y) ^ sigmaC p sc q) ≤ T ∧
      ∀ Z ⊆ shellY, volume Z = 0 → volume (shellO v.toFun ∩ v.toFun ⁻¹' Z) = 0 := by
  obtain ⟨w, Dw, hi, him, hc, hcw, hinv, hO, hw, hE, hZ⟩ :=
    VClass.lemma_inverse hpq ENNReal.coe_lt_top hv
  have hs := hpq.three_lt_sigmaC
  have hs1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (sigmaC p sc q) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hY := isOpen_shellY
  have : IsFiniteMeasure (volume.restrict shellY) :=
    ⟨by simpa using volume_shellY_ne_top.lt_top⟩
  have m1 : MemLp w (ENNReal.ofReal (sigmaC p sc q)) (volume.restrict shellY) := by
    refine MemLp.of_bound (hcw.aestronglyMeasurable hY.measurableSet) 1 ?_
    refine (ae_restrict_iff' hY.measurableSet).2 (Eventually.of_forall fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := him.symm ▸ hy
    rw [hinv x hx]
    exact (norm_le_eN x).trans hx.1.2.le
  have m2 : MemLp Dw (ENNReal.ofReal (sigmaC p sc q)) (volume.restrict shellY) := by
    refine ⟨?_, (eLpNorm_le_of_lintegral_frob (by linarith) hE).trans_lt ENNReal.ofReal_lt_top⟩
    refine LocallyIntegrableOn.aestronglyMeasurable
      ((locallyIntegrableOn_iff hY.isLocallyClosed).2 fun K hK hKc => ?_)
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    exact (hw.memLp K hK hKc).integrable hs1
  refine ⟨hO, ⟨w, Dw, m1, m2, hw.weak⟩, ⟨fun x hx => him ▸ mem_image_of_mem _ hx, hi, him.ge⟩,
    hc, hcw, ⟨hinv, fun y hy => ?_⟩, hE, fun Z _ h0 => hZ Z h0⟩
  obtain ⟨x, hx, rfl⟩ := him.symm ▸ hy
  change v.toFun (w (v.toFun x)) = v.toFun x
  rw [hinv x hx]

end DetCofPos.Paper
