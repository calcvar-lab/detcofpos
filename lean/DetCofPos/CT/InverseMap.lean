import DetCofPos.Analysis.ChainRule
import DetCofPos.CT.Injectivity

/-!
# Lemma 2.1 of [CT], in full

* `det_mul_frob_inverse_le`: `det A · |A⁻¹|^σ ≤ H (A)`. The proof uses only the terms `|cof A|^s` and
  `(det A)^{-q}` of `H`.
* `VClass.lemma_inverse`: **Lemma 2.1 of [CT]**. The map `h` is a homeomorphism from `O` onto `Y`,
  its inverse `v` has a weak gradient with `∫_Y |Dv|^σ ≤ T`, and the preimage in `O` of a null set
  is null.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- **The pointwise inequality behind `∫ |Dv|^σ ≤ T`.** -/
theorem det_mul_frob_inverse_le {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q) {L : Mat 3 3}
    (hL : 0 < L.det) : L.det * frob (mt L.inverse) ^ sigmaC p sc q ≤ Hr p sc q (mt L) := by
  refine (det_mul_frob_inverse_le_cof h hL).trans ?_
  rw [Hr, det_mt, add_assoc]
  exact le_add_of_nonneg_left (Real.rpow_nonneg (frob_nonneg _) p)

variable {p : ℝ} {sc : CofExp} {q : ℝ} {T : ℝ≥0∞} {h : W1p 3 3 (ENNReal.ofReal p) shellC}

/-- **Lemma 2.1 of [CT].** Let `h ∈ V(T)`. Then `h` is a homeomorphism from `O = 𝒞 ∩ h⁻¹(Y)` onto
`Y`, the set `O` contains `{3/4 + 3δ < |x| < 1 - 3δ}`, the inverse `v` has a weak gradient `Dv` with
`∫_Y |Dv|^σ ≤ T`, and `|O ∩ h⁻¹(Z)| = 0` for every null set `Z`. -/
theorem VClass.lemma_inverse (hpq : Regime p sc q) (hT : T < ⊤) (hh : h ∈ VClass p sc q T (1 / 1000)) :
    ∃ (v : Sp 3 → Sp 3) (Dv : Sp 3 → Mat 3 3),
      InjOn h.toFun (shellO h.toFun) ∧ h.toFun '' shellO h.toFun = shellY ∧
      ContinuousOn h.toFun (shellO h.toFun) ∧ ContinuousOn v shellY ∧
      (∀ x ∈ shellO h.toFun, v (h.toFun x) = x) ∧
      {x | 753 / 1000 < eN x ∧ eN x < 997 / 1000} ⊆ shellO h.toFun ∧
      WLoc (ENNReal.ofReal (sigmaC p sc q)) shellY v Dv ∧
      ∫⁻ y in shellY, ENNReal.ofReal (frob (mt (Dv y)) ^ sigmaC p sc q) ≤ T ∧
      ∀ Z : Set (Sp 3), volume Z = 0 → volume (shellO h.toFun ∩ h.toFun ⁻¹' Z) = 0 := by
  obtain ⟨D, v₀, hD⟩ := VClass.exists_invData hpq hh
  have hO := VClass.isOpen_shellO hh
  have hinj := VClass.injOn hpq hT hh
  have hAU : MapsTo h.toFun (shellO h.toFun) shellY := fun x hx => hx.2
  obtain ⟨D', hD'⟩ := hD.symm hpq hO isOpen_shellY hAU
    fun K hK _ => VClass.lintegral_det_lt_top hT hh (hK.trans inter_subset_left)
  refine ⟨invFunOn h.toFun (shellO h.toFun), InvData.dinv h.toFun (shellO h.toFun) h.grad, hinj,
    Subset.antisymm (image_subset_iff.2 hAU) (hD.subset_image isOpen_shellY),
    hh.1.1.mono inter_subset_left, hD.continuousOn_inv isOpen_shellY hinj,
    fun x hx => hinj.leftInvOn_invFunOn hx, fun x hx => mem_shellO hh.2.1 hx.1 hx.2, hD'.wloc, ?_,
    fun Z hZ => hD.volume_preimage_null hZ⟩
  rw [← lintegral_indicator isOpen_shellY.measurableSet, hD.lintegral_eq fun y hy =>
    indicator_of_notMem hy _]
  calc ∫⁻ x in D, ENNReal.ofReal (h.grad x).det * shellY.indicator (fun y => ENNReal.ofReal
        (frob (mt (InvData.dinv h.toFun (shellO h.toFun) h.grad y)) ^ sigmaC p sc q)) (h.toFun x)
      ≤ ∫⁻ x in D, DetCofPos.H p sc q (gradM h x) := by
        refine setLIntegral_mono_ae' hD.meas (Eventually.of_forall fun x hx => ?_)
        have hxO := hD.sub hx
        have hpos := hD.pos x hx
        rw [indicator_of_mem (hAU hxO), InvData.dinv, hinj.leftInvOn_invFunOn hxO,
          ← ENNReal.ofReal_mul hpos.le, gradM_eq_mt, H_of_pos (by rwa [det_mt])]
        exact ENNReal.ofReal_le_ofReal (det_mul_frob_inverse_le hpq hpos)
    _ ≤ ∫⁻ x in shellC, DetCofPos.H p sc q (gradM h x) :=
        lintegral_mono_set (hD.sub.trans inter_subset_left)
    _ ≤ T := hh.2.2

end DetCofPos
