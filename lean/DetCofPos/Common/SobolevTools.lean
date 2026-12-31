import DetCofPos.Common.Mollify

/-!
# Smooth approximation and compactness for Sobolev maps on `ℝᴺ`, exponent `1 < r < ∞`

Adapted from `BoundedDistortion/Common/SobolevTools.lean` of the project Bounded-distortion-lean
(same authors), where the exponent is `3`.

`HasWeakGrad.bump_test_identity` and `fderiv_moll` are adapted from `Homogenization/Mollify.lean`
(formalization of *Homogenization of nonconvex unbounded integrals beyond convex growth*, see
`NOTICE`).

* `exists_smooth_approx`: approximation in `W^{1,r}(ℝᴺ)` by smooth maps with compact support;
* `tendsto_eLpNorm_of_weak`: a sequence supported in a fixed ball, with bounded gradients in `Lʳ`
  and with integrals against bounded measurable functions tending to zero, tends to zero in `Lʳ`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal Convolution Pointwise

namespace DetCofPos

variable {N m : ℕ} {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)]

/-- The weak gradient identity tested with a translated bump function. -/
theorem HasWeakGrad.bump_test_identity {φ : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hweak : HasWeakGrad (Set.univ : Set (Sp N)) φ g)
    (η : ContDiffBump (0 : Sp N)) (x v : Sp N) :
    ∫ y, fderiv ℝ (η.normed volume) (x - y) v • φ y =
      ∫ y, η.normed volume (x - y) • g y v := by
  let k : Sp N → ℝ := η.normed volume
  let ψ : Sp N → ℝ := fun y => k (x - y)
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := η.contDiff_normed
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    change ContDiff ℝ (⊤ : ℕ∞) (k ∘ fun y : Sp N => x - y)
    exact hk.comp (contDiff_const.sub contDiff_id)
  have hψcs : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x η.rOut)
    intro y hy
    have hy' : ψ y ≠ 0 := by
      simp only [Function.mem_support] at hy
      exact hy
    have hys : k (x - y) ≠ 0 := by simpa only [ψ] using hy'
    have hball : x - y ∈ Metric.ball (0 : Sp N) η.rOut := by
      have : x - y ∈ Function.support k := by
        simpa only [Function.mem_support] using hys
      simpa [k, η.support_normed_eq] using this
    rw [Metric.mem_closedBall, dist_eq_norm_sub']
    simpa [norm_sub_rev] using (Metric.mem_ball.mp hball).le
  have htest : ∀ y, fderiv ℝ ψ y v = -(fderiv ℝ k (x - y) v) := by
    intro y
    have hsub : HasFDerivAt (fun z : Sp N => x - z)
        (-ContinuousLinearMap.id ℝ (Sp N)) y := by
      exact (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have hkd : HasFDerivAt k (fderiv ℝ k (x - y)) (x - y) :=
      (hk.differentiable (by simp) (x - y)).hasFDerivAt
    have hc := hkd.comp y hsub
    have := congrArg (fun A : Sp N →L[ℝ] ℝ => A v) hc.fderiv
    change fderiv ℝ (k ∘ fun z : Sp N => x - z) y v = _
    simpa [ContinuousLinearMap.comp_apply] using this
  have hts : tsupport ψ ⊆ (Set.univ : Set (Sp N)) := Set.subset_univ _
  have h := hweak ψ hψ hψcs hts v
  rw [show (fun y => fderiv ℝ ψ y v • φ y) =
      fun y => -(fderiv ℝ k (x - y) v • φ y) by
        funext y
        rw [htest y, neg_smul]] at h
  rw [integral_neg] at h
  exact neg_injective h

omit hrt in
/-- The gradient of the mollification is the mollification of the weak gradient. -/
theorem fderiv_moll {φ : Sp N → Tgt m} {g : Sp N → Mat m N} (hφ : MemLp φ r volume)
    (hgrad : MemLp g r volume) (hweak : HasWeakGrad (Set.univ : Set (Sp N)) φ g)
    (η : ContDiffBump (0 : Sp N)) (z : Sp N) : fderiv ℝ (moll η φ) z = moll η g z := by
  unfold moll
  let k : Sp N → ℝ := η.normed volume
  have hkcd : ContDiff ℝ (1 : ℕ∞) k := by
    exact (η.contDiff_normed (μ := volume) (n := ⊤)).of_le
      (show (↑(1 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
  have hkcs : HasCompactSupport k := η.hasCompactSupport_normed
  have hφloc : LocallyIntegrable φ volume := by
    exact hφ.locallyIntegrable hr.out.le
  have hpENN : (1 : ℝ≥0∞) ≤ r := hr.out.le
  have hgLoc : LocallyIntegrable g volume := hgrad.locallyIntegrable hpENN
  have hderiv := hkcs.hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hkcd hφloc z
  have hderiv' := hderiv.fderiv
  ext v i
  have htest := HasWeakGrad.bump_test_identity hweak η z v
  let F : Sp N → Tgt m := fun y => fderiv ℝ k y v • φ (z - y)
  have hchange :
      ∫ y, fderiv ℝ k y v • φ (z - y) =
        ∫ y, fderiv ℝ k (z - y) v • φ y := by
    simpa only [F, sub_sub_cancel] using
      (integral_sub_left_eq_self F volume z).symm
  have hvec := hchange.trans htest
  have hdkcs : HasCompactSupport (fderiv ℝ k) := hkcs.fderiv ℝ
  have hdkcont : Continuous (fderiv ℝ k) := hkcd.continuous_fderiv (by norm_num)
  have hdkconv := hdkcs.convolutionExists_left
    (ContinuousLinearMap.precompL (Sp N) (ContinuousLinearMap.lsmul ℝ ℝ)) hdkcont hφloc z
  have hdkInt : Integrable
      (fun y => (ContinuousLinearMap.precompL (Sp N) (ContinuousLinearMap.lsmul ℝ ℝ)
        (fderiv ℝ k y)) (φ (z - y))) volume := hdkconv.integrable
  have hgconv := hkcs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (η.continuous_normed (μ := volume)) hgLoc z
  have hgInt : Integrable (fun y => k y • g (z - y)) volume := hgconv.integrable
  have hleft :
      (fderiv ℝ (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] φ) z) v =
        ∫ y, fderiv ℝ k y v • φ (z - y) := by
    rw [hderiv', MeasureTheory.convolution_def,
      ContinuousLinearMap.integral_apply hdkInt]
    apply integral_congr_ae
    filter_upwards with y
    simp [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply]
  have hright :
      ((k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g) z) v =
        ∫ y, k (z - y) • g y v := by
    rw [MeasureTheory.convolution_lsmul, ContinuousLinearMap.integral_apply hgInt]
    simpa only [smul_apply, sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun y => k y • (g (z - y)) v) volume z).symm
  rw [hleft, hright]
  exact congrArg (fun w : Tgt m => w i) hvec

omit hrt in
theorem contDiff_moll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ContDiffBump (0 : Sp N)) {f : Sp N → E} (hf : MemLp f r volume) :
    ContDiff ℝ (⊤ : ℕ∞) (moll η f) :=
  η.hasCompactSupport_normed.contDiff_convolution_left _ η.contDiff_normed
    (hf.locallyIntegrable hr.out.le)

theorem hasCompactSupport_moll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ContDiffBump (0 : Sp N)) {f : Sp N → E} (hf : HasCompactSupport f) :
    HasCompactSupport (moll η f) :=
  η.hasCompactSupport_normed.convolution _ hf

theorem exists_bump {δ : ℝ} (hδ : 0 < δ) : ∃ η : ContDiffBump (0 : Sp N), η.rOut ≤ δ :=
  ⟨⟨δ / 2, δ, by positivity, by linarith⟩, le_rfl⟩

/-- Smooth approximation in `W^{1,r}(ℝᴺ)`. -/
theorem exists_smooth_approx {φ : Sp N → Tgt m} {g : Sp N → Mat m N} (hφ : MemLp φ r volume)
    (hg : MemLp g r volume) (hw : HasWeakGrad univ φ g) (hs : HasCompactSupport φ) {ε : ℝ}
    (hε : 0 < ε) : ∃ v : Sp N → Tgt m, ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧
      eLpNorm (φ - v) r volume ≤ ENNReal.ofReal ε ∧
      eLpNorm (g - fderiv ℝ v) r volume ≤ ENNReal.ofReal ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := exists_moll_le hφ hε
  obtain ⟨δ₂, h₂, H₂⟩ := exists_moll_le hg hε
  obtain ⟨η, hη⟩ := exists_bump (N := N) (lt_min h₁ h₂)
  refine ⟨moll η φ, contDiff_moll η hφ, hasCompactSupport_moll η hs,
    H₁ η (hη.trans (min_le_left _ _)), ?_⟩
  rw [show fderiv ℝ (moll η φ) = moll η g from funext (fderiv_moll hφ hg hw η)]
  exact H₂ η (hη.trans (min_le_right _ _))

/-- `‖φ - η ⋆ φ‖ᵣ ≤ rOut ‖∇φ‖ᵣ` for Sobolev maps. -/
theorem eLpNorm_sub_moll_le_grad {φ : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hφ : MemLp φ r volume) (hg : MemLp g r volume) (hw : HasWeakGrad univ φ g)
    (hs : HasCompactSupport φ) (η : ContDiffBump (0 : Sp N)) :
    eLpNorm (φ - moll η φ) r volume ≤ ENNReal.ofReal η.rOut * eLpNorm g r volume := by
  refine eLpNorm_sub_moll_le η hφ fun y hy => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hR := η.rOut_pos
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := exists_smooth_approx hφ hg hw hs
    (show 0 < (ε : ℝ) / (2 + η.rOut) by positivity)
  set ε' : ℝ := (ε : ℝ) / (2 + η.rOut) with hε'
  have hv1' : ContDiff ℝ 1 v := hv1.of_le (by exact_mod_cast le_top)
  have hvm : AEStronglyMeasurable v volume := hv1.continuous.aestronglyMeasurable
  have hdm : AEStronglyMeasurable (fderiv ℝ v) volume :=
    (hv1'.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hdiff := hφ.1.sub hvm
  have e : (fun x => φ x - φ (x - y))
      = ((φ - v) + fun x => v x - v (x - y)) - fun x => (φ - v) (x - y) := by
    funext x; simp only [Pi.sub_apply, Pi.add_apply]; abel
  have hgt : AEStronglyMeasurable (fun x => v x - v (x - y)) volume :=
    (by have := hv1.continuous; fun_prop : Continuous fun x => v x - v (x - y)).aestronglyMeasurable
  have hdt : AEStronglyMeasurable (fun x => (φ - v) (x - y)) volume :=
    hdiff.comp_measurePreserving (measurePreserving_sub_right volume y)
  have hy' : ‖y‖ₑ ≤ ENNReal.ofReal η.rOut := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy
  have h1 : eLpNorm (fderiv ℝ v) r volume ≤ eLpNorm g r volume + ENNReal.ofReal ε' := by
    have : fderiv ℝ v = g - (g - fderiv ℝ v) := by abel
    rw [this]
    exact (eLpNorm_sub_le hg.1 (hg.1.sub hdm) hr.out.le).trans (by gcongr)
  have h2 : eLpNorm (fun x => v x - v (x - y)) r volume
      ≤ ENNReal.ofReal η.rOut * (eLpNorm g r volume + ENNReal.ofReal ε') :=
    (eLpNorm_sub_translate_le hv1' y).trans (mul_le_mul' hy' h1)
  rw [e]
  calc _ ≤ eLpNorm ((φ - v) + fun x => v x - v (x - y)) r volume
          + eLpNorm (fun x => (φ - v) (x - y)) r volume :=
        eLpNorm_sub_le (hdiff.add hgt) hdt hr.out.le
    _ ≤ (ENNReal.ofReal ε' + ENNReal.ofReal η.rOut * (eLpNorm g r volume + ENNReal.ofReal ε'))
          + ENNReal.ofReal ε' := by
        refine add_le_add ((eLpNorm_add_le hdiff hgt hr.out.le).trans (add_le_add hv3 h2)) ?_
        rw [eLpNorm_comp_sub hdiff]; exact hv3
    _ = ENNReal.ofReal η.rOut * eLpNorm g r volume
          + (ENNReal.ofReal ε' + ENNReal.ofReal η.rOut * ENNReal.ofReal ε'
            + ENNReal.ofReal ε') := by
        ring
    _ = _ := by
        congr 1
        rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal]
        congr 1; rw [hε']; field_simp; ring

/-- Compactness: a sequence supported in a fixed compact set, bounded in `W^{1,r}`, whose integrals
against continuous functions with compact support tend to zero, tends to zero in `Lʳ`. -/
theorem tendsto_eLpNorm_of_weak {φ : ℕ → Sp N → Tgt m} {g : ℕ → Sp N → Mat m N}
    (hφ : ∀ j, MemLp (φ j) r volume) (hg : ∀ j, MemLp (g j) r volume)
    (hw : ∀ j, HasWeakGrad univ (φ j) (g j)) {S : Set (Sp N)} (hS : IsCompact S)
    (hsupp : ∀ j, tsupport (φ j) ⊆ S) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hφB : ∀ j, eLpNorm (φ j) r volume ≤ B) (hgB : ∀ j, eLpNorm (g j) r volume ≤ B)
    (hweak : ∀ k : Sp N → ℝ, Continuous k → HasCompactSupport k →
      Tendsto (fun j => ∫ y, k y • φ j y) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (φ j) r volume) atTop (𝓝 0) := by
  have hcs : ∀ j, HasCompactSupport (φ j) := fun j =>
    hS.of_isClosed_subset (isClosed_tsupport _) (hsupp j)
  -- the mollified sequence tends to zero for a fixed bump function
  have key : ∀ η : ContDiffBump (0 : Sp N),
      Tendsto (fun j => eLpNorm (moll η (φ j)) r volume) atTop (𝓝 0) := by
    intro η
    let K : Set (Sp N) := closedBall (0 : Sp N) η.rOut + S
    have hK : IsCompact K := (isCompact_closedBall _ _).add hS
    have hform : ∀ j x, moll η (φ j) x = ∫ y, η.normed volume (x - y) • φ j y := by
      intro j x
      unfold moll
      rw [MeasureTheory.convolution_lsmul]
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun y => η.normed volume y • φ j (x - y)) volume x).symm
    have hzero : ∀ j x, x ∉ K → moll η (φ j) x = 0 := by
      intro j x hx
      rw [hform]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ S
      · have : x - y ∉ support (η.normed volume) := by
          rw [η.support_normed_eq]
          intro h
          exact hx ⟨x - y, ball_subset_closedBall h, y, hy, sub_add_cancel _ _⟩
        simp [notMem_support.1 this]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hy (hsupp j h)]
    obtain ⟨Cη, hCη⟩ := η.continuous_normed.bounded_above_of_compact_support
      (η.hasCompactSupport_normed (μ := volume))
    have hCη0 : 0 ≤ Cη := (norm_nonneg _).trans (hCη 0)
    have hvS : volume S ≠ ⊤ := hS.measure_lt_top.ne
    -- uniform bound in `L¹`
    set D : ℝ≥0∞ := B * volume S ^ (1 / (1 : ℝ≥0∞).toReal - 1 / r.toReal) with hD
    have hDt : D ≠ ⊤ := ENNReal.mul_ne_top hB (ENNReal.rpow_ne_top_of_nonneg (by
      have := one_lt_toReal r
      rw [ENNReal.toReal_one, sub_nonneg, one_div, one_div, inv_one]
      exact inv_le_one_of_one_le₀ this.le) hvS)
    have hL1 : ∀ j, ∫⁻ y, ‖φ j y‖ₑ ≤ D := by
      intro j
      have h1 : ∫⁻ y, ‖φ j y‖ₑ = eLpNorm (φ j) 1 (volume.restrict S) := by
        rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_indicator hS.measurableSet]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ S
        · simp [hy]
        · simp [hy, image_eq_zero_of_notMem_tsupport fun h => hy (hsupp j h)]
      rw [h1]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr.out.le
        (hφ j).1.restrict).trans ?_
      rw [Measure.restrict_apply_univ]
      exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hφB j)) le_rfl
    have hbd : ∀ j x, ‖moll η (φ j) x‖ₑ ≤ ENNReal.ofReal Cη * D := by
      intro j x
      rw [hform]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      calc ∫⁻ y, ‖η.normed volume (x - y) • φ j y‖ₑ ≤ ∫⁻ y, ENNReal.ofReal Cη * ‖φ j y‖ₑ := by
            refine lintegral_mono fun y => ?_
            rw [enorm_smul]
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hCη _)
        _ = ENNReal.ofReal Cη * ∫⁻ y, ‖φ j y‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by gcongr; exact hL1 j
    have hpt : ∀ x, Tendsto (fun j => moll η (φ j) x) atTop (𝓝 0) := by
      intro x
      simp_rw [hform]
      refine hweak _ (η.continuous_normed.comp (continuous_const.sub continuous_id)) ?_
      exact (η.hasCompactSupport_normed (μ := volume)).comp_homeomorph (Homeomorph.subLeft x)
    have hlim : Tendsto (fun j => ∫⁻ x, ‖moll η (φ j) x‖ₑ ^ r.toReal) atTop
        (𝓝 (∫⁻ _ : Sp N, 0)) := by
      refine tendsto_lintegral_of_dominated_convergence
        (K.indicator fun _ => (ENNReal.ofReal Cη * D) ^ r.toReal) ?_ ?_ ?_ ?_
      · intro j
        exact ((contDiff_moll η (hφ j)).continuous.enorm.measurable.pow_const _)
      · intro j
        refine Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ K
        · simp only [hx, indicator_of_mem]; gcongr; exact hbd j x
        · change ‖moll η (φ j) x‖ₑ ^ r.toReal ≤ _
          rw [hzero j x hx, enorm_zero, ENNReal.zero_rpow_of_pos (toReal_pos' r)]
          exact zero_le
      · rw [lintegral_indicator hK.measurableSet, setLIntegral_const]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (toReal_pos' r).le
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDt)) hK.measure_lt_top.ne
      · refine Eventually.of_forall fun x => ?_
        have h1 := (hpt x).enorm
        rw [enorm_zero] at h1
        have h2 := h1.ennrpow_const r.toReal
        rwa [ENNReal.zero_rpow_of_pos (toReal_pos' r)] at h2
    rw [lintegral_zero] at hlim
    simp_rw [← eLpNorm_rpow_toReal] at hlim
    have h3 := hlim.ennrpow_const (r.toReal)⁻¹
    simp_rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (toReal_pos' r).ne', ENNReal.rpow_one] at h3
    rwa [ENNReal.zero_rpow_of_pos (inv_pos.2 (toReal_pos' r))] at h3
  -- conclusion
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact ⟨0, fun _ _ => le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  obtain ⟨η, hη⟩ := exists_bump (N := N) (show 0 < ε.toReal / 2 / (B.toReal + 1) by positivity)
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_atTop_zero.1 (key η)) (ENNReal.ofReal (ε.toReal / 2))
    (by simpa using by positivity)
  refine ⟨n, fun j hj => ?_⟩
  have hmm : AEStronglyMeasurable (moll η (φ j)) volume :=
    (contDiff_moll η (hφ j)).continuous.aestronglyMeasurable
  calc eLpNorm (φ j) r volume = eLpNorm ((φ j - moll η (φ j)) + moll η (φ j)) r volume := by simp
    _ ≤ eLpNorm (φ j - moll η (φ j)) r volume + eLpNorm (moll η (φ j)) r volume :=
        eLpNorm_add_le ((hφ j).1.sub hmm) hmm hr.out.le
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := by
        refine add_le_add ?_ (hn j hj)
        refine (eLpNorm_sub_moll_le_grad (hφ j) (hg j) (hw j) (hcs j) η).trans ?_
        calc ENNReal.ofReal η.rOut * eLpNorm (g j) r volume ≤ ENNReal.ofReal η.rOut * B := by
              gcongr; exact hgB j
          _ = ENNReal.ofReal (η.rOut * B.toReal) := by
              rw [ENNReal.ofReal_mul η.rOut_pos.le, ENNReal.ofReal_toReal hB]
          _ ≤ _ := by
              refine ENNReal.ofReal_le_ofReal ?_
              calc η.rOut * B.toReal ≤ ε.toReal / 2 / (B.toReal + 1) * (B.toReal + 1) := by
                    gcongr; linarith
                _ = _ := by field_simp
    _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          ENNReal.ofReal_toReal hεt]

end DetCofPos
