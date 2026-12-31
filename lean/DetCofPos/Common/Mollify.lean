import DetCofPos.Common.Sobolev

/-!
# Mollification in `Lʳ(ℝᴺ)`, `1 < r < ∞`

Convolution with a normalized bump function: contraction, convergence, and the bound by the
gradient for smooth maps.

Adapted from `BoundedDistortion/Common/Mollify.lean` of the project Bounded-distortion-lean (same
authors), where the exponent is `3`. Here the exponent `r` is arbitrary in `]1, ∞[`. The conditions
on `r` are instances of `Fact`, so the statements for `r = 3` keep their form.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal Convolution

namespace DetCofPos

instance : Fact ((1 : ℝ≥0∞) < 3) := ⟨by norm_num⟩
instance : Fact ((3 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

theorem one_lt_toReal (r : ℝ≥0∞) [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)] : 1 < r.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt.out).2 hr.out

theorem toReal_pos' (r : ℝ≥0∞) [Fact (1 < r)] [Fact (r ≠ ⊤)] : 0 < r.toReal :=
  zero_lt_one.trans (one_lt_toReal r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)]

omit [NormedSpace ℝ E] in
theorem eLpNorm_rpow_toReal {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → E) :
    eLpNorm f r μ ^ r.toReal = ∫⁻ x, ‖f x‖ₑ ^ r.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans hr.out).ne' hrt.out,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (toReal_pos' r).ne', ENNReal.rpow_one]

omit [NormedSpace ℝ E] in
theorem eLpNorm_three_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → E) :
    eLpNorm f 3 μ ^ (3 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂μ := by
  simpa using eLpNorm_rpow_toReal (r := 3) (μ := μ) f

/-- Jensen's inequality for the power `r`. -/
theorem lintegral_rpow_toReal_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {a : Y → ℝ≥0∞} (ha : AEMeasurable a ν) :
    (∫⁻ y, a y ∂ν) ^ r.toReal ≤ ∫⁻ y, a y ^ r.toReal ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν
    (Real.HolderConjugate.conjExponent (one_lt_toReal r)) ha
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  calc (∫⁻ y, a y ∂ν) ^ r.toReal
      ≤ ((∫⁻ y, a y ^ r.toReal ∂ν) ^ (1 / r.toReal)) ^ r.toReal := by gcongr
    _ = _ := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (toReal_pos' r).ne', ENNReal.rpow_one]

/-- Minkowski's integral inequality for a probability measure, in the form used here. -/
theorem eLpNorm_integral_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [IsProbabilityMeasure ν] {G : X → Y → E}
    (hG : AEStronglyMeasurable (uncurry G) (μ.prod ν)) {c : ℝ≥0∞}
    (hc : ∀ᵐ y ∂ν, eLpNorm (fun x => G x y) r μ ≤ c) :
    eLpNorm (fun x => ∫ y, G x y ∂ν) r μ ≤ c := by
  rw [← ENNReal.rpow_le_rpow_iff (toReal_pos' r), eLpNorm_rpow_toReal]
  calc ∫⁻ x, ‖∫ y, G x y ∂ν‖ₑ ^ r.toReal ∂μ
      ≤ ∫⁻ x, ∫⁻ y, ‖G x y‖ₑ ^ r.toReal ∂ν ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG.prodMk_left] with x hx
        exact (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _)
          (toReal_pos' r).le).trans
          (lintegral_rpow_toReal_le hx.enorm)
    _ = ∫⁻ y, ∫⁻ x, ‖G x y‖ₑ ^ r.toReal ∂μ ∂ν :=
        lintegral_lintegral_swap (hG.enorm.pow_const _)
    _ ≤ ∫⁻ _, c ^ r.toReal ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hc] with y hy
        rw [← eLpNorm_rpow_toReal]; gcongr
    _ = c ^ r.toReal := by simp

variable {N : ℕ}

/-- The convolution with a normalized bump function. -/
noncomputable def moll (η : ContDiffBump (0 : Sp N)) (f : Sp N → E) : Sp N → E :=
  η.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

/-- The probability measure of density `η`. -/
noncomputable def bumpMeasure (η : ContDiffBump (0 : Sp N)) : Measure (Sp N) :=
  volume.withDensity fun y => ENNReal.ofReal (η.normed volume y)

instance (η : ContDiffBump (0 : Sp N)) : IsProbabilityMeasure (bumpMeasure η) := by
  constructor
  rw [bumpMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal η.integrable_normed
      (Eventually.of_forall fun x => η.nonneg_normed x), η.integral_normed, ENNReal.ofReal_one]

theorem moll_apply (η : ContDiffBump (0 : Sp N)) (f : Sp N → E) (x : Sp N) :
    moll η f x = ∫ y, f (x - y) ∂bumpMeasure η := by
  rw [bumpMeasure, integral_withDensity_eq_integral_toReal_smul
    (by exact (η.continuous_normed.measurable.ennreal_ofReal)) (by simp)]
  simp only [moll, convolution_def, ContinuousLinearMap.lsmul_apply,
    ENNReal.toReal_ofReal (η.nonneg_normed _)]

theorem ae_bumpMeasure_norm_le (η : ContDiffBump (0 : Sp N)) :
    ∀ᵐ y ∂bumpMeasure η, ‖y‖ ≤ η.rOut := by
  rw [bumpMeasure, ae_withDensity_iff (η.continuous_normed.measurable.ennreal_ofReal)]
  refine Eventually.of_forall fun y hy => ?_
  by_contra hlt
  refine hy ?_
  have : y ∉ support (η.normed volume) := by
    rw [η.support_normed_eq, mem_ball_zero_iff]; linarith [not_le.1 hlt]
  rw [notMem_support.1 this, ENNReal.ofReal_zero]

theorem bumpMeasure_ac (η : ContDiffBump (0 : Sp N)) : bumpMeasure η ≪ volume :=
  withDensity_absolutelyContinuous _ _

omit [NormedSpace ℝ E] in
theorem aestronglyMeasurable_sub (η : ContDiffBump (0 : Sp N)) {f : Sp N → E}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (uncurry fun x y : Sp N => f (x - y))
      (volume.prod (bumpMeasure η)) := by
  have h : AEStronglyMeasurable (fun z : Sp N × Sp N => f (z.1 - z.2)) (volume.prod volume) :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
  exact h.mono_ac (Measure.AbsolutelyContinuous.rfl.prod (bumpMeasure_ac η))

omit [NormedSpace ℝ E] in
theorem eLpNorm_comp_sub {f : Sp N → E} (hf : AEStronglyMeasurable f volume) (y : Sp N)
    (p : ℝ≥0∞) : eLpNorm (fun x => f (x - y)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_sub_right volume y)

theorem eLpNorm_moll_le (η : ContDiffBump (0 : Sp N)) {f : Sp N → E}
    (hf : AEStronglyMeasurable f volume) : eLpNorm (moll η f) r volume ≤ eLpNorm f r volume := by
  have : moll η f = fun x => ∫ y, f (x - y) ∂bumpMeasure η := funext (moll_apply η f)
  rw [this]
  exact eLpNorm_integral_le (aestronglyMeasurable_sub η hf)
    (Eventually.of_forall fun y => (eLpNorm_comp_sub hf y r).le)

/-- `f - η ⋆ f` is controlled by the translates of `f`. -/
theorem eLpNorm_sub_moll_le [CompleteSpace E] (η : ContDiffBump (0 : Sp N)) {f : Sp N → E}
    (hf : MemLp f r volume) {c : ℝ≥0∞}
    (hc : ∀ y, ‖y‖ ≤ η.rOut → eLpNorm (fun x => f x - f (x - y)) r volume ≤ c) :
    eLpNorm (f - moll η f) r volume ≤ c := by
  have hm := aestronglyMeasurable_sub η hf.1
  have h1 : AEStronglyMeasurable (uncurry fun x y : Sp N => f x - f (x - y))
      (volume.prod (bumpMeasure η)) := hf.1.comp_fst.sub hm
  have hint : ∀ᵐ x : Sp N, Integrable (fun y => f (x - y)) (bumpMeasure η) := by
    have h3 : ∫⁻ x, ∫⁻ y, ‖f (x - y)‖ₑ ^ r.toReal ∂bumpMeasure η < ⊤ := by
      rw [lintegral_lintegral_swap (hm.enorm.pow_const _)]
      simp_rw [← eLpNorm_rpow_toReal, eLpNorm_comp_sub hf.1]
      simpa using ENNReal.rpow_lt_top_of_nonneg (toReal_pos' r).le hf.2.ne
    have h4 := ae_lt_top' (AEMeasurable.lintegral_prod_right' (hm.enorm.pow_const r.toReal)) h3.ne
    filter_upwards [h4, hm.prodMk_left] with x hx hx2
    refine ⟨hx2, ?_⟩
    have h5 := lintegral_rpow_toReal_le (r := r) (ν := bumpMeasure η) hx2.enorm
    by_contra h6
    rw [HasFiniteIntegral, not_lt, top_le_iff] at h6
    simp only [uncurry] at h5 h6
    rw [h6, ENNReal.top_rpow_of_pos (toReal_pos' r)] at h5
    exact absurd (h5.trans_lt hx) (lt_irrefl _)
  have h2 : f - moll η f =ᵐ[volume] fun x => ∫ y, (f x - f (x - y)) ∂bumpMeasure η := by
    filter_upwards [hint] with x hx
    rw [integral_sub (integrable_const _) hx, integral_const, Pi.sub_apply, moll_apply]
    simp
  rw [eLpNorm_congr_ae h2]
  exact eLpNorm_integral_le h1 ((ae_bumpMeasure_norm_le η).mono hc)

/-- For a `C¹` map, `‖f - f(· - y)‖ᵣ ≤ ‖y‖ ‖∇f‖ᵣ`. -/
theorem eLpNorm_sub_translate_le [CompleteSpace E] {f : Sp N → E} (hf : ContDiff ℝ 1 f)
    (y : Sp N) :
    eLpNorm (fun x => f x - f (x - y)) r volume ≤ ‖y‖ₑ * eLpNorm (fderiv ℝ f) r volume := by
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have e : (fun x => f x - f (x - y))
      = fun x => ∫ t, fderiv ℝ f (x - y + t • y) y ∂ν := by
    funext x
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x - y + t • y))
        (fderiv ℝ f (x - y + t • y) y) t := by
      intro t
      have h2 : HasDerivAt (fun t : ℝ => x - y + t • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add (x - y)
      exact ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => h1 t) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_of_le zero_le_one] at h3
    simp only [one_smul, zero_smul, add_zero, sub_add_cancel] at h3
    exact h3.symm
  rw [e]
  have hG : Continuous (uncurry fun (x : Sp N) (t : ℝ) => fderiv ℝ f (x - y + t • y) y) := by
    fun_prop
  refine eLpNorm_integral_le (r := r) (ν := ν) hG.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  calc eLpNorm (fun x => fderiv ℝ f (x - y + t • y) y) r volume
      ≤ eLpNorm (fun x => ‖y‖ • fderiv ℝ f (x - y + t • y)) r volume := by
        refine eLpNorm_mono fun x => ?_
        rw [norm_smul, norm_norm, mul_comm]; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖y‖ₑ * eLpNorm (fun x => fderiv ℝ f (x - (y - t • y))) r volume := by
        have : (fun x => ‖y‖ • fderiv ℝ f (x - y + t • y))
            = ‖y‖ • fun x => fderiv ℝ f (x - (y - t • y)) := by
          funext x; simp only [Pi.smul_apply]; congr 2; abel
        rw [this, eLpNorm_const_smul ‖y‖ (fun x => fderiv ℝ f (x - (y - t • y))) r volume,
          enorm_norm]
    _ = ‖y‖ₑ * eLpNorm (fderiv ℝ f) r volume := by
        rw [eLpNorm_comp_sub hd.aestronglyMeasurable (y - t • y) r]

/-- Translations are continuous in `Lʳ`. -/
theorem exists_translate_le [CompleteSpace E] {f : Sp N → E} (hf : MemLp f r volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Sp N, ‖y‖ ≤ δ →
      eLpNorm (fun x => f x - f (x - y)) r volume ≤ ENNReal.ofReal ε := by
  obtain ⟨g, hg1, hg2, hg3⟩ := hf.exist_eLpNorm_sub_le hrt.out hr.out.le
    (show 0 < ε / 3 by positivity)
  have hg2' : ContDiff ℝ 1 g := hg2.of_le (by exact_mod_cast le_top)
  have hdm : MemLp (fderiv ℝ g) r volume :=
    (hg2'.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hg1.fderiv ℝ)
  set c : ℝ := (eLpNorm (fderiv ℝ g) r volume).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨ε / 3 / (c + 1), by positivity, fun y hy => ?_⟩
  have hgm : AEStronglyMeasurable g volume := hg2.continuous.aestronglyMeasurable
  have hdiff := hf.1.sub hgm
  have e : (fun x => f x - f (x - y))
      = ((f - g) + fun x => g x - g (x - y)) - fun x => (f - g) (x - y) := by
    funext x; simp only [Pi.sub_apply, Pi.add_apply]; abel
  have hgt : AEStronglyMeasurable (fun x => g x - g (x - y)) volume :=
    (by have := hg2.continuous; fun_prop : Continuous fun x => g x - g (x - y)).aestronglyMeasurable
  have hdt : AEStronglyMeasurable (fun x => (f - g) (x - y)) volume :=
    hdiff.comp_measurePreserving (measurePreserving_sub_right volume y)
  have h2 : eLpNorm (fun x => g x - g (x - y)) r volume ≤ ENNReal.ofReal (ε / 3) := by
    refine (eLpNorm_sub_translate_le hg2' y).trans ?_
    rw [← ENNReal.ofReal_toReal hdm.2.ne, ← hc, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg y)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖y‖ * c ≤ ε / 3 / (c + 1) * (c + 1) := by gcongr; linarith
      _ = ε / 3 := by field_simp
  rw [e]
  calc _ ≤ eLpNorm ((f - g) + fun x => g x - g (x - y)) r volume
          + eLpNorm (fun x => (f - g) (x - y)) r volume :=
        eLpNorm_sub_le (hdiff.add hgt) hdt hr.out.le
    _ ≤ (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) + ENNReal.ofReal (ε / 3) := by
        refine add_le_add ((eLpNorm_add_le hdiff hgt hr.out.le).trans (add_le_add hg3 h2)) ?_
        rw [eLpNorm_comp_sub hdiff]; exact hg3
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- `η ⋆ f → f` in `Lʳ` when the radius of `η` tends to zero. -/
theorem exists_moll_le {f : Sp N → E} [CompleteSpace E] (hf : MemLp f r volume) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ η : ContDiffBump (0 : Sp N), η.rOut ≤ δ →
      eLpNorm (f - moll η f) r volume ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := exists_translate_le hf hε
  exact ⟨δ, hδ, fun η hη => eLpNorm_sub_moll_le η hf fun y hy => h y (hy.trans hη)⟩

end DetCofPos
