import DetCofPos.Common.SobolevTools
import DetCofPos.Common.WeakCalculus

/-!
# Poincaré's inequality on a cube, and Lebesgue points in `Lʳ`

The cubes are the balls of `Sp N = Fin N → ℝ` for the sup norm.

* `lintegral_comp_affine`: change of variables `y = s z + b`.
* `exists_poincare_smooth`, `exists_poincare`: for `u ∈ W^{1,r}`, there is a constant `a` with
  `‖u - a‖_{Lʳ(B)} ≤ 2ρ 2ᴺ ‖∇u‖_{Lʳ(B)} + ε`, where `B` is a cube of radius `ρ`.
* `ae_lebesgue_point`: almost every point is a Lebesgue point in `Lʳ`.

The proof for smooth maps follows `Soboxmeasures/PoincareWirtinger.lean` and the proof of
`ae_lebesgue_point` follows `Soboxmeasures/LpDifferentiation.lean`, both from the project
Soboxmeasures-lean (same authors). No cited result is used.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

theorem fact_one_lt {p : ℝ} (hp : 1 < p) : Fact (1 < ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hp⟩

theorem fact_ne_top (p : ℝ) : Fact (ENNReal.ofReal p ≠ ⊤) := ⟨ENNReal.ofReal_ne_top⟩

variable {N m : ℕ} {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)]

omit hr hrt in
/-- Change of variables `y = s z + b`. -/
theorem lintegral_comp_affine (f : Sp N → ℝ≥0∞) {s : ℝ} (hs : 0 < s) (b : Sp N) :
    ∫⁻ z, f (s • z + b) = ENNReal.ofReal (s ^ N)⁻¹ * ∫⁻ y, f y := by
  let e := (Homeomorph.smulOfNeZero s hs.ne' : Sp N ≃ₜ Sp N).toMeasurableEquiv
  have he : Measure.map e (volume : Measure (Sp N))
      = ENNReal.ofReal |(s ^ Module.finrank ℝ (Sp N))⁻¹| • volume :=
    Measure.map_addHaar_smul volume hs.ne'
  calc ∫⁻ z, f (s • z + b) = ∫⁻ y, f (y + b) ∂(Measure.map e volume) := by
        rw [lintegral_map_equiv]; rfl
    _ = _ := by
        rw [he, lintegral_smul_measure, lintegral_add_right_eq_self, Module.finrank_fin_fun,
          abs_of_pos (by positivity), smul_eq_mul]

theorem enorm_sub_rpow_le_segment {φ : Sp N → Tgt m} (hφ : ContDiff ℝ 1 φ) (y z : Sp N) :
    ‖φ y - φ z‖ₑ ^ r.toReal ≤ ‖y - z‖ₑ ^ r.toReal *
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ φ (z + t • (y - z))‖ₑ ^ r.toReal := by
  have hd : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hp := (toReal_pos' r).le
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hc : Continuous fun t : ℝ => fderiv ℝ φ (z + t • (y - z)) := by fun_prop
  have e : φ y - φ z = ∫ t, fderiv ℝ φ (z + t • (y - z)) (y - z) ∂ν := by
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (z + t • (y - z)))
        (fderiv ℝ φ (z + t • (y - z)) (y - z)) t := by
      intro t
      have h2 : HasDerivAt (fun t : ℝ => z + t • (y - z)) (y - z) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - z)).const_add z
      exact ((hφ.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => h1 t) (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_of_le zero_le_one] at h3
    simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h3
    exact h3.symm
  rw [e]
  calc ‖∫ t, fderiv ℝ φ (z + t • (y - z)) (y - z) ∂ν‖ₑ ^ r.toReal
      ≤ (∫⁻ t, ‖y - z‖ₑ * ‖fderiv ℝ φ (z + t • (y - z))‖ₑ ∂ν) ^ r.toReal := by
        refine ENNReal.rpow_le_rpow ?_ hp
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
        rw [mul_comm]; exact ContinuousLinearMap.le_opENorm _ _
    _ = ‖y - z‖ₑ ^ r.toReal * (∫⁻ t, ‖fderiv ℝ φ (z + t • (y - z))‖ₑ ∂ν) ^ r.toReal := by
        rw [lintegral_const_mul' _ _ enorm_ne_top, ENNReal.mul_rpow_of_nonneg _ _ hp]
    _ ≤ _ := by
        gcongr
        exact lintegral_rpow_toReal_le hc.enorm.measurable.aemeasurable

omit hr hrt in
/-- A homothety of ratio `s ≥ 1/2` multiplies the integral over a set by at most `2ᴺ`. -/
theorem lintegral_indicator_comp_le {G : Sp N → ℝ≥0∞} {s : ℝ} (hs : 1 / 2 ≤ s) (b : Sp N)
    {Q : Set (Sp N)} (hQ : MeasurableSet Q) (A : Set (Sp N)) :
    ∫⁻ y in A, Q.indicator G (s • y + b) ≤ 2 ^ N * ∫⁻ w in Q, G w := by
  have hs0 : 0 < s := by linarith
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_comp_affine _ hs0, lintegral_indicator hQ]
  gcongr
  rw [← inv_pow, ENNReal.ofReal_pow (by positivity)]
  gcongr
  rw [← ENNReal.ofReal_ofNat 2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_le_comm₀ hs0 two_pos]; linarith

omit hr hrt in
/-- Tonelli's theorem for three variables. -/
theorem lintegral_rotate {H : Sp N → Sp N → ℝ → ℝ≥0∞}
    (hH : Measurable fun q : (Sp N × Sp N) × ℝ => H q.1.1 q.1.2 q.2) (Q : Set (Sp N)) :
    ∫⁻ z in Q, ∫⁻ y in Q, ∫⁻ t in Ioc (0 : ℝ) 1, H z y t =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in Q, ∫⁻ y in Q, H z y t := by
  have h1 : ∀ z, ∫⁻ y in Q, ∫⁻ t in Ioc (0 : ℝ) 1, H z y t =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in Q, H z y t := by
    intro z
    refine lintegral_lintegral_swap ?_
    exact (hH.comp ((measurable_const.prodMk measurable_fst).prodMk
      measurable_snd)).aemeasurable
  simp only [h1]
  refine lintegral_lintegral_swap ?_
  refine Measurable.aemeasurable ?_
  refine Measurable.lintegral_prod_right' (f := fun (q : (Sp N × ℝ) × Sp N) =>
    H q.1.1 q.2 q.1.2) ?_
  exact hH.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

/-- Poincaré's inequality for smooth maps, with a double integral. -/
theorem lintegral_lintegral_enorm_sub_le {φ : Sp N → Tgt m} (hφ : ContDiff ℝ 1 φ) {ρ : ℝ}
    (x : Sp N) :
    ∫⁻ z in ball x ρ, ∫⁻ y in ball x ρ, ‖φ y - φ z‖ₑ ^ r.toReal ≤
      ENNReal.ofReal (2 * ρ) ^ r.toReal * (2 ^ N * volume (ball x ρ) *
        ∫⁻ w in ball x ρ, ‖fderiv ℝ φ w‖ₑ ^ r.toReal) := by
  have hp := (toReal_pos' r).le
  set Q := ball x ρ with hQ_def
  have hQm : MeasurableSet Q := isOpen_ball.measurableSet
  set G : Sp N → ℝ≥0∞ := fun w => ‖fderiv ℝ φ w‖ₑ ^ r.toReal with hG_def
  have hdf : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have hGm : Measurable G := hdf.enorm.measurable.pow_const _
  set H : Sp N → Sp N → ℝ → ℝ≥0∞ := fun z y t => Q.indicator G (z + t • (y - z)) with hH_def
  have hHm : Measurable fun q : (Sp N × Sp N) × ℝ => H q.1.1 q.1.2 q.2 := by
    refine (hGm.indicator hQm).comp ?_
    fun_prop
  -- pointwise bound
  have hA : ∀ z ∈ Q, ∀ y ∈ Q, ‖φ y - φ z‖ₑ ^ r.toReal ≤
      ENNReal.ofReal (2 * ρ) ^ r.toReal * ∫⁻ t in Ioc (0 : ℝ) 1, H z y t := by
    intro z hz y hy
    refine (enorm_sub_rpow_le_segment hφ y z).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow ?_ hp) ?_)
    · rw [← edist_eq_enorm_sub, edist_dist]
      refine ENNReal.ofReal_le_ofReal ((dist_triangle_right y z x).trans ?_)
      linarith [mem_ball.1 hy, mem_ball.1 hz]
    · refine le_of_eq (setLIntegral_congr_fun (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
        fun t ht => ?_)
      have hmem : z + t • (y - z) ∈ Q :=
        (convex_ball x ρ).add_smul_sub_mem hz hy ⟨ht.1.le, ht.2⟩
      simp only [hH_def, indicator_of_mem hmem, hG_def]
  -- bound for fixed `t`
  have hC : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ z in Q, ∫⁻ y in Q, H z y t ≤
      2 ^ N * volume Q * ∫⁻ w in Q, G w := by
    intro t ht
    rcases le_or_gt t (1 / 2) with h | h
    · have hsw : ∫⁻ z in Q, ∫⁻ y in Q, H z y t = ∫⁻ y in Q, ∫⁻ z in Q, H z y t := by
        refine lintegral_lintegral_swap ?_
        exact (hHm.comp (measurable_id.prodMk measurable_const)).aemeasurable
      rw [hsw]
      calc ∫⁻ y in Q, ∫⁻ z in Q, H z y t ≤ ∫⁻ _ in Q, 2 ^ N * ∫⁻ w in Q, G w := by
            refine lintegral_mono fun y => ?_
            have hh : ∀ z, H z y t = Q.indicator G ((1 - t) • z + t • y) := by
              intro z
              simp only [hH_def]
              congr 1
              module
            simp only [hh]
            exact lintegral_indicator_comp_le (by linarith) _ hQm Q
        _ = _ := by rw [setLIntegral_const]; ring
    · calc ∫⁻ z in Q, ∫⁻ y in Q, H z y t ≤ ∫⁻ _ in Q, 2 ^ N * ∫⁻ w in Q, G w := by
            refine lintegral_mono fun z => ?_
            have hh : ∀ y, H z y t = Q.indicator G (t • y + (1 - t) • z) := by
              intro y
              simp only [hH_def]
              congr 1
              module
            simp only [hh]
            exact lintegral_indicator_comp_le h.le _ hQm Q
        _ = _ := by rw [setLIntegral_const]; ring
  have hB : ∫⁻ z in Q, ∫⁻ y in Q, ∫⁻ t in Ioc (0 : ℝ) 1, H z y t =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in Q, ∫⁻ y in Q, H z y t := lintegral_rotate hHm Q
  have hct : ENNReal.ofReal (2 * ρ) ^ r.toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
  calc ∫⁻ z in Q, ∫⁻ y in Q, ‖φ y - φ z‖ₑ ^ r.toReal
      ≤ ∫⁻ z in Q, ∫⁻ y in Q, ENNReal.ofReal (2 * ρ) ^ r.toReal *
          ∫⁻ t in Ioc (0 : ℝ) 1, H z y t := by
        refine setLIntegral_mono' hQm fun z hz => ?_
        exact setLIntegral_mono' hQm fun y hy => hA z hz y hy
    _ = ENNReal.ofReal (2 * ρ) ^ r.toReal *
          ∫⁻ z in Q, ∫⁻ y in Q, ∫⁻ t in Ioc (0 : ℝ) 1, H z y t := by
        rw [← lintegral_const_mul' _ _ hct]
        congr 1; ext z
        rw [lintegral_const_mul' _ _ hct]
    _ ≤ _ := by
        rw [hB]
        gcongr
        calc ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z in Q, ∫⁻ y in Q, H z y t
            ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, 2 ^ N * volume Q * ∫⁻ w in Q, G w :=
              setLIntegral_mono' measurableSet_Ioc hC
          _ = _ := by simp

/-- **Poincaré's inequality on a cube, for smooth maps.** -/
theorem exists_poincare_smooth {φ : Sp N → Tgt m} (hφ : ContDiff ℝ 1 φ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : Sp N) : ∃ a : Tgt m, eLpNorm (fun y => φ y - a) r (volume.restrict (ball x ρ)) ≤
      ENNReal.ofReal (2 * ρ) * 2 ^ N * eLpNorm (fderiv ℝ φ) r (volume.restrict (ball x ρ)) := by
  have hp0 := toReal_pos' r
  have hp1 := one_lt_toReal r
  set Q := ball x ρ with hQ_def
  have hQ0 : volume Q ≠ 0 := (measure_ball_pos volume x hρ).ne'
  have hQT : volume Q ≠ ⊤ := measure_ball_lt_top.ne
  have hm : Measurable fun z => ∫⁻ y in Q, ‖φ y - φ z‖ₑ ^ r.toReal := by
    refine Measurable.lintegral_prod_right' (f := fun q : Sp N × Sp N =>
      ‖φ q.2 - φ q.1‖ₑ ^ r.toReal) ?_
    have := hφ.continuous
    have hc : Continuous fun q : Sp N × Sp N => φ q.2 - φ q.1 := by fun_prop
    exact hc.enorm.measurable.pow_const _
  obtain ⟨z, -, hz⟩ := exists_le_setLAverage hQ0 hQT hm.aemeasurable.restrict
  refine ⟨φ z, ?_⟩
  rw [← ENNReal.rpow_le_rpow_iff hp0, eLpNorm_rpow_toReal,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    eLpNorm_rpow_toReal]
  refine hz.trans ?_
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ((lintegral_lintegral_enorm_sub_le hφ x).trans ?_)
  have h2 : (2 : ℝ≥0∞) ^ N ≤ (2 ^ N) ^ r.toReal := by
    conv_lhs => rw [← ENNReal.rpow_one (2 ^ N)]
    exact ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hp1.le
  calc _ = ENNReal.ofReal (2 * ρ) ^ r.toReal * 2 ^ N *
        (∫⁻ w in Q, ‖fderiv ℝ φ w‖ₑ ^ r.toReal) * volume Q := by ring
    _ ≤ _ := by gcongr

/-- **Poincaré's inequality on a cube, for Sobolev maps**, with an error `ε > 0`. -/
theorem exists_poincare {U : Set (Sp N)} (hU : IsOpen U) {u : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hu : MemLp u r (volume.restrict U)) (hg : MemLp g r (volume.restrict U))
    (hw : HasWeakGrad U u g) {x : Sp N} {ρ : ℝ} (hρ : 0 < ρ) (hB : closedBall x ρ ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Tgt m, eLpNorm (fun y => u y - a) r (volume.restrict (ball x ρ)) ≤
      ENNReal.ofReal (2 * ρ) * 2 ^ N * eLpNorm g r (volume.restrict (ball x ρ))
        + ENNReal.ofReal ε := by
  set Q := ball x ρ with hQ_def
  have hQm : MeasurableSet Q := isOpen_ball.measurableSet
  obtain ⟨χ, χ1, χ2, χ3, χ4, χ5⟩ := exists_cutoff (isCompact_closedBall x ρ) hU hB
  have hd : Continuous (fderiv ℝ χ) := χ1.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hd.bounded_above_of_compact_support (χ2.fderiv ℝ)
  have χz : ∀ y ∉ U, χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (χ3 h)
  have χz' : ∀ y ∉ U, fderiv ℝ χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (χ3 (tsupport_fderiv_subset ℝ h))
  -- the localized map
  set f : Sp N → Tgt m := fun y => χ y • u y with hf_def
  set G : Sp N → Mat m N := fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y) with hG_def
  have ext0 : ∀ {E : Type} [NormedAddCommGroup E] {h : Sp N → E}, (∀ y ∉ U, h y = 0) →
      MemLp h r (volume.restrict U) → MemLp h r volume := by
    intro E _ h h0 hm
    have : U.indicator h = h := indicator_eq_self.2 fun y hy => by
      by_contra hyU; exact hy (h0 y hyU)
    rw [← this]; exact (memLp_indicator_iff_restrict hU.measurableSet).2 hm
  have hfm : MemLp f r volume := ext0 (fun y hy => by simp [hf_def, χz y hy])
    (hu.of_le_mul (c := 1) (χ1.continuous.aestronglyMeasurable.smul hu.1)
      (Eventually.of_forall fun y => by
        change ‖χ y • u y‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ4 y).1]
        exact mul_le_mul_of_nonneg_right (χ4 y).2 (norm_nonneg _)))
  have hGm : MemLp G r volume := ext0 (fun y hy => by
      simp only [hG_def, χz y hy, χz' y hy, zero_smul, zero_add]; ext; simp)
    ((hg.of_le_mul (c := 1) (χ1.continuous.aestronglyMeasurable.smul hg.1)
      (Eventually.of_forall fun y => by
        change ‖χ y • g y‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ4 y).1]
        exact mul_le_mul_of_nonneg_right (χ4 y).2 (norm_nonneg _))).add
    (hu.of_le_mul (c := M) 
      (((ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m)).continuous₂).comp_aestronglyMeasurable
        (hd.aestronglyMeasurable.prodMk hu.1))
      (Eventually.of_forall fun y => by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))))
  have hfw : HasWeakGrad univ f G := HasWeakGrad.smul_cutoff hr.out.le hu hg hw χ1 χ3
  have hfc : HasCompactSupport f := χ2.smul_right
  have hfQ : ∀ y ∈ Q, f y = u y := fun y hy => by
    have := (χ5.filter_mono (nhds_le_nhdsSet (ball_subset_closedBall hy))).self_of_nhds
    simp only [hf_def, this, one_smul]
  have hGQ : ∀ y ∈ Q, G y = g y := fun y hy => by
    have h1 : ∀ᶠ y in 𝓝 y, χ y = 1 := χ5.filter_mono (nhds_le_nhdsSet (ball_subset_closedBall hy))
    have h2 : fderiv ℝ χ y = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := χ) (f := fun _ => (1 : ℝ)) h1]; simp
    simp only [hG_def, h1.self_of_nhds, h2, one_smul]
    ext; simp
  -- smooth approximation
  set C : ℝ≥0∞ := ENNReal.ofReal (2 * ρ) * 2 ^ N with hC
  have hCr : C = ENNReal.ofReal (2 * ρ * 2 ^ N) := by
    rw [hC, ENNReal.ofReal_mul (p := 2 * ρ) (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat]
  set η : ℝ := ε / (1 + 2 * ρ * 2 ^ N) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨v, v1, -, v3, v4⟩ := exists_smooth_approx hfm hGm hfw hfc hη0
  have v1' : ContDiff ℝ 1 v := v1.of_le (by exact_mod_cast le_top)
  have hvm : AEStronglyMeasurable v volume := v1.continuous.aestronglyMeasurable
  have hdm : AEStronglyMeasurable (fderiv ℝ v) volume :=
    (v1'.continuous_fderiv one_ne_zero).aestronglyMeasurable
  obtain ⟨a, ha⟩ := exists_poincare_smooth (r := r) v1' hρ x
  refine ⟨a, ?_⟩
  have e1 : eLpNorm (fun y => u y - a) r (volume.restrict Q)
      = eLpNorm ((f - v) + fun y => v y - a) r (volume.restrict Q) := by
    refine eLpNorm_congr_ae ((ae_restrict_mem hQm).mono fun y hy => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hfQ y hy]; abel
  have e2 : eLpNorm (fderiv ℝ v) r (volume.restrict Q)
      ≤ eLpNorm g r (volume.restrict Q) + ENNReal.ofReal η := by
    have e3 : eLpNorm (fderiv ℝ v) r (volume.restrict Q)
        = eLpNorm (g - (G - fderiv ℝ v)) r (volume.restrict Q) := by
      refine eLpNorm_congr_ae ((ae_restrict_mem hQm).mono fun y hy => ?_)
      simp only [Pi.sub_apply, hGQ y hy]; abel
    rw [e3]
    refine (eLpNorm_sub_le (hg.1.mono_measure (Measure.restrict_mono
      (ball_subset_closedBall.trans hB) le_rfl)) (hGm.1.sub hdm).restrict hr.out.le).trans ?_
    gcongr
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans v4
  rw [e1]
  refine (eLpNorm_add_le (hfm.1.sub hvm).restrict
    (hvm.sub aestronglyMeasurable_const).restrict hr.out.le).trans ?_
  calc _ ≤ ENNReal.ofReal η + C * (eLpNorm g r (volume.restrict Q) + ENNReal.ofReal η) := by
        refine add_le_add ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans v3) ?_
        exact ha.trans (by gcongr)
    _ = C * eLpNorm g r (volume.restrict Q) + (ENNReal.ofReal η + C * ENNReal.ofReal η) := by ring
    _ = _ := by
        congr 1
        rw [hCr, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hη0.le (by positivity)]
        congr 1; rw [hη]; field_simp

/-- **Lebesgue points in `Lʳ`.** Let `Ω` be open with finite measure and `g ∈ Lʳ(Ω)`. For almost
every `x ∈ Ω` and every `ε > 0`, `‖g - g(x)‖_{Lʳ(B)} ≤ ε |B|^{1/r}` for every small cube `B`
centered at `x`. -/
theorem ae_lebesgue_point {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {Ω : Set (Sp N)} (hΩ : IsOpen Ω) (hv : volume Ω ≠ ⊤) {g : Sp N → E}
    (hg : MemLp g r (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun y => g y - g x) r (volume.restrict (closedBall x ρ))
        ≤ ε * volume (closedBall x ρ) ^ (1 / r.toReal) := by
  have hp0 := toReal_pos' r
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hv
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ c ∈ D, Tendsto
      (fun ρ => (∫⁻ y in closedBall x ρ, Ω.indicator (fun y => ‖g y - c‖ₑ ^ r.toReal) y) /
        volume (closedBall x ρ)) (𝓝[>] 0) (𝓝 (Ω.indicator (fun y => ‖g y - c‖ₑ ^ r.toReal) x)) := by
    rw [ae_ball_iff hDc]
    intro c _
    have hm : MemLp (fun y => g y - c) r (volume.restrict Ω) := hg.sub (memLp_const c)
    have h1 := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (Sp N))
      1).ae_tendsto_lintegral_div
      (f := Ω.indicator fun y => ‖g y - c‖ₑ ^ r.toReal)
      ((aemeasurable_indicator_iff hΩ.measurableSet).2 (hm.1.enorm.pow_const _)) (by
        rw [lintegral_indicator hΩ.measurableSet, ← eLpNorm_rpow_toReal (r := r)]
        exact ENNReal.rpow_ne_top_of_nonneg hp0.le hm.2.ne)
    filter_upwards [ae_restrict_of_ae h1] with x hx
    refine hx.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume (K := 1)
      (fun _ : ℝ => x) (fun ρ => ρ) tendsto_id ?_)
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact mem_closedBall_self (by positivity)
  filter_upwards [hall, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ ε hε
  obtain ⟨c, hcD, hc⟩ := hDd.exists_dist_lt (g x) (show (0 : ℝ) < ε / 2 by positivity)
  have hcx : ‖g x - c‖ₑ < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← edist_eq_enorm_sub, edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
    simpa using hc
  have h1 := hx c hcD
  rw [indicator_of_mem hxΩ] at h1
  have h2 := h1.eventually (gt_mem_nhds (ENNReal.rpow_lt_rpow hcx hp0))
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  filter_upwards [h2, self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hR)] with ρ
    hρ1 (hρ0 : 0 < ρ) hρR
  have hsub : closedBall x ρ ⊆ Ω := (closedBall_subset_ball hρR).trans hball
  set B := closedBall x ρ with hBdef
  have hB0 : volume B ≠ 0 := (measure_closedBall_pos volume x hρ0).ne'
  have hBT : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet
  have h3 : eLpNorm (fun y => g y - c) r (volume.restrict B)
      ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) * volume B ^ (1 / r.toReal) := by
    rw [← ENNReal.rpow_le_rpow_iff hp0, eLpNorm_rpow_toReal, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have h4 := (ENNReal.div_le_iff hB0 hBT).1 hρ1.le
    refine (le_of_eq ?_).trans h4
    exact setLIntegral_congr_fun hBm fun y hy => by rw [indicator_of_mem (hsub hy)]
  have h5 : eLpNorm (fun _ : Sp N => c - g x) r (volume.restrict B)
      ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) * volume B ^ (1 / r.toReal) := by
    rw [eLpNorm_const' _ (zero_lt_one.trans hr.out).ne' hrt.out, Measure.restrict_apply_univ]
    gcongr
    rw [← enorm_neg, neg_sub]; exact hcx.le
  have hgB : AEStronglyMeasurable g (volume.restrict B) :=
    hg.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  calc eLpNorm (fun y => g y - g x) r (volume.restrict B)
      = eLpNorm ((fun y => g y - c) + fun _ => c - g x) r (volume.restrict B) := by
        congr 1; funext y; simp
    _ ≤ _ := eLpNorm_add_le (hgB.sub aestronglyMeasurable_const) aestronglyMeasurable_const
        hr.out.le
    _ ≤ _ := add_le_add h3 h5
    _ = ε * volume B ^ (1 / r.toReal) := by
        rw [← add_mul, ← ENNReal.coe_add, add_halves]

end DetCofPos
