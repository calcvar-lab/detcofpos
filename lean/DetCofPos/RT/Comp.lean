import DetCofPos.Analysis.Degree
import DetCofPos.Analysis.Pieces
import DetCofPos.Analysis.Extend

/-!
# Composition of Sobolev maps with smooth maps

* `WLoc.comp_contDiff`: the composition `i ∘ u` with a smooth map `i`, and `WLoc.comp_contDiffOn`
  when `i` is smooth on an open set that contains the values of `u`.
* `WLoc.comp_diffeo`: the composition `u ∘ γ` with an injective local diffeomorphism `γ`.
* `wloc_of_locally`: being in `WLoc` is a local property.

The proofs approximate `u` by smooth maps (`WLoc.exists_approx`) and pass to the limit in the
definition of the weak gradient.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

variable {N m m' : ℕ}

/-! ## Limits -/

/-- Uniform convergence on a compact set gives convergence in `L¹`. -/
theorem tendsto_L1_of_uniform {E : Type*} [NormedAddCommGroup E] {K : Set (Sp N)}
    (hK : IsCompact K) {f : ℕ → Sp N → E} {f₀ : Sp N → E} (h : TendstoUniformlyOn f f₀ atTop K) :
    Tendsto (fun n => eLpNorm (fun y => f n y - f₀ y) 1 (volume.restrict K)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h1 : Tendsto (fun C : ℝ => volume K * ENNReal.ofReal C) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun C : ℝ => volume K * ENNReal.ofReal C) (𝓝 0)
        (𝓝 (volume K * ENNReal.ofReal 0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal tendsto_id)
        (Or.inr hK.measure_lt_top.ne)
    rw [ENNReal.ofReal_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC, hC0⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 ε hε).and self_mem_nhdsWithin).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h C hC0] with n hn
  refine (eLpNorm_le_of_ae_bound (C := C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [← dist_eq_norm, dist_comm]; exact (hn y hy).le
  · simpa using hC

/-- Convergence in `Lʳ` gives convergence in `L¹` on a compact set. -/
theorem tendsto_L1_of_Lr {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞} (hr : 1 ≤ r)
    {K : Set (Sp N)} (hK : IsCompact K) {f : ℕ → Sp N → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict K))
    (h : Tendsto (fun n => eLpNorm (f n) r (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 1 (volume.restrict K)) atTop (𝓝 0) := by
  have hc : (volume.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / r.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ ?_
    · rw [ENNReal.toReal_one, one_div_one, sub_nonneg]
      rcases eq_or_ne r ⊤ with rfl | hr'
      · simp
      · have : 1 ≤ r.toReal := by
          rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hr' hr
        rw [div_le_one (by linarith)]; exact this
    · rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top.ne
  have h1 := ENNReal.Tendsto.mul_const h (Or.inr hc)
  rw [zero_mul] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr (hf n)

/-- Convergence in `L¹` of a sequence controlled by a sequence converging to zero and by small
multiples of a fixed integrable function. -/
theorem tendsto_L1_of_le {X E E' : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup E'] {F : ℕ → X → E} {B : ℕ → X → E'} {b : X → E'}
    {M : ℝ} (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n x‖ ≤ M * ‖B n x‖ + ε * ‖b x‖)
    (hM : 0 ≤ M) (hBm : ∀ᶠ n in atTop, AEStronglyMeasurable (B n) μ)
    (hB : Tendsto (fun n => eLpNorm (B n) 1 μ) atTop (𝓝 0)) (hb : MemLp b 1 μ) :
    Tendsto (fun n => eLpNorm (F n) 1 μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have h1 : Tendsto (fun C : ℝ => ENNReal.ofReal C * eLpNorm b 1 μ) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun C : ℝ => ENNReal.ofReal C * eLpNorm b 1 μ) (𝓝 0)
        (𝓝 (ENNReal.ofReal 0 * eLpNorm b 1 μ)) :=
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal tendsto_id) (Or.inr hb.eLpNorm_ne_top)
    rw [ENNReal.ofReal_zero, zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨ε, hε, hε0⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 h1 (η / 2) hη2).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have h3 : Tendsto (fun n => ENNReal.ofReal M * eLpNorm (B n) 1 μ) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hB (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  filter_upwards [h ε hε0, hBm, ENNReal.tendsto_nhds_zero.1 h3 (η / 2) hη2] with n h4 h5 h6
  have h7 : eLpNorm (F n) 1 μ ≤ eLpNorm (fun x => M * ‖B n x‖ + ε * ‖b x‖) 1 μ := by
    refine eLpNorm_mono_ae (h4.mono fun x hx => hx.trans ?_)
    exact le_abs_self _
  have h8 : eLpNorm (fun x => M * ‖B n x‖ + ε * ‖b x‖) 1 μ ≤
      eLpNorm (fun x => M * ‖B n x‖) 1 μ + eLpNorm (fun x => ε * ‖b x‖) 1 μ :=
    eLpNorm_add_le (h5.norm.const_mul M) (hb.1.norm.const_mul ε) le_rfl
  have h9 : eLpNorm (fun x => M * ‖B n x‖) 1 μ ≤ ENNReal.ofReal M * eLpNorm (B n) 1 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => by
      rw [norm_mul, norm_norm, Real.norm_of_nonneg hM]) 1
  have h10 : eLpNorm (fun x => ε * ‖b x‖) 1 μ ≤ ENNReal.ofReal ε * eLpNorm b 1 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => by
      rw [norm_mul, norm_norm, Real.norm_of_nonneg hε0.le]) 1
  calc _ ≤ η / 2 + η / 2 := h7.trans (h8.trans (add_le_add (h9.trans h6) (h10.trans hε)))
    _ = η := ENNReal.add_halves η

/-- Convergence of the integrals against a fixed function with compact support. -/
theorem tendsto_integral_smul_of_L1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Sp N)} {φ : Sp N → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hK : tsupport φ ⊆ K) {f : ℕ → Sp N → E} {f₀ : Sp N → E}
    (hf : ∀ᶠ n in atTop, IntegrableOn (f n) K) (hf₀ : IntegrableOn f₀ K)
    (h : Tendsto (fun n => eLpNorm (fun y => f n y - f₀ y) 1 (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, φ y • f n y) atTop (𝓝 (∫ y, φ y • f₀ y)) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have e : ∀ k : Sp N → E, ∫ y, φ y • k y = ∫ y in K, φ y • k y := fun k =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hy (hK h'), zero_smul]).symm
  have hi : ∀ k : Sp N → E, IntegrableOn k K → IntegrableOn (fun y => φ y • k y) K := fun k hk =>
    hk.bdd_smul C hφ.aestronglyMeasurable (Eventually.of_forall hC)
  simp_rw [e]
  refine tendsto_integral_of_L1' _ (hi _ hf₀).1 (hf.mono fun n hn => hi _ hn) ?_
  have h1 : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (fun y => f n y - f₀ y) 1
      (volume.restrict K)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) h (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
    fun n => ?_
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) 1
  rw [Pi.sub_apply, ← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- **Passage to the limit** in the definition of the weak gradient, for one test function. -/
theorem weak_identity_limit {ψ : Sp N → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (v : Sp N) {w : ℕ → Sp N → Tgt m} {w₀ : Sp N → Tgt m} {G : ℕ → Sp N → Mat m N}
    {G₀ : Sp N → Mat m N}
    (h : ∀ᶠ n in atTop, ∫ y, fderiv ℝ ψ y v • w n y = -∫ y, ψ y • G n y v)
    (iw : ∀ᶠ n in atTop, IntegrableOn (w n) (tsupport ψ)) (iw₀ : IntegrableOn w₀ (tsupport ψ))
    (iG : ∀ᶠ n in atTop, IntegrableOn (G n) (tsupport ψ)) (iG₀ : IntegrableOn G₀ (tsupport ψ))
    (hw : Tendsto (fun n => eLpNorm (fun y => w n y - w₀ y) 1 (volume.restrict (tsupport ψ)))
      atTop (𝓝 0))
    (hG : Tendsto (fun n => eLpNorm (fun y => G n y - G₀ y) 1 (volume.restrict (tsupport ψ)))
      atTop (𝓝 0)) :
    ∫ y, fderiv ℝ ψ y v • w₀ y = -∫ y, ψ y • G₀ y v := by
  have t1 := tendsto_integral_smul_of_L1 (φ := fun y => fderiv ℝ ψ y v)
    (contDiff_fderiv_apply hψ v).continuous
    (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset v))
    (tsupport_fderiv_apply_subset v) iw iw₀ hw
  have ap : ∀ k : Sp N → Mat m N, IntegrableOn k (tsupport ψ) →
      IntegrableOn (fun y => k y v) (tsupport ψ) := fun k hk =>
    (ContinuousLinearMap.apply ℝ (Tgt m) v).integrable_comp hk
  have hG' : Tendsto (fun n => eLpNorm (fun y => G n y v - G₀ y v) 1
      (volume.restrict (tsupport ψ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal ‖v‖ * eLpNorm (fun y => G n y - G₀ y) 1
        (volume.restrict (tsupport ψ))) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖v‖) hG
        (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
      fun n => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) 1
    rw [← _root_.sub_apply, mul_comm]
    exact ContinuousLinearMap.le_opNorm _ _
  have t2 := tendsto_integral_smul_of_L1 hψ.continuous hc Subset.rfl (iG.mono fun n hn => ap _ hn)
    (ap _ iG₀) hG'
  exact tendsto_nhds_unique_of_eventuallyEq t1 t2.neg h

/-- Composition with a map whose image measure is controlled. -/
theorem memLp_comp_of_map_le {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {μ : Measure X} {ν : Measure Y} {r C : ℝ≥0∞} (hr : r ≠ ⊤) (hC : C ≠ ⊤)
    {γ : X → Y} (hγ : AEMeasurable γ μ) (h : Measure.map γ μ ≤ C • ν) {k : Y → E}
    (hk : MemLp k r ν) : MemLp (fun x => k (γ x)) r μ ∧
      eLpNorm (fun x => k (γ x)) r μ ≤ C ^ (1 / r).toReal * eLpNorm k r ν := by
  have h1 : MemLp k r (Measure.map γ μ) := (hk.smul_measure hC).mono_measure h
  refine ⟨(memLp_map_measure_iff h1.1 hγ).1 h1, ?_⟩
  have h2 : eLpNorm (fun x => k (γ x)) r μ = eLpNorm k r (Measure.map γ μ) :=
    (eLpNorm_map_measure h1.1 hγ).symm
  rw [h2, ← smul_eq_mul, ← eLpNorm_smul_measure_of_ne_top hr]
  exact eLpNorm_mono_measure _ h

/-! ## Composition on the left -/

section Left

variable {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)] {Ω : Set (Sp N)}
  {u : Sp N → Tgt m} {g : Sp N → Mat m N}

omit hr hrt in
theorem continuous_comp_clm : Continuous fun q : Mat m' m × Mat m N => q.1.comp q.2 :=
  (ContinuousLinearMap.compL ℝ (Sp N) (Tgt m) (Tgt m')).continuous₂

omit hr hrt in
theorem memLp_of_le_mul {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : X → E} {k : X → F} {C : ℝ}
    (hk : MemLp k r μ) (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖k x‖) :
    MemLp f r μ := hk.of_le_mul hf h

omit hr hrt in
theorem memLp_sub' {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    {a b : X → E} (ha : MemLp a r μ) (hb : MemLp b r μ) : MemLp (fun y => a y - b y) r μ :=
  ha.sub hb

/-- **Composition with a smooth map on the left.** -/
theorem WLoc.comp_contDiff (hΩ : IsOpen Ω) (h : WLoc r Ω u g) {i : Tgt m → Tgt m'}
    (hi : ContDiff ℝ (⊤ : ℕ∞) i) :
    WLoc r Ω (fun x => i (u x)) fun x => (fderiv ℝ i (u x)).comp (g x) := by
  have hdi : Continuous (fderiv ℝ i) := hi.continuous_fderiv (by simp)
  have hm : ∀ K ⊆ Ω, IsCompact K →
      MemLp (fun x => (fderiv ℝ i (u x)).comp (g x)) r (volume.restrict K) := by
    intro K hK hKc
    have c1 : ContinuousOn (fun x => fderiv ℝ i (u x)) K := hdi.comp_continuousOn (h.cont.mono hK)
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn c1
    have m1 := h.memLp K hK hKc
    refine memLp_of_le_mul (C := C) m1 (continuous_comp_clm.comp_aestronglyMeasurable
      ((c1.aestronglyMeasurable hKc.measurableSet).prodMk m1.1)) ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
  refine ⟨hi.continuous.comp_continuousOn h.cont, hm, fun ψ hψ hc hs v => ?_⟩
  set K := tsupport ψ with hKdef
  have hK : IsCompact K := hc.isCompact
  have fK := isFiniteMeasure_compact hK
  obtain ⟨w, w1, w2, w3, w4⟩ := h.exists_approx hΩ hK hs
  have hD : ∀ n, fderiv ℝ (fun x => i (w n x)) =
      fun x => (fderiv ℝ i (w n x)).comp (fderiv ℝ (w n) x) := fun n => funext fun x =>
    fderiv_comp x ((hi.differentiable (by simp)) _) (((w1 n).differentiable (by simp)) x)
  have hcw : ∀ n, Continuous (fderiv ℝ (w n)) := fun n => (w1 n).continuous_fderiv (by simp)
  have huc : ContinuousOn u K := h.cont.mono hs
  have t1 : TendstoUniformlyOn (fun n x => i (w n x)) (fun x => i (u x)) atTop K :=
    tendstoUniformlyOn_comp (Φ := fun q : Sp N × Tgt m => i q.2) hK huc w3
      (hi.continuous.comp continuous_snd)
  have t2 : TendstoUniformlyOn (fun n x => fderiv ℝ i (w n x)) (fun x => fderiv ℝ i (u x))
      atTop K :=
    tendstoUniformlyOn_comp (Φ := fun q : Sp N × Tgt m => fderiv ℝ i q.2) hK huc w3
      (hdi.comp continuous_snd)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hdi.comp_continuousOn huc)
  have m1 := h.memLp K hs hK
  have m2 : ∀ n, MemLp (fderiv ℝ (w n)) r (volume.restrict K) := fun n =>
    memLp_of_continuousOn hK (hcw n).continuousOn
  refine weak_identity_limit hψ hc v (w := fun n x => i (w n x))
    (G := fun n x => (fderiv ℝ i (w n x)).comp (fderiv ℝ (w n) x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have h1 := hasWeakGrad_of_contDiff (hi.comp (w1 n)) univ ψ hψ hc (subset_univ _) v
    have h2 : fderiv ℝ (i ∘ w n) = _ := hD n
    rw [h2] at h1
    exact h1
  · exact Eventually.of_forall fun n =>
      (hi.continuous.comp (w1 n).continuous).continuousOn.integrableOn_compact hK
  · exact (hi.continuous.comp_continuousOn huc).integrableOn_compact hK
  · exact Eventually.of_forall fun n => (continuous_comp_clm.comp
      ((hdi.comp (w1 n).continuous).prodMk (hcw n))).continuousOn.integrableOn_compact hK
  · exact (hm K hs hK).integrable hr.out.le
  · exact tendsto_L1_of_uniform hK t1
  · -- convergence of the gradients
    have b1 : Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (w n) x - g x) 1
        (volume.restrict K)) atTop (𝓝 0) := tendsto_L1_of_Lr hr.out.le hK
          (fun n => (m2 n).1.sub m1.1) w4
    have hC0 : 0 ≤ |C| := abs_nonneg C
    refine tendsto_L1_of_le (M := |C| + 1) (b := g) (fun ε hε => ?_) (by linarith)
      (Eventually.of_forall fun n => (m2 n).1.sub m1.1) b1 (m1.mono_exponent hr.out.le)
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 t2 (min ε 1) (lt_min hε one_pos)] with n hn
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have h1 := hn x hx
    rw [dist_comm, dist_eq_norm] at h1
    have h2 : ‖fderiv ℝ i (w n x)‖ ≤ |C| + 1 := by
      have h3 : ‖fderiv ℝ i (w n x)‖ ≤
          ‖fderiv ℝ i (w n x) - fderiv ℝ i (u x)‖ + ‖fderiv ℝ i (u x)‖ := norm_le_norm_sub_add _ _
      have h4 : ‖fderiv ℝ i (u x)‖ ≤ |C| := (hC x hx).trans (le_abs_self C)
      linarith [min_le_right ε 1]
    have e : (fderiv ℝ i (w n x)).comp (fderiv ℝ (w n) x) - (fderiv ℝ i (u x)).comp (g x) =
        (fderiv ℝ i (w n x)).comp (fderiv ℝ (w n) x - g x) +
          (fderiv ℝ i (w n x) - fderiv ℝ i (u x)).comp (g x) := by
      ext v k
      simp
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (h1.le.trans (min_le_left _ _)) (norm_nonneg _))

/-! ## Locality -/

omit hr hrt in
/-- **Being in `WLoc` is a local property.** -/
theorem wloc_of_locally (hr1 : 1 ≤ r)
    (h : ∀ x ∈ Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ WLoc r U u g) : WLoc r Ω u g := by
  have hm : ∀ K ⊆ Ω, IsCompact K → MemLp g r (volume.restrict K) := by
    intro K hK hKc
    have key : ∃ M, MeasurableSet M ∧ K ⊆ M ∧ MemLp g r (volume.restrict M) := by
      refine hKc.induction_on (p := fun K => ∃ M, MeasurableSet M ∧ K ⊆ M ∧
        MemLp g r (volume.restrict M)) ⟨∅, MeasurableSet.empty, Subset.rfl, by simp⟩ ?_ ?_ ?_
      · rintro s t hst ⟨M, h1, h2, h3⟩
        exact ⟨M, h1, hst.trans h2, h3⟩
      · rintro s t ⟨M, h1, h2, h3⟩ ⟨M', h1', h2', h3'⟩
        exact ⟨M ∪ M', h1.union h1', union_subset_union h2 h2', memLp_union h1 h1' h3 h3'⟩
      · intro x hx
        obtain ⟨U, hU, hxU, hw⟩ := h x (hK hx)
        obtain ⟨L, hL, hxL, hLU⟩ := exists_compact_subset hU hxU
        exact ⟨interior L, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hxL), L,
          hL.measurableSet, interior_subset, hw.memLp L hLU hL⟩
    obtain ⟨M, -, h2, h3⟩ := key
    exact h3.mono_measure (Measure.restrict_mono h2 le_rfl)
  have hc : ContinuousOn u Ω := fun x hx => by
    obtain ⟨U, hU, hxU, hw⟩ := h x hx
    exact (hw.cont.continuousAt (hU.mem_nhds hxU)).continuousWithinAt
  refine ⟨hc, hm, hasWeakGrad_of_locally hc (fun K hK hKc => ?_) fun x hx => ?_⟩
  · have := isFiniteMeasure_compact hKc
    exact (hm K hK hKc).integrable hr1
  · obtain ⟨U, hU, hxU, hw⟩ := h x hx
    exact ⟨U, hU, hxU, hw.weak⟩

/-- **Composition on the left** with a map that is smooth on an open set containing the values. -/
theorem WLoc.comp_contDiffOn (hΩ : IsOpen Ω) (h : WLoc r Ω u g) {V : Set (Tgt m)} (hV : IsOpen V)
    (huV : MapsTo u Ω V) {i : Tgt m → Tgt m'} (hi : ContDiffOn ℝ (⊤ : ℕ∞) i V) :
    WLoc r Ω (fun x => i (u x)) fun x => (fderiv ℝ i (u x)).comp (g x) := by
  refine wloc_of_locally hr.out.le fun x hx => ?_
  obtain ⟨L, hL, hxL, hLV⟩ := exists_compact_subset hV (huV hx)
  obtain ⟨χ, χ1, -, χ3, -, χ5⟩ := exists_cutoff hL hV hLV
  have hj : ContDiff ℝ (⊤ : ℕ∞) fun y => χ y • i y := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact χ1.contDiffAt.smul (hi.contDiffAt (hV.mem_nhds (χ3 hy)))
    · have : (fun y => χ y • i y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hU : IsOpen (Ω ∩ u ⁻¹' interior L) := h.cont.isOpen_inter_preimage hΩ isOpen_interior
  refine ⟨_, hU, ⟨hx, hxL⟩, ((h.mono inter_subset_left).comp_contDiff hU hj).congr ?_ ?_⟩
  · intro y hy
    have : χ (u y) = 1 := χ5.self_of_nhdsSet _ (interior_subset hy.2)
    simp only [this, one_smul]
  · intro y hy
    have h1 : (fun y => χ y • i y) =ᶠ[𝓝 (u y)] i := by
      filter_upwards [isOpen_interior.mem_nhds hy.2] with z hz
      rw [show χ z = 1 from χ5.self_of_nhdsSet _ (interior_subset hz), one_smul]
    simp only [h1.fderiv_eq]

/-- A map that is smooth on an open set is in `WLoc`. -/
theorem wloc_of_contDiffOn (hΩ : IsOpen Ω) {i : Sp N → Tgt m} (hi : ContDiffOn ℝ (⊤ : ℕ∞) i Ω) :
    WLoc r Ω i (fderiv ℝ i) := by
  have h1 : WLoc r Ω (fun x : Sp N => x) fun _ => ContinuousLinearMap.id ℝ (Sp N) :=
    (wloc_of_contDiff _ _ (contDiff_id (𝕜 := ℝ) (E := Sp N) (n := 1))).congr (fun _ _ => rfl)
      fun x _ => fderiv_id
  exact (h1.comp_contDiffOn hΩ hΩ (mapsTo_id Ω) hi).congr (fun _ _ => rfl)
    fun x _ => ContinuousLinearMap.comp_id _

end Left

/-! ## Composition on the right -/

section Right

variable {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)] {Ω V : Set (Sp 3)}
  {u : Sp 3 → Tgt m} {g : Sp 3 → Mat m 3} {γ : Sp 3 → Sp 3}

omit hr hrt in
/-- The image of the measure under an injective local diffeomorphism, on a compact set. -/
theorem map_restrict_le (hV : IsOpen V) (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V) (hinj : InjOn γ V)
    (hdet : ∀ x ∈ V, (fderiv ℝ γ x).det ≠ 0) {K : Set (Sp 3)} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ C : ℝ, Measure.map γ (volume.restrict K) ≤
      ENNReal.ofReal C • volume.restrict (γ '' K) := by
  have hc : ContinuousOn γ K := hγ.continuousOn.mono hKV
  have hd : ContinuousOn (fun x => ((fderiv ℝ γ x).det)⁻¹) K :=
    ((continuous_clmDet.comp_continuousOn (hγ.continuousOn_fderiv_of_isOpen hV (by simp))).mono
      hKV).inv₀ fun x hx => hdet x (hKV hx)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd
  refine ⟨C, Measure.le_iff.2 fun s hs => ?_⟩
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hK.measurableSet) hs,
    Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  have hKs : MeasurableSet (K ∩ γ ⁻¹' s) := measurableSet_inter_preimage hK.measurableSet hc hs
  have hf' : ∀ x ∈ K ∩ γ ⁻¹' s, HasFDerivWithinAt γ (fderiv ℝ γ x) (K ∩ γ ⁻¹' s) x := fun x hx =>
    ((hγ.contDiffAt (hV.mem_nhds (hKV hx.1))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have h1 := lintegral_abs_det_fderiv_eq_addHaar_image volume hKs hf'
    (hinj.mono (inter_subset_left.trans hKV))
  have h2 : (volume.restrict K) (γ ⁻¹' s) ≤ volume (K ∩ γ ⁻¹' s) := by
    rw [Measure.restrict_apply' hK.measurableSet, inter_comm]
  have h3 : volume (K ∩ γ ⁻¹' s) ≤
      ENNReal.ofReal C * ∫⁻ x in K ∩ γ ⁻¹' s, ENNReal.ofReal |(fderiv ℝ γ x).det| := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_one]
    refine setLIntegral_mono' hKs fun x hx => ?_
    have h4 := hC x hx.1
    have h5 : 0 < |(fderiv ℝ γ x).det| := abs_pos.2 (hdet x (hKV hx.1))
    rw [Real.norm_eq_abs, abs_inv] at h4
    rw [← ENNReal.ofReal_mul ((inv_nonneg.2 h5.le).trans h4), ENNReal.one_le_ofReal]
    calc (1 : ℝ) = |(fderiv ℝ γ x).det|⁻¹ * |(fderiv ℝ γ x).det| := (inv_mul_cancel₀ h5.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 h5.le
  refine h2.trans (h3.trans ?_)
  rw [h1]
  gcongr
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hx.2, mem_image_of_mem γ hx.1⟩

/-- **Composition with an injective local diffeomorphism on the right.** -/
theorem WLoc.comp_diffeo (hΩ : IsOpen Ω) (hV : IsOpen V) (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ V)
    (hinj : InjOn γ V) (hdet : ∀ x ∈ V, (fderiv ℝ γ x).det ≠ 0) (hmaps : MapsTo γ V Ω)
    (h : WLoc r Ω u g) :
    WLoc r V (fun x => u (γ x)) fun x => (g (γ x)).comp (fderiv ℝ γ x) := by
  have hdγ : ContinuousOn (fderiv ℝ γ) V := hγ.continuousOn_fderiv_of_isOpen hV (by simp)
  -- composition of functions in `Lʳ`
  have key : ∀ K ⊆ V, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ k : Sp 3 → Mat m 3,
      MemLp k r (volume.restrict (γ '' K)) → MemLp (fun x => k (γ x)) r (volume.restrict K) ∧
        eLpNorm (fun x => k (γ x)) r (volume.restrict K) ≤
          C * eLpNorm k r (volume.restrict (γ '' K)) := by
    intro K hK hKc
    obtain ⟨C, hC⟩ := map_restrict_le hV hγ hinj hdet hKc hK
    have ham : AEMeasurable γ (volume.restrict K) :=
      (hγ.continuousOn.mono hK).aemeasurable hKc.measurableSet
    refine ⟨ENNReal.ofReal C ^ (1 / r).toReal,
      ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top, fun k hk => ?_⟩
    exact memLp_comp_of_map_le hrt.out ENNReal.ofReal_ne_top ham hC hk
  have him : ∀ K ⊆ V, IsCompact K → IsCompact (γ '' K) ∧ γ '' K ⊆ Ω := fun K hK hKc =>
    ⟨hKc.image_of_continuousOn (hγ.continuousOn.mono hK), by
      rintro _ ⟨x, hx, rfl⟩; exact hmaps (hK hx)⟩
  have hm : ∀ K ⊆ V, IsCompact K →
      MemLp (fun x => (g (γ x)).comp (fderiv ℝ γ x)) r (volume.restrict K) := by
    intro K hK hKc
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hdγ.mono hK)
    obtain ⟨C', -, hC'⟩ := key K hK hKc
    have m1 := (hC' g (h.memLp _ (him K hK hKc).2 (him K hK hKc).1)).1
    refine memLp_of_le_mul (C := C) m1 (continuous_comp_clm.comp_aestronglyMeasurable
      (m1.1.prodMk ((hdγ.mono hK).aestronglyMeasurable hKc.measurableSet))) ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  refine ⟨h.cont.comp hγ.continuousOn hmaps, hm, fun ψ hψ hc hs v => ?_⟩
  set K := tsupport ψ with hKdef
  have hK : IsCompact K := hc.isCompact
  have fK := isFiniteMeasure_compact hK
  obtain ⟨hK1, hK2⟩ := him K hs hK
  obtain ⟨w, w1, w2, w3, w4⟩ := h.exists_approx hΩ hK1 hK2
  have hcw : ∀ n, Continuous (fderiv ℝ (w n)) := fun n => (w1 n).continuous_fderiv (by simp)
  have hγc : ContinuousOn γ K := hγ.continuousOn.mono hs
  have t1 : TendstoUniformlyOn (fun n x => w n (γ x)) (fun x => u (γ x)) atTop K :=
    (w3.comp γ).mono (subset_preimage_image γ K)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hdγ.mono hs)
  obtain ⟨C', hC't, hC'⟩ := key K hs hK
  have m1 := h.memLp _ hK2 hK1
  have m2 : ∀ n, MemLp (fderiv ℝ (w n)) r (volume.restrict (γ '' K)) := fun n =>
    memLp_of_continuousOn hK1 (hcw n).continuousOn
  have hG : ∀ n, ContinuousOn (fun x => (fderiv ℝ (w n) (γ x)).comp (fderiv ℝ γ x)) K := fun n =>
    continuous_comp_clm.comp_continuousOn
      (((hcw n).comp_continuousOn hγc).prodMk (hdγ.mono hs))
  refine weak_identity_limit hψ hc v (w := fun n x => w n (γ x))
    (G := fun n x => (fderiv ℝ (w n) (γ x)).comp (fderiv ℝ γ x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have h0 : WLoc r V (fun x => w n (γ x)) fun x => (fderiv ℝ (w n) (γ x)).comp (fderiv ℝ γ x) :=
      (wloc_of_contDiffOn hV ((w1 n).comp_contDiffOn hγ)).congr (fun _ _ => rfl) fun x hx =>
        fderiv_comp x (((w1 n).differentiable (by simp)) _)
          ((hγ.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp))
    exact h0.weak ψ hψ hc hs v
  · exact Eventually.of_forall fun n =>
      ((w1 n).continuous.comp_continuousOn hγc).integrableOn_compact hK
  · exact ((h.cont.comp hγ.continuousOn hmaps).mono hs).integrableOn_compact hK
  · exact Eventually.of_forall fun n => (hG n).integrableOn_compact hK
  · exact (hm K hs hK).integrable hr.out.le
  · exact tendsto_L1_of_uniform hK t1
  · -- convergence of the gradients
    have m3 : ∀ n, MemLp (fun y => fderiv ℝ (w n) y - g y) r (volume.restrict (γ '' K)) :=
      fun n => memLp_sub' (m2 n) m1
    have b0 : Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (w n) (γ x) - g (γ x)) r
        (volume.restrict K)) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := C') w4 (Or.inr hC't)
      rw [mul_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
        fun n => (hC' _ (m3 n)).2
    have b1 := tendsto_L1_of_Lr hr.out.le hK (fun n => (hC' _ (m3 n)).1.1) b0
    refine tendsto_L1_of_le (M := |C|) (b := fun x => g (γ x)) (fun ε hε => ?_) (abs_nonneg C)
      (Eventually.of_forall fun n => (hC' _ (m3 n)).1.1) b1 ((hC' g m1).1.mono_exponent hr.out.le)
    refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have e : (fderiv ℝ (w n) (γ x)).comp (fderiv ℝ γ x) - (g (γ x)).comp (fderiv ℝ γ x) =
        (fderiv ℝ (w n) (γ x) - g (γ x)).comp (fderiv ℝ γ x) := by
      ext v k
      simp
    rw [e]
    have h1 : ‖fderiv ℝ γ x‖ ≤ |C| := (hC x hx).trans (le_abs_self C)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg _)))

end Right

end DetCofPos
