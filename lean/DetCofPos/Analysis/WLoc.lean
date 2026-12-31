import DetCofPos.Common.SobolevTools
import DetCofPos.External.ClosureTools

/-!
# Continuous Sobolev maps on an open set

`WLoc p Ω u g`: `u` is continuous on the open set `Ω`, and `g ∈ Lᵖ_loc(Ω)` is its weak gradient.

* `WLoc.exists_approx`: smooth maps with compact support, converging uniformly on a given compact
  subset of `Ω`, with convergence of the gradients in `Lᵖ`.
* `WLoc.cutoff`: the product with a cut-off function is a Sobolev map on the whole space.
* `HasWeakGrad.congr_ae`, `HasWeakGrad.congr_ae_grad`: changes on null sets.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

variable {N m : ℕ}

/-- `u` is continuous on `Ω`, and `g ∈ Lᵖ_loc(Ω)` is its weak gradient. -/
structure WLoc (p : ℝ≥0∞) (Ω : Set (Sp N)) (u : Sp N → Tgt m) (g : Sp N → Mat m N) : Prop where
  cont : ContinuousOn u Ω
  memLp : ∀ K ⊆ Ω, IsCompact K → MemLp g p (volume.restrict K)
  weak : HasWeakGrad Ω u g

section Basic

variable {p : ℝ≥0∞} {Ω Ω' : Set (Sp N)} {u : Sp N → Tgt m} {g : Sp N → Mat m N}

theorem HasWeakGrad.mono (h : HasWeakGrad Ω u g) (hs : Ω' ⊆ Ω) : HasWeakGrad Ω' u g :=
  fun ψ h1 h2 h3 v => h ψ h1 h2 (h3.trans hs) v

theorem WLoc.mono (h : WLoc p Ω u g) (hs : Ω' ⊆ Ω) : WLoc p Ω' u g :=
  ⟨h.cont.mono hs, fun K hK hc => h.memLp K (hK.trans hs) hc, h.weak.mono hs⟩

theorem isFiniteMeasure_compact {K : Set (Sp N)} (hK : IsCompact K) :
    IsFiniteMeasure (volume.restrict K) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩

theorem WLoc.mono_exponent {q : ℝ≥0∞} (h : WLoc p Ω u g) (hq : q ≤ p) : WLoc q Ω u g :=
  ⟨h.cont, fun K hK hc => by
    have := isFiniteMeasure_compact hc
    exact (h.memLp K hK hc).mono_exponent hq, h.weak⟩

theorem W1p.wloc (v : W1p N m p Ω) (hc : ContinuousOn v.toFun Ω) : WLoc p Ω v.toFun v.grad :=
  ⟨hc, fun _ hK _ => v.memLp_grad.mono_measure (Measure.restrict_mono hK le_rfl), v.weak⟩

/-- A weak gradient depends only on the values in the set. -/
theorem HasWeakGrad.congr {u' : Sp N → Tgt m} {g' : Sp N → Mat m N} (h : HasWeakGrad Ω u g)
    (hu : EqOn u u' Ω) (hg : EqOn g g' Ω) : HasWeakGrad Ω u' g' := by
  intro ψ h1 h2 h3 v
  have e1 : (fun y => fderiv ℝ ψ y v • u' y) = fun y => fderiv ℝ ψ y v • u y := by
    funext y
    by_cases hy : y ∈ tsupport ψ
    · rw [hu (h3 hy)]
    · have : fderiv ℝ ψ y v = 0 := by
        by_contra hne
        exact hy (tsupport_fderiv_apply_subset v (subset_tsupport _ hne))
      rw [this, zero_smul, zero_smul]
  have e2 : (fun y => ψ y • g' y v) = fun y => ψ y • g y v := by
    funext y
    by_cases hy : y ∈ tsupport ψ
    · rw [hg (h3 hy)]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  rw [e1, e2]
  exact h ψ h1 h2 h3 v

/-- A weak gradient can be changed on a null set. -/
theorem HasWeakGrad.congr_ae_grad {g' : Sp N → Mat m N} (h : HasWeakGrad Ω u g)
    (hg : ∀ᵐ x, x ∈ Ω → g x = g' x) : HasWeakGrad Ω u g' := by
  intro ψ h1 h2 h3 v
  rw [h ψ h1 h2 h3 v]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  by_cases hxs : x ∈ tsupport ψ
  · rw [hx (h3 hxs)]
  · rw [image_eq_zero_of_notMem_tsupport hxs, zero_smul, zero_smul]

/-- The map can be changed on a null set. -/
theorem HasWeakGrad.congr_ae {u' : Sp N → Tgt m} (h : HasWeakGrad Ω u g)
    (hu : ∀ᵐ x, x ∈ Ω → u x = u' x) : HasWeakGrad Ω u' g := by
  intro ψ h1 h2 h3 v
  rw [← h ψ h1 h2 h3 v]
  refine integral_congr_ae ?_
  filter_upwards [hu] with x hx
  by_cases hxs : x ∈ tsupport ψ
  · rw [hx (h3 hxs)]
  · have h4 : fderiv ℝ ψ x = 0 := by
      by_contra hne
      exact hxs (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
    rw [h4]; simp

theorem WLoc.congr {u' : Sp N → Tgt m} {g' : Sp N → Mat m N} (h : WLoc p Ω u g)
    (hu : EqOn u u' Ω) (hg : EqOn g g' Ω) : WLoc p Ω u' g' := by
  refine ⟨h.cont.congr fun x hx => (hu hx).symm, fun K hK hc => ?_, h.weak.congr hu hg⟩
  refine (h.memLp K hK hc).ae_eq ?_
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  exact hg (hK hx)

theorem WLoc.locallyIntegrable (h : WLoc p Ω u g) (hp : 1 ≤ p) {K : Set (Sp N)} (hK : K ⊆ Ω)
    (hc : IsCompact K) : IntegrableOn g K := by
  have := isFiniteMeasure_compact hc
  exact (h.memLp K hK hc).integrable hp

/-- A continuous function is bounded on a compact set, hence in every `Lᵖ`. -/
theorem memLp_of_continuousOn {E : Type*} [NormedAddCommGroup E] {f : Sp N → E} {K : Set (Sp N)}
    (hc : IsCompact K) (hf : ContinuousOn f K) [SecondCountableTopologyEither (Sp N) E] :
    MemLp f p (volume.restrict K) := by
  have := isFiniteMeasure_compact hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hc.measurableSet) C
    ((ae_restrict_mem hc.measurableSet).mono fun x hx => hC x hx)

end Basic

section Approx

variable {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)] {Ω : Set (Sp N)}
  {u : Sp N → Tgt m} {g : Sp N → Mat m N}

omit hr hrt in
/-- `MemLp.add` in a normed group. For maps with values in `Mat m N`, Lean does not find the
instances of `MemLp.add` in reasonable time. -/
theorem memLp_add {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    {a b : X → E} (ha : MemLp a r μ) (hb : MemLp b r μ) : MemLp (fun y => a y + b y) r μ :=
  ha.add hb

omit hr hrt in
theorem aestronglyMeasurable_smulRight' {μ : Measure (Sp N)} {G : Sp N → Sp N →L[ℝ] ℝ}
    (hG : Continuous G) (ha : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun y => (G y).smulRight (u y)) μ := by
  have hc : Continuous fun q : (Sp N →L[ℝ] ℝ) × Tgt m => q.1.smulRight q.2 :=
    (ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m)).continuous₂
  exact hc.comp_aestronglyMeasurable (hG.aestronglyMeasurable.prodMk ha)

omit hr hrt in
/-- A function supported in `L` and in `Lʳ(L)` is in `Lʳ`. -/
theorem memLp_of_support {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    {f : X → E} {L : Set X} (hL : MeasurableSet L) (hs : support f ⊆ L)
    (h : MemLp f r (μ.restrict L)) : MemLp f r μ := by
  rw [← indicator_eq_self.2 hs]
  exact (memLp_indicator_iff_restrict hL).2 h

omit hr hrt in
theorem support_cutoff_grad (χ : Sp N → ℝ) :
    support (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) ⊆ tsupport χ := by
  intro y hy
  by_contra hy'
  have h1 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy'
  have h2 : fderiv ℝ χ y = 0 := by
    by_contra hne
    exact hy' (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
  refine hy (ContinuousLinearMap.ext fun v => ?_)
  change (χ y • g y + (fderiv ℝ χ y).smulRight (u y)) v = 0
  rw [h1, h2, zero_smul, zero_add, ContinuousLinearMap.smulRight_apply]
  exact zero_smul ℝ (u y)

omit hr hrt in
/-- The gradient of the product with a cut-off function belongs to `Lʳ`. -/
theorem memLp_cutoff_grad {χ : Sp N → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ)
    {L : Set (Sp N)} (hL : IsCompact L) (hKL : tsupport χ ⊆ L)
    (m1 : MemLp u r (volume.restrict L)) (m2 : MemLp g r (volume.restrict L)) :
    MemLp (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) r volume := by
  have hdc : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hc
  obtain ⟨D, hD⟩ := hdc.bounded_above_of_compact_support (hc.fderiv ℝ)
  have n1 : MemLp (fun y => χ y • g y) r (volume.restrict L) :=
    m2.of_le_mul (c := C) (hχ.continuous.aestronglyMeasurable.smul m2.1)
      (Eventually.of_forall fun y => by rw [norm_smul]; gcongr; exact hC y)
  have n2 : MemLp (fun y => (fderiv ℝ χ y).smulRight (u y)) r (volume.restrict L) := by
    have hb : ∀ y, ‖(fderiv ℝ χ y).smulRight (u y)‖ ≤ D * ‖u y‖ := fun y => by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hD y) (norm_nonneg _)
    exact MemLp.of_le_mul (g := u) (c := D) m1 (aestronglyMeasurable_smulRight' hdc m1.1)
      (Eventually.of_forall hb)
  have n3 : MemLp (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) r (volume.restrict L) :=
    memLp_add n1 n2
  exact memLp_of_support hL.measurableSet ((support_cutoff_grad χ).trans hKL) n3

omit hrt in
/-- The product with a cut-off function is a Sobolev map on the whole space. -/
theorem WLoc.cutoff (hΩ : IsOpen Ω) (h : WLoc r Ω u g) {χ : Sp N → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    Continuous (fun y => χ y • u y) ∧ HasCompactSupport (fun y => χ y • u y) ∧
    MemLp (fun y => χ y • u y) r volume ∧
    MemLp (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) r volume ∧
    HasWeakGrad univ (fun y => χ y • u y)
      (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) := by
  have hp : 1 ≤ r := hr.out.le
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hc hΩ hs
  have hsupp : tsupport (fun y => χ y • u y) ⊆ tsupport χ := tsupport_smul_subset_left χ u
  have hcont : Continuous (fun y => χ y • u y) :=
    (hχ.continuous.continuousOn.smul h.cont).continuous_of_tsupport_subset hΩ (hsupp.trans hs)
  have hcs : HasCompactSupport (fun y => χ y • u y) :=
    hc.of_isClosed_subset (isClosed_tsupport _) hsupp
  have m1 : MemLp u r (volume.restrict L) := memLp_of_continuousOn hL (h.cont.mono hLΩ)
  have m2 : MemLp g r (volume.restrict L) := h.memLp L hLΩ hL
  have hint : volume.restrict (interior L) ≤ volume.restrict L :=
    Measure.restrict_mono interior_subset le_rfl
  exact ⟨hcont, hcs, hcont.memLp_of_hasCompactSupport hcs,
    memLp_cutoff_grad hχ hc hL (hKL.trans interior_subset) m1 m2,
    HasWeakGrad.smul_cutoff hp (m1.mono_measure hint) (m2.mono_measure hint)
      (h.weak.mono (interior_subset.trans hLΩ)) hχ hKL⟩

omit hr hrt in
/-- Uniform convergence of the mollifications of a uniformly continuous map. -/
theorem norm_moll_sub_le {f : Sp N → Tgt m} (hf : Continuous f) {ε δ : ℝ}
    (hδ : ∀ x y, ‖y‖ ≤ δ → ‖f (x - y) - f x‖ ≤ ε) (η : ContDiffBump (0 : Sp N))
    (hη : η.rOut ≤ δ) (x : Sp N) : ‖moll η f x - f x‖ ≤ ε := by
  have hb : ∀ᵐ y ∂bumpMeasure η, ‖f (x - y) - f x‖ ≤ ε := by
    filter_upwards [ae_bumpMeasure_norm_le η] with y hy using hδ x y (hy.trans hη)
  have hc : Continuous fun y => f (x - y) := by fun_prop
  have hi : Integrable (fun y => f (x - y)) (bumpMeasure η) := by
    refine Integrable.of_bound hc.aestronglyMeasurable (ε + ‖f x‖) (hb.mono fun y hy => ?_)
    calc ‖f (x - y)‖ = ‖(f (x - y) - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  have e : moll η f x - f x = ∫ y, (f (x - y) - f x) ∂bumpMeasure η := by
    rw [integral_sub hi (integrable_const _), moll_apply]; simp
  rw [e]
  simpa using norm_integral_le_of_norm_le_const hb

/-- **Smooth approximation.** Uniform convergence on `K`, and convergence of the gradients in
`Lʳ(K)`. -/
theorem WLoc.exists_approx (hΩ : IsOpen Ω) (h : WLoc r Ω u g) {K : Set (Sp N)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ v : ℕ → Sp N → Tgt m, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n)) ∧
      (∀ n, HasCompactSupport (v n)) ∧ TendstoUniformlyOn v u atTop K ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (v n) x - g x) r (volume.restrict K))
        atTop (𝓝 0) := by
  obtain ⟨χ, hχ, hχc, hχs, -, hχ1⟩ := exists_cutoff hK hΩ hKΩ
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.cutoff hΩ hχ hχc hχs
  set φ : Sp N → Tgt m := fun y => χ y • u y with hφ
  set G : Sp N → Mat m N := fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y) with hG
  have huc : UniformContinuous φ := h2.uniformContinuous_of_continuous h1
  -- a sequence of bump functions with the two properties
  have key : ∀ n : ℕ, ∃ η : ContDiffBump (0 : Sp N),
      (∀ x, ‖moll η φ x - φ x‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      eLpNorm (G - moll η G) r volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ₁, d1, H1⟩ := Metric.uniformContinuous_iff.1 huc _ hn
    obtain ⟨δ₂, d2, H2⟩ := exists_moll_le h4 hn
    obtain ⟨η, hη⟩ := exists_bump (N := N) (lt_min (half_pos d1) d2)
    refine ⟨η, fun x => norm_moll_sub_le h1 (δ := δ₁ / 2) (fun x y hy => ?_) η
      (hη.trans (min_le_left _ _)) x, H2 η (hη.trans (min_le_right _ _))⟩
    rw [← dist_eq_norm]
    exact (H1 (by rw [dist_eq_norm]; simp; linarith)).le
  choose η hη1 hη2 using key
  refine ⟨fun n => moll (η n) φ, fun n => contDiff_moll (η n) h3,
    fun n => hasCompactSupport_moll (η n) h2, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε]
      with n hn x hx
    have e : φ x = u x := by rw [hφ]; simp [hχ1.self_of_nhdsSet x hx]
    rw [dist_comm, dist_eq_norm, ← e]
    exact (hη1 n x).trans_lt hn
  · have h6 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => zero_le)
      fun n => ?_
    have e : (fun x => fderiv ℝ (moll (η n) φ) x - g x) =ᵐ[volume.restrict K]
        fun x => (moll (η n) G - G) x := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hx1 : ∀ᶠ y in 𝓝 x, χ y = 1 := by
        have := (eventually_nhdsSet_iff_forall.1 hχ1) x hx
        exact this
      have hd : fderiv ℝ χ x = 0 := by
        have : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hx1
        rw [this.fderiv_eq]; simp
      have hGx : G x = g x := by rw [hG]; simp [hx1.self_of_nhds, hd]
      rw [fderiv_moll h3 h4 h5, Pi.sub_apply, hGx]
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [eLpNorm_sub_comm]
    exact hη2 n

end Approx

end DetCofPos
