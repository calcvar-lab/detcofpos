import DetCofPos.CT.Theorem
import DetCofPos.Relaxation
import DetCofPos.RT.Lift

/-!
# Changes of scale, truncation, and construction of Sobolev maps

* `WLoc.rescale`: the map `ξ ↦ R⁻¹ (u (a + R ξ) - a)`.
* `W1p.ofWLoc`: a bounded map in `WLoc` with finite energy is a Sobolev map.
* `WLoc.ae_eq_grad`: uniqueness of the weak gradient, for `p > 3`.
* `trn s`: a smooth map equal to `0` for `‖z‖ ≤ s` and to `z` for `‖z‖ ≥ 2 s`, with a derivative
  bounded independently of `s`.
* `fill_bound`: the fillings with bounded energy are at a bounded distance of the identity.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

/-! ## Measurability -/

theorem continuous_frob : Continuous frob := by
  unfold frob; fun_prop

theorem continuous_cofN : Continuous cofN :=
  continuous_frob.comp (Continuous.matrix_adjugate continuous_id)

theorem measurable_H_mt (p : ℝ) (sc : CofExp) (q : ℝ) : Measurable fun L : Mat 3 3 => H p sc q (mt L) := by
  have h1 : Measurable fun L : Mat 3 3 => (mt L).det := by
    simp_rw [det_mt]; exact continuous_clmDet.measurable
  have h2 : Measurable fun L : Mat 3 3 => frob (mt L) :=
    (continuous_frob.comp continuous_mt).measurable
  have h3 : Measurable fun L : Mat 3 3 => cofN (mt L) :=
    (continuous_cofN.comp continuous_mt).measurable
  unfold H Hr
  exact Measurable.ite (measurableSet_lt measurable_const h1)
    ((((h2.pow_const p).add (h3.pow_const _)).add (h1.pow_const (-q))).ennreal_ofReal) measurable_const

theorem WLoc.aesm {N m : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {u : Sp N → Tgt m} {g : Sp N → Mat m N} (h : WLoc r Ω u g) :
    AEStronglyMeasurable g (volume.restrict Ω) := by
  have h1 : LocallyIntegrableOn g Ω := (locallyIntegrableOn_iff hΩ.isLocallyClosed).2
    fun K hK hKc => h.locallyIntegrable hr hK hKc
  exact h1.aestronglyMeasurable

/-! ## Construction of Sobolev maps -/

/-- A map of `WLoc` that is bounded and has a finite energy is a Sobolev map. -/
noncomputable def W1p.ofWLoc {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 1 < p) {Ω : Set (Sp 3)} (hΩ : IsOpen Ω)
    (hv : volume Ω ≠ ⊤) {u : Sp 3 → Tgt 3} {g : Sp 3 → Mat 3 3}
    (h : WLoc (ENNReal.ofReal p) Ω u g) {C : ℝ} (hC : ∀ x ∈ Ω, ‖u x‖ ≤ C)
    (hE : ∫⁻ x in Ω, H p sc q (mt (g x)) < ⊤) : W1p 3 3 (ENNReal.ofReal p) Ω where
  toFun := u
  grad := g
  memLp := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hv.lt_top⟩
    exact MemLp.of_bound (h.cont.aestronglyMeasurable hΩ.measurableSet) C
      ((ae_restrict_mem hΩ.measurableSet).mono fun x hx => hC x hx)
  memLp_grad := by
    have hp0 : 0 < p := by linarith
    have f1 := fact_one_lt hp
    refine ⟨h.aesm f1.out.le hΩ, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top).2 ?_⟩
    rw [ENNReal.toReal_ofReal hp0.le]
    calc ∫⁻ z in Ω, ‖g z‖ₑ ^ p
        ≤ ∫⁻ z in Ω, ENNReal.ofReal (9 ^ p) * H p sc q (mt (g z)) :=
          lintegral_mono fun z => enorm_rpow_le_H_mt hp0 _
      _ = ENNReal.ofReal (9 ^ p) * ∫⁻ z in Ω, H p sc q (mt (g z)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE
  weak := h.weak

/-- Uniqueness of the weak gradient. -/
theorem WLoc.ae_eq_grad {p : ℝ} (hp : 3 < p) {Ω : Set (Sp 3)} (hΩ : IsOpen Ω)
    {u u' : Sp 3 → Tgt 3} {g g' : Sp 3 → Mat 3 3} (h : WLoc (ENNReal.ofReal p) Ω u g)
    (h' : WLoc (ENNReal.ofReal p) Ω u' g') (he : EqOn u u' Ω) : ∀ᵐ x, x ∈ Ω → g x = g' x := by
  have h1 := (ae_restrict_iff' hΩ.measurableSet).1 (h.ae_hasFDerivAt (by exact_mod_cast hp) hΩ)
  have h2 := (ae_restrict_iff' hΩ.measurableSet).1 (h'.ae_hasFDerivAt (by exact_mod_cast hp) hΩ)
  filter_upwards [h1, h2] with x h3 h4 hx
  refine (h3 hx).unique ((h4 hx).congr_of_eventuallyEq ?_)
  filter_upwards [hΩ.mem_nhds hx] with y hy using he hy

/-- The gradient in `WLoc` can be changed on a null set. -/
theorem WLoc.congr_ae {N m : ℕ} {r : ℝ≥0∞} {Ω : Set (Sp N)} {u u' : Sp N → Tgt m}
    {g g' : Sp N → Mat m N} (h : WLoc r Ω u g) (hu : EqOn u u' Ω)
    (hg : ∀ᵐ x, x ∈ Ω → g x = g' x) : WLoc r Ω u' g' := by
  refine ⟨h.cont.congr fun x hx => (hu hx).symm, fun K hK hc => ?_,
    (h.weak.congr hu fun _ _ => rfl).congr_ae_grad hg⟩
  refine (h.memLp K hK hc).ae_eq ?_
  rw [EventuallyEq, ae_restrict_iff' hc.measurableSet]
  filter_upwards [hg] with x hx hxK using hx (hK hxK)

/-! ## Changes of scale -/

/-- **Change of scale** around the point `a`. -/
theorem WLoc.rescale {r : ℝ≥0∞} [Fact (1 < r)] [Fact (r ≠ ⊤)] {Ω : Set (Sp 3)} (hΩ : IsOpen Ω)
    {u : Sp 3 → Tgt 3} {g : Sp 3 → Mat 3 3} (h : WLoc r Ω u g) (a : Sp 3) {R : ℝ} (hR : 0 < R) :
    WLoc r ((fun ξ => a + R • ξ) ⁻¹' Ω) (fun ξ => R⁻¹ • (u (a + R • ξ) - a))
      fun ξ => g (a + R • ξ) := by
  set A : Sp 3 → Sp 3 := fun ξ => a + R • ξ with hA
  have hAc : ContDiff ℝ (⊤ : ℕ∞) A := contDiff_const.add (contDiff_const_smul R)
  have hAd : ∀ ξ, fderiv ℝ A ξ = R • ContinuousLinearMap.id ℝ (Sp 3) := by
    intro ξ
    have h1 : HasFDerivAt A (R • ContinuousLinearMap.id ℝ (Sp 3)) ξ :=
      ((hasFDerivAt_id ξ).const_smul R).const_add a
    exact h1.fderiv
  have hdet : ∀ ξ, (fderiv ℝ A ξ).det ≠ 0 := by
    intro ξ h0
    rw [hAd] at h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have hv' : R • v = 0 := hv
    exact hv0 ((smul_eq_zero.1 hv').resolve_left hR.ne')
  have hO : IsOpen (A ⁻¹' Ω) := hΩ.preimage hAc.continuous
  have hinj : InjOn A (A ⁻¹' Ω) := fun ξ _ ξ' _ he =>
    smul_right_injective _ hR.ne' (add_left_cancel he)
  have w1 := WLoc.comp_diffeo hΩ hO hAc.contDiffOn hinj (fun ξ _ => hdet ξ) (fun ξ hξ => hξ) h
  have hi : ContDiff ℝ (⊤ : ℕ∞) fun y : Sp 3 => R⁻¹ • (y - a) :=
    (contDiff_const_smul R⁻¹).comp (contDiff_id.sub contDiff_const)
  have hid : ∀ y, fderiv ℝ (fun y : Sp 3 => R⁻¹ • (y - a)) y =
      R⁻¹ • ContinuousLinearMap.id ℝ (Sp 3) := by
    intro y
    have h1 : HasFDerivAt (fun y : Sp 3 => R⁻¹ • (y - a))
        (R⁻¹ • ContinuousLinearMap.id ℝ (Sp 3)) y :=
      ((hasFDerivAt_id y).sub_const a).const_smul R⁻¹
    exact h1.fderiv
  refine (w1.comp_contDiff hO hi).congr (fun ξ _ => rfl) fun ξ _ => ?_
  refine ContinuousLinearMap.ext fun v => ?_
  change (fderiv ℝ (fun y : Sp 3 => R⁻¹ • (y - a)) (u (A ξ))) (g (A ξ) (fderiv ℝ A ξ v)) =
    g (A ξ) v
  rw [hid, hAd]
  change R⁻¹ • g (A ξ) (R • v) = g (A ξ) v
  rw [map_smul, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

/-- Change of variables for a change of scale. -/
theorem setLIntegral_rescale {E : Set (Sp 3)} (hE : MeasurableSet E) (a : Sp 3) {R : ℝ}
    (hR : 0 < R) (f : Sp 3 → ℝ≥0∞) :
    ∫⁻ ξ in (fun ξ => a + R • ξ) ⁻¹' E, f (a + R • ξ) =
      ENNReal.ofReal (R ^ 3)⁻¹ * ∫⁻ x in E, f x := by
  have hm : Measurable fun ξ : Sp 3 => a + R • ξ := by fun_prop
  rw [← lintegral_indicator (hm hE), ← lintegral_indicator hE,
    ← lintegral_comp_affine (E.indicator f) hR a]
  refine lintegral_congr fun ξ => ?_
  rw [add_comm (R • ξ) a]
  rfl

/-! ## Truncation -/

theorem exists_chi : ∃ χ : Sp 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ ball 0 2 ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ᶠ x in 𝓝ˢ (closedBall (0 : Sp 3) 1), χ x = 1 :=
  exists_cutoff (isCompact_closedBall 0 1) isOpen_ball (closedBall_subset_ball (by norm_num))

/-- A smooth cut-off function, equal to `1` near the closed unit ball and to `0` outside the ball of
radius `2`. -/
noncomputable def chi : Sp 3 → ℝ := exists_chi.choose

theorem chi_smooth : ContDiff ℝ (⊤ : ℕ∞) chi := exists_chi.choose_spec.1
theorem chi_compact : HasCompactSupport chi := exists_chi.choose_spec.2.1
theorem chi_supp : tsupport chi ⊆ ball 0 2 := exists_chi.choose_spec.2.2.1
theorem chi_bounds (x : Sp 3) : 0 ≤ chi x ∧ chi x ≤ 1 := exists_chi.choose_spec.2.2.2.1 x
theorem chi_one : ∀ᶠ x in 𝓝ˢ (closedBall (0 : Sp 3) 1), chi x = 1 :=
  exists_chi.choose_spec.2.2.2.2

/-- The smooth truncation that removes the values of norm at most `s`. -/
noncomputable def trn (s : ℝ) (z : Sp 3) : Sp 3 := z - chi (s⁻¹ • z) • z

theorem contDiff_trn (s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (trn s) :=
  contDiff_id.sub ((chi_smooth.comp (contDiff_const_smul s⁻¹)).smul contDiff_id)

theorem norm_inv_smul {s : ℝ} (hs : 0 < s) (z : Sp 3) : ‖s⁻¹ • z‖ = ‖z‖ / s := by
  rw [norm_smul_of_nonneg (inv_nonneg.2 hs.le), inv_mul_eq_div]

/-- The truncation is zero near the points of norm at most `s`. -/
theorem trn_eventually_zero {s : ℝ} (hs : 0 < s) {z : Sp 3} (hz : ‖z‖ ≤ s) :
    trn s =ᶠ[𝓝 z] fun _ => 0 := by
  have h1 : s⁻¹ • z ∈ closedBall (0 : Sp 3) 1 := by
    rw [mem_closedBall_zero_iff, norm_inv_smul hs, div_le_one hs]; exact hz
  have h2 : ∀ᶠ y in 𝓝 (s⁻¹ • z), chi y = 1 := chi_one.filter_mono (nhds_le_nhdsSet h1)
  have h3 : Tendsto (fun y : Sp 3 => s⁻¹ • y) (𝓝 z) (𝓝 (s⁻¹ • z)) :=
    (continuous_const_smul s⁻¹).tendsto z
  filter_upwards [h3.eventually h2] with y hy
  rw [trn, hy, one_smul, sub_self]

theorem trn_zero {s : ℝ} (hs : 0 < s) {z : Sp 3} (hz : ‖z‖ ≤ s) : trn s z = 0 :=
  (trn_eventually_zero hs hz).self_of_nhds

theorem fderiv_trn_zero {s : ℝ} (hs : 0 < s) {z : Sp 3} (hz : ‖z‖ ≤ s) :
    fderiv ℝ (trn s) z = 0 := by
  rw [(trn_eventually_zero hs hz).fderiv_eq, fderiv_fun_const]; rfl

/-- The truncation is the identity near the points of norm at least `2 s`. -/
theorem trn_eventually_id {s : ℝ} (hs : 0 < s) {z : Sp 3} (hz : 2 * s ≤ ‖z‖) :
    trn s =ᶠ[𝓝 z] fun y => y := by
  have h1 : s⁻¹ • z ∈ (tsupport chi)ᶜ := fun h' => by
    have h2 := chi_supp h'
    rw [mem_ball_zero_iff, norm_inv_smul hs, div_lt_iff₀ hs] at h2
    linarith
  have h3 : Tendsto (fun y : Sp 3 => s⁻¹ • y) (𝓝 z) (𝓝 (s⁻¹ • z)) :=
    (continuous_const_smul s⁻¹).tendsto z
  filter_upwards [h3.eventually ((isClosed_tsupport chi).isOpen_compl.mem_nhds h1)] with y hy
  rw [trn, image_eq_zero_of_notMem_tsupport hy, zero_smul, sub_zero]

theorem fderiv_trn_id {s : ℝ} (hs : 0 < s) {z : Sp 3} (hz : 2 * s ≤ ‖z‖) :
    fderiv ℝ (trn s) z = ContinuousLinearMap.id ℝ (Sp 3) := by
  rw [(trn_eventually_id hs hz).fderiv_eq]; exact fderiv_fun_id

theorem norm_trn_sub_le {s : ℝ} (hs : 0 < s) (z : Sp 3) : ‖trn s z - z‖ ≤ 2 * s := by
  by_cases hz : 2 * s ≤ ‖z‖
  · rw [(trn_eventually_id hs hz).self_of_nhds, sub_self, norm_zero]; positivity
  · push Not at hz
    have h1 := chi_bounds (s⁻¹ • z)
    rw [trn, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg h1.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1.2).trans hz.le

/-- The derivative of the truncation is bounded independently of `s`. -/
theorem exists_fderiv_trn_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ s > 0, ∀ z, ‖fderiv ℝ (trn s) z‖ ≤ C := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun z : Sp 3 => chi z • z := chi_smooth.smul contDiff_id
  have h2 : HasCompactSupport fun z : Sp 3 => chi z • z := chi_compact.smul_right
  obtain ⟨C, hC⟩ := (h1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (h2.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨1 + C, by linarith, fun s hs z => ?_⟩
  have e : trn s = fun y => y - s • ((fun z : Sp 3 => chi z • z) (s⁻¹ • y)) := by
    funext y
    change y - chi (s⁻¹ • y) • y = y - s • (chi (s⁻¹ • y) • s⁻¹ • y)
    rw [smul_comm (chi (s⁻¹ • y)) s⁻¹ y, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have h3 : HasFDerivAt (fun y : Sp 3 => s⁻¹ • y) (s⁻¹ • ContinuousLinearMap.id ℝ (Sp 3)) z :=
    (hasFDerivAt_id z).const_smul s⁻¹
  have h4 := ((h1.differentiable (by simp)) (s⁻¹ • z)).hasFDerivAt.comp z h3
  have h5 := (hasFDerivAt_id z).sub (h4.const_smul s)
  have h6 : fderiv ℝ (trn s) z = ContinuousLinearMap.id ℝ (Sp 3) -
      s • (fderiv ℝ (fun z : Sp 3 => chi z • z) (s⁻¹ • z)).comp
        (s⁻¹ • ContinuousLinearMap.id ℝ (Sp 3)) := by
    rw [e]; exact h5.fderiv
  have h7 : s • (fderiv ℝ (fun z : Sp 3 => chi z • z) (s⁻¹ • z)).comp
      (s⁻¹ • ContinuousLinearMap.id ℝ (Sp 3)) =
        fderiv ℝ (fun z : Sp 3 => chi z • z) (s⁻¹ • z) := by
    refine ContinuousLinearMap.ext fun v => ?_
    change s • (fderiv ℝ (fun z : Sp 3 => chi z • z) (s⁻¹ • z)) (s⁻¹ • v) = _
    rw [map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [h6, h7]
  exact (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hC _))

/-! ## The distance of a filling to the identity -/

/-- Subtraction of the identity. -/
theorem WLoc.sub_id {r : ℝ≥0∞} (hr : 1 ≤ r) {Ω : Set (Sp 3)} {u : Sp 3 → Tgt 3}
    {g : Sp 3 → Mat 3 3} (h : WLoc r Ω u g) :
    WLoc r Ω (fun x => u x - x) fun x => g x - ContinuousLinearMap.id ℝ (Sp 3) := by
  have h1 : WLoc r Ω (fun x : Sp 3 => -x) fun _ => -ContinuousLinearMap.id ℝ (Sp 3) :=
    (wloc_of_contDiff _ _ (contDiff_neg (𝕜 := ℝ) (F := Sp 3) (n := 1))).congr (fun _ _ => rfl)
      fun x _ => (hasFDerivAt_id x).neg.fderiv
  exact (WLoc.add hr h h1).congr (fun x _ => (sub_eq_add_neg _ _).symm)
    fun x _ => (sub_eq_add_neg _ _).symm

theorem wloc_zero (r : ℝ≥0∞) (Ω : Set (Sp 3)) :
    WLoc r Ω (fun _ : Sp 3 => (0 : Tgt 3)) fun _ => 0 :=
  (wloc_of_contDiff _ _ (contDiff_const (n := 1))).congr (fun _ _ => rfl)
    fun _ _ => fderiv_const_apply 0

theorem eLpNorm_indicator_group {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {S : Set X} (hS : MeasurableSet S) (f : X → E) (r : ℝ≥0∞) :
    eLpNorm (S.indicator f) r μ = eLpNorm f r (μ.restrict S) :=
  eLpNorm_indicator_eq_eLpNorm_restrict hS

/-- The triangle inequality in `Lᵖ` for a generic normed group. -/
theorem eLpNorm_sub_le_group {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {r : ℝ≥0∞} {a b : X → E} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (hr : 1 ≤ r) :
    eLpNorm (fun x => a x - b x) r μ ≤ eLpNorm a r μ + eLpNorm b r μ := eLpNorm_sub_le ha hb hr

/-- **The fillings with bounded energy are at a bounded distance of the identity.** -/
theorem fill_bound {p : ℝ} (hp : 3 < p) (sc : CofExp) (q : ℝ) {E : ℝ≥0∞} (hE : E ≠ ⊤) :
    ∃ M : ℝ, ∀ G : W1p 3 3 (ENNReal.ofReal p) unitBall, ContinuousOn G.toFun unitBall →
      (∃ s < 1, ∀ x, s < eN x → eN x < 1 → ‖G.toFun x - x‖ ≤ 1) →
        ∫⁻ x in unitBall, H p sc q (mt (G.grad x)) ≤ E → ∀ ξ ∈ unitBall, ‖G.toFun ξ - ξ‖ ≤ M := by
  have hp0 : 0 < p := by linarith
  have f1 := fact_one_lt (show 1 < p by linarith)
  have f2 := fact_ne_top (p := p)
  have hfin : IsFiniteMeasure (volume.restrict unitBall) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (isBounded_eN_lt 1).measure_lt_top⟩
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_trn_le
  set K : ℝ≥0∞ := ENNReal.ofReal (morreyC 3 p (2 * 2)) * (ENNReal.ofReal C *
    ((ENNReal.ofReal (9 ^ p) * E) ^ (1 / p) + eLpNorm (fun _ : Sp 3 =>
      ContinuousLinearMap.id ℝ (Sp 3)) (ENNReal.ofReal p) (volume.restrict unitBall))) with hK
  have hKt : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨?_, (memLp_const _).eLpNorm_ne_top⟩))
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE)
  refine ⟨K.toReal + 2, fun G hGc hGs hGE ξ hξ => ?_⟩
  obtain ⟨s, hs1, hGs⟩ := hGs
  set L : Sp 3 → Mat 3 3 := fun x => (fderiv ℝ (trn 1) (G.toFun x - x)).comp
    (G.grad x - ContinuousLinearMap.id ℝ (Sp 3)) with hL
  set Z : Sp 3 → Sp 3 := unitBall.indicator fun x => trn 1 (G.toFun x - x) with hZ
  have hw0 := ((G.wloc hGc).sub_id f1.out.le).comp_contDiff isOpen_unitBall (contDiff_trn 1)
  have hw : WLoc (ENNReal.ofReal p) univ Z (unitBall.indicator L) := by
    refine wloc_of_locally f1.out.le fun x _ => ?_
    by_cases hx : eN x < 1
    · exact ⟨unitBall, isOpen_unitBall, hx, hw0.congr
        (fun y hy => (indicator_of_mem (s := unitBall) hy
          fun x => trn 1 (G.toFun x - x)).symm)
        fun y hy => (indicator_of_mem (s := unitBall) hy L).symm⟩
    · push Not at hx
      refine ⟨{y | s < eN y}, isOpen_lt continuous_const continuous_eN, hs1.trans_le hx,
        (wloc_zero _ _).congr (fun y hy => ?_) fun y hy => ?_⟩
      · by_cases h1 : eN y < 1
        · rw [hZ, indicator_of_mem (s := unitBall) h1, trn_zero one_pos (hGs y hy h1)]
        · exact (indicator_of_notMem (s := unitBall) h1 _).symm
      · by_cases h1 : eN y < 1
        · rw [indicator_of_mem (s := unitBall) h1, hL]
          simp only [fderiv_trn_zero one_pos (hGs y hy h1), ContinuousLinearMap.zero_comp]
        · exact (indicator_of_notMem (s := unitBall) h1 _).symm
  -- a point outside the unit ball
  set z₀ : Sp 3 := fun _ => 3 / 2 with hz₀
  have hz1 : ‖z₀‖ ≤ 3 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
    rw [hz₀, Real.norm_of_nonneg (by norm_num)]
  have hz2 : Z z₀ = 0 := by
    refine indicator_of_notMem (s := unitBall) (fun h' => ?_) _
    have h1 : eN z₀ < 1 := h'
    have h2 : ‖z₀ 0‖ ≤ ‖z₀‖ := norm_le_pi_norm z₀ 0
    have h3 := norm_le_eN z₀
    rw [hz₀, Real.norm_of_nonneg (by norm_num)] at h2
    linarith
  have hξ1 : ‖ξ‖ < 2 := (norm_le_eN ξ).trans_lt (lt_trans hξ (by norm_num))
  have hm := WLoc.morrey (N := 3) (by exact_mod_cast hp) isOpen_univ hw (c := 0) (ρ := 2) two_pos
    (subset_univ _) 0 (y := ξ) (z := z₀) (by rwa [mem_ball_zero_iff])
    (by rw [mem_ball_zero_iff]; linarith)
  rw [hz2] at hm
  simp only [_root_.zero_apply, sub_zero] at hm
  have hZξ : Z ξ = trn 1 (G.toFun ξ - ξ) := indicator_of_mem (s := unitBall) hξ _
  -- the bound on the gradient
  have hg1 : eLpNorm G.grad (ENNReal.ofReal p) (volume.restrict unitBall) ≤
      (ENNReal.ofReal (9 ^ p) * E) ^ (1 / p) := by
    rw [one_div, ENNReal.le_rpow_inv_iff hp0, eLpNorm_ofReal_rpow (by linarith)]
    calc ∫⁻ x in unitBall, ‖G.grad x‖ₑ ^ p
        ≤ ∫⁻ x in unitBall, ENNReal.ofReal (9 ^ p) * H p sc q (mt (G.grad x)) :=
          lintegral_mono fun z => enorm_rpow_le_H_mt hp0 _
      _ = ENNReal.ofReal (9 ^ p) * ∫⁻ x in unitBall, H p sc q (mt (G.grad x)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  have hg2 : eLpNorm (unitBall.indicator L) (ENNReal.ofReal p) (volume.restrict (ball 0 2)) ≤
      ENNReal.ofReal C * ((ENNReal.ofReal (9 ^ p) * E) ^ (1 / p) + eLpNorm (fun _ : Sp 3 =>
        ContinuousLinearMap.id ℝ (Sp 3)) (ENNReal.ofReal p) (volume.restrict unitBall)) := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (eLpNorm_indicator_group isOpen_unitBall.measurableSet L _).le.trans ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C)
      (g := fun x => G.grad x - ContinuousLinearMap.id ℝ (Sp 3))
      (Eventually.of_forall fun x => ?_) _).trans ?_
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hC 1 one_pos _) (norm_nonneg _))
    · gcongr
      refine (eLpNorm_sub_le_group G.memLp_grad.1 aestronglyMeasurable_const f1.out.le).trans ?_
      gcongr
  have h1 : ‖Z ξ‖ₑ ≤ K := hm.trans (by rw [hK]; gcongr)
  have h2 : ‖Z ξ‖ ≤ K.toReal := by
    rw [← toReal_enorm]; exact ENNReal.toReal_mono hKt h1
  have h3 := norm_trn_sub_le one_pos (G.toFun ξ - ξ)
  rw [hZξ] at h2
  calc ‖G.toFun ξ - ξ‖ = ‖trn 1 (G.toFun ξ - ξ) - (trn 1 (G.toFun ξ - ξ) - (G.toFun ξ - ξ))‖ := by
        rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith)

end DetCofPos
