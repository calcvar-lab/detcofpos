import DetCofPos.RT.Holes

/-!
# A criterion for `W^{1,p}_0`

`exists_isW1p0`: a continuous map on the whole space, equal to zero outside an open set `A` whose
closure is in the cube, and with a weak gradient in `Lᵖ (A)`, belongs to `W^{1,p}_0` of the cube.
The regularity of the boundary of `A` plays no role. The proof uses the truncations `trn s`, with
`s → 0`, and mollification.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

/-- Dominated convergence in `Lᵖ`. -/
theorem tendsto_eLpNorm_of_dominated {X E E' : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup E'] {p : ℝ} (hp : 1 < p) {F : ℕ → X → E}
    {b : X → E'} (hb : MemLp b (ENNReal.ofReal p) μ) {C : ℝ}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (h1 : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ C * ‖b x‖)
    (h2 : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have key : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ ^ p ∂μ) atTop (𝓝 (∫⁻ _, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence'
      (fun x => (ENNReal.ofReal |C| * ‖b x‖ₑ) ^ p) (fun n => (hF n).enorm.pow_const p)
      (fun n => ?_) ?_ ?_
    · filter_upwards [h1 n] with x hx
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (abs_nonneg C)]
      exact ENNReal.ofReal_le_ofReal (hx.trans (by gcongr; exact le_abs_self C))
    · have h3 : ∀ x, (ENNReal.ofReal |C| * ‖b x‖ₑ) ^ p =
          ENNReal.ofReal |C| ^ p * ‖b x‖ₑ ^ p := fun x => ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      simp_rw [h3]
      have h4 : ENNReal.ofReal |C| ^ p ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
      rw [lintegral_const_mul' _ _ h4, ← eLpNorm_ofReal_rpow hp]
      exact ENNReal.mul_ne_top h4 (ENNReal.rpow_ne_top_of_nonneg hp0.le hb.eLpNorm_ne_top)
    · filter_upwards [h2] with x hx
      have h3 : Tendsto (fun n => ‖F n x‖ₑ ^ p) atTop (𝓝 (‖(0 : E)‖ₑ ^ p)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_enorm.tendsto _).comp hx)
      rwa [enorm_zero, ENNReal.zero_rpow_of_pos hp0] at h3
  rw [lintegral_zero] at key
  have h3 := (ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0 |>.comp key
  rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)] at h3
  refine h3.congr fun n => ?_
  change (∫⁻ x, ‖F n x‖ₑ ^ p ∂μ) ^ p⁻¹ = _
  rw [← eLpNorm_ofReal_rpow hp, ENNReal.rpow_rpow_inv hp0.ne']

/-! ## Mollification with control of the support -/

theorem tsupport_moll_subset {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ContDiffBump (0 : Sp N)) (f : Sp N → E) :
    tsupport (moll η f) ⊆ cthickening η.rOut (tsupport f) := by
  refine closure_minimal (fun x hx => ?_) isClosed_cthickening
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset _ hx
  rw [η.support_normed_eq, mem_ball_zero_iff] at ha
  refine mem_cthickening_of_dist_le _ b _ _ (subset_tsupport f hb) ?_
  rw [dist_eq_norm, add_sub_cancel_right]
  exact ha.le

/-- Smooth approximation with a support in a given open set. -/
theorem exists_smooth_in {N m : ℕ} {r : ℝ≥0∞} [Fact (1 < r)] [Fact (r ≠ ⊤)] {φ : Sp N → Tgt m}
    {g : Sp N → Mat m N} (hφ : MemLp φ r volume) (hg : MemLp g r volume)
    (hw : HasWeakGrad univ φ g) (hs : HasCompactSupport φ) {U : Set (Sp N)} (hU : IsOpen U)
    (hsU : tsupport φ ⊆ U) {ε : ℝ} (hε : 0 < ε) : ∃ v : Sp N → Tgt m, ContDiff ℝ (⊤ : ℕ∞) v ∧
      HasCompactSupport v ∧ tsupport v ⊆ U ∧ eLpNorm (φ - v) r volume ≤ ENNReal.ofReal ε ∧
        eLpNorm (g - fderiv ℝ v) r volume ≤ ENNReal.ofReal ε := by
  obtain ⟨δ₁, h₁, H₁⟩ := exists_moll_le hφ hε
  obtain ⟨δ₂, h₂, H₂⟩ := exists_moll_le hg hε
  obtain ⟨δ₃, h₃, H₃⟩ := hs.isCompact.exists_cthickening_subset_open hU hsU
  obtain ⟨η, hη⟩ := exists_bump (N := N) (lt_min (lt_min h₁ h₂) h₃)
  refine ⟨moll η φ, contDiff_moll η hφ, hasCompactSupport_moll η hs, ?_,
    H₁ η (hη.trans ((min_le_left _ _).trans (min_le_left _ _))), ?_⟩
  · exact (tsupport_moll_subset η φ).trans
      ((cthickening_mono (hη.trans (min_le_right _ _)) _).trans H₃)
  · rw [show fderiv ℝ (moll η φ) = moll η g from funext (fderiv_moll hφ hg hw η)]
    exact H₂ η (hη.trans ((min_le_left _ _).trans (min_le_right _ _)))

/-! ## The gradient on the zero set -/

/-- The sequence of truncation levels. -/
noncomputable def lvs (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem lvs_pos (n : ℕ) : 0 < lvs n := by rw [lvs]; positivity

theorem tendsto_lvs : Tendsto lvs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Uniform convergence of the truncations. -/
theorem trn_uniform (ζ : Sp 3 → Sp 3) (K : Set (Sp 3)) :
    TendstoUniformlyOn (fun n x => trn (lvs n) (ζ x)) ζ atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : Tendsto (fun n => 2 * lvs n) atTop (𝓝 0) := by
    simpa using tendsto_lvs.const_mul 2
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn x _
  rw [dist_comm, dist_eq_norm]
  exact (norm_trn_sub_le (lvs_pos n) _).trans_lt hn

/-- Convergence of the gradients of the truncations, away from the zero set. -/
theorem trn_grad_tendsto (z : Sp 3) (L : Mat 3 3) (hzL : z = 0 → L = 0) :
    Tendsto (fun n => (fderiv ℝ (trn (lvs n)) z).comp L - L) atTop (𝓝 0) := by
  by_cases hz : z = 0
  · rw [hzL hz]
    simp only [ContinuousLinearMap.comp_zero, sub_zero]
    exact tendsto_const_nhds
  · have h1 : Tendsto (fun n => 2 * lvs n) atTop (𝓝 0) := by
      simpa using tendsto_lvs.const_mul 2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.eventually (gt_mem_nhds (norm_pos_iff.2 hz))] with n hn
    rw [fderiv_trn_id (lvs_pos n) hn.le]
    exact (sub_self L).symm

theorem trn_grad_le {C : ℝ} (hC : ∀ s > 0, ∀ z, ‖fderiv ℝ (trn s) z‖ ≤ C) (n : ℕ) (z : Sp 3)
    (L : Mat 3 3) : ‖(fderiv ℝ (trn (lvs n)) z).comp L - L‖ ≤ (C + 1) * ‖L‖ := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (trn (lvs n)) z) L).trans
    (mul_le_mul_of_nonneg_right (hC _ (lvs_pos n) z) (norm_nonneg _))
  linarith

theorem memLp_indicator_group {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {r : ℝ≥0∞} {S : Set X} (hS : MeasurableSet S) {f : X → E}
    (hf : MemLp f r μ) : MemLp (S.indicator f) r μ := hf.indicator hS

theorem memLp_indicator_volume {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {r : ℝ≥0∞} {S : Set X} (hS : MeasurableSet S) {f : X → E}
    (hf : MemLp f r (μ.restrict S)) : MemLp (S.indicator f) r μ :=
  (memLp_indicator_iff_restrict hS).2 hf

theorem eLpNorm_sub_comm_group {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {r : ℝ≥0∞} (a b : X → E) :
    eLpNorm (fun x => a x - b x) r μ = eLpNorm (b - a) r μ := eLpNorm_sub_comm a b r μ

theorem eLpNorm_sub_split {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {r : ℝ≥0∞} {a b c : X → E} (ha : AEStronglyMeasurable a μ)
    (hc : AEStronglyMeasurable c μ) (hb : AEStronglyMeasurable b μ) (hr : 1 ≤ r) :
    eLpNorm (a - b) r μ ≤ eLpNorm (fun x => a x - c x) r μ + eLpNorm (fun x => c x - b x) r μ := by
  have e : a - b = (fun x => a x - c x) + fun x => c x - b x := by
    funext x; simp
  rw [e]
  exact eLpNorm_add_le (ha.sub hc) (hc.sub hb) hr

/-- **The weak gradient is zero almost everywhere on the zero set.** -/
theorem ae_grad_zero {p : ℝ} (hp : 3 < p) {A : Set (Sp 3)} (hA : IsOpen A) {ζ : Sp 3 → Sp 3}
    {g : Sp 3 → Mat 3 3} (hζ : Continuous ζ) (hw : WLoc (ENNReal.ofReal p) A ζ g) :
    ∀ᵐ x, x ∈ A → ζ x = 0 → g x = 0 := by
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have f2 := fact_ne_top (p := p)
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_trn_le
  set S : Set (Sp 3) := {x | ζ x ≠ 0} with hS
  have hSo : IsOpen S := isOpen_ne_fun hζ continuous_const
  have hsz : ∀ x, ζ x = 0 → S.indicator g x = 0 := fun x hx =>
    indicator_of_notMem (s := S) (fun h' => h' hx) g
  have hsn : ∀ x, ζ x ≠ 0 → S.indicator g x = g x := fun x hx =>
    indicator_of_mem (s := S) hx g
  have h1 : WLoc (ENNReal.ofReal p) A ζ (S.indicator g) := by
    refine ⟨hw.cont, fun K hK hKc => memLp_indicator_group hSo.measurableSet (hw.memLp K hK hKc),
      fun ψ hψ hc hs v => ?_⟩
    have hK : IsCompact (tsupport ψ) := hc.isCompact
    have hwn := fun n => hw.comp_contDiff hA (contDiff_trn (lvs n))
    have m1 := hw.memLp _ hs hK
    have mS := memLp_indicator_group hSo.measurableSet m1
    refine weak_identity_limit hψ hc v (w := fun n x => trn (lvs n) (ζ x))
      (G := fun n x => (fderiv ℝ (trn (lvs n)) (ζ x)).comp (g x))
      (Eventually.of_forall fun n => (hwn n).weak ψ hψ hc hs v)
      (Eventually.of_forall fun n => ((hwn n).cont.mono hs).integrableOn_compact hK)
      (hζ.continuousOn.integrableOn_compact hK)
      (Eventually.of_forall fun n => (hwn n).locallyIntegrable f1.out.le hs hK)
      ?_ (tendsto_L1_of_uniform hK (trn_uniform ζ _)) ?_
    · have := isFiniteMeasure_compact hK
      exact mS.integrable f1.out.le
    · have hm : ∀ n, AEStronglyMeasurable (fun x => (fderiv ℝ (trn (lvs n)) (ζ x)).comp (g x) -
          S.indicator g x) (volume.restrict (tsupport ψ)) := fun n =>
        ((hwn n).memLp _ hs hK).1.sub mS.1
      refine tendsto_L1_of_Lr f1.out.le hK hm ?_
      refine tendsto_eLpNorm_of_dominated hp1 m1 (C := C + 1) hm (fun n => ?_) ?_
      · refine Eventually.of_forall fun x => ?_
        by_cases hx : ζ x = 0
        · rw [hsz x hx, sub_zero, hx, fderiv_trn_zero (lvs_pos n) (by
            rw [norm_zero]; exact (lvs_pos n).le), ContinuousLinearMap.zero_comp, norm_zero]
          positivity
        · rw [hsn x hx]
          exact trn_grad_le hC n _ _
      · refine Eventually.of_forall fun x => ?_
        by_cases hx : ζ x = 0
        · refine tendsto_const_nhds.congr fun n => ?_
          rw [hsz x hx, sub_zero, hx, fderiv_trn_zero (lvs_pos n) (by
            rw [norm_zero]; exact (lvs_pos n).le), ContinuousLinearMap.zero_comp]
        · simp_rw [hsn x hx]
          exact trn_grad_tendsto _ _ fun h' => absurd h' hx
  filter_upwards [hw.ae_eq_grad hp hA h1 fun _ _ => rfl] with x hx hxA hx0
  rw [hx hxA, hsz x hx0]

/-! ## The criterion -/

/-- **A criterion for `W^{1,p}_0`**, for a bounded open set `A` contained in an open set `Ω` of
finite volume. The map also has a weak gradient on the whole space. -/
theorem exists_isW1p0_of_open {p : ℝ} (hp : 3 < p) {A Ω : Set (Sp 3)} (hA : IsOpen A)
    (hAb : Bornology.IsBounded A) (hAΩ : A ⊆ Ω) (hQo : IsOpen Ω) (hv : volume Ω ≠ ⊤)
    {ζ : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3} (hζ : Continuous ζ)
    (h0 : ∀ x ∉ A, ζ x = 0) (hw : WLoc (ENNReal.ofReal p) A ζ g)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict A)) :
    HasWeakGrad univ ζ (A.indicator g) ∧
      ∃ Z : W1p 3 3 (ENNReal.ofReal p) Ω, IsW1p0 Z ∧ Z.toFun = ζ ∧ Z.grad = A.indicator g := by
  have hK : IsCompact (closure A) := hAb.isCompact_closure
  have hAK : A ⊆ closure A := subset_closure
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have f2 := fact_ne_top (p := p)
  obtain ⟨C, hC0, hC⟩ := exists_fderiv_trn_le
  have hcs : HasCompactSupport ζ := HasCompactSupport.intro hK fun x hx => h0 x fun h' =>
    hx (hAK h')
  have hzin : ∀ x ∉ A, A.indicator g x = 0 := fun x hx => indicator_of_notMem hx g
  have hin : ∀ x ∈ A, A.indicator g x = g x := fun x hx => indicator_of_mem hx g
  have hG : MemLp (A.indicator g) (ENNReal.ofReal p) volume :=
    memLp_indicator_volume hA.measurableSet hg
  -- the truncated maps
  set w : ℕ → Sp 3 → Sp 3 := fun n x => trn (lvs n) (ζ x) with hwdef
  set G : ℕ → Sp 3 → Mat 3 3 := fun n x =>
    (fderiv ℝ (trn (lvs n)) (ζ x)).comp (A.indicator g x) with hGdef
  have hwc : ∀ n, Continuous (w n) := fun n => (contDiff_trn (lvs n)).continuous.comp hζ
  have hws : ∀ n, tsupport (w n) ⊆ A := fun n => by
    have h1 : tsupport (w n) ⊆ {x | lvs n ≤ ‖ζ x‖} := by
      refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const hζ.norm)
      by_contra hne
      exact hx (trn_zero (lvs_pos n) (not_le.1 hne).le)
    intro x hx
    by_contra hne
    have h2 : lvs n ≤ ‖ζ x‖ := h1 hx
    rw [h0 x hne, norm_zero] at h2
    exact absurd h2 (not_le.2 (lvs_pos n))
  have hwcs : ∀ n, HasCompactSupport (w n) := fun n =>
    hK.of_isClosed_subset (isClosed_tsupport _) ((hws n).trans hAK)
  have hwW : ∀ n, WLoc (ENNReal.ofReal p) univ (w n) (G n) := by
    intro n
    refine wloc_of_locally f1.out.le fun x _ => ?_
    by_cases hx : x ∈ A
    · exact ⟨A, hA, hx, (hw.comp_contDiff hA (contDiff_trn (lvs n))).congr (fun _ _ => rfl)
        fun y hy => by simp only [hGdef, hin y hy]⟩
    · refine ⟨{y | ‖ζ y‖ < lvs n}, isOpen_lt hζ.norm continuous_const, ?_,
        (wloc_zero _ _).congr (fun y hy => ?_) fun y hy => ?_⟩
      · change ‖ζ x‖ < lvs n
        rw [h0 x hx, norm_zero]; exact lvs_pos n
      · exact (trn_zero (lvs_pos n) (le_of_lt hy)).symm
      · simp only [hGdef, fderiv_trn_zero (lvs_pos n) (le_of_lt hy),
          ContinuousLinearMap.zero_comp]
  have hwm : ∀ n, MemLp (w n) (ENNReal.ofReal p) volume := fun n =>
    (hwc n).memLp_of_hasCompactSupport (hwcs n)
  -- convergence of the gradients
  have hz : ∀ᵐ x, ζ x = 0 → A.indicator g x = 0 := by
    filter_upwards [ae_grad_zero hp hA hζ hw] with x hx hx0
    by_cases hxA : x ∈ A
    · rw [hin x hxA]; exact hx hxA hx0
    · exact hzin x hxA
  have hGmeas : ∀ n, AEStronglyMeasurable (G n) volume := fun n => by
    have h1 := (hwW n).aesm f1.out.le isOpen_univ
    rwa [Measure.restrict_univ] at h1
  have hGt : Tendsto (fun n => eLpNorm (fun x => G n x - A.indicator g x) (ENNReal.ofReal p)
      volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_dominated hp1 hG (C := C + 1) (fun n => (hGmeas n).sub hG.1)
      (fun n => Eventually.of_forall fun x => trn_grad_le hC n _ _) ?_
    filter_upwards [hz] with x hx using trn_grad_tendsto _ _ hx
  have hGm : ∀ n, MemLp (G n) (ENNReal.ofReal p) volume := fun n => by
    refine memLp_of_le_mul (C := C) hG (hGmeas n) (Eventually.of_forall fun x => ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ (lvs_pos n) _) (norm_nonneg _))
  -- the map as an element of the Sobolev space
  have hweak : HasWeakGrad univ ζ (A.indicator g) := by
    intro ψ hψ hc hs v
    have hKψ : IsCompact (tsupport ψ) := hc.isCompact
    have fK := isFiniteMeasure_compact hKψ
    have r1 : ∀ {k : Sp 3 → Mat 3 3}, MemLp k (ENNReal.ofReal p) volume →
        IntegrableOn k (tsupport ψ) := fun hk =>
      (hk.mono_measure Measure.restrict_le_self).integrable f1.out.le
    refine weak_identity_limit hψ hc v (w := w) (G := G)
      (Eventually.of_forall fun n => (hwW n).weak ψ hψ hc hs v)
      (Eventually.of_forall fun n => (hwc n).continuousOn.integrableOn_compact hKψ)
      (hζ.continuousOn.integrableOn_compact hKψ) (Eventually.of_forall fun n => r1 (hGm n))
      (r1 hG) (tendsto_L1_of_uniform hKψ (trn_uniform ζ _)) ?_
    refine tendsto_L1_of_Lr f1.out.le hKψ
      (fun n => ((hGmeas n).sub hG.1).mono_measure Measure.restrict_le_self) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGt (fun n => zero_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
  refine ⟨hweak, ⟨ζ, A.indicator g, (hζ.memLp_of_hasCompactSupport hcs).mono_measure
    Measure.restrict_le_self, hG.mono_measure Measure.restrict_le_self,
      hweak.mono (subset_univ _)⟩, ?_, rfl, rfl⟩
  -- smooth approximations
  choose φ φ1 φ2 φ3 φ4 φ5 using fun n => exists_smooth_in (hwm n) (hGm n) (hwW n).weak (hwcs n)
    hQo ((hws n).trans hAΩ) (lvs_pos n)
  have ht : Tendsto (fun n => ENNReal.ofReal (lvs n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_lvs
    rwa [ENNReal.ofReal_zero] at this
  refine ⟨φ, fun n => ⟨φ1 n, φ2 n, φ3 n⟩, ?_, ?_⟩
  · set V : ℝ≥0∞ := volume Ω ^ (ENNReal.ofReal p).toReal⁻¹ with hV
    have hVt : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hv
    have h1 : Tendsto (fun n => ENNReal.ofReal (lvs n) + V * ENNReal.ofReal (2 * lvs n)) atTop
        (𝓝 0) := by
      have h2 : Tendsto (fun n => ENNReal.ofReal (2 * lvs n)) atTop (𝓝 0) := by
        have h3 : Tendsto (fun n => 2 * lvs n) atTop (𝓝 0) := by
          simpa using tendsto_lvs.const_mul 2
        have := ENNReal.tendsto_ofReal h3
        rwa [ENNReal.ofReal_zero] at this
      simpa using ht.add (ENNReal.Tendsto.const_mul h2 (Or.inr hVt))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
      fun n => ?_
    have e : φ n - ζ = fun x => (φ n x - w n x) - (ζ x - w n x) := by
      funext x; rw [Pi.sub_apply]; abel
    have k1 : AEStronglyMeasurable (fun x => φ n x - w n x) (volume.restrict Ω) :=
      ((φ1 n).continuous.sub (hwc n)).aestronglyMeasurable
    have k2 : AEStronglyMeasurable (fun x => ζ x - w n x) (volume.restrict Ω) :=
      (hζ.sub (hwc n)).aestronglyMeasurable
    change eLpNorm (φ n - ζ) _ _ ≤ _
    rw [e]
    refine (eLpNorm_sub_le_group k1 k2 f1.out.le).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_sub_comm_group (φ n) (w n)]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (φ4 n)
    · refine (eLpNorm_le_of_ae_bound (C := 2 * lvs n) (Eventually.of_forall fun x => ?_)).trans ?_
      · rw [norm_sub_rev]; exact norm_trn_sub_le (lvs_pos n) _
      · rw [Measure.restrict_apply_univ]
  · have h1 : Tendsto (fun n => ENNReal.ofReal (lvs n) + eLpNorm (fun x => G n x -
        A.indicator g x) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by simpa using ht.add hGt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
      fun n => ?_
    have hdφ : AEStronglyMeasurable (fderiv ℝ (φ n)) volume :=
      ((φ1 n).continuous_fderiv (by simp)).aestronglyMeasurable
    change eLpNorm (fderiv ℝ (φ n) - A.indicator g) _ _ ≤ _
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (eLpNorm_sub_split (c := G n) hdφ (hGmeas n) hG.1 f1.out.le).trans
      (add_le_add ?_ le_rfl)
    rw [eLpNorm_sub_comm_group (fderiv ℝ (φ n)) (G n)]
    exact φ5 n

/-- **A criterion for `W^{1,p}_0`** of the unit cube. -/
theorem exists_isW1p0 {p : ℝ} (hp : 3 < p) {A K : Set (Sp 3)} (hA : IsOpen A) (hK : IsCompact K)
    (hAK : A ⊆ K) (hKQ : K ⊆ unitQ) {ζ : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3} (hζ : Continuous ζ)
    (h0 : ∀ x ∉ A, ζ x = 0) (hw : WLoc (ENNReal.ofReal p) A ζ g)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict A)) :
    ∃ Z : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 Z ∧ Z.grad = A.indicator g := by
  obtain ⟨-, Z, h1, -, h2⟩ := exists_isW1p0_of_open hp hA (hK.isBounded.subset hAK)
    (hAK.trans hKQ) (by rw [unitQ_eq_ball]; exact isOpen_ball)
    (by rw [volume_unitQ]; exact ENNReal.one_ne_top) hζ h0 hw hg
  exact ⟨Z, h1, h2⟩

end DetCofPos
