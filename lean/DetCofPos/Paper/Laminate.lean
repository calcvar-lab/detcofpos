import DetCofPos.Paper.General
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Convexity of the cell value in each entry

`exists_saw` gives a Lipschitz function of one variable, uniformly small, whose derivative takes two
values. `cellZ_convex_col` is the inequality of convexity of `Z_p W` between two matrices of
`GL⁺(3)` which differ in one column. It is used in the proof of `co:envelope`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞}

/-! ## A saw-tooth function -/

/-- The `1`-periodic step function, with the values `c - 1` and `c`. -/
noncomputable def step (c : ℝ) (t : ℝ) : ℝ := if Int.fract t < c then c - 1 else c

theorem step_periodic (c : ℝ) : Periodic (step c) 1 := fun t => by simp [step]

theorem measurable_step (c : ℝ) : Measurable (step c) :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const) measurable_const
    measurable_const

theorem abs_step_le {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (t : ℝ) : ‖step c t‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le, step]
  split_ifs <;> constructor <;> linarith

theorem step_intervalIntegrable {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (a b : ℝ) :
    IntervalIntegrable (step c) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (measurable_step c).aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using abs_step_le h0 h1 t)

theorem integral_step {c : ℝ} (h0 : 0 < c) (h1 : c < 1) : ∫ t in (0 : ℝ)..1, step c t = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (step_intervalIntegrable h0 h1 0 c)
    (step_intervalIntegrable h0 h1 c 1)]
  have e1 : ∫ t in (0 : ℝ)..c, step c t = ∫ _ in (0 : ℝ)..c, (c - 1) := by
    rw [intervalIntegral.integral_of_le h0.le, intervalIntegral.integral_of_le h0.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have : Int.fract t = t := Int.fract_eq_self.2 ⟨ht.1.le, ht.2.trans h1⟩
    simp only [step, this, if_pos ht.2]
  have e2 : ∫ t in c..1, step c t = ∫ _ in c..1, c := by
    rw [intervalIntegral.integral_of_le h1.le, intervalIntegral.integral_of_le h1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have : Int.fract t = t := Int.fract_eq_self.2 ⟨h0.le.trans ht.1.le, ht.2⟩
    simp only [step, this, if_neg ht.1.not_gt]
  rw [e1, e2, intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]; ring

theorem integral_step_int {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (t : ℝ) (n : ℤ) :
    ∫ s in t..t + n, step c s = 0 := by
  have h := (step_periodic c).intervalIntegral_add_zsmul_eq n t (step_intervalIntegrable h0 h1)
  rw [(step_periodic c).intervalIntegral_add_eq t 0, zero_add, integral_step h0 h1] at h
  simpa using h

theorem abs_primitive_le {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, step c s| ≤ 1 := by
  have e : ∫ s in (0 : ℝ)..t, step c s = ∫ s in (0 : ℝ)..Int.fract t, step c s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (step_intervalIntegrable h0 h1 0 (Int.fract t)) (step_intervalIntegrable h0 h1 _ t)]
    have := integral_step_int h0 h1 (Int.fract t) ⌊t⌋
    rw [Int.fract_add_floor] at this
    rw [this, add_zero]
  rw [e]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
    fun s _ => abs_step_le h0 h1 s).trans ?_
  rw [sub_zero, one_mul, abs_of_nonneg (Int.fract_nonneg t)]
  exact (Int.fract_lt_one t).le

/-- **The saw-tooth function.** -/
theorem exists_saw {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (n : ℕ) :
    ∃ (s : ℝ → ℝ) (E : Set ℝ), MeasurableSet E ∧ LipschitzWith 1 s ∧
      (∀ t, |s t| ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ᵐ t, HasDerivAt s (open Classical in if t ∈ E then c - 1 else c) t) ∧
      volume.restrict (Ioo (0 : ℝ) 1) E = ENNReal.ofReal c := by
  classical
  have hn : (0 : ℝ) < n + 1 := by positivity
  set h : ℝ → ℝ := fun t => step c ((n + 1) * t) with hh
  have hm : Measurable h := (measurable_step c).comp (measurable_const.mul measurable_id)
  have hb : ∀ t, ‖h t‖ ≤ 1 := fun t => abs_step_le h0 h1 _
  have hi : ∀ a b, IntervalIntegrable h volume a b := fun a b =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa using hb t)
  have hl : LocallyIntegrable h volume := (locallyIntegrable_const (1 : ℝ)).mono
    hm.aestronglyMeasurable (Eventually.of_forall fun t => by simpa using hb t)
  set E : Set ℝ := {t | Int.fract ((n + 1) * t) < c} with hE
  have hEm : MeasurableSet E :=
    measurableSet_lt (measurable_fract.comp (measurable_const.mul measurable_id)) measurable_const
  have hhE : ∀ t, h t = if t ∈ E then c - 1 else c := fun t => rfl
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, h s, E, hEm, ?_, fun t => ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _), dist_comm a b]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a) (C := 1)
      fun s _ => hb s
    simpa [Real.dist_eq, abs_sub_comm] using this
  · change |∫ s in (0 : ℝ)..t, step c ((n + 1) * s)| ≤ _
    rw [intervalIntegral.integral_comp_mul_left _ hn.ne', mul_zero, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.2 hn), one_div]
    exact mul_le_of_le_one_right (inv_pos.2 hn).le (abs_primitive_le h0 h1 _)
  · filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hl] with t ht
    rw [← hhE]; exact ht 0
  · -- the measure of `E`, from the vanishing of the mean of `h`
    set μ := volume.restrict (Ioo (0 : ℝ) 1) with hμ
    have hμ1 : IsProbabilityMeasure μ := ⟨by simp [hμ]⟩
    have hz : ∫ t, h t ∂μ = 0 := by
      rw [hμ, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hh,
        intervalIntegral.integral_comp_mul_left _ hn.ne', mul_zero, mul_one]
      have := integral_step_int h0 h1 0 (n + 1 : ℤ)
      rw [zero_add] at this
      push_cast at this
      rw [this, smul_zero]
    have he : ∀ t, h t = c - E.indicator (fun _ => (1 : ℝ)) t := fun t => by
      rw [hhE]; by_cases ht : t ∈ E <;> simp [ht]
    simp only [he] at hz
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hEm),
      integral_indicator_const _ hEm] at hz
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] at hz
    rw [← ofReal_measureReal (measure_ne_top μ E)]
    congr 1; linarith

/-! ## Laminates -/

/-- The matrix `a ⊗ e_k`. -/
def colM (a : Fin 3 → ℝ) (k : Fin 3) : M3 := Matrix.of fun i l => if l = k then a i else 0

theorem measurePreserving_coord (k : Fin 3) :
    MeasurePreserving (fun x : Sp 3 => x k) (volume.restrict unitQ)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have h := measurePreserving_eval
    (fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) k
  rwa [← Measure.restrict_pi_pi, ← volume_pi] at h

/-- The integral on `Q` of a function of `x_k` with two values. -/
theorem lintegral_two_values {E : Set ℝ} (hE : MeasurableSet E) {c : ℝ} (h0 : 0 < c)
    (hc : volume.restrict (Ioo (0 : ℝ) 1) E = ENNReal.ofReal c) (k : Fin 3) (α β : ℝ≥0∞) :
    ∫⁻ x in unitQ, (open Classical in if x k ∈ E then α else β) =
      ENNReal.ofReal c * α + ENNReal.ofReal (1 - c) * β := by
  classical
  have hμ1 : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hf : Measurable fun t : ℝ => if t ∈ E then α else β :=
    Measurable.ite hE measurable_const measurable_const
  rw [(measurePreserving_coord k).lintegral_comp hf]
  have e : (fun t : ℝ => if t ∈ E then α else β) =
      fun t => E.indicator (fun _ => α) t + Eᶜ.indicator (fun _ => β) t := by
    funext t; by_cases ht : t ∈ E <;> simp [ht]
  rw [e, lintegral_add_left (measurable_const.indicator hE), lintegral_indicator_const hE,
    lintegral_indicator_const hE.compl, prob_compl_eq_one_sub hE, hc, mul_comm α, mul_comm β,
    ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_one]

/-- One term of the laminate, as a map of `W^{1,p}(Q)`. -/
theorem exists_wave (p : ℝ) (a : Fin 3 → ℝ) (k : Fin 3) {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
    (n : ℕ) :
    ∃ (w : W1p 3 3 (ENNReal.ofReal p) unitQ) (E : Set ℝ), MeasurableSet E ∧
      (∀ x, ‖w.toFun x‖ ≤ 1 / ((n : ℝ) + 1) * ‖a‖) ∧ (∀ x, ‖w.grad x‖ ≤ ‖a‖) ∧
      (∀ᵐ x, gradM w x = (open Classical in if x k ∈ E then c - 1 else c) • colM a k) ∧
      volume.restrict (Ioo (0 : ℝ) 1) E = ENNReal.ofReal c := by
  classical
  obtain ⟨s, E, hE, hs, hsb, hsd, hEc⟩ := exists_saw h0 h1 n
  set w : Sp 3 → Tgt 3 := fun x => s (x k) • a with hw
  have hL : LipschitzWith ‖a‖₊ w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [hw, dist_eq_norm, ← sub_smul, norm_smul, mul_comm, coe_nnnorm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← dist_eq_norm]
    refine (hs.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_le_pi_dist x y k
  have hwb : ∀ x, ‖w x‖ ≤ 1 / ((n : ℝ) + 1) * ‖a‖ := fun x => by
    rw [hw, norm_smul]; exact mul_le_mul_of_nonneg_right (hsb _) (norm_nonneg _)
  have hgb : ∀ x, ‖fderiv ℝ w x‖ ≤ ‖a‖ := fun x => norm_fderiv_le_of_lipschitz ℝ hL
  refine ⟨⟨w, fderiv ℝ w, MemLp.of_bound hL.continuous.aestronglyMeasurable _
    (Eventually.of_forall hwb), MemLp.of_bound (measurable_fderiv ℝ w).aestronglyMeasurable _
    (Eventually.of_forall hgb), lipschitzWith_hasWeakGrad hL _⟩, E, hE, hwb, hgb, ?_, hEc⟩
  filter_upwards [(Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    k).ae hsd] with x hx
  have hk : HasFDerivAt (fun y : Sp 3 => y k) (ContinuousLinearMap.proj k : Sp 3 →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj k : Sp 3 →L[ℝ] ℝ).hasFDerivAt
  have h2 := (HasDerivAt.comp_hasFDerivAt x hx hk).smul_const a
  rw [gradM_eq_mt]
  change mt (fderiv ℝ w x) = _
  have e : fderiv ℝ w x = _ := h2.fderiv
  rw [e]
  ext i l
  rw [mt_apply]
  by_cases hl : l = k
  · subst hl; simp only [colM, Function.eval]; split_ifs <;> simp
  · simp only [colM, Function.eval]; split_ifs <;> simp [hl]

/-- **Convexity along the columns.** The function `Z_p W` is convex between two matrices
`F + (c-1) a ⊗ e_k` and `F + c a ⊗ e_k`. -/
theorem cellZ_convex_col (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) {F : M3} (hF : 0 < F.det)
    (a : Fin 3 → ℝ) (k : Fin 3) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    cellZ p W F ≤ ENNReal.ofReal c * cellZ p W (F + (c - 1) • colM a k) +
      ENNReal.ofReal (1 - c) * cellZ p W (F + c • colM a k) := by
  classical
  have hp : 3 < p := hreg.three_lt
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  set V := cellZ p W with hV
  choose w E hE hwb hgb hgr hEc using fun n : ℕ => exists_wave p a k h0 h1 n
  let u : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ := fun n =>
    { toFun := fun x => (linW hp1 F).toFun x + (w n).toFun x
      grad := fun x => (linW hp1 F).grad x + (w n).grad x
      memLp := (linW hp1 F).memLp.add (w n).memLp
      memLp_grad := memLp_add (linW hp1 F).memLp_grad (w n).memLp_grad
      weak := hasWeakGrad_add f1.out.le (linW hp1 F).memLp (linW hp1 F).memLp_grad (w n).memLp
        (w n).memLp_grad (linW hp1 F).weak (w n).weak }
  -- the energy
  have hen : ∀ n, energy V (u n) = ENNReal.ofReal c * V (F + (c - 1) • colM a k) +
      ENNReal.ofReal (1 - c) * V (F + c • colM a k) := fun n => by
    rw [← lintegral_two_values (hE n) h0 (hEc n) k, energy]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (hgr n)] with x hx
    have : gradM (u n) x = F + gradM (w n) x := by
      rw [gradM_eq_mt]
      change mt ((linW hp1 F).grad x + (w n).grad x) = _
      rw [mt_add', ← gradM_eq_mt, ← gradM_eq_mt, gradM_linW]
    rw [this, hx]
    by_cases h : x k ∈ E n <;> simp [h]
  -- the weak convergence
  have hweak : WeakW1pTendsto (ENNReal.ofReal p) unitQ u (linW hp1 F) := by
    have hv : volume unitQ ≠ ⊤ := by rw [volume_unitQ]; exact ENNReal.one_ne_top
    refine weakW1p_of_tendsto hp1 isOpen_unitQ hv
      (B := eLpNorm (linW hp1 F).grad (ENNReal.ofReal p) (volume.restrict unitQ) +
        ENNReal.ofReal ‖a‖) ?_ (ENNReal.add_ne_top.2 ⟨(linW hp1 F).memLp_grad.2.ne,
          ENNReal.ofReal_ne_top⟩) fun n => ?_
    · have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1) * ‖a‖)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖a‖
        simpa using ENNReal.tendsto_ofReal this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun n => (eLpNorm_le_of_ae_bound (C := 1 / ((n : ℝ) + 1) * ‖a‖)
          (Eventually.of_forall fun x => ?_)).trans (le_of_eq ?_)
      · change ‖(linW hp1 F).toFun x + (w n).toFun x - (linW hp1 F).toFun x‖ ≤ _
        rw [add_sub_cancel_left]; exact hwb n x
      · simp [volume_unitQ]
    · refine (eLpNorm_add_le (linW hp1 F).memLp_grad.1 (w n).memLp_grad.1 f1.out.le).trans ?_
      refine add_le_add le_rfl ((eLpNorm_le_of_ae_bound (C := ‖a‖)
        (Eventually.of_forall (hgb n))).trans (le_of_eq ?_))
      simp [volume_unitQ]
  have hB := bounds_cellZ hp hreg.2.1 hW
  have h3 := cellB_le_liminf hp1 V hweak
  simp only [hen, liminf_const] at h3
  refine le_trans (le_of_eq ?_) h3
  have h4 := relaxed_eq hreg hB isOpen_unitQ isBounded_unitQ (linW hp1 F)
  rw [energy_linW, cellZ_cellZ hreg hW hF] at h4
  exact h4.symm

end DetCofPos.Paper
