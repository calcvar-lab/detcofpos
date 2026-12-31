import DetCofPos.Paper.Reverse

/-!
# The blow-up at a point of differentiability

`GoodPoint` is the set `𝒟` of the article: points where `det ∇u > 0` and where the averages of the
oscillations of `∇u`, `cof ∇u`, `(det ∇u)^{-q}` and `Z_p W (∇u)` tend to zero. Almost every point of `Ω` is a
good point if the energy is finite. At such a point, the rescaled maps satisfy the hypotheses of
`exists_reverse_near`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} {Ω : Set (Sp 3)}

/-- The averages of `|a - a (x)|` on the cubes centered at `x` tend to zero. -/
def LebOne (a : Sp 3 → ℝ) (x : Sp 3) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    ∫⁻ y in ball x ρ, ‖a y - a x‖ₑ ≤ ε * volume (ball x ρ)

theorem ae_lebOne (hΩ : IsOpen Ω) {a : Sp 3 → ℝ} (ha : IntegrableOn a Ω) :
    ∀ᵐ x, x ∈ Ω → LebOne a x := by
  have h1 : Integrable (Ω.indicator a) volume := (integrable_indicator_iff hΩ.measurableSet).2 ha
  filter_upwards [(Besicovitch.vitaliFamily
    (volume : Measure (Sp 3))).ae_tendsto_lintegral_enorm_sub_div h1.locallyIntegrable]
    with x hx hxΩ ε hε
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  have h2 := (hx.comp (Besicovitch.tendsto_filterAt volume x)).eventually_le_const hε
  filter_upwards [h2, self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hR)] with ρ h3
    (hρ0 : 0 < ρ) h4
  have hv0 := (measure_closedBall_pos volume x hρ0).ne'
  have hvt : volume (closedBall x ρ) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h5 := (ENNReal.div_le_iff hv0 hvt).1 h3
  rw [Measure.addHaar_closedBall_eq_addHaar_ball] at h5
  refine le_trans (le_of_eq_of_le ?_ (lintegral_mono_set ball_subset_closedBall)) h5
  refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
  rw [indicator_of_mem hxΩ, indicator_of_mem (hball (ball_subset_ball h4.le hy))]

/-- The set `𝒟` of the article. -/
structure GoodPoint (p : ℝ) (sc : CofExp) (q : ℝ) (W : M3 → ℝ≥0∞) (u : W1p 3 3 (ENNReal.ofReal p) Ω) (x : Sp 3) :
    Prop where
  mem : x ∈ Ω
  det : 0 < (gradM u x).det
  leb : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    eLpNorm (fun y => u.grad y - u.grad x) (ENNReal.ofReal p) (volume.restrict (closedBall x ρ)) ≤
      ε * volume (closedBall x ρ) ^ (1 / (ENNReal.ofReal p).toReal)
  lebCof : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
    eLpNorm (fun y => adjL (u.grad y) - adjL (u.grad x)) (ENNReal.ofReal (sc : ℝ))
      (volume.restrict (closedBall x ρ)) ≤
      ε * volume (closedBall x ρ) ^ (1 / (ENNReal.ofReal (sc : ℝ)).toReal)
  lebDet : LebOne (fun y => (gradM u y).det ^ (-q)) x
  lebZ : LebOne (fun y => (cellZ p W (gradM u y)).toReal) x

/-- The function `H (∇u)` is integrable if `W (∇u)` is integrable. -/
theorem lintegral_H_lt_top (hW : Bounds p sc q W) (hv : volume Ω ≠ ⊤)
    {u : W1p 3 3 (ENNReal.ofReal p) Ω} (h : ∫⁻ x in Ω, W (gradM u x) ≠ ⊤) :
    ∫⁻ x in Ω, 1 + H p sc q (gradM u x) < ⊤ := by
  obtain ⟨-, c₀, C₀, hc₀, hb⟩ := hW
  have hc : (c₀ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc₀.ne'
  calc ∫⁻ x in Ω, 1 + H p sc q (gradM u x) ≤ ∫⁻ x in Ω, (c₀ : ℝ≥0∞)⁻¹ * (1 + W (gradM u x)) := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl
          ENNReal.coe_ne_top), mul_comm]
        exact (hb _).1
    _ = (c₀ : ℝ≥0∞)⁻¹ * (volume Ω + ∫⁻ x in Ω, W (gradM u x)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc), lintegral_add_left measurable_const,
          setLIntegral_const, one_mul]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hc))
        (ENNReal.add_lt_top.2 ⟨hv.lt_top, h.lt_top⟩)

theorem aemeasurable_H (u : W1p 3 3 (ENNReal.ofReal p) Ω) :
    AEMeasurable (fun x => 1 + H p sc q (gradM u x)) (volume.restrict Ω) :=
  ((measurable_H_mt p sc q).comp_aemeasurable u.memLp_grad.1.aemeasurable).const_add 1

/-- The determinant is positive almost everywhere if `H (∇u)` is integrable. -/
theorem ae_det_pos (hΩ : IsOpen Ω) {u : W1p 3 3 (ENNReal.ofReal p) Ω}
    (h : ∫⁻ x in Ω, 1 + H p sc q (gradM u x) < ⊤) : ∀ᵐ x, x ∈ Ω → 0 < (gradM u x).det := by
  have h1 := ae_lt_top' (aemeasurable_H u) h.ne
  rw [ae_restrict_iff' hΩ.measurableSet] at h1
  filter_upwards [h1] with x hx hxΩ
  by_contra hd
  have h2 := hx hxΩ
  rw [H_of_nonpos hd, add_top] at h2
  exact lt_irrefl _ h2

theorem mt_adjL (L : Mat 3 3) : mt (adjL L) = (mt L).adjugate := mt_ofMt _

/-- The adjugate matrix of `∇u` is in `L^s` if `H (∇u)` is integrable. -/
theorem memLp_adjL (hΩ : IsOpen Ω) {u : W1p 3 3 (ENNReal.ofReal p) Ω}
    (h : ∫⁻ x in Ω, 1 + H p sc q (gradM u x) < ⊤) (hdet : ∀ᵐ x, x ∈ Ω → 0 < (gradM u x).det) :
    MemLp (fun x => adjL (u.grad x)) (ENNReal.ofReal (sc : ℝ)) (volume.restrict Ω) := by
  have s0 := sc.pos
  refine ⟨continuous_adjL.comp_aestronglyMeasurable u.memLp_grad.1, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.2 s0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal s0.le]
  refine (lintegral_mono_ae (g := fun x => ENNReal.ofReal (9 ^ (sc : ℝ)) *
    (1 + H p sc q (gradM u x))) ?_).trans_lt ?_
  · rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hdet] with x hx hxΩ
    have h2 := hx hxΩ
    rw [one_add_H_of_pos h2, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) s0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ‖adjL (u.grad x)‖ ^ (sc : ℝ) ≤ 9 ^ (sc : ℝ) * cofN (gradM u x) ^ (sc : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (cofN_nonneg _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ((norm_le_frob _).trans (le_of_eq ?_)) s0.le
      rw [mt_adjL, cofN, gradM_eq_mt]
    refine h3.trans ?_
    gcongr
    rw [Hr]
    linarith [Real.rpow_nonneg (frob_nonneg (gradM u x)) p, Real.rpow_nonneg h2.le (-q)]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

/-- **Almost every point is a good point.** -/
theorem ae_goodPoint (hp : 3 < p) (hs : 1 < (sc : ℝ)) (hq : 0 < q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hv : volume Ω ≠ ⊤) {u : W1p 3 3 (ENNReal.ofReal p) Ω}
    (h : ∫⁻ x in Ω, cellZ p W (gradM u x) ≠ ⊤) : ∀ᵐ x, x ∈ Ω → GoodPoint p sc q W u x := by
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have f2 := fact_ne_top p
  have hZ := bounds_cellZ hp hq hW
  have hH := lintegral_H_lt_top hZ hv h
  have hdet := ae_det_pos hΩ hH
  have h1 := (ae_restrict_iff' hΩ.measurableSet).1 (ae_lebesgue_point hΩ hv u.memLp_grad)
  have i1 : IntegrableOn (fun y => (gradM u y).det ^ (-q)) Ω := by
    have hd : AEMeasurable (fun x => (gradM u x).det ^ (-q)) (volume.restrict Ω) := by
      have h2 : AEMeasurable (fun x => (u.grad x).det) (volume.restrict Ω) :=
        continuous_clmDet.measurable.comp_aemeasurable u.memLp_grad.1.aemeasurable
      refine (h2.pow_const (-q)).congr (Eventually.of_forall fun x => ?_)
      simp only [gradM_eq_mt, det_mt]
    refine ⟨hd.aestronglyMeasurable, (lintegral_mono_ae ?_).trans_lt hH⟩
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hdet] with x hx hxΩ
    have h2 := hx hxΩ
    rw [one_add_H_of_pos h2, ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg h2.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Hr]
    linarith [Real.rpow_nonneg (frob_nonneg (gradM u x)) p,
      Real.rpow_nonneg (cofN_nonneg (gradM u x)) (sc : ℝ)]
  have i2 : IntegrableOn (fun y => (cellZ p W (gradM u y)).toReal) Ω :=
    integrable_toReal_of_lintegral_ne_top (measurable_W_gradM hZ u) h
  have g1 := fact_one_lt hs
  have g2 := fact_ne_top (sc : ℝ)
  have h5 := (ae_restrict_iff' hΩ.measurableSet).1
    (ae_lebesgue_point hΩ hv (memLp_adjL hΩ hH hdet))
  filter_upwards [h1, hdet, ae_lebOne hΩ i1, ae_lebOne hΩ i2, h5] with x h1 h2 h3 h4 h5 hx
  exact ⟨hx, h2 hx, h1 hx, h5 hx, h3 hx, h4 hx⟩

/-- A bound of the oscillation of `|L|^p` near the identity. -/
theorem exists_frob_bound (hp : 0 < p) {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : Mat 3 3,
    |frob (mt L) ^ p - frob 1 ^ p| ≤ κ + C * ‖L - ContinuousLinearMap.id ℝ (Sp 3)‖ ^ p := by
  set I := ContinuousLinearMap.id ℝ (Sp 3) with hI
  have hc : ContinuousAt (fun L : Mat 3 3 => frob (mt L) ^ p) I :=
    ((continuous_frob.comp continuous_mt).rpow_const fun _ => Or.inr hp.le).continuousAt
  obtain ⟨s, hs, h1⟩ := Metric.continuousAt_iff.1 hc κ hκ
  have h3 : ∀ L : Mat 3 3, frob (mt L) ^ p ≤ 3 ^ p * (‖L - I‖ + 1) ^ p := fun L => by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (frob_nonneg _) ((frob_le_norm L).trans ?_) hp.le
    have h4 : ‖L‖ ≤ ‖L - I‖ + 1 := by
      calc ‖L‖ = ‖(L - I) + I‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact ContinuousLinearMap.norm_id_le)
    linarith
  refine ⟨3 ^ p * (1 + 1 / s) ^ p, by positivity, fun L => ?_⟩
  by_cases hL : ‖L - I‖ < s
  · have h2 := h1 (by rwa [dist_eq_norm] : dist L I < s)
    rw [Real.dist_eq, mt_id'] at h2
    exact h2.le.trans (le_add_of_nonneg_right (by positivity))
  · have hL := not_lt.1 hL
    have h4 : ‖L - I‖ + 1 ≤ (1 + 1 / s) * ‖L - I‖ := by
      have : 1 ≤ 1 / s * ‖L - I‖ := by rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs]; linarith
      linarith
    have h5 : (‖L - I‖ + 1) ^ p ≤ (1 + 1 / s) ^ p * ‖L - I‖ ^ p := by
      rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) h4 hp.le
    have h6 : frob (1 : M3) ^ p ≤ 3 ^ p * (‖L - I‖ + 1) ^ p := by
      have := h3 I
      rw [mt_id', sub_self, norm_zero] at this
      refine this.trans ?_
      gcongr; exact norm_nonneg _
    have h7 := Real.rpow_nonneg (frob_nonneg (mt L)) p
    have h8 := Real.rpow_nonneg (frob_nonneg (1 : M3)) p
    have h9 : 3 ^ p * (‖L - I‖ + 1) ^ p ≤ 3 ^ p * (1 + 1 / s) ^ p * ‖L - I‖ ^ p := by
      rw [mul_assoc]; gcongr
    rw [abs_le]
    constructor <;> linarith [h3 L]

theorem gap_ofReal {a b : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) :
    gap (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal |a - b| := by
  rw [gap, ← ENNReal.ofReal_sub _ hb, ← ENNReal.ofReal_sub _ ha]
  rcases le_total a b with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : a - b ≤ 0), zero_add, abs_of_nonpos (by linarith),
      neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (by linarith : b - a ≤ 0), add_zero, abs_of_nonneg (by linarith)]

theorem adjL_comp (A B : Mat 3 3) : adjL (A.comp B) = (adjL B).comp (adjL A) := by
  refine mt_injective ?_
  rw [mt_comp', mt_adjL, mt_adjL, mt_adjL, mt_comp', Matrix.adjugate_mul_distrib]

theorem adjL_id : adjL (ContinuousLinearMap.id ℝ (Sp 3)) = ContinuousLinearMap.id ℝ (Sp 3) := by
  refine mt_injective ?_
  rw [mt_adjL, mt_id', Matrix.adjugate_one]

/-- The oscillation at a Lebesgue point, in the rescaled cube. -/
theorem lintegral_osc_scale {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    {g : Sp 3 → E} {x₀ : Sp 3} {ρ : ℝ} (hρ : 0 < ρ) {η : ℝ≥0}
    (h : eLpNorm (fun y => g y - g x₀) (ENNReal.ofReal r) (volume.restrict (closedBall x₀ ρ)) ≤
      η * volume (closedBall x₀ ρ) ^ (1 / (ENNReal.ofReal r).toReal)) :
    ∫⁻ y in unitQ, ‖g (scale x₀ (2 * ρ) y) - g x₀‖ₑ ^ r ≤ (η : ℝ≥0∞) ^ r := by
  set V : ℝ≥0∞ := ENNReal.ofReal ((2 * ρ) ^ 3) with hV
  have hvol : volume (closedBall x₀ ρ) = V := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, Real.volume_pi_ball _ hρ]
    simp only [Fintype.card_fin, hV]
  have hV0 : V ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hVt : V ≠ ⊤ := ENNReal.ofReal_ne_top
  have hκ0 : V ^ (1 / r) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hκt : V ^ (1 / r) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  rw [hvol, ENNReal.toReal_ofReal hr.le] at h
  have h1 : eLpNorm (fun y => g (scale x₀ (2 * ρ) y) - g x₀) (ENNReal.ofReal r)
      (volume.restrict unitQ) ≤ η := by
    rw [eLpNorm_comp_scale ENNReal.ofReal_ne_top x₀ hρ fun z => g z - g x₀]
    have e2 : ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ ^ (1 / ENNReal.ofReal r).toReal =
        (V ^ (1 / r))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_rpow, one_div,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le, one_div]
    rw [e2]
    calc _ ≤ (V ^ (1 / r))⁻¹ * (η * V ^ (1 / r)) := by
          gcongr
          exact (eLpNorm_mono_measure _
            (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans h
      _ = ((V ^ (1 / r))⁻¹ * V ^ (1 / r)) * η := by ring
      _ = η := by rw [ENNReal.inv_mul_cancel hκ0 hκt, one_mul]
  have h2 := ENNReal.rpow_le_rpow h1 hr.le
  rwa [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
    ENNReal.rpow_one] at h2

theorem ofReal_five {a C x C' y d z : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hx : 0 ≤ x) (hC' : 0 ≤ C')
    (hy : 0 ≤ y) (hd : 0 ≤ d) (hz : 0 ≤ z) :
    ENNReal.ofReal (((a + C * x) + (a + C' * y)) + d * z) =
      ((ENNReal.ofReal a + ENNReal.ofReal C * ENNReal.ofReal x) +
        (ENNReal.ofReal a + ENNReal.ofReal C' * ENNReal.ofReal y)) +
        ENNReal.ofReal d * ENNReal.ofReal z := by
  have h1 := mul_nonneg hC hx
  have h2 := mul_nonneg hC' hy
  have h3 := mul_nonneg hd hz
  rw [ENNReal.ofReal_add (add_nonneg (add_nonneg ha h1) (add_nonneg ha h2)) h3,
    ENNReal.ofReal_add (add_nonneg ha h1) (add_nonneg ha h2), ENNReal.ofReal_add ha h1,
    ENNReal.ofReal_add ha h2, ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC', ENNReal.ofReal_mul hd]

set_option maxHeartbeats 1000000 in
/-- **The blow-up at a good point.** -/
theorem GoodPoint.blowUp_near (hp : 3 < p) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : W1p 3 3 (ENNReal.ofReal p) Ω} (hdet : ∀ᵐ x, x ∈ Ω → 0 < (gradM u x).det) {x₀ : Sp 3}
    (hx : GoodPoint p sc q W u x₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ (hρ : 0 < ρ) (hB : ball x₀ ρ ⊆ Ω) (a : Tgt 3),
      let v := blowUp (by linarith : 1 < p) u hρ hB (toL (gradM u x₀)⁻¹) a
      eLpNorm (fun y => v.toFun y - y) (ENNReal.ofReal p) (volume.restrict unitQ) ≤
        ENNReal.ofReal δ ∧
      eLpNorm (fun y => v.grad y - ContinuousLinearMap.id ℝ (Sp 3)) (ENNReal.ofReal p)
        (volume.restrict unitQ) ≤ ENNReal.ofReal δ ∧
      ∫⁻ y in unitQ, gap (H p sc q (gradM v y)) (H p sc q 1) ≤ ENNReal.ofReal δ := by
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have f2 := fact_ne_top p
  have hp0 : 0 < p := by linarith
  have hv : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hv
  set F := gradM u x₀ with hF
  have hFd : 0 < F.det := hx.det
  have hFL : toL F = u.grad x₀ := toL_toMatrix' (u.grad x₀)
  set I := ContinuousLinearMap.id ℝ (Sp 3) with hI
  set K : ℝ := ‖toL F⁻¹‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  -- the parameters
  set d := F.det ^ q with hd
  have hd0 : 0 < d := Real.rpow_pos_of_pos hFd q
  obtain ⟨C, hC0, hC⟩ := exists_frob_bound hp0 (show 0 < δ / 5 by positivity)
  have s0 := sc.pos
  obtain ⟨C', hC0', hC'⟩ := exists_frob_bound s0 (show 0 < δ / 5 by positivity)
  have pick : ∀ {r : ℝ} (C : ℝ), 0 < r → ∃ t : ℝ, 0 < t ∧ C * t ^ r ≤ δ / 5 ∧ t ≤ δ := by
    intro r C hr0
    have h1 : Tendsto (fun t : ℝ => C * t ^ r) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => C * t ^ r) (𝓝 0) (𝓝 (C * 0 ^ r)) :=
        ((Real.continuousAt_rpow_const 0 r (Or.inr hr0.le)).tendsto).const_mul C
      rw [Real.zero_rpow hr0.ne', mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨a1, a2⟩, a3⟩ := (((h1.eventually_le_const (show 0 < δ / 5 by positivity)).and
      (nhdsWithin_le_nhds (eventually_le_nhds hδ))).and self_mem_nhdsWithin).exists
    exact ⟨t, a3, a1, a2⟩
  obtain ⟨t, ht0, ht1⟩ := pick C hp0
  -- the parameters for the cofactors
  obtain ⟨t', ht0', ht1', -⟩ := pick C' s0
  set K' : ℝ := ‖adjL (toL F⁻¹)‖ with hK'
  have hK0' : 0 ≤ K' := norm_nonneg _
  set η' : ℝ≥0 := (t' / (K' + 1)).toNNReal with hη'
  have hη0' : 0 < η' := Real.toNNReal_pos.2 (by positivity)
  have hηK' : K' * η' ≤ t' := by
    rw [hη', Real.coe_toNNReal _ (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set η : ℝ≥0 := (t / (9 * (K + 1))).toNNReal with hη
  have hη0 : 0 < η := Real.toNNReal_pos.2 (by positivity)
  have hηK : 9 * K * η ≤ t := by
    rw [hη, Real.coe_toNNReal _ (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hηE : (η : ℝ≥0∞) = ENNReal.ofReal η := (ENNReal.ofReal_coe_nnreal).symm
  -- the affine map
  set A : Sp 3 → Tgt 3 := fun x => toL F (x - x₀) with hA
  have hAc : ContDiff ℝ (⊤ : ℕ∞) A := (toL F).contDiff.comp (contDiff_id.sub contDiff_const)
  have hAd : fderiv ℝ A = fun _ => u.grad x₀ := by
    funext x
    have h1 : HasFDerivAt A ((toL F).comp (ContinuousLinearMap.id ℝ (Sp 3))) x :=
      (toL F).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
    rw [h1.fderiv, ContinuousLinearMap.comp_id, hFL]
  have hAw : HasWeakGrad Ω A fun _ => u.grad x₀ := by
    rw [← hAd]; exact hasWeakGrad_of_contDiff hAc Ω
  have hAm : MemLp A (ENNReal.ofReal p) (volume.restrict Ω) := by
    obtain ⟨C, hC⟩ := (hb.isCompact_closure.image hAc.continuous).isBounded.exists_norm_le
    refine MemLp.of_bound hAc.continuous.aestronglyMeasurable C ?_
    exact (ae_restrict_mem hΩ.measurableSet).mono fun x hx => hC _ ⟨x, subset_closure hx, rfl⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx.mem
  filter_upwards [hx.leb η hη0, hx.lebCof η' hη0', hx.lebDet (ENNReal.ofReal (δ / (5 * d)))
    (ENNReal.ofReal_pos.2 (by positivity)), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds hR)] with ρ hρ1 hρ1' hρ2 (hρ : 0 < ρ) hρR
  have hcB : closedBall x₀ ρ ⊆ Ω := (closedBall_subset_ball hρR).trans hball
  have hB : ball x₀ ρ ⊆ Ω := ball_subset_closedBall.trans hcB
  have hs : (0 : ℝ) < 2 * ρ := by positivity
  set S : ℝ≥0∞ := ENNReal.ofReal (2 * ρ) with hS
  set V : ℝ≥0∞ := ENNReal.ofReal ((2 * ρ) ^ 3) with hV
  have hvolb : volume (ball x₀ ρ) = V := by
    rw [Real.volume_pi_ball _ hρ]; simp only [Fintype.card_fin, hV]
  have hvol : volume (closedBall x₀ ρ) = V := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, hvolb]
  have hS0 : S ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hSt : S ≠ ⊤ := ENNReal.ofReal_ne_top
  have hV0 : V ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hVt : V ≠ ⊤ := ENNReal.ofReal_ne_top
  set κ : ℝ≥0∞ := V ^ (1 / p) with hκ
  have hκ0 : κ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hκt : κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  have hE0 : S * κ * η ≠ 0 := mul_ne_zero (mul_ne_zero hS0 hκ0) (ENNReal.coe_ne_zero.2 hη0.ne')
  have hEt : S * κ * η ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hSt hκt) ENNReal.coe_ne_top
  rw [hvol, ENNReal.toReal_ofReal hp0.le, ← hκ] at hρ1
  have hg1 := (eLpNorm_mono_measure (fun y => u.grad y - u.grad x₀)
      (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans hρ1
  -- Poincaré's inequality
  obtain ⟨a, ha⟩ := exists_poincare hΩ (u.memLp.sub hAm) (u.memLp_grad.sub (memLp_const _))
    (HasWeakGrad.sub f1.out.le u.memLp u.memLp_grad hAm (memLp_const _) u.weak hAw) hρ hcB
    (ENNReal.toReal_pos hE0 hEt)
  rw [ENNReal.ofReal_toReal hEt] at ha
  have ha' : eLpNorm (fun x => u.toFun x - A x - a) (ENNReal.ofReal p)
      (volume.restrict (ball x₀ ρ)) ≤ 9 * (S * κ * η) := by
    refine ha.trans ?_
    calc S * 2 ^ 3 * eLpNorm (fun y => u.grad y - u.grad x₀) (ENNReal.ofReal p)
          (volume.restrict (ball x₀ ρ)) + S * κ * η
        ≤ S * 2 ^ 3 * (η * κ) + S * κ * η := by gcongr
      _ = 9 * (S * κ * η) := by ring
  have e2 : ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ ^ (1 / ENNReal.ofReal p).toReal = κ⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_rpow, hκ, one_div,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
  have h9 : (9 : ℝ≥0∞) = ENNReal.ofReal 9 := by simp
  have hKt : 9 * ENNReal.ofReal K * η ≤ ENNReal.ofReal t := by
    rw [hηE, h9, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hηK
  refine ⟨hρ, hB, a, ?_⟩
  set v := blowUp hp1 u hρ hB (toL F⁻¹) a with hvdef
  have hvg : ∀ y, v.grad y = (toL F⁻¹).comp (u.grad (scale x₀ (2 * ρ) y)) :=
    fun y => blowUp_grad hp1 u hρ hB _ a y
  have hIe : I = (toL F⁻¹).comp (u.grad x₀) := by
    ext w : 1
    rw [← hFL]; exact (toL_inv_apply hFd.ne' w).symm
  have k1 : eLpNorm (fun y => v.toFun y - y) (ENNReal.ofReal p) (volume.restrict unitQ) ≤
      ENNReal.ofReal t := by
    refine (eLpNorm_blowUp_sub_le hp1 u hρ hB hFd.ne' a).trans (le_trans ?_ hKt)
    have e1 : ENNReal.ofReal ((2 * ρ)⁻¹ * ‖toL F⁻¹‖) = S⁻¹ * ENNReal.ofReal K := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hs]
    rw [e1, e2]
    calc _ ≤ S⁻¹ * ENNReal.ofReal K * (κ⁻¹ * (9 * (S * κ * η))) := by gcongr
      _ = (S⁻¹ * S) * (κ⁻¹ * κ) * (9 * ENNReal.ofReal K * η) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hS0 hSt, ENNReal.inv_mul_cancel hκ0 hκt, one_mul,
          one_mul]
  have k2 : eLpNorm (fun y => v.grad y - I) (ENNReal.ofReal p) (volume.restrict unitQ) ≤
      ENNReal.ofReal t := by
    have h1 : eLpNorm (fun y => v.grad y - I) (ENNReal.ofReal p) (volume.restrict unitQ) ≤
        ENNReal.ofReal K * eLpNorm (fun y => u.grad (scale x₀ (2 * ρ) y) - u.grad x₀)
          (ENNReal.ofReal p) (volume.restrict unitQ) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun y => ?_) _
      have e : v.grad y - I = (toL F⁻¹).comp (u.grad (scale x₀ (2 * ρ) y) - u.grad x₀) := by
        rw [ContinuousLinearMap.comp_sub, ← hvg, ← hIe]
      rw [e]; exact ContinuousLinearMap.opNorm_comp_le _ _
    refine h1.trans (le_trans ?_ hKt)
    rw [eLpNorm_comp_scale ENNReal.ofReal_ne_top x₀ hρ fun z => u.grad z - u.grad x₀, e2]
    calc _ ≤ ENNReal.ofReal K * (κ⁻¹ * (η * κ)) := by gcongr
      _ = (κ⁻¹ * κ) * (ENNReal.ofReal K * η) := by ring
      _ ≤ _ := by
          rw [ENNReal.inv_mul_cancel hκ0 hκt, one_mul]
          gcongr
          exact le_mul_of_one_le_left zero_le (by norm_num)
  -- the cofactors
  have k3 : ∀ y, ‖adjL (v.grad y) - I‖ₑ ≤
      ENNReal.ofReal K' * ‖adjL (u.grad (scale x₀ (2 * ρ) y)) - adjL (u.grad x₀)‖ₑ := fun y => by
    have e : adjL (v.grad y) - I =
        (adjL (u.grad (scale x₀ (2 * ρ) y)) - adjL (u.grad x₀)).comp (adjL (toL F⁻¹)) := by
      rw [ContinuousLinearMap.sub_comp, ← adjL_comp, ← adjL_comp, ← hvg, ← hIe, hI, adjL_id]
    rw [e, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK0']
    refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.opNorm_comp_le _ _).trans (le_of_eq ?_))
    rw [mul_comm]
  have k4 : ∫⁻ y in unitQ, ‖adjL (v.grad y) - I‖ₑ ^ (sc : ℝ) ≤ ENNReal.ofReal (t' ^ (sc : ℝ)) := by
    have h1 := lintegral_osc_scale (g := fun z => adjL (u.grad z)) s0 hρ hρ1'
    calc _ ≤ ∫⁻ y in unitQ, ENNReal.ofReal K' ^ (sc : ℝ) *
            ‖adjL (u.grad (scale x₀ (2 * ρ) y)) - adjL (u.grad x₀)‖ₑ ^ (sc : ℝ) :=
          lintegral_mono fun y => by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ s0.le]
            exact ENNReal.rpow_le_rpow (k3 y) s0.le
      _ ≤ ENNReal.ofReal K' ^ (sc : ℝ) * (η' : ℝ≥0∞) ^ (sc : ℝ) := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg s0.le ENNReal.ofReal_ne_top)]
          gcongr
      _ ≤ _ := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ s0.le, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul hK0', ENNReal.ofReal_rpow_of_nonneg (by positivity) s0.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hηK' s0.le)
  have htδ := ENNReal.ofReal_le_ofReal ht1.2
  refine ⟨k1.trans htδ, k2.trans htδ, ?_⟩
  -- the energy
  have hd1 : (0 : ℝ) < (1 : M3).det := by rw [Matrix.det_one]; exact one_pos
  set b : Sp 3 → ℝ := fun z => (gradM u z).det ^ (-q) with hbdef
  have hvM : ∀ y, gradM v y = F⁻¹ * gradM u (scale x₀ (2 * ρ) y) := fun y => by
    rw [gradM_eq_mt, hvg, mt_comp', gradM_eq_mt]
    congr 1
    exact LinearMap.toMatrix'_toLin' _
  have hpt : ∀ᵐ y, y ∈ unitQ → gap (H p sc q (gradM v y)) (H p sc q 1) ≤
      ((ENNReal.ofReal (δ / 5) + ENNReal.ofReal C * ‖v.grad y - I‖ₑ ^ p) +
        (ENNReal.ofReal (δ / 5) + ENNReal.ofReal C' * ‖adjL (v.grad y) - I‖ₑ ^ (sc : ℝ))) +
        ENNReal.ofReal d * ‖b (scale x₀ (2 * ρ) y) - b x₀‖ₑ := by
    have h1 : ∀ᵐ y, scale x₀ (2 * ρ) y ∈ Ω → 0 < (gradM u (scale x₀ (2 * ρ) y)).det := by
      have h2 : Measure.QuasiMeasurePreserving (scale x₀ (2 * ρ)) volume volume :=
        ⟨(scaleH x₀ hs).continuous.measurable, by
          rw [map_scale x₀ hs]; exact Measure.smul_absolutelyContinuous⟩
      exact h2.ae hdet
    filter_upwards [h1] with y hy hyQ
    have hyB : scale x₀ (2 * ρ) y ∈ ball x₀ ρ := by
      rw [← mem_preimage, preimage_scale x₀ hρ]; exact hyQ
    have hG := hy (hB hyB)
    set G := gradM u (scale x₀ (2 * ρ) y) with hGdef
    have hFi : 0 < (F⁻¹).det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.2 hFd
    have hvd : 0 < (gradM v y).det := by rw [hvM, Matrix.det_mul]; exact mul_pos hFi hG
    rw [H_of_pos hvd, H_of_pos hd1, gap_ofReal (Hr_nonneg p sc q hd1) (Hr_nonneg p sc q hvd)]
    have e3 : (gradM v y).det ^ (-q) = d * b (scale x₀ (2 * ρ) y) := by
      rw [hvM, Matrix.det_mul, Real.mul_rpow hFi.le hG.le, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv', Real.inv_rpow hFd.le, Real.rpow_neg hFd.le, inv_inv]
    have e4 : (1 : M3).det ^ (-q) = d * b x₀ := by
      rw [Matrix.det_one, Real.one_rpow, hbdef, hd]
      change 1 = F.det ^ q * F.det ^ (-q)
      rw [← Real.rpow_add hFd, add_neg_cancel, Real.rpow_zero]
    have e6 : |cofN (gradM v y) ^ (sc : ℝ) - cofN 1 ^ (sc : ℝ)| ≤
        δ / 5 + C' * ‖adjL (v.grad y) - I‖ ^ (sc : ℝ) := by
      have h := hC' (adjL (v.grad y))
      rw [mt_adjL] at h
      rwa [gradM_eq_mt, cofN, cofN, Matrix.adjugate_one]
    have e5 : |Hr p sc q (gradM v y) - Hr p sc q 1| ≤
        ((δ / 5 + C * ‖v.grad y - I‖ ^ p) + (δ / 5 + C' * ‖adjL (v.grad y) - I‖ ^ (sc : ℝ))) +
          d * |b (scale x₀ (2 * ρ) y) - b x₀| := by
      rw [Hr, Hr, e3, e4]
      calc _ = |((frob (gradM v y) ^ p - frob 1 ^ p) +
              (cofN (gradM v y) ^ (sc : ℝ) - cofN 1 ^ (sc : ℝ))) +
              d * (b (scale x₀ (2 * ρ) y) - b x₀)| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by
            rw [abs_mul, abs_of_pos hd0]
            exact add_le_add ((abs_add_le _ _).trans (add_le_add (hC (v.grad y)) e6)) le_rfl)
    refine (ENNReal.ofReal_le_ofReal e5).trans (le_of_eq ?_)
    rw [ofReal_five (by positivity) hC0 (Real.rpow_nonneg (norm_nonneg _) _) hC0'
      (Real.rpow_nonneg (norm_nonneg _) _) hd0.le (abs_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) s0.le, ofReal_norm, ofReal_norm,
      ← Real.norm_eq_abs, ofReal_norm]
  calc ∫⁻ y in unitQ, gap (H p sc q (gradM v y)) (H p sc q 1)
      ≤ ∫⁻ y in unitQ, ((ENNReal.ofReal (δ / 5) + ENNReal.ofReal C * ‖v.grad y - I‖ₑ ^ p) +
          (ENNReal.ofReal (δ / 5) + ENNReal.ofReal C' * ‖adjL (v.grad y) - I‖ₑ ^ (sc : ℝ))) +
          ENNReal.ofReal d * ‖b (scale x₀ (2 * ρ) y) - b x₀‖ₑ :=
        lintegral_mono_ae ((ae_restrict_iff' isOpen_unitQ.measurableSet).2 hpt)
    _ = ((ENNReal.ofReal (δ / 5) + ENNReal.ofReal C * ∫⁻ y in unitQ, ‖v.grad y - I‖ₑ ^ p) +
          (ENNReal.ofReal (δ / 5) + ENNReal.ofReal C' *
            ∫⁻ y in unitQ, ‖adjL (v.grad y) - I‖ₑ ^ (sc : ℝ))) +
          ENNReal.ofReal d * ∫⁻ y in unitQ, ‖b (scale x₀ (2 * ρ) y) - b x₀‖ₑ := by
        have hm : AEMeasurable (fun y => ‖v.grad y - I‖ₑ ^ p) (volume.restrict unitQ) :=
          ((v.memLp_grad.1.sub aestronglyMeasurable_const).enorm).pow_const p
        have hm' : AEMeasurable (fun y => ‖adjL (v.grad y) - I‖ₑ ^ (sc : ℝ))
            (volume.restrict unitQ) :=
          (((continuous_adjL.comp_aestronglyMeasurable v.memLp_grad.1).sub
            aestronglyMeasurable_const).enorm).pow_const _
        have n1 := (hm.const_mul (ENNReal.ofReal C)).const_add (ENNReal.ofReal (δ / 5))
        have n2 := (hm'.const_mul (ENNReal.ofReal C')).const_add (ENNReal.ofReal (δ / 5))
        have n3 : AEMeasurable (fun y =>
            (ENNReal.ofReal (δ / 5) + ENNReal.ofReal C * ‖v.grad y - I‖ₑ ^ p) +
              (ENNReal.ofReal (δ / 5) + ENNReal.ofReal C' * ‖adjL (v.grad y) - I‖ₑ ^ (sc : ℝ)))
            (volume.restrict unitQ) := n1.add n2
        rw [lintegral_add_left' n3, lintegral_add_left' n1,
          lintegral_add_left measurable_const, lintegral_add_left measurable_const,
          setLIntegral_const, volume_unitQ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ((ENNReal.ofReal (δ / 5) + ENNReal.ofReal (δ / 5)) +
          (ENNReal.ofReal (δ / 5) + ENNReal.ofReal (δ / 5))) + ENNReal.ofReal (δ / 5) := by
        refine add_le_add (add_le_add (add_le_add le_rfl ?_) (add_le_add le_rfl ?_)) ?_
        · have h1 : ∫⁻ y in unitQ, ‖v.grad y - I‖ₑ ^ p ≤ ENNReal.ofReal t ^ p := by
            rw [← eLpNorm_ofReal_rpow hp1]
            exact ENNReal.rpow_le_rpow k2 hp0.le
          calc _ ≤ ENNReal.ofReal C * ENNReal.ofReal t ^ p := by gcongr
            _ = ENNReal.ofReal (C * t ^ p) := by
                rw [ENNReal.ofReal_rpow_of_nonneg ht0.le hp0.le, ENNReal.ofReal_mul hC0]
            _ ≤ _ := ENNReal.ofReal_le_ofReal ht1.1
        · calc _ ≤ ENNReal.ofReal C' * ENNReal.ofReal (t' ^ (sc : ℝ)) := by gcongr
            _ = ENNReal.ofReal (C' * t' ^ (sc : ℝ)) := (ENNReal.ofReal_mul hC0').symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal ht1'
        · rw [lintegral_comp_scale x₀ hρ fun z => ‖b z - b x₀‖ₑ,
            ENNReal.ofReal_inv_of_pos (by positivity)]
          rw [hvolb] at hρ2
          calc _ ≤ ENNReal.ofReal d * (V⁻¹ * (ENNReal.ofReal (δ / (5 * d)) * V)) := by gcongr
            _ = (V⁻¹ * V) * (ENNReal.ofReal d * ENNReal.ofReal (δ / (5 * d))) := by ring
            _ = ENNReal.ofReal (d * (δ / (5 * d))) := by
                rw [ENNReal.inv_mul_cancel hV0 hVt, one_mul, ENNReal.ofReal_mul hd0.le]
            _ = _ := by congr 1; field_simp
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end DetCofPos.Paper
