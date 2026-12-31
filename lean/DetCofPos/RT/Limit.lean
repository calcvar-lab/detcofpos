import DetCofPos.RT.Uniform

/-!
# The energy of the sequence on open sets and on small balls

Let `u_j ⇀ id` in `W^{1,p}` of the cube with `∫_Q W (F Du_j) ≤ b + η`, where `b = B W (F)`.

* `eventually_energy_le`: for `j` large, the energy on an open set `V` is at most
  `b |closure V| + 2 η`.
* `exists_udata`: for `j` large, `u_j` satisfies the conditions `UData` at a given scale `ρ`, with
  the constant `64 CF (2 + b)`. This constant does not depend on `ρ`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} {F : M3}

/-- The function `G ↦ W (F G)` satisfies the two-sided bound. -/
theorem bounds_comp {CF : ℝ≥0} (hW : Measurable[borel M3] W) (hCF : 1 ≤ CF)
    (h : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G)) :
    Bounds p sc q fun G => W (F * G) := by
  have hC0 : CF ≠ 0 := (lt_of_lt_of_le one_pos hCF).ne'
  refine ⟨?_, CF⁻¹, CF, by positivity, fun G => ⟨?_, (h G).2⟩⟩
  · let _ : MeasurableSpace M3 := borel M3
    have : BorelSpace M3 := ⟨rfl⟩
    have h1 : Continuous fun G : M3 => F * G := continuous_const.matrix_mul continuous_id
    exact hW.comp h1.measurable
  · rw [ENNReal.coe_inv hC0, ENNReal.inv_mul_le_iff (by exact_mod_cast hC0) ENNReal.coe_ne_top]
    exact (h G).1

theorem relB_comp (p : ℝ) (W : M3 → ℝ≥0∞) (F : M3) :
    relB p (fun G => W (F * G)) 1 = relB p W F := by
  simp only [relB, energyAt, one_mul]

/-- **The energy on an open set.** -/
theorem eventually_energy_le (hp : 1 < p) (hW : Bounds p sc q fun G => W (F * G))
    {u : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ} (hu : TendsToId u) (hbt : relB p W F ≠ ⊤)
    {η : ℝ≥0∞} (hη : η ≠ 0) (hηt : η ≠ ⊤) (hE : ∀ j, energyAt W F (u j) ≤ relB p W F + η)
    {V : Set (Sp 3)} (hVQ : V ⊆ unitQ) :
    ∀ᶠ j in atTop, ∫⁻ x in V, W (F * gradM (u j) x) ≤
      relB p W F * volume (closure V) + 2 * η := by
  set b := relB p W F with hb
  set V' := unitQ \ closure V with hV'
  have hVo : IsOpen V' := isOpen_unitQ.sdiff isClosed_closure
  have hVQ' : V' ⊆ unitQ := sdiff_subset
  have hv : volume V' ≠ ⊤ := ((measure_mono hVQ').trans_lt isBounded_unitQ.measure_lt_top).ne
  have low : ∫⁻ _ in V', b ≤ liminf (fun j => ∫⁻ x in V', W (F * gradM (u j) x)) atTop := by
    refine lintegral_le_liminf_of_local hVo hv aemeasurable_const ?_
    have h1 := ae_eventually_le hp hW isOpen_unitQ isBounded_unitQ
      (φ := idW (ENNReal.ofReal p)) hu
    have h2 := ae_mono (Measure.restrict_mono hVQ' le_rfl) h1
    filter_upwards [h2] with x hx t ht
    rw [gradM_idW, relB_comp] at hx
    exact hx (by rw [Matrix.det_one]; exact one_pos) t ht
  rw [setLIntegral_const] at low
  have low2 : ∀ᶠ j in atTop, b * volume V' ≤ (∫⁻ x in V', W (F * gradM (u j) x)) + η := by
    by_cases h0 : b * volume V' = 0
    · exact Eventually.of_forall fun j => by rw [h0]; exact zero_le
    · have h1 : b * volume V' - η < b * volume V' :=
        ENNReal.sub_lt_self (ENNReal.mul_ne_top hbt hv) h0 hη
      filter_upwards [eventually_lt_of_lt_liminf (h1.trans_le low)] with j hj
      exact tsub_le_iff_right.1 hj.le
  filter_upwards [low2] with j hj
  have hdis : Disjoint V V' := disjoint_left.2 fun x hx hx' => hx'.2 (subset_closure hx)
  have h1 : (∫⁻ x in V, W (F * gradM (u j) x)) + ∫⁻ x in V', W (F * gradM (u j) x) ≤ b + η := by
    rw [← lintegral_union hVo.measurableSet hdis]
    exact (lintegral_mono_set (union_subset hVQ hVQ')).trans (hE j)
  have h2 : b ≤ b * volume V' + b * volume (closure V) := by
    calc b = b * volume unitQ := by rw [volume_unitQ, mul_one]
      _ ≤ b * (volume V' + volume (closure V)) := by
          gcongr
          refine (measure_mono fun x hx => ?_).trans (measure_union_le _ _)
          by_cases h : x ∈ closure V
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩
      _ = _ := mul_add _ _ _
  have h3 : ∫⁻ x in V', W (F * gradM (u j) x) ≠ ⊤ :=
    ((le_add_self.trans h1).trans_lt (ENNReal.add_lt_top.2 ⟨hbt.lt_top, hηt.lt_top⟩)).ne
  refine ENNReal.le_of_add_le_add_right h3 (h1.trans ?_)
  calc b + η ≤ b * volume V' + b * volume (closure V) + η := by gcongr
    _ ≤ (∫⁻ x in V', W (F * gradM (u j) x)) + η + b * volume (closure V) + η := by gcongr
    _ = _ := by ring

/-- The energy density bounds the energy of `W`. -/
theorem setLIntegral_H_le {CF : ℝ≥0}
    (h : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G))
    (k : Sp 3 → M3) (V : Set (Sp 3)) :
    ∫⁻ x in V, H p sc q (k x) ≤ CF * (volume V + ∫⁻ x in V, W (F * k x)) := by
  calc _ ≤ ∫⁻ x in V, CF * (1 + W (F * k x)) :=
        lintegral_mono fun x => le_add_self.trans (h (k x)).1
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
          setLIntegral_const, one_mul]

theorem setLIntegral_W_le {CF : ℝ≥0}
    (h : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G))
    (k : Sp 3 → M3) (V : Set (Sp 3)) :
    ∫⁻ x in V, W (F * k x) ≤ CF * (volume V + ∫⁻ x in V, H p sc q (k x)) := by
  calc _ ≤ ∫⁻ x in V, CF * (1 + H p sc q (k x)) :=
        lintegral_mono fun x => le_add_self.trans (h (k x)).2
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
          setLIntegral_const, one_mul]

/-- **The conditions on the maps of the sequence**, at a given scale. The maps `w j` are the
continuous representatives of the `u j`. -/
theorem exists_udata_ae (hp : 3 < p) {CF : ℝ≥0} (hWm : Measurable[borel M3] W) (hCF : 1 ≤ CF)
    (hbd : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G))
    {u : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ} (hu : TendsToId u) (hbt : relB p W F ≠ ⊤)
    {η : ℝ≥0∞} (hη : η ≠ 0) (hηt : η ≠ ⊤) (hE : ∀ j, energyAt W F (u j) ≤ relB p W F + η)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 100)
    (hηρ : 2 * η ≤ ENNReal.ofReal (64 * ρ ^ 3)) :
    ∃ w : ℕ → Sp 3 → Sp 3, (∀ j, ∀ᵐ x, x ∈ cub → w j x = (u j).toFun x) ∧ ∀ᶠ j in atTop,
      UData p sc q ε ρ (64 * CF * (2 + relB p W F)) (w j) (u j).grad := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set b := relB p W F with hb
  have hEt : b + η < ⊤ := ENNReal.add_lt_top.2 ⟨hbt.lt_top, hηt.lt_top⟩
  have hH : ∀ j, ∫⁻ x in unitQ, H p sc q (gradM (u j) x) ≤ CF * (1 + (b + η)) := fun j => by
    refine (setLIntegral_H_le hbd _ _).trans ?_
    rw [volume_unitQ]
    gcongr
    exact hE j
  have hHt : (CF : ℝ≥0∞) * (1 + (b + η)) < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hEt⟩)
  -- the bound on the gradients
  set A : ℝ≥0∞ := (ENNReal.ofReal (9 ^ p) * (CF * (1 + (b + η)))) ^ (1 / p) with hA
  have hAt : A ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHt.ne)
  have hgA : ∀ j, eLpNorm (u j).grad (ENNReal.ofReal p) (volume.restrict unitQ) ≤ A := by
    intro j
    rw [← ENNReal.rpow_le_rpow_iff hp0, eLpNorm_ofReal_rpow hp1, hA, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    calc _ ≤ ∫⁻ x in unitQ, ENNReal.ofReal (9 ^ p) * H p sc q (gradM (u j) x) :=
          lintegral_mono fun x => enorm_rpow_le_H_mt hp0 _
      _ = ENNReal.ofReal (9 ^ p) * ∫⁻ x in unitQ, H p sc q (gradM (u j) x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact hH j
  obtain ⟨w, hw, hwu, hunif⟩ := exists_uniform_ae hp hu hAt hgA
  refine ⟨w, hwu, ?_⟩
  have hcQ : cub ⊆ unitQ := by rw [unitQ_eq_ball]; exact ball_subset_ball (by norm_num)
  -- the covering
  obtain ⟨S, hSs, hSf, hSc⟩ := (isCompact_closedBall cQ (19 / 40)).finite_cover_balls hρ
  have hVQ : ∀ y ∈ S, ball y (2 * ρ) ⊆ unitQ := fun y hy => by
    rw [unitQ_eq_ball]
    refine ball_subset_ball' ?_
    have := mem_closedBall.1 (hSs hy)
    linarith
  have hcov : ∀ᶠ j in atTop, ∀ y ∈ S, ∫⁻ x in ball y (2 * ρ), W (F * gradM (u j) x) ≤
      b * volume (closure (ball y (2 * ρ))) + 2 * η :=
    (hSf.eventually_all).2 fun y hy => eventually_energy_le hp1 (bounds_comp hWm hCF hbd) hu hbt
      hη hηt hE (hVQ y hy)
  filter_upwards [hcov, hunif ε hε] with j hj hj'
  refine ⟨hw j, hj', ?_, fun y hy => ?_⟩
  · have h1 : ∀ᵐ x ∂volume.restrict unitQ, H p sc q (gradM (u j) x) < ⊤ :=
      ae_lt_top' ((measurable_H_mt p sc q).comp_aemeasurable (u j).memLp_grad.1.aemeasurable)
        ((hH j).trans_lt hHt).ne
    rw [ae_restrict_iff' isOpen_unitQ.measurableSet] at h1
    filter_upwards [h1] with x hx hxc
    by_contra hd
    have h2 := hx (hcQ hxc)
    rw [H_of_nonpos (by rw [gradM_eq_mt, det_mt]; exact hd)] at h2
    exact lt_irrefl _ h2
  · have hyc : y ∈ closedBall cQ (19 / 40) := ball_subset_closedBall (hy (mem_ball_self hρ))
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hSc hyc)
    have hsub : ball y ρ ⊆ ball z (2 * ρ) := ball_subset_ball' (by
      have := mem_ball.1 hyz; linarith)
    have hvol : volume (closure (ball z (2 * ρ))) ≤ ENNReal.ofReal (64 * ρ ^ 3) := by
      refine (measure_mono closure_ball_subset_closedBall).trans (le_of_eq ?_)
      rw [Real.volume_pi_closedBall _ (by positivity)]
      congr 1
      simp only [Fintype.card_fin]; ring
    have hvol' : volume (ball z (2 * ρ)) ≤ ENNReal.ofReal (64 * ρ ^ 3) :=
      (measure_mono subset_closure).trans hvol
    calc ∫⁻ x in ball y ρ, H p sc q (mt ((u j).grad x))
        ≤ ∫⁻ x in ball z (2 * ρ), H p sc q (gradM (u j) x) := lintegral_mono_set hsub
      _ ≤ CF * (volume (ball z (2 * ρ)) + ∫⁻ x in ball z (2 * ρ), W (F * gradM (u j) x)) :=
          setLIntegral_H_le hbd _ _
      _ ≤ CF * (ENNReal.ofReal (64 * ρ ^ 3) + (b * ENNReal.ofReal (64 * ρ ^ 3) +
            ENNReal.ofReal (64 * ρ ^ 3))) := by
          gcongr
          exact (hj z hz).trans (by gcongr)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          norm_num
          ring

/-- **The conditions on the maps of the sequence**, at a given scale. -/
theorem exists_udata (hp : 3 < p) {CF : ℝ≥0} (hWm : Measurable[borel M3] W) (hCF : 1 ≤ CF)
    (hbd : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G))
    {u : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ} (hu : TendsToId u) (hbt : relB p W F ≠ ⊤)
    {η : ℝ≥0∞} (hη : η ≠ 0) (hηt : η ≠ ⊤) (hE : ∀ j, energyAt W F (u j) ≤ relB p W F + η)
    {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 100)
    (hηρ : 2 * η ≤ ENNReal.ofReal (64 * ρ ^ 3)) :
    ∃ w : ℕ → Sp 3 → Sp 3, ∀ᶠ j in atTop,
      UData p sc q ε ρ (64 * CF * (2 + relB p W F)) (w j) (u j).grad := by
  obtain ⟨w, _, h⟩ := exists_udata_ae hp hWm hCF hbd hu hbt hη hηt hE hε hρ hρ' hηρ
  exact ⟨w, h⟩

end DetCofPos
