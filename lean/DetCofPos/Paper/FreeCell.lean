import DetCofPos.RT.Theorem

/-!
# The statements of Sections 5 and 6 of the article

* `lebesgueSet`, `blow` : `lem:blow`.
* `dist_lower`, `dist_upper` : `prop:dist`.
* `exists_repr`, `exists_data` : `prop:data`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

open DetCofPos

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} {F : M3} {Ω : Set (Sp 3)}

/-- The set `ℒ_φ` of the article, for `φ = u`: the points `x ∈ Ω` where the averages of
`|∇u - ∇u (x)|^p` on the cubes `K_r (x)` tend to zero. The norm is the Frobenius norm. -/
def lebesgueSet (p : ℝ) (u : W1p 3 3 (ENNReal.ofReal p) Ω) : Set (Sp 3) :=
  {x | x ∈ Ω ∧ Tendsto (fun r : ℝ => (volume (ball x r))⁻¹ *
    ∫⁻ z in ball x r, ENNReal.ofReal (frob (gradM u z - gradM u x) ^ p)) (𝓝[>] 0) (𝓝 0)}

/-- **`lem:blow`.** -/
theorem blow (hp : 3 < p) (hW : Bounds p sc q W) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : W1p 3 3 (ENNReal.ofReal p) Ω} {v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}
    (hv : WeakW1pTendsto (ENNReal.ofReal p) Ω v u) {x : Sp 3} (hx : x ∈ lebesgueSet p u)
    (hdet : 0 < (gradM u x).det) {t : ℝ≥0∞} (ht : t < relB p W (gradM u x)) :
    ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ → closure (ball x r) ⊆ Ω ∧ ∃ j₀, ∀ j ≥ j₀,
      t ≤ (volume (ball x r))⁻¹ * ∫⁻ z in ball x r, W (gradM (v j) z) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have key := eventually_le_of_point hp1 hW hΩ hb hv hx.1 (fun ε hε => ?_) hdet ht
  · obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ x hx.1
    obtain ⟨r₁, hr₁, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 key
    refine ⟨min r₁ R, lt_min hr₁ hR, fun r hr hr' => ⟨?_, ?_⟩⟩
    · exact (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball (hr'.trans_le (min_le_right _ _)))).trans hball
    · obtain ⟨j₀, hj⟩ := eventually_atTop.1 (h1 ⟨hr, hr'.trans_le (min_le_left _ _)⟩)
      refine ⟨j₀, fun j hjj => ?_⟩
      have hV0 : volume (ball x r) ≠ 0 := (measure_ball_pos _ _ hr).ne'
      have hVt : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
      calc t = (volume (ball x r))⁻¹ * (t * volume (ball x r)) := by
            rw [mul_comm t, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
        _ ≤ _ := by gcongr; exact hj j hjj
  · set κ : ℝ≥0∞ := (ε : ℝ≥0∞) ^ p / ENNReal.ofReal (9 ^ p) with hκ
    have h9 : ENNReal.ofReal (9 ^ p) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hκ0 : 0 < κ := ENNReal.div_pos
      (ENNReal.rpow_pos (ENNReal.coe_pos.2 hε) ENNReal.coe_ne_top).ne' ENNReal.ofReal_ne_top
    filter_upwards [hx.2.eventually (gt_mem_nhds hκ0), self_mem_nhdsWithin] with r hr hr0
    have hr0' : (0 : ℝ) < r := hr0
    have hV0 : volume (ball x r) ≠ 0 := (measure_ball_pos _ _ hr0').ne'
    have hVt : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have hvol : volume (closedBall x r) = volume (ball x r) :=
      Measure.addHaar_closedBall_eq_addHaar_ball volume _ _
    have hae : volume.restrict (closedBall x r) = volume.restrict (ball x r) :=
      Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge ball_subset_closedBall hvol.le
        measurableSet_ball.nullMeasurableSet (hvol ▸ hVt)).symm
    rw [hae, hvol, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_le_rpow_iff hp0,
      eLpNorm_ofReal_rpow hp1, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    set I := ∫⁻ z in ball x r, ENNReal.ofReal (frob (gradM u z - gradM u x) ^ p) with hI
    have h1 : I ≤ κ * volume (ball x r) := by
      calc I = ((volume (ball x r))⁻¹ * I) * volume (ball x r) := by
            rw [mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hV0 hVt, one_mul]
        _ ≤ _ := by gcongr
    calc ∫⁻ y in ball x r, ‖u.grad y - u.grad x‖ₑ ^ p
        ≤ ∫⁻ y in ball x r, ENNReal.ofReal (9 ^ p) *
            ENNReal.ofReal (frob (gradM u y - gradM u x) ^ p) := by
          refine lintegral_mono fun y => ?_
          have h2 : gradM u y - gradM u x = mt (u.grad y - u.grad x) := by
            ext i k; simp [gradM, mt, LinearMap.toMatrix'_apply]
          rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
            ← Real.mul_rpow (by norm_num) (frob_nonneg _)]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (norm_nonneg _) (norm_le_frob _) hp0.le)
      _ = ENNReal.ofReal (9 ^ p) * I := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (9 ^ p) * (κ * volume (ball x r)) := by gcongr
      _ = _ := by rw [← mul_assoc, hκ, ENNReal.mul_div_cancel h9 ENNReal.ofReal_ne_top]

/-- The free cell value is finite. -/
theorem relB_ne_top {CF : ℝ≥0} (hbd : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧
    1 + W (F * G) ≤ CF * (1 + H p sc q G)) : relB p W F ≠ ⊤ := by
  have h1 : relB p W F ≤ W F := by
    refine (iInf₂_le (fun _ => idW (ENNReal.ofReal p))
      ⟨fun _ _ _ _ => tendsto_const_nhds, fun _ _ _ _ => tendsto_const_nhds⟩).trans ?_
    simp only [energyAt, gradM_idW, mul_one, liminf_const]
    rw [setLIntegral_const, volume_unitQ, mul_one]
  have h2 : W F ≤ CF * (1 + H p sc q 1) := by
    have := (hbd 1).2
    rw [mul_one] at this
    exact le_add_self.trans this
  refine ((h1.trans h2).trans_lt ?_).ne
  rw [H_of_pos (by rw [Matrix.det_one]; exact one_pos)]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩)

/-- **`prop:dist`, (i).** -/
theorem dist_lower (hp : 3 < p) {CF : ℝ≥0} (hWm : Measurable[borel M3] W) (hCF : 1 ≤ CF)
    (hbd : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G))
    {v : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ} (hv : TendsToId v)
    {U : Set (Sp 3)} (hU : IsOpen U) (hUQ : U ⊆ unitQ) :
    relB p W F * volume U ≤ liminf (fun j => ∫⁻ x in U, W (F * gradM (v j) x)) atTop := by
  have hp1 : 1 < p := by linarith
  have hvU : volume U ≠ ⊤ := ((measure_mono hUQ).trans_lt isBounded_unitQ.measure_lt_top).ne
  rw [← setLIntegral_const]
  refine lintegral_le_liminf_of_local hU hvU aemeasurable_const ?_
  have h1 := ae_eventually_le hp1 (bounds_comp hWm hCF hbd) isOpen_unitQ isBounded_unitQ
    (φ := idW (ENNReal.ofReal p)) hv
  filter_upwards [ae_mono (Measure.restrict_mono hUQ le_rfl) h1] with x hx t ht
  rw [gradM_idW, relB_comp] at hx
  exact hx (by rw [Matrix.det_one]; exact one_pos) t ht

/-- **`prop:dist`, (ii).** -/
theorem dist_upper (hp : 3 < p) {CF : ℝ≥0} (hWm : Measurable[borel M3] W) (hCF : 1 ≤ CF)
    (hbd : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G))
    {v : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ} (hv : TendsToId v) {η : ℝ} (hη : 0 < η)
    (hE : ∀ j, energyAt W F (v j) ≤ relB p W F + ENNReal.ofReal η)
    {V : Set (Sp 3)} (hVQ : V ⊆ unitQ) :
    ∃ j₀, ∀ j ≥ j₀, ∫⁻ x in V, W (F * gradM (v j) x) ≤
      relB p W F * volume (closure V) + 2 * ENNReal.ofReal η :=
  eventually_atTop.1 (eventually_energy_le (by linarith) (bounds_comp hWm hCF hbd) hv
    (relB_ne_top hbd) (ENNReal.ofReal_pos.2 hη).ne' ENNReal.ofReal_ne_top hE hVQ)

theorem cub_subset_unitQ : cub ⊆ unitQ := by
  rw [unitQ_eq_ball]; exact ball_subset_ball (by norm_num)

/-- A map of `W^{1,p}(Q)` has a representative which is continuous on `Q`, for `p > 3`. The
continuous representatives on the cubes `K_{r n} (c_Q)` are glued. -/
theorem exists_repr (hp : 3 < p) (u : W1p 3 3 (ENNReal.ofReal p) unitQ) :
    ∃ g : Sp 3 → Tgt 3, ContinuousOn g unitQ ∧ ∀ᵐ x, x ∈ unitQ → g x = u.toFun x := by
  classical
  set r : ℕ → ℝ := fun n => 1 / 2 - 1 / ((n : ℝ) + 3) with hr
  have hr1 : ∀ n, r n < 1 / 2 := fun n => by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    simp only [hr]; linarith
  have hmono : Monotone r := fun n m h => by
    have h1 : (n : ℝ) ≤ m := by exact_mod_cast h
    have : 1 / ((m : ℝ) + 3) ≤ 1 / ((n : ℝ) + 3) := by gcongr
    simp only [hr]; linarith
  have hK : ∀ n, closedBall cQ (r n) ⊆ unitQ := fun n => by
    rw [unitQ_eq_ball]; exact closedBall_subset_ball (hr1 n)
  have hex : ∀ x ∈ unitQ, ∃ n, x ∈ ball cQ (r n) := fun x hx => by
    rw [unitQ_eq_ball, mem_ball] at hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
    refine ⟨n, ?_⟩
    have : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) := by gcongr; norm_num
    rw [mem_ball]; simp only [hr]; linarith
  have hw : ∀ n, ∃ w : Sp 3 → Tgt 3, Continuous w ∧
      ∀ᵐ x ∂volume.restrict (closedBall cQ (r n)), w x = u.toFun x := fun n =>
    exists_continuous_ae_eq (by exact_mod_cast hp) isOpen_unitQ
      (fun K hK _ => u.memLp.mono_measure (Measure.restrict_mono hK le_rfl))
      (fun K hK _ => u.memLp_grad.mono_measure (Measure.restrict_mono hK le_rfl)) u.weak
      (isCompact_closedBall _ _) (hK n)
  choose w hwc hwu using hw
  -- two representatives agree on the smaller cube
  have heq : ∀ n m, n ≤ m → EqOn (w n) (w m) (ball cQ (r n)) := fun n m h => by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball (hwc n).continuousOn
      (hwc m).continuousOn
    have h1 := ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall (x := cQ)) (hwu n)
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (x := cQ) (hmono h))) (hwu m)
    filter_upwards [h1, h2] with x h3 h4 using h3.trans h4.symm
  set g : Sp 3 → Tgt 3 := fun x => if h : ∃ n, x ∈ ball cQ (r n) then w (Nat.find h) x else 0
    with hg
  have hgw : ∀ n, EqOn g (w n) (ball cQ (r n)) := fun n x hx => by
    have h : ∃ n, x ∈ ball cQ (r n) := ⟨n, hx⟩
    simp only [hg, dif_pos h]
    exact heq _ _ (Nat.find_min' h hx) (Nat.find_spec h)
  refine ⟨g, fun x hx => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hex x hx
    exact ((hwc n).continuousAt.congr
      ((hgw n).symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hn))).continuousWithinAt
  · have h : ∀ᵐ x, ∀ n, x ∈ closedBall cQ (r n) → w n x = u.toFun x :=
      ae_all_iff.2 fun n => (ae_restrict_iff' measurableSet_closedBall).1 (hwu n)
    filter_upwards [h] with x hx hxQ
    obtain ⟨n, hn⟩ := hex x hxQ
    exact (hgw n hn).trans (hx n (ball_subset_closedBall hn))

/-- **`prop:data`.** The cube `Q'` is `cub`. The map `v` is continuous on `Q`. -/
theorem exists_data (hp : 3 < p) {CF : ℝ≥0} (hWm : Measurable[borel M3] W) (hCF : 1 ≤ CF)
    (hbd : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G))
    {V : Set (Sp 3)} (hVQ : V ⊆ unitQ) {ε ρ η : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 100)
    (hη : 0 < η) (hη' : η ≤ 32 * ρ ^ 3) :
    ∃ v : W1p 3 3 (ENNReal.ofReal p) unitQ, ContinuousOn v.toFun unitQ ∧
      (∀ x ∈ cub, ‖v.toFun x - x‖ ≤ ε) ∧
      (∀ᵐ x ∂volume.restrict unitQ, 0 < (gradM v x).det) ∧
      ∫⁻ x in V, W (F * gradM v x) ≤ relB p W F * volume (closure V) + 2 * ENNReal.ofReal η ∧
      ∀ y, ball y ρ ⊆ cub → ∫⁻ x in ball y ρ, H p sc q (gradM v x) ≤
        64 * CF * (2 + relB p W F) * ENNReal.ofReal (ρ ^ 3) := by
  have hp1 : 1 < p := by linarith
  have hbt := relB_ne_top hbd
  have hη0 : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.2 hη).ne'
  obtain ⟨u, hu, hE⟩ := exists_sequence hbt hη0
  have hηρ : 2 * ENNReal.ofReal η ≤ ENNReal.ofReal (64 * ρ ^ 3) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨w, hwu, hw⟩ := exists_udata_ae hp hWm hCF hbd hu hbt hη0 ENNReal.ofReal_ne_top hE hε hρ
    hρ' hηρ
  obtain ⟨j, hj, hjV⟩ := (hw.and (eventually_energy_le hp1 (bounds_comp hWm hCF hbd) hu hbt hη0
    ENNReal.ofReal_ne_top hE hVQ)).exists
  classical
  -- the continuous representative on `Q`
  obtain ⟨g, hg, hgu⟩ := exists_repr hp (u j)
  set f : Sp 3 → Tgt 3 := fun x => if x ∈ unitQ then g x else (u j).toFun x with hf
  have hfg : EqOn f g unitQ := fun x hx => by simp only [hf, if_pos hx]
  have hfu : ∀ᵐ x, f x = (u j).toFun x := by
    filter_upwards [hgu] with x hx
    by_cases h : x ∈ unitQ
    · simp only [hf, if_pos h, hx h]
    · simp only [hf, if_neg h]
  have hfc : ContinuousOn f unitQ := hg.congr hfg
  have hfw : ∀ x ∈ cub, f x = w j x := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball (hfc.mono cub_subset_unitQ)
      hj.wloc.cont
    refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [hfu, hwu j] with x h1 h2 hx using h1.trans (h2 hx).symm
  have hH : ∫⁻ x in unitQ, H p sc q (gradM (u j) x) < ⊤ := by
    refine (setLIntegral_H_le hbd _ _).trans_lt ?_
    rw [volume_unitQ]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩)
    exact (hE j).trans_lt (ENNReal.add_lt_top.2 ⟨hbt.lt_top, ENNReal.ofReal_lt_top⟩)
  refine ⟨⟨f, (u j).grad, (u j).memLp.ae_eq (ae_restrict_of_ae (hfu.mono fun x hx => hx.symm)),
    (u j).memLp_grad, (u j).weak.congr_ae ?_⟩, ?_, fun x hx => ?_, ?_, hjV, hj.energy⟩
  · filter_upwards [hfu] with x hx _ using hx.symm
  · exact hfc
  · change ‖f x - x‖ ≤ ε
    rw [hfw x hx]; exact hj.near x hx
  · filter_upwards [ae_lt_top' ((measurable_H_mt p sc q).comp_aemeasurable
      (u j).memLp_grad.1.aemeasurable) hH.ne] with x hx
    by_contra hd
    have h2 : H p sc q (mt ((u j).grad x)) = ⊤ := H_of_nonpos hd
    exact lt_irrefl _ (h2 ▸ hx)

end DetCofPos.Paper
