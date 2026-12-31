import DetCofPos.Paper.Exhaust
import DetCofPos.Paper.Usc

/-!
# Filling the solid torus

`exists_fill` gives a map `θ`, zero outside the solid torus and bounded by one, such that the energy
of `F (I + Dθ)` on the solid torus is almost `Z_p W (F) |tors|`. The solid torus is filled, up to a
small measure, by finitely many small cubes, each with a rescaled copy of an almost optimal map.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞}

/-- The change of variables for `unscale`. -/
theorem lintegral_comp_unscale (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) {A : Set (Sp 3)}
    (hA : MeasurableSet A) (f : Sp 3 → ℝ≥0∞) :
    ∫⁻ z in unscale x₀ s ⁻¹' A, f (unscale x₀ s z) = ENNReal.ofReal (s ^ 3) * ∫⁻ y in A, f y := by
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  set x₁ := cQ + s⁻¹ • (cQ - x₀) with hx₁
  have e : unscale x₀ s = scaleH x₁ hs' := funext (unscale_eq x₀ s)
  have hm : Measurable (unscale x₀ s) := by rw [e]; exact (scaleH x₁ hs').continuous.measurable
  have h1 := (scaleH x₁ hs').measurableEmbedding.lintegral_map (μ := volume) (A.indicator f)
  have h2 : Measure.map (scaleH x₁ hs') volume = ENNReal.ofReal (s⁻¹ ^ 3)⁻¹ • volume :=
    map_scale x₁ hs'
  rw [h2, lintegral_smul_measure, lintegral_indicator hA, ← e, smul_eq_mul, inv_pow, inv_inv] at h1
  rw [h1, ← lintegral_indicator (hm hA)]
  rfl

theorem volume_unscale (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) {A : Set (Sp 3)} (hA : MeasurableSet A) :
    volume (unscale x₀ s ⁻¹' A) = ENNReal.ofReal (s ^ 3) * volume A := by
  have h := lintegral_comp_unscale x₀ hs hA fun _ => 1
  rwa [setLIntegral_const, setLIntegral_const, one_mul, one_mul] at h

theorem unscale_preimage_unitQ (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) :
    unscale x₀ s ⁻¹' unitQ = ball x₀ (s / 2) := by
  ext z
  rw [unitQ_eq_ball, mem_preimage, mem_ball_iff_norm, mem_ball_iff_norm, unscale,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs),
    inv_mul_lt_iff₀ hs]
  constructor <;> intro h <;> linarith

theorem volume_ball_three' (x : Sp 3) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal ((2 * r) ^ 3) := by
  rw [Real.volume_pi_ball _ hr]; simp only [Fintype.card_fin]

theorem volume_closedBall_eq (x : Sp 3) (r : ℝ) : volume (closedBall x r) = volume (ball x r) :=
  Measure.addHaar_closedBall_eq_addHaar_ball volume x r

/-- **Filling the solid torus** (`eq:filltorus`). -/
theorem exists_fill (hp : 3 < p) (hW : Bounds p sc q W) {F : M3} (hF : 0 < F.det) {E : ℝ≥0∞}
    (hE : cellZ p W F < E) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ ϑ D, ZeroMap p tors ϑ D ∧ (∀ x, ‖ϑ x‖ ≤ 1) ∧
      ∫⁻ y in tors, W (F * (1 + mt (D y))) ≤ E * volume tors + ε := by
  have hp1 : 1 < p := by linarith
  have hQo := isOpen_unitQ
  obtain ⟨Z, hZ⟩ := iInf_lt_iff.1 hE
  obtain ⟨hZ0, hZE⟩ := iInf_lt_iff.1 hZ
  obtain ⟨ζ, hζ, -⟩ := exists_zeroMap hp hQo.measurableSet hZ0
  set g := unitQ.indicator Z.grad with hg
  obtain ⟨M, hM0, hM⟩ := hζ.exists_bound isBounded_unitQ
  have hen : ∫⁻ y in unitQ, W (F * (1 + mt (g y))) ≤ E := by
    refine le_trans (le_of_eq ?_) hZE.le
    refine setLIntegral_congr_fun hQo.measurableSet fun y hy => ?_
    simp only [hg, indicator_of_mem hy, gradM_eq_mt]
  have hloc : ∀ x : Sp 3, x ∈ tors → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ S ⊆ closedBall x ρ,
      (1 / 8 : ℝ≥0∞) * volume (closedBall x ρ) ≤ volume S ∧
        Filled p (fun _ A => W (F * (1 + mt A))) (fun _ => E) 1 S := by
    intro x _
    have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ρ * M < 1 := by
      have : Tendsto (fun ρ : ℝ => ρ * M) (𝓝 0) (𝓝 (0 * M)) := tendsto_id.mul_const M
      rw [zero_mul] at this
      exact this.eventually_lt_const one_pos
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with ρ hρ1 hρ0
    have hρ0 : 0 < ρ := hρ0
    have hv : volume (closedBall x (ρ / 2)) = ENNReal.ofReal (ρ ^ 3) := by
      rw [volume_closedBall_eq, volume_ball_three' _ (half_pos hρ0)]; congr 2; ring
    refine ⟨closedBall x (ρ / 2), closedBall_subset_closedBall (by linarith), ?_,
      isCompact_closedBall _ _, _, _, (hζ.scaled hp1 x hρ0).mono ?_, fun z => ?_, ?_⟩
    · rw [hv, volume_closedBall_eq, volume_ball_three' _ hρ0, mul_pow, ENNReal.ofReal_mul
        (by positivity), ← mul_assoc]
      refine le_of_eq ?_
      have : (1 / 8 : ℝ≥0∞) * ENNReal.ofReal (2 ^ 3) = 1 := by
        rw [show (2 : ℝ) ^ 3 = 8 by norm_num, ENNReal.ofReal_ofNat, one_div,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      rw [this, one_mul]
    · rw [unscale_preimage_unitQ x hρ0]; exact ball_subset_closedBall
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      exact (mul_le_mul_of_nonneg_left (hM _) hρ0.le).trans hρ1.le
    · have hae : volume.restrict (closedBall x (ρ / 2)) = volume.restrict (ball x (ρ / 2)) :=
        Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
          (volume_closedBall_eq _ _).le measurableSet_ball.nullMeasurableSet
          measure_closedBall_lt_top.ne).symm
      rw [hae, ← unscale_preimage_unitQ x hρ0,
        lintegral_comp_unscale x hρ0 hQo.measurableSet fun y => W (F * (1 + mt (g y))),
        setLIntegral_const, volume_unscale x hρ0 hQo.measurableSet, volume_unitQ, mul_one, mul_comm]
      gcongr
  have hWF := hW.lt_top hF
  have hWF1 : W F + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hWF.ne, ENNReal.one_ne_top⟩
  obtain ⟨K, hKT, ⟨hKc, ϑ, D, h1, h2, h3⟩, h4⟩ := exists_filled hp1 isOpen_tors
    volume_tors_lt.ne zero_le_one (by norm_num : (1 / 8 : ℝ≥0∞) ≠ 0)
    (Eventually.of_forall hloc) (ENNReal.div_pos hε.ne' hWF1)
  refine ⟨ϑ, D, h1.mono hKT, h2, ?_⟩
  rw [← union_sdiff_cancel hKT, lintegral_union (isOpen_tors.measurableSet.diff hKc.measurableSet)
    disjoint_sdiff_right, union_sdiff_cancel hKT]
  refine add_le_add (h3.trans ?_) ?_
  · rw [setLIntegral_const]; gcongr
  · have e : ∫⁻ y in tors \ K, W (F * (1 + mt (D y))) = ∫⁻ _ in tors \ K, W F := by
      refine setLIntegral_congr_fun (isOpen_tors.measurableSet.diff hKc.measurableSet)
        fun y hy => ?_
      simp only [h1.gzero y hy.2, mt_zero', add_zero, mul_one]
    rw [e, setLIntegral_const]
    calc _ ≤ (W F + 1) * (ε / (W F + 1)) := by gcongr; exact le_self_add
      _ ≤ ε := ENNReal.mul_div_le

/-- The level sets of the depth are null sets. -/
theorem volume_dep_eq (c : ℝ) : volume {x : Sp 3 | dep x = c} = 0 := by
  have h1 : volume {u : Sp 3 | u 2 = c} = 0 := by
    rw [volume_pi]; exact Measure.pi_hyperplane _ _ _
  have h2 : {x : Sp 3 | dep x = c} ⊆ psi '' {u : Sp 3 | u 2 = c} := fun x hx =>
    ⟨tht x, by change tht x 2 = c; rw [tht_two]; exact hx, psi_tht x⟩
  refine measure_mono_null h2 ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (contDiff_psi.differentiable (by simp)).differentiableOn h1

end DetCofPos.Paper
