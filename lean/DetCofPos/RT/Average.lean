import DetCofPos.RT.Comp
import DetCofPos.CT.Energy

/-!
# An averaging lemma, and the pointwise bounds on `H` for the lifted maps

* `lintegral_le_of_balls`: if the integral of `f` on every ball `B (x, r (x))` centered in `S` is at
  most `M r (x)³`, then `∫_S f ≤ 64 M |S'|`, where `S'` contains the balls `B (x, r (x) / 4)`. This
  replaces the covering by small cubes in the note [RT].
* `det_ge_of_near_one`: `det T ≥ 1/48` if `‖T - 1‖ ≤ 1/2`.
* `H_comp_le`: the bound on `H (A L B)`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

theorem volume_ball_three (x : Sp 3) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal ((2 * r) ^ 3) := by
  rw [Real.volume_pi_ball x hr]; simp

/-- **Averaging.** -/
theorem lintegral_le_of_balls {S S' : Set (Sp 3)} (hS : MeasurableSet S)
    {r : Sp 3 → ℝ} (hr : Measurable r) (hr0 : ∀ x ∈ S, 0 < r x)
    (hcomp : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ < (r x + r y) / 4 → r x ≤ 2 * r y)
    (hSS' : ∀ x ∈ S, ball x (r x / 4) ⊆ S') {f : Sp 3 → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict S)) {M : ℝ≥0∞}
    (hM : ∀ x ∈ S, ∫⁻ y in S ∩ ball x (r x), f y ≤ M * ENNReal.ofReal (r x ^ 3)) :
    ∫⁻ x in S, f x ≤ 64 * M * volume S' := by
  set k : Sp 3 → Sp 3 → ℝ≥0∞ := fun x y =>
    {q : Sp 3 × Sp 3 | ‖q.1 - q.2‖ < r q.1 / 4}.indicator
      (fun q => f q.1 * ENNReal.ofReal ((r q.1 / 2) ^ 3)⁻¹) (x, y) with hk
  have hkm : AEMeasurable (uncurry k) ((volume.restrict S).prod (volume.restrict S')) := by
    refine AEMeasurable.indicator ?_ (measurableSet_lt (by fun_prop) (by fun_prop))
    exact (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (by fun_prop)
  have kpos : ∀ x y, ‖x - y‖ < r x / 4 → k x y = f x * ENNReal.ofReal ((r x / 2) ^ 3)⁻¹ :=
    fun x y h => indicator_of_mem
      (show (x, y) ∈ {q : Sp 3 × Sp 3 | ‖q.1 - q.2‖ < r q.1 / 4} from h) _
  have kzero : ∀ x y, ¬ ‖x - y‖ < r x / 4 → k x y = 0 :=
    fun x y h => indicator_of_notMem
      (show (x, y) ∉ {q : Sp 3 × Sp 3 | ‖q.1 - q.2‖ < r q.1 / 4} from h) _
  -- the average of the constant function
  have h1 : ∀ x ∈ S, f x ≤ ∫⁻ y in S', k x y := by
    intro x hx
    have hx0 := hr0 x hx
    have e : ∀ y, k x y = (ball x (r x / 4)).indicator
        (fun _ => f x * ENNReal.ofReal ((r x / 2) ^ 3)⁻¹) y := by
      intro y
      by_cases hy : ‖x - y‖ < r x / 4
      · rw [kpos x y hy, indicator_of_mem]
        rw [mem_ball, dist_comm, dist_eq_norm]; exact hy
      · rw [kzero x y hy, indicator_of_notMem]
        rw [mem_ball, dist_comm, dist_eq_norm]; exact hy
    simp_rw [e]
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
      Measure.restrict_apply measurableSet_ball, inter_eq_left.2 (hSS' x hx),
      volume_ball_three _ (by linarith), mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have : ((r x / 2) ^ 3)⁻¹ * (2 * (r x / 4)) ^ 3 = 1 := by field_simp; norm_num
    rw [this, ENNReal.ofReal_one, mul_one]
  -- the bound for the other order of integration
  have h2 : ∀ y, ∫⁻ x in S, k x y ≤ 64 * M := by
    intro y
    by_cases hne : ∃ x₀ ∈ S, ‖x₀ - y‖ < r x₀ / 4
    · obtain ⟨x₀, hx₀, hy₀⟩ := hne
      have hr₀ := hr0 x₀ hx₀
      have h3 : ∀ x ∈ S, k x y ≤ (ball x₀ (r x₀)).indicator
          (fun x => f x * ENNReal.ofReal ((r x₀ / 4) ^ 3)⁻¹) x := by
        intro x hx
        by_cases hxy : ‖x - y‖ < r x / 4
        · have hxx : ‖x - x₀‖ < (r x + r x₀) / 4 := by
            calc ‖x - x₀‖ = ‖(x - y) - (x₀ - y)‖ := by congr 1; abel
              _ ≤ ‖x - y‖ + ‖x₀ - y‖ := norm_sub_le _ _
              _ < _ := by linarith
          have c1 := hcomp x hx x₀ hx₀ hxx
          have c2 := hcomp x₀ hx₀ x hx (by rw [norm_sub_rev, add_comm]; exact hxx)
          have hmem : x ∈ ball x₀ (r x₀) := by
            rw [mem_ball, dist_eq_norm]; linarith
          rw [kpos x y hxy, indicator_of_mem hmem]
          refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
          have := hr0 x hx
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 3)
        · rw [kzero x y hxy]; exact zero_le
      calc ∫⁻ x in S, k x y ≤ ∫⁻ x in S, (ball x₀ (r x₀)).indicator
            (fun x => f x * ENNReal.ofReal ((r x₀ / 4) ^ 3)⁻¹) x := setLIntegral_mono' hS h3
        _ = (∫⁻ x in S ∩ ball x₀ (r x₀), f x) * ENNReal.ofReal ((r x₀ / 4) ^ 3)⁻¹ := by
            rw [lintegral_indicator measurableSet_ball,
              Measure.restrict_restrict measurableSet_ball,
              lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, inter_comm]
        _ ≤ M * ENNReal.ofReal (r x₀ ^ 3) * ENNReal.ofReal ((r x₀ / 4) ^ 3)⁻¹ := by
            gcongr; exact hM x₀ hx₀
        _ = 64 * M := by
            rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have : r x₀ ^ 3 * ((r x₀ / 4) ^ 3)⁻¹ = 64 := by field_simp; norm_num
            rw [this, mul_comm]; congr 1; norm_num
    · push Not at hne
      have : ∫⁻ x in S, k x y = 0 := by
        rw [setLIntegral_congr_fun hS (g := fun _ => 0) fun x hx =>
          kzero x y (not_lt.2 (hne x hx)), lintegral_zero]
      rw [this]; exact zero_le
  calc ∫⁻ x in S, f x ≤ ∫⁻ x in S, ∫⁻ y in S', k x y := setLIntegral_mono' hS h1
    _ = ∫⁻ y in S', ∫⁻ x in S, k x y := lintegral_lintegral_swap hkm
    _ ≤ ∫⁻ _ in S', 64 * M := lintegral_mono fun y => h2 y
    _ = _ := by rw [setLIntegral_const]

/-! ## Determinants and `H` -/

/-- A linear map close to the identity has a determinant bounded from below. -/
theorem det_ge_of_near_one {T : Mat 3 3} (hT : ‖T - ContinuousLinearMap.id ℝ (Sp 3)‖ ≤ 1 / 2) :
    1 / 48 ≤ T.det := by
  set E : Mat 3 3 := T - ContinuousLinearMap.id ℝ (Sp 3) with hE
  -- lower bound for the maps on the segment
  have low : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Sp 3,
      ‖v‖ ≤ 2 * ‖(ContinuousLinearMap.id ℝ (Sp 3) + t • E) v‖ := by
    intro t ht v
    have h1 : ‖E v‖ ≤ 1 / 2 * ‖v‖ := (E.le_opNorm v).trans (by gcongr)
    have h2 : ‖t • E v‖ ≤ 1 / 2 * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h1
    have h3 : ‖v‖ ≤ ‖v + t • E v‖ + ‖t • E v‖ := by
      have := norm_sub_le (v + t • E v) (t • E v)
      rwa [add_sub_cancel_right] at this
    have h4 : (ContinuousLinearMap.id ℝ (Sp 3) + t • E) v = v + t • E v := rfl
    rw [h4]; linarith
  have inj : ∀ t ∈ Icc (0 : ℝ) 1, (ContinuousLinearMap.id ℝ (Sp 3) + t • E).det ≠ 0 := by
    intro t ht h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have h1 := low t ht v
    have h2 : (ContinuousLinearMap.id ℝ (Sp 3) + t • E) v = 0 := hv
    rw [h2, norm_zero, mul_zero] at h1
    exact hv0 (norm_le_zero_iff.1 h1)
  have e1 : ContinuousLinearMap.id ℝ (Sp 3) + (1 : ℝ) • E = T := by
    rw [one_smul, hE, add_sub_cancel]
  have e0 : (ContinuousLinearMap.id ℝ (Sp 3) + (0 : ℝ) • E).det = 1 := by
    rw [zero_smul, add_zero]; exact LinearMap.det_id
  have hc : ContinuousOn (fun t : ℝ => (ContinuousLinearMap.id ℝ (Sp 3) + t • E).det) (Icc 0 1) :=
    (continuous_clmDet.comp (by fun_prop)).continuousOn
  have hT0 : T.det ≠ 0 := by
    have := inj 1 ⟨zero_le_one, le_rfl⟩
    rwa [e1] at this
  have hpos : 0 < T.det := by
    by_contra hneg
    have h1 : (0 : ℝ) ∈ Icc (ContinuousLinearMap.id ℝ (Sp 3) + (1 : ℝ) • E).det
        (ContinuousLinearMap.id ℝ (Sp 3) + (0 : ℝ) • E).det := by
      rw [e1, e0]; exact ⟨not_lt.1 hneg, zero_le_one⟩
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hc h1
    exact inj t ht ht0
  have h1 : ‖T.inverse‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v => ?_
    have := low 1 ⟨zero_le_one, le_rfl⟩ (T.inverse v)
    rwa [e1, apply_inverse_apply hT0] at this
  have h2 := abs_det_le T.inverse
  rw [det_inverse hT0, abs_of_pos (inv_pos.2 hpos)] at h2
  have h3 : ‖T.inverse‖ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h1 3
  have h4 : (T.det)⁻¹ ≤ 48 := by linarith
  rw [one_div, inv_le_comm₀ (by norm_num) hpos]
  exact h4

/-- **The bound on `H`** for the composition with two maps, one on each side. -/
theorem H_comp_le {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 0 < p) (hq : 0 < q) {A L B : Mat 3 3} {a c : ℝ} (hc : 0 < c)
    (h1 : ‖A‖ * ‖B‖ ≤ a) (h2 : c ≤ A.det * B.det) :
    H p sc q (mt ((A.comp L).comp B)) ≤ ENNReal.ofReal ((27 * a) ^ p + ((27 * a) ^ 2) ^ (sc : ℝ) + c ^ (-q)) * H p sc q (mt L) := by
  have ha : 0 ≤ a := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h1
  have hK : 0 < (27 * a) ^ p + ((27 * a) ^ 2) ^ (sc : ℝ) + c ^ (-q) :=
    add_pos_of_nonneg_of_pos (add_nonneg (Real.rpow_nonneg (by linarith) p)
      (Real.rpow_nonneg (sq_nonneg _) _)) (Real.rpow_pos_of_pos hc _)
  have hdet : (mt ((A.comp L).comp B)).det = A.det * B.det * (mt L).det := by
    have e1 : ((A.comp L).comp B).det = (A.comp L).det * B.det := LinearMap.det_comp _ _
    have e2 : (A.comp L).det = A.det * L.det := LinearMap.det_comp _ _
    rw [det_mt, det_mt, e1, e2]; ring
  by_cases hL : 0 < (mt L).det
  · have hAB : 0 < A.det * B.det := hc.trans_le h2
    rw [H_of_pos hL, H_of_pos (by rw [hdet]; positivity), ← ENNReal.ofReal_mul hK.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Hr, Hr, hdet]
    have hf0 := frob_nonneg (mt L)
    have k1 : frob (mt ((A.comp L).comp B)) ≤ 27 * a * frob (mt L) := by
      have k2 : ‖(A.comp L).comp B‖ ≤ ‖A‖ * ‖L‖ * ‖B‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      calc _ ≤ 3 * ‖(A.comp L).comp B‖ := frob_le_norm _
        _ ≤ 3 * (‖A‖ * ‖L‖ * ‖B‖) := by gcongr
        _ = 3 * (‖A‖ * ‖B‖ * ‖L‖) := by ring
        _ ≤ 3 * (a * (9 * frob (mt L))) := by gcongr; exact norm_le_frob L
        _ = _ := by ring
    have k3 : frob (mt ((A.comp L).comp B)) ^ p ≤ (27 * a) ^ p * frob (mt L) ^ p := by
      rw [← Real.mul_rpow (by linarith) hf0]
      exact Real.rpow_le_rpow (frob_nonneg _) k1 hp.le
    have k4 : (A.det * B.det * (mt L).det) ^ (-q) ≤ c ^ (-q) * (mt L).det ^ (-q) := by
      rw [Real.mul_rpow hAB.le hL.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hc h2 (by linarith)) (Real.rpow_nonneg hL.le _)
    have k5 := Real.rpow_nonneg hf0 p
    have k6 := Real.rpow_nonneg hL.le (-q)
    have k7 : 0 ≤ (27 * a) ^ p := Real.rpow_nonneg (by linarith) p
    have k8 : 0 ≤ c ^ (-q) := Real.rpow_nonneg hc.le _
    have k9 : cofN (mt ((A.comp L).comp B)) ^ (sc : ℝ) ≤
        ((27 * a) ^ 2) ^ (sc : ℝ) * cofN (mt L) ^ (sc : ℝ) := by
      rw [← Real.mul_rpow (sq_nonneg _) (cofN_nonneg _)]
      refine Real.rpow_le_rpow (cofN_nonneg _) ((cofN_comp_le A L B).trans ?_) sc.pos.le
      have := cofN_nonneg (mt L)
      gcongr
    have k10 := Real.rpow_nonneg (cofN_nonneg (mt L)) (sc : ℝ)
    have k11 : 0 ≤ ((27 * a) ^ 2) ^ (sc : ℝ) := Real.rpow_nonneg (sq_nonneg _) _
    nlinarith [mul_nonneg k7 k6, mul_nonneg k8 k5, mul_nonneg k7 k10, mul_nonneg k8 k10,
      mul_nonneg k11 k5, mul_nonneg k11 k6]
  · rw [H_of_nonpos hL, ENNReal.mul_top (by simpa using hK)]
    exact le_top

end DetCofPos
