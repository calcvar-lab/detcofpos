import DetCofPos.Analysis.ChainRule
import DetCofPos.CT.Maps

/-!
# The energy estimates of the proof of Theorem 1.2 of [CT]

* `energy_pointwise`: `det E · H (G L E⁻¹) ≤ γ H (L)`, where `γ` depends only on bounds of
  `G`, `G⁻¹`, `E`, `E⁻¹`.
* `Rk`: the radii `R_k = ½ exp (-c (b^k - 1))`.
* `gam_layer_le`: on the layer `{r_{k+1} < |x| < r_k}` the factor `γ` is bounded independently of
  `k`. This is the place where `η (b) > 0` is used.

The operator norms are those of the sup norm of `ℝ³`, so the numerical constants differ from those
of the note.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- The factor in the pointwise energy inequality. -/
noncomputable def gam (p : ℝ) (sc : CofExp) (q α β a a' : ℝ) : ℝ :=
  6 * a ^ 3 * ((27 * (α * a')) ^ p + ((27 * (α * a')) ^ 2) ^ (sc : ℝ) + (36 * (β * a) ^ 3) ^ q)

theorem det_comp_comp {G L E : Mat 3 3} (hE : E.det ≠ 0) :
    ((G.comp L).comp E.inverse).det = G.det * L.det * (E.det)⁻¹ := by
  have h1 : ((G.comp L).comp E.inverse).det = (G.comp L).det * E.inverse.det :=
    LinearMap.det_comp _ _
  have h2 : (G.comp L).det = G.det * L.det := LinearMap.det_comp _ _
  rw [h1, h2, det_inverse hE]

/-- **Pointwise energy inequality.** -/
theorem energy_pointwise {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 0 < p) (hq : 0 < q) {G L E : Mat 3 3} (hG : 0 < G.det)
    (hL : 0 < L.det) (hE : 0 < E.det) {α β a a' : ℝ} (h1 : ‖G‖ ≤ α) (h2 : ‖G.inverse‖ ≤ β)
    (h3 : ‖E‖ ≤ a) (h4 : ‖E.inverse‖ ≤ a') :
    ENNReal.ofReal E.det * H p sc q (mt ((G.comp L).comp E.inverse))
      ≤ ENNReal.ofReal (gam p sc q α β a a') * H p sc q (mt L) := by
  have α0 := (norm_nonneg _).trans h1
  have β0 := (norm_nonneg _).trans h2
  have a0 := (norm_nonneg _).trans h3
  have a0' := (norm_nonneg _).trans h4
  set X := (G.comp L).comp E.inverse with hX
  have hdX : X.det = G.det * L.det * (E.det)⁻¹ := det_comp_comp hE.ne'
  have hdX0 : 0 < X.det := by rw [hdX]; positivity
  have f0 := frob_nonneg (mt L)
  rw [H_of_pos (by rwa [det_mt]), H_of_pos (by rwa [det_mt]), ← ENNReal.ofReal_mul hE.le,
    ← ENNReal.ofReal_mul (by unfold gam; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Hr, Hr, det_mt, det_mt]
  have e1 : E.det ≤ 6 * a ^ 3 := (le_abs_self _).trans ((abs_det_le E).trans (by gcongr))
  -- the first term
  have n1 : frob (mt X) ≤ 27 * (α * a') * frob (mt L) := by
    calc frob (mt X) ≤ 3 * ‖X‖ := frob_le_norm X
      _ ≤ 3 * ((‖G‖ * ‖L‖) * ‖E.inverse‖) := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 3 * ((α * (9 * frob (mt L))) * a') := by gcongr; exact norm_le_frob L
      _ = 27 * (α * a') * frob (mt L) := by ring
  have t1 : frob (mt X) ^ p ≤ (27 * (α * a')) ^ p * frob (mt L) ^ p := by
    rw [← Real.mul_rpow (by positivity) f0]
    exact Real.rpow_le_rpow (frob_nonneg _) n1 hp.le
  -- the cofactors
  have s0 := sc.pos
  have j0 := cofN_nonneg (mt L)
  have t3 : cofN (mt X) ^ (sc : ℝ) ≤
      ((27 * (α * a')) ^ 2) ^ (sc : ℝ) * cofN (mt L) ^ (sc : ℝ) := by
    rw [← Real.mul_rpow (by positivity) j0]
    refine Real.rpow_le_rpow (cofN_nonneg _) ?_ s0.le
    refine (cofN_comp_le G L E.inverse).trans ?_
    gcongr
  -- the determinant
  have g1 : (G.det)⁻¹ ≤ 6 * β ^ 3 := by
    rw [← det_inverse hG.ne']
    exact (le_abs_self _).trans ((abs_det_le _).trans (by gcongr))
  have t2 : X.det ^ (-q) ≤ (36 * (β * a) ^ 3) ^ q * L.det ^ (-q) := by
    have e2 : X.det ^ (-q) = (E.det * (G.det)⁻¹) ^ q * L.det ^ (-q) := by
      have e3 : X.det = (E.det * (G.det)⁻¹)⁻¹ * L.det := by rw [hdX]; field_simp
      rw [e3, Real.mul_rpow (by positivity) hL.le, Real.rpow_neg (by positivity),
        Real.inv_rpow (by positivity), inv_inv]
    have e4 : E.det * (G.det)⁻¹ ≤ 36 * (β * a) ^ 3 := by
      calc E.det * (G.det)⁻¹ ≤ (6 * a ^ 3) * (6 * β ^ 3) := by gcongr
        _ = 36 * (β * a) ^ 3 := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) e4 hq.le) (by positivity)
  have d0 : 0 ≤ L.det ^ (-q) := by positivity
  have f1 : 0 ≤ frob (mt L) ^ p := by positivity
  have c1 : 0 ≤ (27 * (α * a')) ^ p := by positivity
  have c2 : 0 ≤ (36 * (β * a) ^ 3) ^ q := by positivity
  have c3 : 0 ≤ ((27 * (α * a')) ^ 2) ^ (sc : ℝ) := by positivity
  have f2 : 0 ≤ cofN (mt L) ^ (sc : ℝ) := by positivity
  calc E.det * (frob (mt X) ^ p + cofN (mt X) ^ (sc : ℝ) + X.det ^ (-q))
      ≤ (6 * a ^ 3) * ((27 * (α * a')) ^ p * frob (mt L) ^ p
          + ((27 * (α * a')) ^ 2) ^ (sc : ℝ) * cofN (mt L) ^ (sc : ℝ)
          + (36 * (β * a) ^ 3) ^ q * L.det ^ (-q)) := by
        refine mul_le_mul e1 (add_le_add (add_le_add t1 t3) t2) ?_ (by positivity)
        have := frob_nonneg (mt X)
        have := cofN_nonneg (mt X)
        positivity
    _ ≤ (6 * a ^ 3) * (((27 * (α * a')) ^ p + ((27 * (α * a')) ^ 2) ^ (sc : ℝ)
          + (36 * (β * a) ^ 3) ^ q)
          * (frob (mt L) ^ p + cofN (mt L) ^ (sc : ℝ) + L.det ^ (-q))) := by
        gcongr
        nlinarith [mul_nonneg c1 d0, mul_nonneg c2 f1, mul_nonneg c1 f2, mul_nonneg c2 f2,
          mul_nonneg c3 d0, mul_nonneg c3 f1]
    _ = gam p sc q α β a a' * (frob (mt L) ^ p + cofN (mt L) ^ (sc : ℝ) + L.det ^ (-q)) := by
        rw [gam]; ring

/-- The factor increases with the three quantities `a`, `α a'`, `β a`. -/
theorem gam_le {p : ℝ} {sc : CofExp} {q α β a a' X Y W : ℝ} (hp : 0 < p) (hq : 0 < q) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (h1 : a ≤ X) (h2 : α * a' ≤ Y) (h3 : β * a ≤ W) :
    gam p sc q α β a a' ≤ 6 * X ^ 3 *
      ((27 * Y) ^ p + ((27 * Y) ^ 2) ^ (sc : ℝ) + (36 * W ^ 3) ^ q) := by
  have hX : 0 ≤ X := ha.trans h1
  have s0 := sc.pos
  rw [gam]
  gcongr

/-! ### The radii -/

/-- The radii `R_k = ½ exp (-c (b^k - 1))`. -/
noncomputable def Rk (c b : ℝ) (k : ℕ) : ℝ := 1 / 2 * Real.exp (-(c * (b ^ k - 1)))

theorem Rk_pos (c b : ℝ) (k : ℕ) : 0 < Rk c b k := by rw [Rk]; positivity

theorem halving_Rk {c b : ℝ} (hb : 1 < b) (hc : 0 < c) (h : Real.log 2 ≤ c * (b - 1)) :
    Halving (Rk c b) := by
  refine ⟨by simp [Rk], Rk_pos c b, fun k => ?_⟩
  have h1 : (1 : ℝ) ≤ b ^ k := one_le_pow₀ hb.le
  have h2 : Real.log 2 ≤ c * (b ^ (k + 1) - b ^ k) := by
    have : b ^ (k + 1) - b ^ k = b ^ k * (b - 1) := by ring
    rw [this]
    calc Real.log 2 ≤ c * (b - 1) := h
      _ ≤ c * (b ^ k * (b - 1)) := by
          have : 0 < b - 1 := by linarith
          gcongr; exact le_mul_of_one_le_left this.le h1
  have h3 : 2 * Real.exp (-(c * (b ^ (k + 1) - 1))) ≤ Real.exp (-(c * (b ^ k - 1))) := by
    conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  rw [Rk, Rk]; linarith

theorem Rk_ratio (c b : ℝ) (i j : ℕ) : Rk c b i / Rk c b j = Real.exp (c * (b ^ j - b ^ i)) := by
  rw [Rk, Rk, mul_div_mul_left _ _ (by norm_num), ← Real.exp_sub]; congr 1; ring

/-- `R_{k-1}` with `R_{-1} = 1`. -/
noncomputable def Rp (c b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => Rk c b k

theorem Rp_div_le {c b : ℝ} (hb : 1 < b) (hc : 0 < c) (k : ℕ) :
    Rp c b k / Rk c b (k + 1) ≤ 2 * Real.exp (c * (b ^ k * (b - 1 / b))) := by
  have hb0 : 0 < b := by linarith
  rcases k with - | k
  · have e : Rp c b 0 / Rk c b (0 + 1) = 2 * Real.exp (c * (b - 1)) := by
      rw [Rp, Rk, one_div, mul_inv, ← Real.exp_neg, neg_neg]; norm_num
    rw [e]
    have : b - 1 ≤ b ^ 0 * (b - 1 / b) := by
      have h1 : 1 / b ≤ 1 := by rw [div_le_one hb0]; exact hb.le
      rw [pow_zero, one_mul]; linarith
    gcongr
  · rw [Rp, Rk_ratio]
    have e : b ^ (k + 1 + 1) - b ^ k = b ^ (k + 1) * (b - 1 / b) := by field_simp; ring
    rw [e]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)

/-- **The factor on a layer is bounded independently of `k`.** -/
theorem gam_layer_le {p : ℝ} {sc : CofExp} {q b M c : ℝ} (hp : 0 < p) (hq : 0 < q) (hb : 1 < b) (hM : 1 ≤ M)
    (hc : 0 < c) (hcη : M * (3 + p * b ^ 2 + 2 * (sc : ℝ) * b ^ 2 + 3 * q * (1 + b ^ 2)) ≤ c * etaC p sc q b) {k : ℕ} {t : ℝ}
    (ht : 0 < t) (ht' : 1 / t ≤ Real.exp (M * b ^ k)) :
    gam p sc q (2 * (Rp c b k * Real.exp (M * b ^ (k + 2))))
      (2 * (Real.exp (M * b ^ (k + 2)) / Rk c b (k + 2))) (2 * (2 * Rk c b k / t))
      (2 / Rk c b (k + 1)) ≤ 48 * Real.exp (3 * c) * (216 ^ p + (216 ^ 2) ^ (sc : ℝ) + 18432 ^ q) := by
  have hb0 : 0 < b := by linarith
  have hbk : 0 < b ^ k := by positivity
  have hRp : 0 < Rp c b k := by
    rcases k with - | k
    · exact one_pos
    · exact Rk_pos c b k
  have R1 := Rk_pos c b k
  have R2 := Rk_pos c b (k + 1)
  have R3 := Rk_pos c b (k + 2)
  -- the three quantities
  have x1 : 2 * (2 * Rk c b k / t) ≤ 2 * Real.exp (c + (M - c) * b ^ k) := by
    have e : 2 * (2 * Rk c b k / t) = 2 * Real.exp (-(c * (b ^ k - 1))) * (1 / t) := by
      rw [Rk]; ring
    rw [e]
    calc 2 * Real.exp (-(c * (b ^ k - 1))) * (1 / t)
        ≤ 2 * Real.exp (-(c * (b ^ k - 1))) * Real.exp (M * b ^ k) := by gcongr
      _ = 2 * Real.exp (c + (M - c) * b ^ k) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have x2 : 2 * (Rp c b k * Real.exp (M * b ^ (k + 2))) * (2 / Rk c b (k + 1))
      ≤ 8 * Real.exp (c * (b ^ k * (b - 1 / b)) + M * b ^ (k + 2)) := by
    have e : 2 * (Rp c b k * Real.exp (M * b ^ (k + 2))) * (2 / Rk c b (k + 1))
        = 4 * (Rp c b k / Rk c b (k + 1)) * Real.exp (M * b ^ (k + 2)) := by ring
    rw [e, Real.exp_add]
    calc 4 * (Rp c b k / Rk c b (k + 1)) * Real.exp (M * b ^ (k + 2))
        ≤ 4 * (2 * Real.exp (c * (b ^ k * (b - 1 / b)))) * Real.exp (M * b ^ (k + 2)) := by
          gcongr; exact Rp_div_le hb hc k
      _ = _ := by ring
  have x3 : 2 * (Real.exp (M * b ^ (k + 2)) / Rk c b (k + 2)) * (2 * (2 * Rk c b k / t))
      ≤ 8 * Real.exp (c * (b ^ k * (b ^ 2 - 1)) + M * (b ^ k * (1 + b ^ 2))) := by
    have e : 2 * (Real.exp (M * b ^ (k + 2)) / Rk c b (k + 2)) * (2 * (2 * Rk c b k / t))
        = 8 * (Rk c b k / Rk c b (k + 2)) * Real.exp (M * b ^ (k + 2)) * (1 / t) := by ring
    rw [e, Rk_ratio]
    calc 8 * Real.exp (c * (b ^ (k + 2) - b ^ k)) * Real.exp (M * b ^ (k + 2)) * (1 / t)
        ≤ 8 * Real.exp (c * (b ^ (k + 2) - b ^ k)) * Real.exp (M * b ^ (k + 2))
            * Real.exp (M * b ^ k) := by gcongr
      _ = _ := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  refine (gam_le hp hq (by positivity) (by positivity) (by positivity) (by positivity)
    x1 x2 x3).trans ?_
  -- the exponents
  set m' := max (p * (b - 1 / b)) (2 * (sc : ℝ) * (b - 1 / b)) with hm'
  have m1 : p * (b - 1 / b) ≤ max m' (3 * q * (b ^ 2 - 1)) :=
    (le_max_left _ _).trans (le_max_left _ _)
  have m3 : 2 * (sc : ℝ) * (b - 1 / b) ≤ max m' (3 * q * (b ^ 2 - 1)) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have m2 := le_max_right m' (3 * q * (b ^ 2 - 1))
  have hηe : etaC p sc q b = 3 - max m' (3 * q * (b ^ 2 - 1)) := rfl
  set m := max m' (3 * q * (b ^ 2 - 1))
  have s0 := sc.pos
  have k3 : 0 ≤ 2 * (sc : ℝ) * b ^ 2 := by positivity
  have k1 : 0 ≤ p * b ^ 2 := by positivity
  have k2 : 0 ≤ 3 * q * (1 + b ^ 2) := by positivity
  have s1 : 3 * (M - c) + p * (c * (b - 1 / b) + M * b ^ 2) ≤ 0 := by
    have h1 : c * (p * (b - 1 / b)) ≤ c * m := by gcongr
    rw [hηe] at hcη
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M) k2, mul_nonneg (by linarith : (0 : ℝ) ≤ M) k3]
  have s3 : 3 * (M - c) + 2 * (sc : ℝ) * (c * (b - 1 / b) + M * b ^ 2) ≤ 0 := by
    have h1 : c * (2 * (sc : ℝ) * (b - 1 / b)) ≤ c * m := by gcongr
    rw [hηe] at hcη
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M) k2, mul_nonneg (by linarith : (0 : ℝ) ≤ M) k1]
  have s2 : 3 * (M - c) + 3 * q * (c * (b ^ 2 - 1) + M * (1 + b ^ 2)) ≤ 0 := by
    have h1 : c * (3 * q * (b ^ 2 - 1)) ≤ c * m := by gcongr
    rw [hηe] at hcη
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M) k1, mul_nonneg (by linarith : (0 : ℝ) ≤ M) k3]
  have eX : (2 * Real.exp (c + (M - c) * b ^ k)) ^ 3
      = 8 * Real.exp (3 * c) * Real.exp (3 * (M - c) * b ^ k) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    norm_num; ring
  have eY : (27 * (8 * Real.exp (c * (b ^ k * (b - 1 / b)) + M * b ^ (k + 2)))) ^ p
      = 216 ^ p * Real.exp (p * (c * (b - 1 / b) + M * b ^ 2) * b ^ k) := by
    rw [← mul_assoc, Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 1
    · norm_num
    · congr 1; ring
  have eY' : ((27 * (8 * Real.exp (c * (b ^ k * (b - 1 / b)) + M * b ^ (k + 2)))) ^ 2) ^ (sc : ℝ)
      = (216 ^ 2) ^ (sc : ℝ) *
        Real.exp (2 * (sc : ℝ) * (c * (b - 1 / b) + M * b ^ 2) * b ^ k) := by
    rw [← mul_assoc, mul_pow, ← Real.exp_nat_mul,
      Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 1
    · norm_num
    · congr 1; push_cast; ring
  have eW : (36 * (8 * Real.exp (c * (b ^ k * (b ^ 2 - 1)) + M * (b ^ k * (1 + b ^ 2)))) ^ 3) ^ q
      = 18432 ^ q * Real.exp (3 * q * (c * (b ^ 2 - 1) + M * (1 + b ^ 2)) * b ^ k) := by
    rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
      ← Real.exp_mul]
    congr 1
    · norm_num
    · congr 1; push_cast; ring
  rw [eX, eY, eY', eW]
  have b1 : Real.exp (3 * (M - c) * b ^ k) * Real.exp (p * (c * (b - 1 / b) + M * b ^ 2) * b ^ k)
      ≤ 1 := by
    rw [← Real.exp_add, ← add_mul, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg s1 hbk.le
  have b3 : Real.exp (3 * (M - c) * b ^ k) *
      Real.exp (2 * (sc : ℝ) * (c * (b - 1 / b) + M * b ^ 2) * b ^ k) ≤ 1 := by
    rw [← Real.exp_add, ← add_mul, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg s3 hbk.le
  have b2 : Real.exp (3 * (M - c) * b ^ k) *
      Real.exp (3 * q * (c * (b ^ 2 - 1) + M * (1 + b ^ 2)) * b ^ k) ≤ 1 := by
    rw [← Real.exp_add, ← add_mul, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg s2 hbk.le
  have p1 : (0 : ℝ) ≤ 216 ^ p := by positivity
  have p3 : (0 : ℝ) ≤ (216 ^ 2) ^ (sc : ℝ) := by positivity
  have p2 : (0 : ℝ) ≤ 18432 ^ q := by positivity
  calc _ = 48 * Real.exp (3 * c) * (216 ^ p * (Real.exp (3 * (M - c) * b ^ k) *
          Real.exp (p * (c * (b - 1 / b) + M * b ^ 2) * b ^ k))
        + (216 ^ 2) ^ (sc : ℝ) * (Real.exp (3 * (M - c) * b ^ k) *
          Real.exp (2 * (sc : ℝ) * (c * (b - 1 / b) + M * b ^ 2) * b ^ k))
        + 18432 ^ q * (Real.exp (3 * (M - c) * b ^ k) *
          Real.exp (3 * q * (c * (b ^ 2 - 1) + M * (1 + b ^ 2)) * b ^ k))) := by ring
    _ ≤ 48 * Real.exp (3 * c) * (216 ^ p * 1 + (216 ^ 2) ^ (sc : ℝ) * 1 + 18432 ^ q * 1) := by gcongr
    _ = _ := by ring

end DetCofPos
