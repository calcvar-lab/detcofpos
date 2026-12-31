import DetCofPos.Paper.ObjectiveDensity

/-!
# Example 3: a frame-indifferent density

`exists_frameIndifferent_of` is Example 3. If `p > 3`, `2/s + 1/q < 1` and `q (1 - 2/p) > 2/3`, there exists a frame-indifferent density
`W`, continuous on `GL⁺(3)`, with the growth condition, such that `Z_p W` is not on `GL⁺(3)` the sum
of a function bounded on the bounded sets and of a polyconvex function.

`cellZ_ge` is the lower bound of `Z_p W` at `T^{n/3} I`. The pointwise inequality
`wr_lower` is integrated. The minors have a zero integral and the quadratic form has a nonnegative
integral.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q k T : ℝ}

/-- **Polyconvexity** for a function with values in `]-∞, ∞]`. -/
def PolyconvexE (g : M3 → EReal) : Prop :=
  ∃ G : M3 × M3 × ℝ → EReal, (∀ x, G x ≠ ⊥) ∧
    (∀ x y, ∀ s : ℝ, 0 < s → s < 1 →
      G (s • x + (1 - s) • y) ≤ (s : EReal) * G x + ((1 - s : ℝ) : EReal) * G y) ∧
    ∀ F : M3, g F = G (F, cofM F, F.det)

/-- The two definitions of polyconvexity agree. -/
theorem polyconvexE_coe (W : M3 → ℝ≥0∞) :
    PolyconvexE (fun F => (W F : EReal)) ↔ Polyconvex W := Iff.rfl

/-! ## The integral -/

theorem ell_affine (q r : ℝ) : ell q r = ell q 0 + (ell q 1 - ell q 0) * r := by
  simp only [ell]; ring

/-- The matrix `t ^ (1/3) I`. -/
noncomputable def sF (t : ℝ) : M3 := (rS t)⁻¹ • (1 : M3)

theorem dS_sF {t : ℝ} (ht : 0 < t) : dS t (sF t) = 1 := by
  rw [dS, sF, smul_smul, mul_inv_cancel₀ (rS_pos ht).ne', one_smul]

theorem det_dS {t : ℝ} (ht : 0 < t) (F : M3) : (dS t F).det = F.det / t := by
  rw [dS, Matrix.det_smul, Fintype.card_fin, rS_cube ht, div_eq_inv_mul]

theorem det_sF {t : ℝ} (ht : 0 < t) : (sF t).det = t := by
  have h := det_dS ht (sF t)
  rw [dS_sF ht, Matrix.det_one, eq_div_iff ht.ne', one_mul] at h
  exact h.symm

theorem mul_sF (t : ℝ) (Y : M3) : Y * sF t = (rS t)⁻¹ • Y := by
  rw [sF, Matrix.mul_smul, mul_one]

/-- The matrices `Y (t ^ (1/3) I)` are smaller than `Y` if `t ≤ 1`. -/
theorem frob_mul_sF_le {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) (Y : M3) : frob (Y * sF t) ≤ frob Y := by
  rw [mul_sF, frob_smul, abs_of_pos (inv_pos.2 (rS_pos ht))]
  exact mul_le_of_le_one_left (frob_nonneg _) (inv_le_one_of_one_le₀ (one_le_rS ht h1))

/-- `Λ (r Y)`, with the integrals of its terms. -/
theorem Lam_smul (r : ℝ) (Y : M3) : Lam (r • Y) = 2 * (4 + 1 / 20) * r * Y 0 0 +
    2 * (-4 + 1 / 20) * r * Y 1 1 + 2 * (1 / 20) * r * Y 2 2 +
    (-8 * r ^ 2) * (Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1) +
    (-10 * r ^ 2) * (Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) + r ^ 2 * quadR (dR 1 Y) := by
  simp [Lam, trS, dR, quadR]; ring

/-- The lower bound is integrated. -/
theorem integral_lower (hp : 3 < p) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ) (hζ : IsW1p0 ζ)
    {t : ℝ} (ht : 0 < t) (a b N : ℝ) (hN : 0 ≤ N) :
    IntegrableOn (fun x => a * (b * ell q ((sF t + gradM ζ x).det / t)) +
      N * (bM + Lam (dS t (sF t + gradM ζ x) - 1))) unitQ ∧
    a * (b * ell q 1) + N * bM ≤ ∫ x in unitQ, (a * (b * ell q ((sF t + gradM ζ x).det / t)) +
      N * (bM + Lam (dS t (sF t + gradM ζ x) - 1))) := by
  set r := rS t with hr
  set A : M3 := r • (1 : M3) with hA
  obtain ⟨d1, d2⟩ := integral_det_mul hp A ζ hζ
  obtain ⟨a1, a2⟩ := integral_entry hp ζ hζ 0 0
  obtain ⟨b1, b2⟩ := integral_entry hp ζ hζ 1 1
  obtain ⟨c1, c2⟩ := integral_entry hp ζ hζ 2 2
  obtain ⟨m1, m2⟩ := integral_minor hp ζ hζ (i := 1) (j := 2) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨n1, n2⟩ := integral_minor hp ζ hζ (i := 0) (j := 1) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨q1, q2⟩ := integral_quadR_nonneg hp 1 ζ hζ
  have hdet : ∀ Y : M3, (sF t + Y).det / t = (1 + A * Y).det := fun Y => by
    rw [← det_dS ht, dS, smul_add, ← hr, ← dS_sF ht, dS, ← hr, hA, Matrix.smul_mul, one_mul]
  have hLam : ∀ Y : M3, Lam (dS t (sF t + Y) - 1) = Lam (r • Y) := fun Y => by
    rw [dS, smul_add, ← hr, ← dS_sF ht, dS, ← hr, add_sub_cancel_left]
  have hv : volume.real unitQ = 1 := by simp [Measure.real, volume_unitQ]
  have i0 : IntegrableOn (fun _ : Sp 3 => a * (b * ell q 0) + N * bM) unitQ :=
    integrableOn_const (by rw [volume_unitQ]; simp)
  have add : ∀ {f g : Sp 3 → ℝ} {u v : ℝ}, (IntegrableOn f unitQ ∧ ∫ x in unitQ, f x = u) →
      (IntegrableOn g unitQ ∧ ∫ x in unitQ, g x = v) →
      (IntegrableOn (fun x => f x + g x) unitQ ∧ ∫ x in unitQ, f x + g x = u + v) :=
    fun hf hg => ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩
  have mul : ∀ {f : Sp 3 → ℝ} {u : ℝ} (s : ℝ), (IntegrableOn f unitQ ∧ ∫ x in unitQ, f x = u) →
      (IntegrableOn (fun x => s * f x) unitQ ∧ ∫ x in unitQ, s * f x = s * u) :=
    fun s hf => ⟨hf.1.const_mul s, by rw [integral_const_mul, hf.2]⟩
  have hs := add (add (add (add (add (add (add ⟨i0, by rw [setIntegral_const, hv, one_smul]⟩
    (mul (a * (b * (ell q 1 - ell q 0))) ⟨d1, d2⟩))
    (mul (N * (2 * (4 + 1 / 20) * r)) ⟨a1, a2⟩)) (mul (N * (2 * (-4 + 1 / 20) * r)) ⟨b1, b2⟩))
    (mul (N * (2 * (1 / 20) * r)) ⟨c1, c2⟩)) (mul (N * (-8 * r ^ 2)) ⟨m1, m2⟩))
    (mul (N * (-10 * r ^ 2)) ⟨n1, n2⟩)) (mul (N * r ^ 2) ⟨q1, rfl⟩)
  have e : ∀ x, a * (b * ell q ((sF t + gradM ζ x).det / t)) +
      N * (bM + Lam (dS t (sF t + gradM ζ x) - 1)) =
      a * (b * ell q 0) + N * bM + a * (b * (ell q 1 - ell q 0)) * (1 + A * gradM ζ x).det +
        N * (2 * (4 + 1 / 20) * r) * gradM ζ x 0 0 + N * (2 * (-4 + 1 / 20) * r) * gradM ζ x 1 1 +
        N * (2 * (1 / 20) * r) * gradM ζ x 2 2 +
        N * (-8 * r ^ 2) * (gradM ζ x 1 1 * gradM ζ x 2 2 - gradM ζ x 1 2 * gradM ζ x 2 1) +
        N * (-10 * r ^ 2) * (gradM ζ x 0 0 * gradM ζ x 1 1 - gradM ζ x 0 1 * gradM ζ x 1 0) +
        N * r ^ 2 * quadR (dR 1 (gradM ζ x)) := fun x => by
    rw [hdet, hLam, ell_affine, Lam_smul]; ring
  simp only [e]
  refine ⟨hs.1, ?_⟩
  rw [hs.2]
  have := mul_nonneg (mul_nonneg hN (sq_nonneg r)) q2
  linarith

section

variable (hq : 0 < q) (hk : 1 ≤ k) (hT : 0 < T) (hT' : T ≤ 1 / 100)
include hq hk hT hT'

/-- **The lower bound of the cell value** at `T^{n/3} I`. -/
theorem cellZ_ge (hp : 3 < p) (hkψ : ∀ X : M3, 0 ≤ bX X + k * VG (1 + X)) :
    ∃ K > 0, ∀ n : ℕ, ENNReal.ofReal ((T ^ n) ^ (-q) * ell q 1 + n * bM -
      n * (K * (T ^ n) ^ ex p q) * (n * bM)) ≤ cellZ p (objW p sc q k T) (sF (T ^ n)) := by
  obtain ⟨K, K0, hK⟩ := wr_lower (p := p) hq hk hT hT' (by linarith) hkψ
  refine ⟨K, K0, fun n => ?_⟩
  have t0 : 0 < T ^ n := by positivity
  have hd : 0 < (sF (T ^ n)).det := by rw [det_sF t0]; exact t0
  rw [cellZ_eq_add hp _ hd]
  refine le_iInf₂ fun ζ hζ => ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = n * (K * (T ^ n) ^ ex p q) := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; positivity
  obtain ⟨h1, h2⟩ := integral_lower (q := q) hp ζ hζ t0 (1 + θ) ((T ^ n) ^ (-q)) n hn
  have h3 : ENNReal.ofReal ((1 + θ) * ((T ^ n) ^ (-q) * ell q 1) + n * bM) ≤
      ENNReal.ofReal (1 + θ) * ∫⁻ x in unitQ, objW p sc q k T (sF (T ^ n) + gradM ζ x) := by
    refine (ENNReal.ofReal_le_ofReal h2).trans ((ofReal_integral_le h1).trans ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    by_cases hx : 0 < (sF (T ^ n) + gradM ζ x).det
    · simp only [objW, if_pos hx]
      rw [← ENNReal.ofReal_mul (by linarith)]
      have := hK n _ hx
      rw [← hθ] at this
      exact ENNReal.ofReal_le_ofReal this
    · simp only [objW, if_neg hx]
      rw [ENNReal.mul_top (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith)]
      exact le_top
  have hM : 0 ≤ n * bM := mul_nonneg hn (by norm_num [bM])
  rw [← hθ]
  have h4 : (T ^ n) ^ (-q) * ell q 1 + n * bM - θ * (n * bM) ≤
      (1 + θ)⁻¹ * ((1 + θ) * ((T ^ n) ^ (-q) * ell q 1) + n * bM) := by
    have h5 : 0 < 1 + θ := by linarith
    rw [mul_add, inv_mul_cancel_left₀ h5.ne']
    have h6 : 1 - θ ≤ (1 + θ)⁻¹ := by
      rw [← one_div, le_div_iff₀ h5]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h6 hM]
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  have h5 : 0 < 1 + θ := by linarith
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos h5]
  refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact h5)
    ENNReal.ofReal_ne_top, one_mul]

end

/-! ## The mean of the minors -/

theorem cofM_mul (A B : M3) : cofM (A * B) = cofM A * cofM B := by
  rw [cofM, cofM, cofM, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]

/-- The mean of eight values. -/
noncomputable def mean8 {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℝ → ℝ → ℝ → V) : V :=
  (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • f 1 1 1 + (1 / 2 : ℝ) • f (-1) 1 1) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • f 1 1 (-1) + (1 / 2 : ℝ) • f (-1) 1 (-1))) +
  (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • f 1 (-1) 1 + (1 / 2 : ℝ) • f (-1) (-1) 1) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • f 1 (-1) (-1) + (1 / 2 : ℝ) • f (-1) (-1) (-1)))

theorem mean8_one (η : ℝ) : mean8 (fun e s t => 1 + η • X₀ e s t) = 1 := by
  ext i a
  simp only [mean8, Matrix.add_apply, Matrix.smul_apply, X₀]
  fin_cases i <;> fin_cases a <;> simp <;> ring

theorem mean8_cof (η : ℝ) : mean8 (fun e s t => cofM (1 + η • X₀ e s t)) = 1 := by
  ext i a
  simp only [mean8, Matrix.add_apply, Matrix.smul_apply, X₀, cofM, Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases a <;> simp <;> ring

theorem mean8_mul (f : ℝ → ℝ → ℝ → M3) (B : M3) :
    mean8 (fun e s t => f e s t * B) = mean8 f * B := by
  simp only [mean8, Matrix.add_mul, Matrix.smul_mul]

/-- The mean of the minors of the eight matrices `(I + η X₀ (e, s, t)) B`. -/
theorem mean8_minors (η : ℝ) (B : M3) : mean8 (fun e s t =>
    (((1 + η • X₀ e s t) * B, cofM ((1 + η • X₀ e s t) * B), ((1 + η • X₀ e s t) * B).det) :
      M3 × M3 × ℝ)) = (B, cofM B, B.det) := by
  have h1 : mean8 (fun e s t => (1 + η • X₀ e s t) * B) = B := by
    rw [mean8_mul, mean8_one, one_mul]
  have h2 : mean8 (fun e s t => cofM ((1 + η • X₀ e s t) * B)) = cofM B := by
    simp only [cofM_mul]; rw [mean8_mul, mean8_cof, one_mul]
  have o : (1 : ℝ) ^ 2 = 1 := by norm_num
  have m : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have h3 : mean8 (fun e s t => ((1 + η • X₀ e s t) * B).det) = B.det := by
    simp only [mean8, Matrix.det_mul, det_X₀ o o o, det_X₀ m o o, det_X₀ o o m, det_X₀ m o m,
      det_X₀ o m o, det_X₀ m m o, det_X₀ o m m, det_X₀ m m m, smul_eq_mul]
    ring
  exact Prod.ext h1 (Prod.ext h2 h3)

/-! ## The failure of the decomposition -/

/-- The values of the density at the eight matrices. -/
theorem value_le (hq : 0 < q) (hT : 0 < T) (hT' : T ≤ 1 / 100) (hp : 0 < p) {η τ : ℝ}
    (hη0 : 0 < η) (hη : η ≤ 1 / 100) (hψ : ∀ e s t : ℝ, e ^ 2 = 1 → s ^ 2 = 1 → t ^ 2 = 1 →
      psi k (1 + η • X₀ e s t) ≤ e * τ - 6 * η ^ 2) (n : ℕ) {e s t : ℝ} (he : e ^ 2 = 1)
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    0 < ((1 + η • X₀ e s t) * sF (T ^ n)).det ∧ frob ((1 + η • X₀ e s t) * sF (T ^ n)) ≤ 3 ∧
    wr p sc q k T ((1 + η • X₀ e s t) * sF (T ^ n)) ≤ 3 ^ p + 9 ^ (sc : ℝ) + (T ^ n) ^ (-q) * ell q 1 +
      n * (bM - 6 * η ^ 2) + e * ((T ^ n) ^ (-q) * (ell q 1 - ell q 0) * (8 * η + 36 * η ^ 3) +
        n * τ) := by
  have t0 : 0 < T ^ n := by positivity
  have t1 : T ^ n ≤ 1 := pow_le_one₀ hT.le (by linarith)
  have hd : ((1 + η • X₀ e s t) * sF (T ^ n)).det =
      T ^ n * (1 + e * (8 * η + 36 * η ^ 3)) := by
    rw [Matrix.det_mul, det_sF t0, det_X₀ he hs ht, mul_comm]
  have e1 : |e| ≤ 1 := by
    rw [← sq_abs] at he; nlinarith [abs_nonneg e]
  have h1 : 8 * η + 36 * η ^ 3 ≤ 1 / 2 := by
    have : η ^ 3 ≤ η := by nlinarith [sq_nonneg η]
    linarith
  have h2 : 0 ≤ 8 * η + 36 * η ^ 3 := by positivity
  have h3 := abs_le.1 e1
  have h4 : 1 / 2 ≤ 1 + e * (8 * η + 36 * η ^ 3) := by nlinarith
  have h5 : 1 + e * (8 * η + 36 * η ^ 3) ≤ 2 := by nlinarith
  have hpos : 0 < ((1 + η • X₀ e s t) * sF (T ^ n)).det := by
    rw [hd]; exact mul_pos t0 (by linarith)
  have hdiv : ((1 + η • X₀ e s t) * sF (T ^ n)).det / T ^ n = 1 + e * (8 * η + 36 * η ^ 3) := by
    rw [hd, mul_div_cancel_left₀ _ t0.ne']
  have hF : frob ((1 + η • X₀ e s t) * sF (T ^ n)) ≤ 3 := by
    set Y := 1 + η • X₀ e s t with hY
    have g1 := frob_mul_sF_le t0 t1 Y
    have g2 : frob Y ^ 2 ≤ 9 := by
      have g3 := frob_X₀ he hs ht (-η)
      have g4 := frob_sub_one_sq (((-η) • X₀ e s t))
      have g5 : (-η) • X₀ e s t - 1 = -Y := by rw [hY, neg_smul]; abel
      have g6 : frob (-Y) = frob Y := by simp [frob]
      rw [g5, g6, g3] at g4
      nlinarith
    exact g1.trans (le_of_sq_le_sq (by linarith) (by norm_num))
  refine ⟨hpos, hF, ?_⟩
  have h6 := wr_le (sc := sc) (p := p) (k := k) hq hT hT' n hpos (by rw [hdiv]; exact h4)
    (by rw [hdiv]; exact h5)
  have h7 : dS (T ^ n) ((1 + η • X₀ e s t) * sF (T ^ n)) = 1 + η • X₀ e s t := by
    rw [dS_mul, dS_sF t0, mul_one]
  rw [hdiv, h7, ell_affine] at h6
  have h8 : frob ((1 + η • X₀ e s t) * sF (T ^ n)) ^ p ≤ 3 ^ p :=
    Real.rpow_le_rpow (frob_nonneg _) hF hp.le
  have h10 : cofN ((1 + η • X₀ e s t) * sF (T ^ n)) ^ (sc : ℝ) ≤ 9 ^ (sc : ℝ) :=
    Real.rpow_le_rpow (cofN_nonneg _) ((cofN_le_sq _).trans
      ((pow_le_pow_left₀ (frob_nonneg _) hF 2).trans (by norm_num))) sc.pos.le
  have h9 := mul_le_mul_of_nonneg_left (hψ e s t he hs ht) (n.cast_nonneg : (0 : ℝ) ≤ n)
  linarith

theorem ex_pos (hreg : Regime p sc q) : 0 < ex p q := by
  have hp := hreg.three_lt
  have hq := hreg.two_lt_q
  have h1 : 1 / 3 < 1 - 2 / p := by
    have : 2 / p < 2 / 3 := by gcongr
    linarith
  rw [ex]; nlinarith

/-- The mean of eight real upper bounds. -/
theorem mean8_le {G : M3 × M3 × ℝ → EReal}
    (h : ∀ x y, ∀ s : ℝ, 0 < s → s < 1 →
      G (s • x + (1 - s) • y) ≤ (s : EReal) * G x + ((1 - s : ℝ) : EReal) * G y)
    (f : ℝ → ℝ → ℝ → M3 × M3 × ℝ) {A B : ℝ}
    (hf : ∀ e s t : ℝ, e ^ 2 = 1 → s ^ 2 = 1 → t ^ 2 = 1 →
      G (f e s t) ≤ ((A + e * B : ℝ) : EReal)) :
    G (mean8 f) ≤ (A : EReal) := by
  have o : (1 : ℝ) ^ 2 = 1 := by norm_num
  have m : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have pair : ∀ s t : ℝ, s ^ 2 = 1 → t ^ 2 = 1 →
      G ((1 / 2 : ℝ) • f 1 s t + (1 / 2 : ℝ) • f (-1) s t) ≤ (A : EReal) := fun s t hs ht => by
    have := Polyconvex.midpoint h (hf 1 s t o hs ht) (hf (-1) s t m hs ht)
    rwa [show (A + 1 * B + (A + -1 * B)) / 2 = A by ring] at this
  have two : ∀ {x y : M3 × M3 × ℝ}, G x ≤ (A : EReal) → G y ≤ (A : EReal) →
      G ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ (A : EReal) := fun hx hy => by
    have := Polyconvex.midpoint h hx hy
    rwa [show (A + A) / 2 = A by ring] at this
  exact two (two (pair 1 1 o o) (pair 1 (-1) o m)) (two (pair (-1) 1 m o) (pair (-1) (-1) m m))

theorem not_decomposable (hreg : WeakRegime p sc q) (he : 0 < ex p q) (hk : 1 ≤ k) (hT : 0 < T) (hT' : T ≤ 1 / 100)
    (hkψ : ∀ X : M3, 0 ≤ bX X + k * VG (1 + X)) :
    ¬ ∃ (f : M3 → ℝ) (g : M3 → EReal), (∀ r : ℝ, ∃ C : ℝ, ∀ F : M3, frob F ≤ r → |f F| ≤ C) ∧
      PolyconvexE g ∧ ∀ F : M3, 0 < F.det →
        (cellZ p (objW p sc q k T) F : EReal) = (f F : EReal) + g F := by
  rintro ⟨f, g, hf, ⟨G, hbot, hG, hgG⟩, hdec⟩
  have hp : 3 < p := hreg.three_lt
  have hq : 0 < q := hreg.2.1
  obtain ⟨C, hC⟩ := hf 3
  obtain ⟨η, η0, η1, hψ⟩ := exists_eta hk
  obtain ⟨K, K0, hK⟩ := cellZ_ge (p := p) hq hk hT hT' hp hkψ
  -- the inequality for every `n`
  have key : ∀ n : ℕ, n * (6 * η ^ 2) ≤ 3 ^ p + 9 ^ (sc : ℝ) + 2 * C +
      n * (K * (T ^ n) ^ ex p q) * (n * bM) := by
    intro n
    have t0 : 0 < T ^ n := by positivity
    have t1 : T ^ n ≤ 1 := pow_le_one₀ hT.le (by linarith)
    have hd : 0 < (sF (T ^ n)).det := by rw [det_sF t0]; exact t0
    set J := (T ^ n) ^ (-q) * ell q 1 with hJ
    have up := mean8_le hG (fun e s t => ((1 + η • X₀ e s t) * sF (T ^ n),
        cofM ((1 + η • X₀ e s t) * sF (T ^ n)), ((1 + η • X₀ e s t) * sF (T ^ n)).det))
      (A := 3 ^ p + 9 ^ (sc : ℝ) + J + n * (bM - 6 * η ^ 2) + C)
      (B := (T ^ n) ^ (-q) * (ell q 1 - ell q 0) * (8 * η + 36 * η ^ 3) +
        n * (2 * trS (η • X₀ 1 1 1))) fun e s t he hs ht => by
      obtain ⟨h1, h2, h3⟩ := value_le (p := p) hq hT hT' (by linarith) η0 η1 hψ n he hs ht
      set F := (1 + η • X₀ e s t) * sF (T ^ n) with hF
      rw [← hgG]
      have h4 : (cellZ p (objW p sc q k T) F : EReal) ≤ ((wr p sc q k T F : ℝ) : EReal) := by
        have h5 : cellZ p (objW p sc q k T) F ≤ ENNReal.ofReal (wr p sc q k T F) :=
          (cellZ_le p _ F).trans (le_of_eq (if_pos h1))
        have h6 : 0 ≤ wr p sc q k T F :=
          (Hr_nonneg p sc q h1).trans (wr_bounds (p := p) hq hk hT hT' h1).1
        refine (EReal.coe_ennreal_le_coe_ennreal_iff.2 h5).trans (le_of_eq ?_)
        rw [EReal.coe_ennreal_ofReal, max_eq_left h6]
      rw [hdec F h1] at h4
      have h7 := (abs_le.1 (hC F h2)).1
      have h8 : g F ≤ ((wr p sc q k T F - f F : ℝ) : EReal) := by
        induction hg : g F with
        | bot => exact bot_le
        | top => rw [hg, EReal.coe_add_top] at h4; exact absurd h4 (not_le.2 (EReal.coe_lt_top _))
        | coe y =>
          rw [hg, ← EReal.coe_add, EReal.coe_le_coe_iff] at h4
          rw [EReal.coe_le_coe_iff]; linarith
      refine h8.trans ?_
      rw [EReal.coe_le_coe_iff]; linarith
    rw [mean8_minors, ← hgG] at up
    -- the lower bound
    have low := EReal.coe_ennreal_le_coe_ennreal_iff.2 (hK n)
    rw [hdec _ hd, EReal.coe_ennreal_ofReal] at low
    have low' := (EReal.coe_le_coe_iff.2 (le_max_left (J + n * bM -
      n * (K * (T ^ n) ^ ex p q) * (n * bM)) 0)).trans low
    have h2 : frob (sF (T ^ n)) ≤ 3 := by
      have h3 := frob_mul_sF_le t0 t1 1
      rw [one_mul] at h3
      refine h3.trans (le_of_sq_le_sq ?_ (by norm_num))
      rw [frob_sq']; simp; norm_num
    have h7 := (abs_le.1 (hC _ h2)).2
    have h8 := add_le_add_right up ((f (sF (T ^ n)) : ℝ) : EReal)
    have h9 := low'.trans h8
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h9
    linarith
  -- the limit
  have hT1 : T ^ ex p q < 1 := Real.rpow_lt_one hT.le (by linarith) he
  have hT0 : 0 < T ^ ex p q := by positivity
  have lim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (show |T ^ ex p q| < 1 by rw [abs_of_pos hT0]; exact hT1)).const_mul (K * bM)
  rw [mul_zero] at lim
  have hη2 : 0 < 6 * η ^ 2 := by positivity
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hη2
  obtain ⟨n, h2, h3⟩ := ((lim.eventually (gt_mem_nhds zero_lt_one)).and
    (h1.eventually_gt_atTop (3 ^ p + 9 ^ (sc : ℝ) + 2 * C + 1))).exists
  have h4 := key n
  have e : (T ^ n) ^ ex p q = (T ^ ex p q) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_mul hT.le,
      mul_comm]
  rw [e] at h4
  have e2 : n * (K * (T ^ ex p q) ^ n) * (n * bM) =
      K * bM * ((n : ℝ) ^ 2 * (T ^ ex p q) ^ n) := by ring
  rw [e2] at h4
  linarith

/-- **Example 3**, for `2/s + 1/q < 1`, under the additional condition `2/3 < q (1 - 2/p)`, which is
`0 < ex p q`. This condition holds for `q ≥ 2`, and it follows from `3/s + 2/q < 1`. -/
theorem exists_frameIndifferent_of (hreg : WeakRegime p sc q) (he : 0 < ex p q) :
    ∃ W : M3 → ℝ≥0∞,
      ContinuousOn W {F : M3 | 0 < F.det} ∧
      (∀ F : M3, W F = ⊤ ↔ ¬ 0 < F.det) ∧
      (∀ R F : M3, R.transpose * R = 1 → R.det = 1 →
        W (R * F) = W F ∧ cellZ p W (R * F) = cellZ p W F) ∧
      Bounds p sc q W ∧ Bounds p sc q (cellZ p W) ∧
      (∀ F : M3, 0 < F.det → cellZ p (cellZ p W) F = cellZ p W F) ∧
      ¬ ∃ (f : M3 → ℝ) (g : M3 → EReal), (∀ r : ℝ, ∃ C : ℝ, ∀ F : M3, frob F ≤ r → |f F| ≤ C) ∧
        PolyconvexE g ∧ ∀ F : M3, 0 < F.det → (cellZ p W F : EReal) = (f F : EReal) + g F := by
  have hp : 3 < p := hreg.three_lt
  have hq : 0 < q := hreg.2.1
  obtain ⟨k, hk, hkψ⟩ := exists_k
  have hT : (0 : ℝ) < 1 / 100 := by norm_num
  have hB := bounds_objW (sc := sc) (p := p) hq hk hT le_rfl (by linarith)
  refine ⟨objW p sc q k (1 / 100), continuousOn_objW hq hT le_rfl (by linarith), fun F => ?_,
    fun R F h1 h2 => ⟨objW_rot h1 h2 F, cellZ_objW_rot h1 h2 F⟩, hB, bounds_cellZ hp hq hB,
    fun F hF => cellZ_cellZ hreg hB hF, not_decomposable hreg he hk hT le_rfl hkψ⟩
  by_cases hF : 0 < F.det
  · simp [objW, hF]
  · simp [objW, hF]

/-- `Z_p W` is not polyconvex. This is the case `f = 0`. -/
theorem not_polyconvex_of_not_sum {V : M3 → ℝ≥0∞}
    (h : ¬ ∃ (f : M3 → ℝ) (g : M3 → EReal),
      (∀ r : ℝ, ∃ C : ℝ, ∀ F : M3, frob F ≤ r → |f F| ≤ C) ∧
        PolyconvexE g ∧ ∀ F : M3, 0 < F.det → (V F : EReal) = (f F : EReal) + g F) :
    ¬ Polyconvex V := fun hV =>
  h ⟨fun _ => 0, fun F => (V F : EReal), fun _ => ⟨0, fun _ _ => by simp⟩, hV, fun F _ => by simp⟩

/-- **Example 3.** There exists a density `W`, continuous and finite on `GL⁺(3)` and infinite
elsewhere, with the following properties.
* `W` and `Z_p W` are frame-indifferent.
* `W` and `Z_p W` satisfy the growth condition, and `Z_p (Z_p W) = Z_p W` on `GL⁺(3)`.
* `Z_p W` is not on `GL⁺(3)` the sum of a function bounded on the bounded sets and of a polyconvex
  function with values in `]-∞, ∞]`. -/
theorem exists_frameIndifferent (hreg : Regime p sc q) :
    ∃ W : M3 → ℝ≥0∞,
      ContinuousOn W {F : M3 | 0 < F.det} ∧
      (∀ F : M3, W F = ⊤ ↔ ¬ 0 < F.det) ∧
      (∀ R F : M3, R.transpose * R = 1 → R.det = 1 →
        W (R * F) = W F ∧ cellZ p W (R * F) = cellZ p W F) ∧
      Bounds p sc q W ∧ Bounds p sc q (cellZ p W) ∧
      (∀ F : M3, 0 < F.det → cellZ p (cellZ p W) F = cellZ p W F) ∧
      ¬ ∃ (f : M3 → ℝ) (g : M3 → EReal), (∀ r : ℝ, ∃ C : ℝ, ∀ F : M3, frob F ≤ r → |f F| ≤ C) ∧
        PolyconvexE g ∧ ∀ F : M3, 0 < F.det → (cellZ p W F : EReal) = (f F : EReal) + g F :=
  exists_frameIndifferent_of hreg.weak (ex_pos hreg)

end DetCofPos.Paper
