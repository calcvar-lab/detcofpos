import DetCofPos.Common.Sobolev

/-!
# Densities, energies, and the two values `Z_p W (F)` and `B W (F)`

Definitions of the introduction of the article.

* `H` is the model density `|F|^p + |cof F|^s + (det F)^{-q}`, with the value `∞` where `det ≤ 0`.
  The norm is the Frobenius norm. The exponent `s` of the article is written `sc`. Its type `CofExp`
  is the half-line `[1, ∞[`.
* `Regime p sc q` is the condition `p > 3`, `q > 0`, `3/s + 2/q < 1`. The article assumes the weaker
  condition `2/s + 1/q < 1`, which is `WeakRegime` (`DetCofPos/Weak/Regime.lean`).
* `Bounds p sc q W` is the two-sided bound `c₀ (1 + H) ≤ 1 + W ≤ C₀ (1 + H)` with `W` Borel.
* `cellZ p W F` is `Z_p W (F)` and `relB p W F` is `B W (F)`.

Proved here: the interface between the bounds on `W` and its form at one matrix
(`Bounds.at_matrix`), and `B W (F) ≤ W (F)` (`relB_le`).

`frob`, `frob_mul_le` and `one_add_H_mul_le` come from `BoundedDistortion/Distortion.lean` of the
project Bounded-distortion-lean, `hasWeakGrad_of_contDiff` from
`Homogenization/AffSobolev.lean` (Apache License 2.0, see `NOTICE`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace DetCofPos

/-- Real `3 × 3` matrices. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The Euclidean norm on `ℝ³ = Sp 3`. -/
noncomputable def eN (x : Sp 3) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖

/-- The Frobenius norm. -/
noncomputable def frob (A : M3) : ℝ := √(∑ i, ∑ j, A i j ^ 2)

/-- The exponents of the cofactor term: the real numbers `s ≥ 1`. -/
abbrev CofExp := {s : ℝ // 1 ≤ s}

/-- The Frobenius norm of the matrix of cofactors, `|cof A|`. The matrix of cofactors is the
transpose of the adjugate, and the two have the same Frobenius norm. -/
noncomputable def cofN (A : M3) : ℝ := frob A.adjugate

/-- The real value `|A|^p + |cof A|^s + (det A)^{-q}`, used where `det A > 0`. -/
noncomputable def Hr (p : ℝ) (sc : CofExp) (q : ℝ) (A : M3) : ℝ :=
  frob A ^ p + cofN A ^ (sc : ℝ) + A.det ^ (-q)

/-- The function `H` of the article: `|A|^p + |cof A|^s + (det A)^{-q}` if `det A > 0`, and `∞`
otherwise. -/
noncomputable def H (p : ℝ) (sc : CofExp) (q : ℝ) (A : M3) : ℝ≥0∞ :=
  if 0 < A.det then ENNReal.ofReal (Hr p sc q A) else ⊤

/-- The condition of an earlier version of the article: `p > 3`, `q > 0` and `3/s + 2/q < 1`. -/
def Regime (p : ℝ) (sc : CofExp) (q : ℝ) : Prop := 3 < p ∧ 0 < q ∧ 3 / (sc : ℝ) + 2 / q < 1

theorem CofExp.pos (sc : CofExp) : 0 < (sc : ℝ) := lt_of_lt_of_le one_pos sc.2

theorem Regime.three_lt {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q) : 3 < p := h.1

theorem Regime.p_pos {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q) : 0 < p := by
  linarith [h.1]

theorem Regime.q_pos {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q) : 0 < q := h.2.1

/-- In the regime, `s > 3`. -/
theorem Regime.three_lt_sc {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q) : 3 < (sc : ℝ) := by
  obtain ⟨-, hq, h⟩ := h
  have h2 : 0 < 2 / q := by positivity
  have h1 : 3 / (sc : ℝ) < 1 := by linarith
  rwa [div_lt_one sc.pos] at h1

/-- In the regime, `q > 2`. -/
theorem Regime.two_lt_q {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q) : 2 < q := by
  obtain ⟨-, hq, h⟩ := h
  have h2 : 0 < 3 / (sc : ℝ) := div_pos (by norm_num) sc.pos
  have h1 : 2 / q < 1 := by linarith
  rwa [div_lt_one hq] at h1

/-- `W` is Borel and `c₀ (1 + H) ≤ 1 + W ≤ C₀ (1 + H)` with `0 < c₀` and `C₀ < ∞`. -/
def Bounds (p : ℝ) (sc : CofExp) (q : ℝ) (W : M3 → ℝ≥0∞) : Prop :=
  Measurable[borel M3] W ∧ ∃ c₀ C₀ : ℝ≥0, 0 < c₀ ∧
    ∀ A, c₀ * (1 + H p sc q A) ≤ 1 + W A ∧ 1 + W A ≤ C₀ * (1 + H p sc q A)

/-- The matrix of the weak gradient. -/
def gradM {p : ℝ≥0∞} {Ω : Set (Sp 3)} (u : W1p 3 3 p Ω) (x : Sp 3) : M3 :=
  LinearMap.toMatrix' (u.grad x : Sp 3 →ₗ[ℝ] Tgt 3)

/-- The open unit cube `Q = ]0,1[³`. -/
def unitQ : Set (Sp 3) := Set.pi univ fun _ => Ioo 0 1

/-- `u ∈ W^{1,p}_0(Ω)`: limit in `W^{1,p}` of smooth maps with compact support in `Ω`. -/
def IsW1p0 {p : ℝ≥0∞} {Ω : Set (Sp 3)} (u : W1p 3 3 p Ω) : Prop :=
  ∃ φ : ℕ → Sp 3 → Tgt 3,
    (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Ω) ∧
    Tendsto (fun n => eLpNorm (φ n - u.toFun) p (volume.restrict Ω)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fderiv ℝ (φ n) - u.grad) p (volume.restrict Ω)) atTop (𝓝 0)

/-- `E_F (id + ζ) = ∫_Q W (F (I + Dζ))`. -/
noncomputable def cellEnergy (W : M3 → ℝ≥0∞) (F : M3) {p : ℝ≥0∞} (ζ : W1p 3 3 p unitQ) : ℝ≥0∞ :=
  ∫⁻ x in unitQ, W (F * (1 + gradM ζ x))

/-- `E_F (u) = ∫_Q W (F ∇u)`. -/
noncomputable def energyAt (W : M3 → ℝ≥0∞) (F : M3) {p : ℝ≥0∞} (u : W1p 3 3 p unitQ) : ℝ≥0∞ :=
  ∫⁻ x in unitQ, W (F * gradM u x)

/-- `Z_p W (F)`: the infimum of `E_F` over `id + W^{1,p}_0(Q; ℝ³)`. -/
noncomputable def cellZ (p : ℝ) (W : M3 → ℝ≥0∞) (F : M3) : ℝ≥0∞ :=
  ⨅ (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ) (_ : IsW1p0 ζ), cellEnergy W F ζ

/-- `u_j ⇀ id` in `W^{1,p}(Q; ℝ³)`. -/
def TendsToId {p : ℝ≥0∞} (u : ℕ → W1p 3 3 p unitQ) : Prop :=
  WeakLpTendsto p unitQ (fun j => (u j).toFun) (fun x => x) ∧
    WeakLpTendsto p unitQ (fun j => (u j).grad) (fun _ => ContinuousLinearMap.id ℝ (Sp 3))

/-- `B W (F)`: the infimum of `liminf_j E_F (u_j)` over the sequences `u_j ⇀ id` in
`W^{1,p}(Q; ℝ³)`. -/
noncomputable def relB (p : ℝ) (W : M3 → ℝ≥0∞) (F : M3) : ℝ≥0∞ :=
  ⨅ (u : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ) (_ : TendsToId u),
    liminf (fun j => energyAt W F (u j)) atTop

/-! ## The bounds on `W` at a matrix `F` -/

theorem frob_nonneg (A : M3) : 0 ≤ frob A := Real.sqrt_nonneg _

theorem frob_sq (A : M3) : frob A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := Real.sq_sqrt (by positivity)

theorem frob_mul_le (A B : M3) : frob (A * B) ≤ frob A * frob B := by
  apply le_of_sq_le_sq _ (mul_nonneg (frob_nonneg A) (frob_nonneg B))
  rw [mul_pow, frob_sq, frob_sq, frob_sq]
  calc ∑ i, ∑ k, (A * B) i k ^ 2
      ≤ ∑ i, ∑ k, (∑ j, A i j ^ 2) * ∑ j, B j k ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        rw [Matrix.mul_apply]
        exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ i, ∑ j, A i j ^ 2) * ∑ j, ∑ k, B j k ^ 2 := by
        rw [Finset.sum_comm (f := fun j k => B j k ^ 2), Finset.sum_mul]
        simp_rw [Finset.mul_sum]

theorem cofN_nonneg (A : M3) : 0 ≤ cofN A := frob_nonneg _

theorem cofN_mul_le (A B : M3) : cofN (A * B) ≤ cofN A * cofN B := by
  rw [cofN, Matrix.adjugate_mul_distrib, mul_comm (cofN A)]
  exact frob_mul_le _ _

theorem frob_smul (c : ℝ) (A : M3) : frob (c • A) = |c| * frob A := by
  have h : frob (c • A) ^ 2 = (|c| * frob A) ^ 2 := by
    rw [mul_pow, frob_sq, frob_sq, sq_abs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
  exact (sq_eq_sq₀ (frob_nonneg _) (mul_nonneg (abs_nonneg _) (frob_nonneg _))).1 h

/-- `|cof A| = |A⁻¹| det A` if `det A > 0`. -/
theorem cofN_eq {A : M3} (hA : 0 < A.det) : cofN A = A.det * frob A⁻¹ := by
  rw [Matrix.inv_def, frob_smul, Ring.inverse_eq_inv', abs_of_pos (inv_pos.2 hA), cofN,
    ← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]

/-- `|cof A| ≤ |A|²`. -/
theorem cofN_le_sq (A : M3) : cofN A ≤ frob A ^ 2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [cofN, frob_sq, frob_sq, Matrix.adjugate_fin_three]
  simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  generalize A 0 0 = a, A 0 1 = b, A 0 2 = c, A 1 0 = d, A 1 1 = e, A 1 2 = f, A 2 0 = g,
    A 2 1 = h, A 2 2 = i
  have hx : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  have hy : 0 ≤ d ^ 2 + e ^ 2 + f ^ 2 := by positivity
  have hz : 0 ≤ g ^ 2 + h ^ 2 + i ^ 2 := by positivity
  linarith [mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz, mul_nonneg hx hx,
    mul_nonneg hy hy, mul_nonneg hz hz, sq_nonneg (a * d + b * e + c * f),
    sq_nonneg (d * g + e * h + f * i), sq_nonneg (a * g + b * h + c * i)]

theorem Hr_nonneg (p : ℝ) (sc : CofExp) (q : ℝ) {A : M3} (hA : 0 < A.det) : 0 ≤ Hr p sc q A :=
  add_nonneg (add_nonneg (Real.rpow_nonneg (frob_nonneg A) p) (Real.rpow_nonneg (cofN_nonneg A) _))
    (Real.rpow_nonneg hA.le _)

/-- `1 + H (AB) ≤ (1 + H (A)) (1 + H (B))`, for the real values. -/
theorem one_add_Hr_mul_le {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 0 ≤ p) {A B : M3} (hA : 0 < A.det)
    (hB : 0 < B.det) :
    1 + Hr p sc q (A * B) ≤ (1 + Hr p sc q A) * (1 + Hr p sc q B) := by
  have h1 : frob (A * B) ^ p ≤ frob A ^ p * frob B ^ p := by
    rw [← Real.mul_rpow (frob_nonneg A) (frob_nonneg B)]
    exact Real.rpow_le_rpow (frob_nonneg _) (frob_mul_le A B) hp
  have h3 : cofN (A * B) ^ (sc : ℝ) ≤ cofN A ^ (sc : ℝ) * cofN B ^ (sc : ℝ) := by
    rw [← Real.mul_rpow (cofN_nonneg A) (cofN_nonneg B)]
    exact Real.rpow_le_rpow (cofN_nonneg _) (cofN_mul_le A B) sc.pos.le
  have h2 : (A * B).det ^ (-q) = A.det ^ (-q) * B.det ^ (-q) := by
    rw [det_mul, Real.mul_rpow hA.le hB.le]
  have a1 := Real.rpow_nonneg (frob_nonneg A) p
  have a2 := Real.rpow_nonneg (frob_nonneg B) p
  have a3 := Real.rpow_nonneg hA.le (-q)
  have a4 := Real.rpow_nonneg hB.le (-q)
  have a5 := Real.rpow_nonneg (cofN_nonneg A) (sc : ℝ)
  have a6 := Real.rpow_nonneg (cofN_nonneg B) (sc : ℝ)
  simp only [Hr, h2]
  nlinarith [mul_nonneg a1 a4, mul_nonneg a3 a2, mul_nonneg a1 a6, mul_nonneg a5 a2,
    mul_nonneg a5 a4, mul_nonneg a3 a6]

theorem H_of_pos {p : ℝ} {sc : CofExp} {q : ℝ} {A : M3} (hA : 0 < A.det) : H p sc q A =
    ENNReal.ofReal (Hr p sc q A) :=
  if_pos hA

theorem H_of_nonpos {p : ℝ} {sc : CofExp} {q : ℝ} {A : M3} (hA : ¬ 0 < A.det) : H p sc q A = ⊤ :=
    if_neg hA

theorem one_add_H_of_pos {p : ℝ} {sc : CofExp} {q : ℝ} {A : M3} (hA : 0 < A.det) :
    1 + H p sc q A = ENNReal.ofReal (1 + Hr p sc q A) := by
  rw [H_of_pos hA, ENNReal.ofReal_add zero_le_one (Hr_nonneg p sc q hA), ENNReal.ofReal_one]

/-- `1 + H (AB) ≤ (1 + H (A)) (1 + H (B))` for `det A > 0` and every `B`. -/
theorem one_add_H_mul_le {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 0 ≤ p) {A : M3} (hA : 0 < A.det) (B :
    M3) :
    1 + H p sc q (A * B) ≤ (1 + H p sc q A) * (1 + H p sc q B) := by
  by_cases hB : 0 < B.det
  · have hAB : 0 < (A * B).det := by rw [det_mul]; exact mul_pos hA hB
    rw [one_add_H_of_pos hAB, one_add_H_of_pos hA, one_add_H_of_pos hB,
      ← ENNReal.ofReal_mul (by linarith [Hr_nonneg p sc q hA])]
    exact ENNReal.ofReal_le_ofReal (one_add_Hr_mul_le hp hA hB)
  · rw [H_of_nonpos hB, add_top, ENNReal.mul_top (by simp)]
    exact le_top

/-- **Interface with [RT], condition (1).** If `W` satisfies the bounds and `det F > 0`, then
`C_F⁻¹ (1 + H (G)) ≤ 1 + W (F G) ≤ C_F (1 + H (G))` for every `G`, with `1 ≤ C_F < ∞`. -/
theorem Bounds.at_matrix {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 0 ≤ p) {W : M3 → ℝ≥0∞} (hW : Bounds p
    sc q W) {F : M3}
    (hF : 0 < F.det) : ∃ CF : ℝ≥0, 1 ≤ CF ∧ ∀ G : M3,
      1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G) := by
  obtain ⟨-, c₀, C₀, hc₀, h⟩ := hW
  have hu : IsUnit F.det := (ne_of_gt hF).isUnit
  have hFi : 0 < (F⁻¹).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.2 hF
  set a : ℝ≥0 := (1 + Hr p sc q F).toNNReal with ha
  set b : ℝ≥0 := (1 + Hr p sc q F⁻¹).toNNReal with hb
  have haE : 1 + H p sc q F = a := one_add_H_of_pos hF
  have hbE : 1 + H p sc q F⁻¹ = b := one_add_H_of_pos hFi
  refine ⟨1 + C₀ * a + b * c₀⁻¹, by
    rw [add_assoc]; exact le_self_add, fun G => ⟨?_, ?_⟩⟩
  · have h1 : 1 + H p sc q G ≤ b * (1 + H p sc q (F * G)) := by
      have := one_add_H_mul_le (sc := sc) (q := q) hp hFi (F * G)
      rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, hbE] at this
    have h2 : 1 + H p sc q (F * G) ≤ (c₀⁻¹ : ℝ≥0) * (1 + W (F * G)) := by
      have := mul_le_mul_right (h (F * G)).1 ((c₀⁻¹ : ℝ≥0) : ℝ≥0∞)
      rwa [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hc₀.ne', ENNReal.coe_one,
        one_mul] at this
    calc 1 + H p sc q G ≤ b * ((c₀⁻¹ : ℝ≥0) * (1 + W (F * G))) := h1.trans (by gcongr)
      _ = ((b * c₀⁻¹ : ℝ≥0) : ℝ≥0∞) * (1 + W (F * G)) := by rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ _ := by
        gcongr
        exact le_add_self
  · calc 1 + W (F * G) ≤ C₀ * (1 + H p sc q (F * G)) := (h _).2
      _ ≤ C₀ * (a * (1 + H p sc q G)) := by
        gcongr; rw [← haE]; exact one_add_H_mul_le hp hF G
      _ = ((C₀ * a : ℝ≥0) : ℝ≥0∞) * (1 + H p sc q G) := by rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ _ := by
        gcongr
        rw [add_right_comm]; exact le_add_self

/-- `W (F) < ∞` when `det F > 0`. -/
theorem Bounds.lt_top {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} (hW : Bounds p sc q W) {F :
    M3} (hF : 0 < F.det) :
    W F < ⊤ := by
  obtain ⟨-, c₀, C₀, -, h⟩ := hW
  have h1 : 1 + W F < ⊤ := (h F).2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (by
    rw [one_add_H_of_pos hF]; exact ENNReal.ofReal_lt_top))
  exact lt_of_le_of_lt le_add_self h1

/-- `Z_p W (F) = W (F)` gives condition (2) of [RT]. -/
theorem le_cellEnergy_of_cellZ_eq {p : ℝ} {W : M3 → ℝ≥0∞} {F : M3} (hZ : cellZ p W F = W F)
    (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ) (hζ : IsW1p0 ζ) : W F ≤ cellEnergy W F ζ :=
  hZ ▸ iInf₂_le ζ hζ

/-! ## The identity map, and `B W (F) ≤ W (F)` -/

/-- A smooth map has its derivative as weak gradient. -/
theorem hasWeakGrad_of_contDiff {N m : ℕ} {φ : Sp N → Tgt m} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (U : Set (Sp N)) : HasWeakGrad U φ (fderiv ℝ φ) := by
  intro ψ hψ hψc _ v
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (v := v)
    (f := ψ) (g := φ) ?_ ?_ ?_ (fun x _ => hψd x) (fun x _ => hφd x)
  · rw [h, neg_neg]
  · exact (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      hφ.continuous).integrable_of_hasCompactSupport ((hψc.fderiv_apply (𝕜 := ℝ) v).smul_right)
  · exact (hψ.continuous.smul ((hφ.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hψc.smul_right
  · exact (hψ.continuous.smul hφ.continuous).integrable_of_hasCompactSupport hψc.smul_right

theorem unitQ_eq : unitQ = Set.pi univ fun _ : Fin 3 => Ioo (0 : ℝ) 1 := rfl

theorem volume_unitQ : volume unitQ = 1 := by
  rw [unitQ_eq, Real.volume_pi_Ioo]; simp

instance : IsFiniteMeasure (volume.restrict unitQ) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitQ]; exact ENNReal.one_lt_top⟩

/-- The identity as an element of `W^{1,p}(Q; ℝ³)`. -/
noncomputable def idW (p : ℝ≥0∞) : W1p 3 3 p unitQ where
  toFun := fun x => x
  grad := fun _ => ContinuousLinearMap.id ℝ (Sp 3)
  memLp := by
    refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
    refine (ae_restrict_mem (by exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).mono ?_
    intro x hx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have := hx i (mem_univ i)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  memLp_grad := memLp_const _
  weak := by
    have h := hasWeakGrad_of_contDiff (N := 3) (m := 3) (φ := fun x => x) contDiff_id unitQ
    have h2 : fderiv ℝ (fun x : Sp 3 => x) = fun _ => ContinuousLinearMap.id ℝ (Sp 3) := by
      funext x; exact fderiv_fun_id
    rwa [h2] at h

theorem gradM_idW (p : ℝ≥0∞) (x : Sp 3) : gradM (idW p) x = 1 := by
  simp [gradM, idW]

/-- The constant sequence gives `B W (F) ≤ W (F)`. -/
theorem relB_le (p : ℝ) (W : M3 → ℝ≥0∞) (F : M3) : relB p W F ≤ W F := by
  have h0 : TendsToId fun _ => idW (ENNReal.ofReal p) :=
    ⟨fun _ _ _ _ => tendsto_const_nhds, fun _ _ _ _ => tendsto_const_nhds⟩
  refine (iInf₂_le (fun _ => idW (ENNReal.ofReal p)) h0).trans (le_of_eq ?_)
  simp only [energyAt, gradM_idW, mul_one, lintegral_const, Measure.restrict_apply_univ,
    volume_unitQ, liminf_const]

end DetCofPos
