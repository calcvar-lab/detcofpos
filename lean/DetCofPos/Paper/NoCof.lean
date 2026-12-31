import DetCofPos.Paper.Strong
import DetCofPos.Paper.Objective

/-!
# The growth without the cofactor term

The growth condition with `|F|^p + (det F)^{-q}` is the growth condition of the article with
`s = p / 2`, since `|cof F| ≤ |F|²`, and `2/s + 1/q < 1` is then `4/p + 1/q < 1`. The theorems of
the project therefore contain the case without the term in `cof F`.

* `HDet`, `BoundsDet`, `RegimeDet`, `VClassDet`, `fillJDet`, `PhiNDet`: the definitions without the
  cofactor term.
* `boundsDet_iff`: `BoundsDet p q W` is equivalent to `Bounds p (p/2) q W`.
* `regimeDet_iff`: `RegimeDet p q` is equivalent to `WeakRegime p (p/2) q`, for `p > 3`.
* `regimeDet_of_six`: `6/p + 2/q < 1` implies `RegimeDet p q`.
* `det_relB`, `det_lsc`, `det_lsc_iff`, `det_relax`, `det_rtFilling`, `det_iSup`,
  `det_exists_minimizer`, `det_pos_of_minimizer_det`, `det_envelope`, `det_strong_liminf`,
  `det_relaxed_min`, `det_lsc_of_relB_eq`: the theorems, the corollaries and Proposition 1.
* `cellZ_HDet`: `Z_p H = H` on `GL⁺(3)`.
* `det_exists_nonpolyconvex`, `det_exists_frameIndifferent`: the two examples.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p q : ℝ} {W : M3 → ℝ≥0∞} {Ω : Set (Sp 3)}

/-! ## Definitions -/

/-- The function `|A|^p + (det A)^{-q}` if `det A > 0`, and `∞` otherwise. -/
noncomputable def HDet (p q : ℝ) (A : M3) : ℝ≥0∞ :=
  if 0 < A.det then ENNReal.ofReal (frob A ^ p + A.det ^ (-q)) else ⊤

/-- The condition `p, q > 0` and `4/p + 1/q < 1`. -/
def RegimeDet (p q : ℝ) : Prop := 0 < p ∧ 0 < q ∧ 4 / p + 1 / q < 1

/-- `W` is Borel and `c₀ (1 + HDet) ≤ 1 + W ≤ C₀ (1 + HDet)` with `0 < c₀` and `C₀ < ∞`. -/
def BoundsDet (p q : ℝ) (W : M3 → ℝ≥0∞) : Prop :=
  Measurable[borel M3] W ∧ ∃ c₀ C₀ : ℝ≥0, 0 < c₀ ∧
    ∀ A, c₀ * (1 + HDet p q A) ≤ 1 + W A ∧ 1 + W A ≤ C₀ * (1 + HDet p q A)

/-- The class `V(T, δ)` without the cofactor term. -/
def VClassDet (p q : ℝ) (T : ℝ≥0∞) (δ : ℝ) : Set (W1p 3 3 (ENNReal.ofReal p) shellC) :=
  {h | Oriented h ∧ (∀ x ∈ shellC, eN (h.toFun x - x) ≤ δ) ∧
    ∫⁻ x in shellC, HDet p q (gradM h x) ≤ T}

/-- The functional `J` without the cofactor term. -/
noncomputable def fillJDet (p q : ℝ) (h : W1p 3 3 (ENNReal.ofReal p) shellC) : ℝ≥0∞ :=
  ⨅ (g : W1p 3 3 (ENNReal.ofReal p) unitBall) (_ : Fills g h),
    ∫⁻ x in unitBall, HDet p q (gradM g x)

/-- The class `V_N(T, δ)` without the cofactor term. -/
def VNClassDet (p q : ℝ) (N : ℕ) (T : ℝ≥0∞) (δ : ℝ) : Set (W1p 3 3 (ENNReal.ofReal p) shellC) :=
  {h ∈ VClassDet p q T δ | ∀ D, IsCube (1 / N) D →
    ∫⁻ x in D ∩ shellC, HDet p q (gradM h x) ≤ T / (N : ℝ≥0∞) ^ 3}

/-- `Φ_N(T, δ)` without the cofactor term. -/
noncomputable def PhiNDet (p q : ℝ) (N : ℕ) (T : ℝ≥0∞) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ h ∈ VNClassDet p q N T δ, fillJDet p q h

/-! ## The exponent `s = p / 2` -/

/-- The exponent `s = p / 2`. -/
noncomputable def halfExp (p : ℝ) (hp : 3 < p) : CofExp := ⟨p / 2, by linarith⟩

theorem RegimeDet.four_lt (h : RegimeDet p q) : 4 < p := by
  obtain ⟨hp, hq, h⟩ := h
  have h2 : 0 < 1 / q := by positivity
  have h1 : 4 / p < 1 := by linarith
  rwa [div_lt_one hp] at h1

theorem RegimeDet.three_lt (h : RegimeDet p q) : 3 < p := by linarith [h.four_lt]

/-- For `s = p / 2`, the condition `2/s + 1/q < 1` is `4/p + 1/q < 1`. -/
theorem regimeDet_iff (hp : 3 < p) : RegimeDet p q ↔ WeakRegime p (halfExp p hp) q := by
  have e : 2 / (p / 2) = 4 / p := by rw [div_div_eq_mul_div]; norm_num
  change (0 < p ∧ 0 < q ∧ 4 / p + 1 / q < 1) ↔ (3 < p ∧ 0 < q ∧ 2 / (p / 2) + 1 / q < 1)
  rw [e]
  exact ⟨fun h => ⟨hp, h.2⟩, fun h => ⟨by linarith, h.2⟩⟩

theorem RegimeDet.regime (h : RegimeDet p q) : WeakRegime p (halfExp p h.three_lt) q :=
  (regimeDet_iff h.three_lt).1 h

/-- The condition `6/p + 2/q < 1` implies `4/p + 1/q < 1`. -/
theorem regimeDet_of_six (hp : 0 < p) (hq : 0 < q) (h : 6 / p + 2 / q < 1) : RegimeDet p q := by
  refine ⟨hp, hq, ?_⟩
  have h1 : 0 < 1 / p := by positivity
  have h2 : 0 < 1 / q := by positivity
  have e1 : 6 / p = 6 * (1 / p) := by ring
  have e2 : 2 / q = 2 * (1 / q) := by ring
  have e3 : 4 / p = 4 * (1 / p) := by ring
  rw [e1, e2] at h
  rw [e3]
  linarith

theorem HDet_of_pos {A : M3} (hA : 0 < A.det) :
    HDet p q A = ENNReal.ofReal (frob A ^ p + A.det ^ (-q)) := if_pos hA

theorem HDet_of_nonpos {A : M3} (hA : ¬ 0 < A.det) : HDet p q A = ⊤ := if_neg hA

theorem HDet_le_H (sc : CofExp) (A : M3) : HDet p q A ≤ H p sc q A := by
  by_cases hA : 0 < A.det
  · rw [HDet_of_pos hA, H_of_pos hA, Hr]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [Real.rpow_nonneg (cofN_nonneg A) (sc : ℝ)])
  · rw [H_of_nonpos hA]; exact le_top

theorem H_le_two_HDet (hp : 3 < p) (A : M3) : H p (halfExp p hp) q A ≤ 2 * HDet p q A := by
  by_cases hA : 0 < A.det
  · have h1 : cofN A ^ (p / 2) ≤ frob A ^ p := by
      calc cofN A ^ (p / 2) ≤ (frob A ^ 2) ^ (p / 2) :=
            Real.rpow_le_rpow (cofN_nonneg A) (cofN_le_sq A) (by linarith)
        _ = frob A ^ p := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (frob_nonneg A)]
            congr 1; push_cast; ring
    have h2 := Real.rpow_nonneg hA.le (-q)
    rw [HDet_of_pos hA, H_of_pos hA, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    change frob A ^ p + cofN A ^ (p / 2) + A.det ^ (-q) ≤ _
    linarith
  · rw [HDet_of_nonpos hA, ENNReal.mul_top two_ne_zero]; exact le_top

theorem one_add_H_le (hp : 3 < p) (A : M3) :
    1 + H p (halfExp p hp) q A ≤ 2 * (1 + HDet p q A) := by
  rw [mul_add, mul_one]
  exact add_le_add one_le_two (H_le_two_HDet hp A)

/-- **The two growth conditions are equivalent for `s = p / 2`.** -/
theorem boundsDet_iff (hp : 3 < p) : BoundsDet p q W ↔ Bounds p (halfExp p hp) q W := by
  constructor
  · rintro ⟨hm, c, C, hc, h⟩
    refine ⟨hm, c / 2, C, by positivity, fun A => ⟨?_, (h A).2.trans ?_⟩⟩
    · calc ((c / 2 : ℝ≥0) : ℝ≥0∞) * (1 + H p (halfExp p hp) q A)
          ≤ ((c / 2 : ℝ≥0) : ℝ≥0∞) * (2 * (1 + HDet p q A)) := by
            gcongr; exact one_add_H_le hp A
        _ = ((c / 2 * 2 : ℝ≥0) : ℝ≥0∞) * (1 + HDet p q A) := by
            rw [ENNReal.coe_mul, mul_assoc]; rfl
        _ = c * (1 + HDet p q A) := by rw [div_mul_cancel₀ c two_ne_zero]
        _ ≤ _ := (h A).1
    · gcongr; exact HDet_le_H _ A
  · rintro ⟨hm, c, C, hc, h⟩
    refine ⟨hm, c, C * 2, hc, fun A => ⟨le_trans ?_ (h A).1, (h A).2.trans ?_⟩⟩
    · gcongr; exact HDet_le_H _ A
    · rw [ENNReal.coe_mul, mul_assoc]
      gcongr; exact one_add_H_le hp A

theorem BoundsDet.bounds (hp : 3 < p) (h : BoundsDet p q W) : Bounds p (halfExp p hp) q W :=
  (boundsDet_iff hp).1 h

/-! ## Theorem 1 -/

/-- **Theorem 1 (i)** without the cofactor term. -/
theorem det_relB (hreg : RegimeDet p q) (hW : BoundsDet p q W) {F : M3} (hF : 0 < F.det)
    (hZ : cellZ p W F = W F) : relB p W F = W F :=
  corollary_relB hreg.regime (hW.bounds _) hF hZ

/-- **Theorem 1 (ii)** without the cofactor term. -/
theorem det_lsc (hreg : RegimeDet p q) (hW : BoundsDet p q W)
    (hZ : ∀ F : M3, 0 < F.det → cellZ p W F = W F) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω} {φ : W1p 3 3 (ENNReal.ofReal p) Ω}
    (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) :
    ∫⁻ x in Ω, W (gradM φ x) ≤ liminf (fun j => ∫⁻ x in Ω, W (gradM (u j) x)) atTop :=
  corollary_lsc hreg.regime (hW.bounds _) hZ hΩ hb hw

/-- **Theorem 1 (iii)** without the cofactor term. -/
theorem det_lsc_iff (hreg : RegimeDet p q) (hW : BoundsDet p q W) :
    (∀ Ω : Set (Sp 3), IsOpen Ω → Bornology.IsBounded Ω → WeaklyLsc p W Ω) ↔
      ∀ F : M3, 0 < F.det → cellZ p W F = W F :=
  lsc_iff hreg.regime (hW.bounds _)

/-! ## Proposition 1 -/

/-- **Proposition 1** without the cofactor term. -/
theorem det_lsc_of_relB_eq (hp : 3 < p) (hq : 0 < q) (hW : BoundsDet p q W)
    (hB : ∀ F : M3, 0 < F.det → relB p W F = W F) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω} {φ : W1p 3 3 (ENNReal.ofReal p) Ω}
    (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) :
    ∫⁻ x in Ω, W (gradM φ x) ≤ liminf (fun j => ∫⁻ x in Ω, W (gradM (u j) x)) atTop :=
  lsc_of_relB_eq hp hq (hW.bounds hp) hB hΩ hb hw

/-! ## Corollaries 1, 2 and 3 -/

/-- **Corollary 1 (i)** without the cofactor term. -/
theorem det_exists_minimizer (hreg : RegimeDet p q) (hW : BoundsDet p q W)
    (hZ : ∀ F : M3, 0 < F.det → cellZ p W F = W F) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : Sp 3 → Sp 3} (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (u₀ : W1p 3 3 (ENNReal.ofReal p) Ω) (hu₀ : energy W u₀ < ⊤) :
    ∃ u, InAffine u₀ u ∧ ∀ v, InAffine u₀ v → total W f u ≤ total W f v :=
  exists_minimizer hreg.regime (hW.bounds _) hZ hΩ hb hf u₀ hu₀

/-- **Corollary 1 (ii)** without the cofactor term. -/
theorem det_pos_of_minimizer_det (hp : 3 < p) (hW : BoundsDet p q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : Sp 3 → Sp 3} {u₀ u : W1p 3 3 (ENNReal.ofReal p) Ω}
    (hu₀ : energy W u₀ < ⊤) (hu : ∀ v, InAffine u₀ v → total W f u ≤ total W f v) :
    ∀ᵐ x ∂volume.restrict Ω, 0 < (gradM u x).det :=
  det_pos_of_minimizer hp (hW.bounds hp) hΩ hb hu₀ hu

/-- **Corollary 2** without the cofactor term. -/
theorem det_envelope (hreg : RegimeDet p q) (hW : BoundsDet p q W) :
    (∀ F : M3, 0 < F.det → relB p W F = cellZ p W F) ∧
    ((∀ F : M3, 0 < F.det → ∃ r > 0, ∃ L : ℝ, ∀ A B : M3, frob (A - F) < r → frob (B - F) < r →
        0 < A.det ∧ 0 < B.det ∧ cellZ p W A ≠ ⊤ ∧ cellZ p W B ≠ ⊤ ∧
          |(cellZ p W A).toReal - (cellZ p W B).toReal| ≤ L * frob (A - B)) ∧
      LowerSemicontinuous (cellZ p W)) ∧
    ∀ g : M3 → ℝ≥0∞, (∀ A, g A ≤ W A) →
      (∀ F : M3, 0 < F.det → ∀ Z : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 Z →
        g F ≤ ∫⁻ x in unitQ, g (F + gradM Z x)) → ∀ F, g F ≤ cellZ p W F :=
  envelope hreg.regime (hW.bounds _)

/-- **Corollary 3 (i)** without the cofactor term. -/
theorem det_strong_liminf (hreg : RegimeDet p q) (hW : BoundsDet p q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω} {φ : Sp 3 → Tgt 3}
    (hφ : MemLp φ (ENNReal.ofReal p) (volume.restrict Ω))
    (h0 : Tendsto (fun j => eLpNorm (fun y => (v j).toFun y - φ y) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hfin : liminf (fun j => energy W (v j)) atTop < ⊤) :
    ∃ u : W1p 3 3 (ENNReal.ofReal p) Ω, u.toFun = φ ∧
      ∫⁻ x in Ω, cellZ p W (gradM u x) ≤ liminf (fun j => energy W (v j)) atTop :=
  strong_liminf hreg.regime (hW.bounds _) hΩ hb hφ h0 hfin

/-- **Corollary 3 (ii)** without the cofactor term. -/
theorem det_relaxed_min (hreg : RegimeDet p q) (hW : BoundsDet p q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : Sp 3 → Sp 3}
    (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (u₀ : W1p 3 3 (ENNReal.ofReal p) Ω) (hu₀ : energy W u₀ < ⊤) :
    (∃ u, InAffine u₀ u ∧ ∀ v, InAffine u₀ v → relaxedTotal W f u ≤ relaxedTotal W f v) ∧
    ∀ u, InAffine u₀ u → (∀ v, InAffine u₀ v → relaxedTotal W f u ≤ relaxedTotal W f v) →
      (⨅ (v : W1p 3 3 (ENNReal.ofReal p) Ω) (_ : InAffine u₀ v), total W f v) =
        relaxedTotal W f u ∧
      ∃ v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω, (∀ j, InAffine u₀ (v j)) ∧
        (∀ ε > 0, ∀ᶠ j in atTop, ∀ x, euc ((v j).toFun x - u.toFun x) ≤ ε) ∧
        Tendsto (fun j => total W f (v j)) atTop (𝓝 (relaxedTotal W f u)) :=
  relaxed_min hreg.regime (hW.bounds _) hΩ hb hf u₀ hu₀

/-! ## Example 1: `Z_p H = H` -/

/-- The tangent of `HDet` at `F`. -/
theorem tangent_det_le (hp : 1 ≤ p) (hq : 0 < q) {F G : M3} (hF : 0 < F.det) :
    ENNReal.ofReal (frob F ^ p * (1 + p * (ip F (F * G) / frob F ^ 2))
      + F.det ^ (-q) * (1 - q * ((1 + G).det - 1))) ≤ HDet p q (F * (1 + G)) := by
  by_cases hd : 0 < (F * (1 + G)).det
  swap
  · rw [HDet_of_nonpos hd]; exact le_top
  rw [HDet_of_pos hd]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
  · have f0 := frob_pos hF
    have e1 : ip F (F * (1 + G)) / frob F ^ 2 - 1 = ip F (F * G) / frob F ^ 2 := by
      have : ip F (F * (1 + G)) = frob F ^ 2 + ip F (F * G) := by
        rw [mul_add, mul_one, frob_sq]
        simp only [ip, Matrix.add_apply, mul_add, Finset.sum_add_distrib, pow_two]
      rw [this, add_div, div_self (by positivity), add_sub_cancel_left]
    rw [← e1]
    exact tangent_rpow_le hp f0
  · rw [Matrix.det_mul] at hd ⊢
    have hJ : 0 < (1 + G).det := pos_of_mul_pos_right hd hF.le
    rw [Real.mul_rpow hF.le hJ.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hF.le _)
    rw [Real.rpow_def_of_pos hJ]
    have h1 := Real.add_one_le_exp (Real.log (1 + G).det * -q)
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hJ) hq.le
    linarith

/-- Jensen's inequality for `HDet`. -/
theorem HDet_le_cellEnergy (hp : 3 < p) (hq : 0 < q) {F : M3} (hF : 0 < F.det)
    {ζ : W1p 3 3 (ENNReal.ofReal p) unitQ} (hζ : IsW1p0 ζ) :
    HDet p q F ≤ cellEnergy (HDet p q) F ζ := by
  obtain ⟨h1, h2, h3, -⟩ := integral_of_isW1p0 hp ζ hζ
  have eip : ∀ x, ip F (F * gradM ζ x) = ∑ i, ∑ j, ∑ l, F i j * F i l * rowW ζ l x j := by
    intro x
    simp only [ip, Matrix.mul_apply, Finset.mul_sum, rowW_apply, mul_assoc]
  have i1 : IntegrableOn (fun x => ip F (F * gradM ζ x)) unitQ := by
    simp only [eip]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (h1 l j).1.const_mul _
  have e1 : ∫ x in unitQ, ip F (F * gradM ζ x) = 0 := by
    simp only [eip]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun l _ => (h1 l j).1.const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
      (h1 l j).1.const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => (h1 l j).1.const_mul _]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_const_mul, (h1 l j).2, mul_zero]
  simp only [← det_one_add_gradM] at h2 h3
  set c₁ := frob F ^ p with hc₁
  set c₃ := F.det ^ (-q) with hc₃
  have ea : ∀ x, c₁ * (1 + p * (ip F (F * gradM ζ x) / frob F ^ 2))
      + c₃ * (1 - q * ((1 + gradM ζ x).det - 1)) =
      (c₁ + c₃ * (1 + q)) + c₁ * p / frob F ^ 2 * ip F (F * gradM ζ x) +
        (-(c₃ * q)) * (1 + gradM ζ x).det := fun x => by ring
  have i0 : IntegrableOn (fun _ : Sp 3 => c₁ + c₃ * (1 + q)) unitQ :=
    integrableOn_const (by rw [volume_unitQ]; simp)
  have i2 := i1.const_mul (c₁ * p / frob F ^ 2)
  have i3 := h2.const_mul (-(c₃ * q))
  have hv : volume.real unitQ = 1 := by simp [Measure.real, volume_unitQ]
  have key : ∫ x in unitQ, (c₁ * (1 + p * (ip F (F * gradM ζ x) / frob F ^ 2))
      + c₃ * (1 - q * ((1 + gradM ζ x).det - 1))) = c₁ + c₃ := by
    simp only [ea]
    refine (integral_add_add i0 i2 i3).trans ?_
    rw [integral_const_mul, integral_const_mul, e1, h3, setIntegral_const, hv]
    simp only [smul_eq_mul]; ring
  have ii : IntegrableOn (fun x => c₁ * (1 + p * (ip F (F * gradM ζ x) / frob F ^ 2))
      + c₃ * (1 - q * ((1 + gradM ζ x).det - 1))) unitQ := by
    simp only [ea]; exact (i0.add i2).add i3
  rw [HDet_of_pos hF, ← key]
  exact (ofReal_integral_le ii).trans
    (lintegral_mono fun x => tangent_det_le (by linarith) hq hF)

/-- **Example 1** without the cofactor term: `Z_p H (F) = H (F)` on `GL⁺(3)`. -/
theorem cellZ_HDet (hp : 3 < p) (hq : 0 < q) {F : M3} (hF : 0 < F.det) :
    cellZ p (HDet p q) F = HDet p q F :=
  le_antisymm (cellZ_le p _ F) (le_iInf₂ fun _ hζ => HDet_le_cellEnergy hp hq hF hζ)

/-! ## Theorem 2 -/

/-- **Theorem 2** without the cofactor term. The growth condition for `Z_p W` holds with the
constants of `W`. -/
theorem det_relax (hreg : RegimeDet p q) (hWm : Measurable[borel M3] W) {c₀ C₀ : ℝ≥0} (hc : 0 < c₀)
    (hW : ∀ A, c₀ * (1 + HDet p q A) ≤ 1 + W A ∧ 1 + W A ≤ C₀ * (1 + HDet p q A)) :
    (Measurable[borel M3] (cellZ p W) ∧
      (∀ A, c₀ * (1 + HDet p q A) ≤ 1 + cellZ p W A ∧
        1 + cellZ p W A ≤ C₀ * (1 + HDet p q A)) ∧
      ∀ F : M3, 0 < F.det → cellZ p (cellZ p W) F = cellZ p W F) ∧
    (∀ Ω : Set (Sp 3), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ u : W1p 3 3 (ENNReal.ofReal p) Ω,
        relaxed W u = ∫⁻ x in Ω, cellZ p W (gradM u x) ∧
        (∫⁻ x in Ω, cellZ p W (gradM u x) < ⊤ →
          ∃ v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω, (∀ j, InAffine u (v j)) ∧
            (∀ ε > 0, ∀ᶠ j in atTop, ∀ x, euc ((v j).toFun x - u.toFun x) ≤ ε) ∧
            WeakW1pTendsto (ENNReal.ofReal p) Ω v u ∧
            Tendsto (fun j => energy W (v j)) atTop (𝓝 (relaxed W u)))) ∧
    ((∀ Ω : Set (Sp 3), IsOpen Ω → Bornology.IsBounded Ω → WeaklyLsc p W Ω) ↔
      ∀ F : M3, 0 < F.det → cellZ p W F = W F) := by
  have hp := hreg.three_lt
  have hB : BoundsDet p q W := ⟨hWm, c₀, C₀, hc, hW⟩
  obtain ⟨-, c, C, hc', hW'⟩ := hB.bounds hp
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := relax hreg.regime hWm hc' hW'
  refine ⟨⟨h1, fun F => ⟨?_, (add_le_add_right (cellZ_le p W F) 1).trans (hW F).2⟩, h3⟩, h4, h5⟩
  by_cases hF : 0 < F.det
  · rw [← tsub_le_iff_left]
    refine le_iInf₂ fun ζ hζ => ?_
    rw [tsub_le_iff_left]
    calc _ ≤ c₀ * (1 + cellEnergy (HDet p q) F ζ) := by
          gcongr; exact HDet_le_cellEnergy hp hreg.2.1 hF hζ
      _ = ∫⁻ x in unitQ, c₀ * (1 + HDet p q (F * (1 + gradM ζ x))) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
            setLIntegral_const, volume_unitQ, one_mul, cellEnergy]
      _ ≤ ∫⁻ x in unitQ, 1 + W (F * (1 + gradM ζ x)) := lintegral_mono fun x => (hW _).1
      _ = _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, volume_unitQ, one_mul,
            cellEnergy]
  · rw [cellZ_of_nonpos hp hc' hW' hWm hF, add_top]; exact le_top

/-! ## Theorems 3 and 4 -/

theorem VClass_subset_det (sc : CofExp) (T : ℝ≥0∞) (δ : ℝ) :
    VClass p sc q T δ ⊆ VClassDet p q T δ := fun _ hh =>
  ⟨hh.1, hh.2.1, (lintegral_mono fun _ => HDet_le_H sc _).trans hh.2.2⟩

theorem VClassDet_subset (hp : 3 < p) (T : ℝ≥0∞) (δ : ℝ) :
    VClassDet p q T δ ⊆ VClass p (halfExp p hp) q (2 * T) δ := fun h hh => by
  refine ⟨hh.1, hh.2.1, (lintegral_mono fun _ => H_le_two_HDet hp _).trans ?_⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  gcongr
  exact hh.2.2

theorem fillJDet_le (sc : CofExp) (h : W1p 3 3 (ENNReal.ofReal p) shellC) :
    fillJDet p q h ≤ fillJ p sc q h :=
  iInf₂_mono fun _ _ => lintegral_mono fun _ => HDet_le_H sc _

theorem fillJ_le_two_mul (hp : 3 < p) (h : W1p 3 3 (ENNReal.ofReal p) shellC) :
    fillJ p (halfExp p hp) q h ≤ 2 * fillJDet p q h := by
  rw [fillJDet, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf fun g => ?_
  rw [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  refine le_iInf fun hg => (iInf₂_le g hg).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact lintegral_mono fun _ => H_le_two_HDet hp _

theorem PhiN_le_two_mul (hp : 3 < p) (N : ℕ) (T : ℝ≥0∞) (δ : ℝ) :
    PhiN p (halfExp p hp) q N T δ ≤ 2 * PhiNDet p q N T δ := by
  refine iSup₂_le fun h hh => (fillJ_le_two_mul hp h).trans ?_
  gcongr
  exact le_iSup₂ (f := fun h (_ : h ∈ VNClassDet p q N T δ) => fillJDet p q h) h
    ⟨VClass_subset_det _ _ _ hh.1, fun D hD =>
      (lintegral_mono fun _ => HDet_le_H _ _).trans (hh.2 D hD)⟩

/-- **Theorem 3** without the cofactor term. -/
theorem det_rtFilling (hp : 3 < p) (hq : 0 < q) : ∃ Cs : ℝ≥0, 1 ≤ Cs ∧
    ∀ (W : M3 → ℝ≥0∞) (F : M3) (CF : ℝ≥0), Measurable[borel M3] W → 0 < F.det → 1 ≤ CF →
      (∀ G, 1 + HDet p q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + HDet p q G)) →
      (∀ ζ : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 ζ → W F ≤ cellEnergy W F ζ) →
      (∃ N : ℕ, 1 ≤ N ∧ ∃ δ ∈ Ioo (0 : ℝ) 1,
        PhiNDet p q N (Cs * CF * (2 + relB p W F)) δ < ⊤) →
      relB p W F = W F := by
  obtain ⟨Cs, hCs, h⟩ := rtFilling p (halfExp p hp) q hp hq
  refine ⟨Cs * 2, hCs.trans (le_mul_of_one_le_right zero_le one_le_two),
    fun W F CF hWm hF hCF hbd hqc hfin => ?_⟩
  obtain ⟨N, hN, δ, hδ, hΦ⟩ := hfin
  refine h W F (2 * CF) hWm hF (hCF.trans (le_mul_of_one_le_left zero_le one_le_two))
    (fun G => ⟨?_, ?_⟩) hqc ⟨N, hN, δ, hδ, ?_⟩
  · refine (one_add_H_le hp G).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hbd G).1 _
  · refine (hbd G).2.trans (mul_le_mul' ?_ (add_le_add le_rfl (HDet_le_H _ G)))
    exact ENNReal.coe_le_coe.2 (le_mul_of_one_le_left zero_le one_le_two)
  · have e : (Cs : ℝ≥0∞) * ((2 * CF : ℝ≥0) : ℝ≥0∞) = ((Cs * 2 : ℝ≥0) : ℝ≥0∞) * CF := by
      rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, mul_assoc]
    rw [e]
    exact (PhiN_le_two_mul hp N _ δ).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hΦ)

/-- **Theorem 4** without the cofactor term. -/
theorem det_iSup (hreg : RegimeDet p q) {T : ℝ≥0} (hT : 0 < T) :
    ⨆ h ∈ VClassDet p q T (1 / 1000), fillJDet p q h < ⊤ := by
  have hT2 : 0 < 2 * T := by positivity
  refine lt_of_le_of_lt (iSup₂_le fun h hh => ?_) (corollary_iSup hreg.regime hT2)
  refine (fillJDet_le (halfExp p hreg.three_lt) h).trans ?_
  refine le_iSup₂ (f := fun h (_ : h ∈ VClass p (halfExp p hreg.three_lt) q
    ((2 * T : ℝ≥0) : ℝ≥0∞) (1 / 1000)) => fillJ p (halfExp p hreg.three_lt) q h) h ?_
  have := VClassDet_subset hreg.three_lt _ _ hh
  rwa [ENNReal.coe_mul]

/-! ## Examples 2 and 3 -/

/-- **Example 2** without the cofactor term: there is a density with this growth, continuous on
`GL⁺(3)`, with `Z_p W = W`, which is not polyconvex. -/
theorem det_exists_nonpolyconvex (hp : 3 < p) (hq : 0 < q) :
    ∃ W : M3 → ℝ≥0∞, ContinuousOn W {F : M3 | 0 < F.det} ∧ BoundsDet p q W ∧
      (∀ F : M3, 0 < F.det → cellZ p W F = W F) ∧ ¬ Polyconvex W := by
  obtain ⟨lam, -, c, -, -, -, h1, h2, h3, h4⟩ :=
    exists_nonpolyconvex (sc := halfExp p hp) hp hq
  exact ⟨_, h1, (boundsDet_iff hp).2 h2, h3, h4⟩

/-- **Example 3** without the cofactor term, with the condition `2/3 < q (1 - 2/p)`. -/
theorem det_exists_frameIndifferent (hreg : RegimeDet p q) (he : 0 < ex p q) :
    ∃ W : M3 → ℝ≥0∞,
      ContinuousOn W {F : M3 | 0 < F.det} ∧
      (∀ F : M3, W F = ⊤ ↔ ¬ 0 < F.det) ∧
      (∀ R F : M3, R.transpose * R = 1 → R.det = 1 →
        W (R * F) = W F ∧ cellZ p W (R * F) = cellZ p W F) ∧
      BoundsDet p q W ∧ BoundsDet p q (cellZ p W) ∧
      (∀ F : M3, 0 < F.det → cellZ p (cellZ p W) F = cellZ p W F) ∧
      ¬ ∃ (f : M3 → ℝ) (g : M3 → EReal), (∀ r : ℝ, ∃ C : ℝ, ∀ F : M3, frob F ≤ r → |f F| ≤ C) ∧
        PolyconvexE g ∧ ∀ F : M3, 0 < F.det → (cellZ p W F : EReal) = (f F : EReal) + g F := by
  obtain ⟨W, h1, h2, h3, h4, h5, h6⟩ := exists_frameIndifferent_of hreg.regime he
  exact ⟨W, h1, h2, h3, (boundsDet_iff _).2 h4, (boundsDet_iff _).2 h5, h6⟩

end DetCofPos.Paper
