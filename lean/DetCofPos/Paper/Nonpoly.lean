import DetCofPos.Paper.Envelope
import DetCofPos.Paper.Plancherel

/-!
# A density which is not polyconvex

This file is `ex:nonpoly`. For every `p > 3` and `q > 0` there exist `lam > 0` and `c > 0` such that
the density equal to `H (F) + lam * quadP (F - 4 I) + c` on `GL⁺(3)`, and to `∞` elsewhere,
satisfies
the growth condition and `Z_p W = W` on `GL⁺(3)`, and is not polyconvex.

The article averages over sixteen matrices. They take each value twice, since `D X D = (-D) X (-D)`.
The Lean proof uses eight matrices.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ}

/-- The matrix of the cofactors. -/
def cofM (F : M3) : M3 := F.adjugate.transpose

/-- **Polyconvexity**: `W (F) = g (F, cof F, det F)` with a convex function `g` with values in
`]-∞, ∞]`. -/
def Polyconvex (W : M3 → ℝ≥0∞) : Prop :=
  ∃ g : M3 × M3 × ℝ → EReal, (∀ x, g x ≠ ⊥) ∧
    (∀ x y, ∀ s : ℝ, 0 < s → s < 1 →
      g (s • x + (1 - s) • y) ≤ (s : EReal) * g x + ((1 - s : ℝ) : EReal) * g y) ∧
    ∀ F : M3, (W F : EReal) = g (F, cofM F, F.det)

/-- The real value of the density on `GL⁺(3)`. -/
noncomputable def nr (p : ℝ) (sc : CofExp) (q lam c : ℝ) (F : M3) : ℝ :=
  Hr p sc q F + lam * quadP (F - (4 : ℝ) • (1 : M3)) + c

/-- The density of `ex:nonpoly`. -/
noncomputable def nonW (p : ℝ) (sc : CofExp) (q lam c : ℝ) (F : M3) : ℝ≥0∞ :=
  if 0 < F.det then ENNReal.ofReal (nr p sc q lam c F) else ⊤

/-! ## The growth condition -/

theorem abs_quadP_le (X : M3) : |quadP X| ≤ 3 * frob X ^ 2 := by
  rw [frob_sq, abs_le]
  simp only [Fin.sum_univ_three, quadP]
  constructor <;>
  nlinarith [sq_nonneg (X 0 0 - X 1 1), sq_nonneg (X 1 1 - X 2 2), sq_nonneg (X 2 2 - X 0 0),
    sq_nonneg (X 0 0 + X 1 1), sq_nonneg (X 1 1 + X 2 2), sq_nonneg (X 2 2 + X 0 0),
    sq_nonneg (X 0 1), sq_nonneg (X 1 2), sq_nonneg (X 2 0), sq_nonneg (X 1 0), sq_nonneg (X 2 1),
    sq_nonneg (X 0 2), sq_nonneg (X 0 0), sq_nonneg (X 1 1), sq_nonneg (X 2 2)]

theorem frob_shift_sq_le (F : M3) : frob (F - (4 : ℝ) • (1 : M3)) ^ 2 ≤ 2 * frob F ^ 2 + 96 := by
  rw [frob_sq, frob_sq]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp
  nlinarith [sq_nonneg (F 0 0 + 4), sq_nonneg (F 1 1 + 4), sq_nonneg (F 2 2 + 4),
    sq_nonneg (F 0 1), sq_nonneg (F 1 2), sq_nonneg (F 2 0), sq_nonneg (F 1 0), sq_nonneg (F 2 1),
    sq_nonneg (F 0 2)]

/-- The quadratic term is absorbed by `|F|^p`. -/
theorem exists_absorb (hp : 2 < p) {lam : ℝ} (hl : 0 < lam) :
    ∃ c > 0, ∀ F : M3, lam * |quadP (F - (4 : ℝ) • (1 : M3))| ≤ frob F ^ p / 2 + c := by
  have hp2 : 0 < p - 2 := by linarith
  set T : ℝ := (12 * lam) ^ (1 / (p - 2)) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  have hTp : T ^ (p - 2) = 12 * lam := by
    rw [hT, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp2.ne', Real.rpow_one]
  refine ⟨6 * lam * T ^ 2 + 288 * lam, by positivity, fun F => ?_⟩
  set t := frob F with ht
  have ht0 : 0 ≤ t := frob_nonneg F
  have h1 : |quadP (F - (4 : ℝ) • (1 : M3))| ≤ 3 * (2 * t ^ 2 + 96) :=
    (abs_quadP_le _).trans (by linarith [frob_shift_sq_le F])
  have h2 : 6 * lam * t ^ 2 ≤ t ^ p / 2 + 6 * lam * T ^ 2 := by
    have h3 : 0 ≤ t ^ p := Real.rpow_nonneg ht0 p
    rcases le_total t T with h | h
    · have : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0 h 2
      nlinarith
    · have t0 : 0 < t := hT0.trans_le h
      have h4 : 12 * lam ≤ t ^ (p - 2) := by
        rw [← hTp]; exact Real.rpow_le_rpow hT0.le h hp2.le
      have h5 : t ^ p = t ^ (p - 2) * t ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add t0]; congr 1; ring
      have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg t)
      rw [← h5] at h6
      nlinarith [mul_nonneg hl.le (sq_nonneg T)]
  have h7 := mul_le_mul_of_nonneg_left h1 hl.le
  linarith

/-- The two bounds of the density on `GL⁺(3)`. -/
theorem nr_bounds {lam c : ℝ}
    (hc : ∀ F : M3, lam * |quadP (F - (4 : ℝ) • (1 : M3))| ≤ frob F ^ p / 2 + c) (hl : 0 < lam)
    {F : M3} (hF : 0 < F.det) :
    Hr p sc q F / 2 ≤ nr p sc q lam c F ∧ nr p sc q lam c F ≤ 3 / 2 * Hr p sc q F + 2 * c := by
  have h1 := hc F
  have h2 := abs_le.1 (le_refl |quadP (F - (4 : ℝ) • (1 : M3))|)
  have h3 := mul_le_mul_of_nonneg_left h2.1 hl.le
  have h4 := mul_le_mul_of_nonneg_left h2.2 hl.le
  have h5 := Real.rpow_nonneg hF.le (-q)
  have h6 := Real.rpow_nonneg (cofN_nonneg F) (sc : ℝ)
  simp only [nr, Hr]
  constructor <;> linarith

theorem continuous_quadP : Continuous quadP := by
  unfold quadP
  have : ∀ i a, Continuous fun X : M3 => X i a := fun i a => continuous_id.matrix_elem i a
  fun_prop

theorem bounds_nonW {lam c : ℝ} (hc0 : 0 < c)
    (hc : ∀ F : M3, lam * |quadP (F - (4 : ℝ) • (1 : M3))| ≤ frob F ^ p / 2 + c)
    (hl : 0 < lam) : Bounds p sc q (nonW p sc q lam c) := by
  refine ⟨?_, (1 / 2 : ℝ).toNNReal, (2 + 2 * c).toNNReal, by simp, fun A => ?_⟩
  · let _ : MeasurableSpace M3 := borel M3
    have : BorelSpace M3 := ⟨rfl⟩
    have h1 : Measurable fun A : M3 => A.det := (Continuous.matrix_det continuous_id).measurable
    have h2 : Measurable fun A : M3 => frob A := continuous_frob.measurable
    have h3 : Measurable fun A : M3 => quadP (A - (4 : ℝ) • (1 : M3)) :=
      (continuous_quadP.comp (continuous_id.sub continuous_const)).measurable
    have h4 : Measurable fun A : M3 => cofN A := continuous_cofN.measurable
    unfold nonW nr Hr
    exact Measurable.ite (measurableSet_lt measurable_const h1)
      (((((h2.pow_const p).add (h4.pow_const _)).add (h1.pow_const (-q))).add (h3.const_mul lam)).add_const
        c).ennreal_ofReal measurable_const
  · by_cases hA : 0 < A.det
    · obtain ⟨h1, h2⟩ := nr_bounds (sc := sc) (q := q) hc hl hA
      have h0 := Hr_nonneg p sc q hA
      have hn : 0 ≤ nr p sc q lam c A := by linarith
      have e : 1 + nonW p sc q lam c A = ENNReal.ofReal (1 + nr p sc q lam c A) := by
        rw [nonW, if_pos hA, ENNReal.ofReal_add zero_le_one hn, ENNReal.ofReal_one]
      rw [e, one_add_H_of_pos hA]
      change ENNReal.ofReal (1 / 2) * _ ≤ _ ∧ _ ≤ ENNReal.ofReal (2 + 2 * c) * _
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      constructor <;> refine ENNReal.ofReal_le_ofReal ?_
      · linarith
      · nlinarith
    · have h1 : ENNReal.ofReal (2 + 2 * c) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [nonW, if_neg hA, H_of_nonpos hA, add_top]
      refine ⟨le_top, ?_⟩
      change ⊤ ≤ ENNReal.ofReal (2 + 2 * c) * ⊤
      rw [ENNReal.mul_top h1]

/-! ## Quasiconvexity -/

theorem quadP_add (A B : M3) : quadP (A + B) = quadP A +
    (2 * A 0 0 - 2 * A 1 1 - 2 * A 2 2) * B 0 0 + (2 * A 1 1 - 2 * A 0 0 - 2 * A 2 2) * B 1 1 +
    (2 * A 2 2 - 2 * A 0 0 - 2 * A 1 1) * B 2 2 + 2 * A 0 1 * B 0 1 + 2 * A 1 2 * B 1 2 +
    2 * A 2 0 * B 2 0 + quadP B := by
  simp only [quadP, Matrix.add_apply]; ring

/-- The inequality of quasiconvexity for `quadP`. -/
theorem quadP_quasiconvex (hp : 3 < p) (G : M3) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ)
    (hζ : IsW1p0 ζ) : IntegrableOn (fun x => quadP (G + gradM ζ x)) unitQ ∧
      quadP G ≤ ∫ x in unitQ, quadP (G + gradM ζ x) := by
  obtain ⟨h1, -, -, -⟩ := integral_of_isW1p0 hp ζ hζ
  simp only [rowW_apply] at h1
  obtain ⟨h2, h3⟩ := integral_quadP_nonneg hp ζ hζ
  have i0 : IntegrableOn (fun _ : Sp 3 => quadP G) unitQ :=
    integrableOn_const (by rw [volume_unitQ]; simp)
  have hv : volume.real unitQ = 1 := by simp [Measure.real, volume_unitQ]
  have t : ∀ (i k : Fin 3) (r : ℝ), IntegrableOn (fun x => r * gradM ζ x i k) unitQ ∧
      ∫ x in unitQ, r * gradM ζ x i k = 0 := fun i k r =>
    ⟨(h1 i k).1.const_mul r, by rw [integral_const_mul, (h1 i k).2, mul_zero]⟩
  have add : ∀ {f g : Sp 3 → ℝ} {a b : ℝ}, (IntegrableOn f unitQ ∧ ∫ x in unitQ, f x = a) →
      (IntegrableOn g unitQ ∧ ∫ x in unitQ, g x = b) →
      (IntegrableOn (fun x => f x + g x) unitQ ∧ ∫ x in unitQ, f x + g x = a + b) :=
    fun hf hg => ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩
  have hs := add (add (add (add (add (add (add ⟨i0, by rw [setIntegral_const, hv, one_smul]⟩
    (t 0 0 (2 * G 0 0 - 2 * G 1 1 - 2 * G 2 2))) (t 1 1 (2 * G 1 1 - 2 * G 0 0 - 2 * G 2 2)))
    (t 2 2 (2 * G 2 2 - 2 * G 0 0 - 2 * G 1 1))) (t 0 1 (2 * G 0 1))) (t 1 2 (2 * G 1 2)))
    (t 2 0 (2 * G 2 0))) ⟨h2, rfl⟩
  simp only [quadP_add G]
  exact ⟨hs.1, by rw [hs.2]; linarith⟩

/-- **`Z_p W = W` on `GL⁺(3)`** for the density of `ex:nonpoly`. -/
theorem cellZ_nonW (hp : 3 < p) (hq : 0 < q) {lam c : ℝ} (hc0 : 0 < c)
    (hc : ∀ F : M3, lam * |quadP (F - (4 : ℝ) • (1 : M3))| ≤ frob F ^ p / 2 + c) (hl : 0 < lam)
    {F : M3} (hF : 0 < F.det) : cellZ p (nonW p sc q lam c) F = nonW p sc q lam c F := by
  refine le_antisymm (cellZ_le p _ F) ?_
  rw [cellZ_eq_add hp _ hF]
  refine le_iInf₂ fun ζ hζ => ?_
  by_cases hfin : ∫⁻ x in unitQ, nonW p sc q lam c (F + gradM ζ x) = ⊤
  · rw [hfin]; exact le_top
  set μ := volume.restrict unitQ with hμ
  have hWB := bounds_nonW (p := p) (sc := sc) (q := q) hc0 hc hl
  let _ : MeasurableSpace M3 := borel M3
  have : BorelSpace M3 := ⟨rfl⟩
  have hcm : Continuous fun A : Mat 3 3 => F + mt A :=
    continuous_const.add (continuous_matrix fun i k => by simp only [mt_apply]; fun_prop)
  have hgm : AEMeasurable (fun x => F + gradM ζ x) μ :=
    hcm.measurable.comp_aemeasurable ζ.memLp_grad.1.aemeasurable
  -- the determinant is positive
  have hdet : ∀ᵐ x ∂μ, 0 < (F + gradM ζ x).det := by
    filter_upwards [ae_lt_top' (hWB.1.comp_aemeasurable hgm) hfin] with x hx
    by_contra h
    simp only [comp_apply, nonW, if_neg h] at hx
    exact lt_irrefl _ hx
  -- the integrability of `H`
  have hHm : AEMeasurable (fun x => Hr p sc q (F + gradM ζ x)) μ := by
    have h1 : Measurable fun A : M3 => A.det := (Continuous.matrix_det continuous_id).measurable
    have h2 : Measurable fun A : M3 => frob A := continuous_frob.measurable
    have h4 : Measurable fun A : M3 => cofN A := continuous_cofN.measurable
    exact (((h2.pow_const p).add (h4.pow_const _)).add (h1.pow_const (-q))).comp_aemeasurable hgm
  have hHi : Integrable (fun x => Hr p sc q (F + gradM ζ x)) μ := by
    refine ⟨hHm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have h2 : ∫⁻ x, ENNReal.ofReal ‖Hr p sc q (F + gradM ζ x)‖ ∂μ ≤
        ∫⁻ x, 2 * nonW p sc q lam c (F + gradM ζ x) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [hdet] with x hx
      rw [Real.norm_of_nonneg (Hr_nonneg p sc q hx), nonW, if_pos hx,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith [(nr_bounds (sc := sc) (q := q) hc hl hx).1])
    refine h2.trans_lt ?_
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.2 hfin)
  -- Jensen's inequality for `H`
  have hHj : Hr p sc q F ≤ ∫ x, Hr p sc q (F + gradM ζ x) ∂μ := by
    have h1 : H p sc q F ≤ ∫⁻ x, H p sc q (F + gradM ζ x) ∂μ := by
      rw [← cellZ_H hp hq hF, cellZ_eq_add hp _ hF]; exact iInf₂_le ζ hζ
    have h2 : ∫⁻ x, H p sc q (F + gradM ζ x) ∂μ =
        ENNReal.ofReal (∫ x, Hr p sc q (F + gradM ζ x) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hHi (hdet.mono fun x hx => Hr_nonneg p sc q hx)]
      refine lintegral_congr_ae (hdet.mono fun x hx => ?_)
      simp only [H_of_pos hx]
    rw [h2, H_of_pos hF] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae
      (hdet.mono fun x hx => Hr_nonneg p sc q hx))).1 h1
  obtain ⟨hPi, hPj⟩ := quadP_quasiconvex hp (F - (4 : ℝ) • (1 : M3)) ζ hζ
  have e : ∀ x, F - (4 : ℝ) • (1 : M3) + gradM ζ x = F + gradM ζ x - (4 : ℝ) • (1 : M3) :=
    fun x => by abel
  simp only [e] at hPi hPj
  have ic : Integrable (fun _ : Sp 3 => c) μ := integrable_const c
  have hv : volume.real unitQ = 1 := by simp [Measure.real, volume_unitQ]
  have hni : Integrable (fun x => nr p sc q lam c (F + gradM ζ x)) μ :=
    (hHi.add (hPi.const_mul lam)).add ic
  have hnj : nr p sc q lam c F ≤ ∫ x, nr p sc q lam c (F + gradM ζ x) ∂μ := by
    have e1 := integral_add (hHi.add (hPi.const_mul lam)) ic
    have e2 := integral_add hHi (hPi.const_mul lam)
    have e3 : ∫ x, nr p sc q lam c (F + gradM ζ x) ∂μ = ∫ x, Hr p sc q (F + gradM ζ x) ∂μ +
        lam * (∫ x in unitQ, quadP (F + gradM ζ x - (4 : ℝ) • (1 : M3))) + c := by
      refine e1.trans ?_
      rw [setIntegral_const, hv, one_smul]
      congr 1
      refine e2.trans ?_
      rw [integral_const_mul]
    rw [e3, nr]
    have := mul_le_mul_of_nonneg_left hPj hl.le
    linarith
  rw [nonW, if_pos hF]
  refine (ENNReal.ofReal_le_ofReal hnj).trans ((ofReal_integral_le hni).trans (le_of_eq ?_))
  refine lintegral_congr_ae (hdet.mono fun x hx => ?_)
  simp only [nonW, if_pos hx]

/-! ## The failure of polyconvexity -/

/-- The matrices `4 I + ε D X D` of the article, with `D = diag (1, s, t)`. -/
noncomputable def nF (e s t : ℝ) : M3 :=
  !![4 + e, e * s * (1 / 2), e * t * 2;
     e * s * 2, 4 + e, e * (s * t) * (1 / 2);
     e * t * (1 / 2), e * (s * t) * 2, 4 + e]

theorem Polyconvex.midpoint {g : M3 × M3 × ℝ → EReal}
    (h : ∀ x y, ∀ s : ℝ, 0 < s → s < 1 →
      g (s • x + (1 - s) • y) ≤ (s : EReal) * g x + ((1 - s : ℝ) : EReal) * g y)
    {x y : M3 × M3 × ℝ} {a b : ℝ} (hx : g x ≤ a) (hy : g y ≤ b) :
    g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤ ((a + b) / 2 : ℝ) := by
  have h1 := h x y (1 / 2) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
  refine h1.trans ?_
  have p0 : (0 : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine (add_le_add (mul_le_mul_of_nonneg_left hx p0) (mul_le_mul_of_nonneg_left hy p0)).trans ?_
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

theorem quadP_nF {e s t : ℝ} (he : e ^ 2 = 1) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    quadP (nF e s t - (4 : ℝ) • (1 : M3)) = -(9 / 4) := by
  have : quadP (nF e s t - (4 : ℝ) • (1 : M3)) =
      e ^ 2 * (-3 + s ^ 2 / 4 + s ^ 2 * t ^ 2 / 4 + t ^ 2 / 4) := by
    simp [quadP, nF, Matrix.sub_apply, Matrix.smul_apply]; ring
  rw [this, he, hs, ht]; norm_num

theorem det_nF (e s t : ℝ) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) : (nF e s t).det =
    (4 + e) ^ 3 - 3 * (4 + e) * e ^ 2 + e ^ 3 * (65 / 8) := by
  rw [Matrix.det_fin_three]
  simp [nF]
  linear_combination (-(4 + e) * e ^ 2 * (1 + t ^ 2) + e ^ 3 * (65 / 8) * t ^ 2) * hs +
    (-2 * (4 + e) * e ^ 2 + e ^ 3 * (65 / 8)) * ht

theorem cof_nF (e s t : ℝ) : cofM (nF e s t) =
    !![(4 + e) ^ 2 - (e * s * t) ^ 2, -(2 * e * s * (4 + e) - e ^ 2 * s * t ^ 2 / 4),
        4 * e ^ 2 * s ^ 2 * t - (4 + e) * e * t / 2;
       -(e * s * (4 + e) / 2 - 4 * e ^ 2 * s * t ^ 2), (4 + e) ^ 2 - (e * t) ^ 2,
        -(2 * (4 + e) * e * s * t - e ^ 2 * s * t / 4);
       e ^ 2 * s ^ 2 * t / 4 - 2 * e * t * (4 + e),
        -((4 + e) * e * s * t / 2 - 4 * e ^ 2 * s * t), (4 + e) ^ 2 - (e * s) ^ 2] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [cofM, nF, Matrix.adjugate_fin_three] <;> ring

/-- The mean of the eight matrices. -/
theorem mean_nF : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • nF 1 1 1 +
      (1 / 2 : ℝ) • nF 1 1 (-1)) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • nF 1 (-1) 1 +
      (1 / 2 : ℝ) • nF 1 (-1) (-1))) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • nF (-1) 1 1 +
      (1 / 2 : ℝ) • nF (-1) 1 (-1)) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • nF (-1) (-1) 1 +
      (1 / 2 : ℝ) • nF (-1) (-1) (-1))) = (4 : ℝ) • (1 : M3) := by
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, nF]
  fin_cases i <;> fin_cases k <;> simp <;> norm_num

theorem cof_four : cofM ((4 : ℝ) • (1 : M3)) = (16 : ℝ) • (1 : M3) := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [cofM, Matrix.adjugate_fin_three] <;> norm_num

/-- The mean of the matrices of the cofactors. -/
theorem mean_cof : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • cofM (nF 1 1 1) +
      (1 / 2 : ℝ) • cofM (nF 1 1 (-1))) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • cofM (nF 1 (-1) 1) +
      (1 / 2 : ℝ) • cofM (nF 1 (-1) (-1)))) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • cofM (nF (-1) 1 1) +
      (1 / 2 : ℝ) • cofM (nF (-1) 1 (-1))) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • cofM (nF (-1) (-1) 1) +
      (1 / 2 : ℝ) • cofM (nF (-1) (-1) (-1)))) = cofM ((4 : ℝ) • (1 : M3)) := by
  rw [cof_four]
  simp only [cof_nF]
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply]
  fin_cases i <;> fin_cases k <;> simp <;> norm_num

/-- The mean of the determinants. -/
theorem mean_det : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (nF 1 1 1).det +
      (1 / 2 : ℝ) • (nF 1 1 (-1)).det) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (nF 1 (-1) 1).det +
      (1 / 2 : ℝ) • (nF 1 (-1) (-1)).det)) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • (nF (-1) 1 1).det +
      (1 / 2 : ℝ) • (nF (-1) 1 (-1)).det) +
    (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (nF (-1) (-1) 1).det +
      (1 / 2 : ℝ) • (nF (-1) (-1) (-1)).det)) = ((4 : ℝ) • (1 : M3)).det := by
  have d : ∀ {e s t : ℝ}, s ^ 2 = 1 → t ^ 2 = 1 → (nF e s t).det =
    (4 + e) ^ 3 - 3 * (4 + e) * e ^ 2 + e ^ 3 * (65 / 8) := fun {e s t} h1 h2 => det_nF e s t h1 h2
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [d h1 h1, d h1 h2, d h2 h1, d h2 h2, d h1 h1, d h1 h2, d h2 h1, d h2 h2, Matrix.det_fin_three]
  simp; norm_num

theorem not_polyconvex {lam c : ℝ} (hlam : 0 < lam)
    (hc : ∀ F : M3, lam * |quadP (F - (4 : ℝ) • (1 : M3))| ≤ frob F ^ p / 2 + c)
    (hl : (Hr p sc q (nF 1 1 1) + Hr p sc q (nF 1 1 (-1)) + Hr p sc q (nF 1 (-1) 1) +
      Hr p sc q (nF 1 (-1) (-1)) + Hr p sc q (nF (-1) 1 1) + Hr p sc q (nF (-1) 1 (-1)) +
      Hr p sc q (nF (-1) (-1) 1) + Hr p sc q (nF (-1) (-1) (-1))) / 8 - 9 / 4 * lam <
        Hr p sc q ((4 : ℝ) • (1 : M3))) : ¬ Polyconvex (nonW p sc q lam c) := by
  rintro ⟨g, -, hg, hgW⟩
  -- the values at the eight matrices
  have val : ∀ {F : M3}, 0 < F.det → g (F, cofM F, F.det) = (nr p sc q lam c F : EReal) :=
    fun {F} hF => by
      rw [← hgW, nonW, if_pos hF, EReal.coe_ennreal_ofReal, max_eq_left]
      linarith [(nr_bounds (sc := sc) (q := q) hc hlam hF).1, Hr_nonneg p sc q hF]
  have v : ∀ {e s t : ℝ}, (e = 1 ∨ e = -1) → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      g (nF e s t, cofM (nF e s t), (nF e s t).det) ≤
        ((Hr p sc q (nF e s t) + lam * -(9 / 4) + c : ℝ) : EReal) := by
    intro e s t he hs ht
    have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have ht2 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    have hd : 0 < (nF e s t).det := by
      rw [det_nF e s t hs2 ht2]; rcases he with rfl | rfl <;> norm_num
    rw [val hd, nr, quadP_nF he2 hs2 ht2]
  have o : ((1 : ℝ) = 1 ∨ (1 : ℝ) = -1) := Or.inl rfl
  have m : ((-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) := Or.inr rfl
  have key := Polyconvex.midpoint hg
    (Polyconvex.midpoint hg (Polyconvex.midpoint hg (v o o o) (v o o m))
      (Polyconvex.midpoint hg (v o m o) (v o m m)))
    (Polyconvex.midpoint hg (Polyconvex.midpoint hg (v m o o) (v m o m))
      (Polyconvex.midpoint hg (v m m o) (v m m m)))
  -- the mean of the minors
  have h4 : 0 < ((4 : ℝ) • (1 : M3)).det := by
    rw [Matrix.det_fin_three]; simp
  have mean : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) •
        ((nF 1 1 1, cofM (nF 1 1 1), (nF 1 1 1).det) : M3 × M3 × ℝ) +
        (1 / 2 : ℝ) • (nF 1 1 (-1), cofM (nF 1 1 (-1)), (nF 1 1 (-1)).det)) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (nF 1 (-1) 1, cofM (nF 1 (-1) 1), (nF 1 (-1) 1).det) +
        (1 / 2 : ℝ) • (nF 1 (-1) (-1), cofM (nF 1 (-1) (-1)), (nF 1 (-1) (-1)).det))) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • ((1 / 2 : ℝ) •
        (nF (-1) 1 1, cofM (nF (-1) 1 1), (nF (-1) 1 1).det) +
        (1 / 2 : ℝ) • (nF (-1) 1 (-1), cofM (nF (-1) 1 (-1)), (nF (-1) 1 (-1)).det)) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (nF (-1) (-1) 1, cofM (nF (-1) (-1) 1), (nF (-1) (-1) 1).det) +
        (1 / 2 : ℝ) • (nF (-1) (-1) (-1), cofM (nF (-1) (-1) (-1)), (nF (-1) (-1) (-1)).det))) =
      ((4 : ℝ) • (1 : M3), cofM ((4 : ℝ) • (1 : M3)), ((4 : ℝ) • (1 : M3)).det) := by
    exact Prod.ext mean_nF (Prod.ext mean_cof mean_det)
  rw [mean, val h4, EReal.coe_le_coe_iff, nr] at key
  have h0 : quadP ((4 : ℝ) • (1 : M3) - (4 : ℝ) • (1 : M3)) = 0 := by simp [quadP]
  rw [h0] at key
  linarith

/-- **`ex:nonpoly`.** -/
theorem exists_nonpolyconvex (hp : 3 < p) (hq : 0 < q) :
    ∃ lam > 0, ∃ c > 0,
      (∀ F : M3, 0 < F.det →
        0 ≤ Hr p sc q F + lam * quadP (F - (4 : ℝ) • (1 : M3)) + c ∧
        nonW p sc q lam c F = ENNReal.ofReal (Hr p sc q F + lam * quadP (F - (4 : ℝ) • (1 : M3)) + c)) ∧
      (∀ F : M3, ¬ 0 < F.det → nonW p sc q lam c F = ⊤) ∧
      ContinuousOn (nonW p sc q lam c) {F : M3 | 0 < F.det} ∧
      Bounds p sc q (nonW p sc q lam c) ∧
      (∀ F : M3, 0 < F.det → cellZ p (nonW p sc q lam c) F = nonW p sc q lam c F) ∧
      ¬ Polyconvex (nonW p sc q lam c) := by
  set S := (Hr p sc q (nF 1 1 1) + Hr p sc q (nF 1 1 (-1)) + Hr p sc q (nF 1 (-1) 1) +
      Hr p sc q (nF 1 (-1) (-1)) + Hr p sc q (nF (-1) 1 1) + Hr p sc q (nF (-1) 1 (-1)) +
      Hr p sc q (nF (-1) (-1) 1) + Hr p sc q (nF (-1) (-1) (-1))) / 8 with hS
  set lam : ℝ := |S - Hr p sc q ((4 : ℝ) • (1 : M3))| + 1 with hlam
  have hl : 0 < lam := by positivity
  obtain ⟨c, hc0, hc⟩ := exists_absorb (p := p) (by linarith) hl
  refine ⟨lam, hl, c, hc0, fun F hF => ⟨?_, by rw [nonW, if_pos hF, nr]⟩,
    fun F hF => by rw [nonW, if_neg hF], ?_, bounds_nonW hc0 hc hl,
    fun F hF => cellZ_nonW hp hq hc0 hc hl hF, not_polyconvex hl hc ?_⟩
  · have h := (nr_bounds (sc := sc) (q := q) hc hl hF).1
    have h0 := Hr_nonneg p sc q hF
    rw [nr] at h; linarith
  · have h1 : ContinuousOn (fun F : M3 => ENNReal.ofReal (nr p sc q lam c F)) {F : M3 | 0 < F.det} :=
      fun F hF => (ENNReal.continuous_ofReal.continuousAt.comp
        (((continuousAt_Hr (by linarith) hF).add ((continuous_quadP.comp
          (continuous_id.sub continuous_const)).continuousAt.const_mul lam)).add
            continuousAt_const)).continuousWithinAt
    exact h1.congr fun F hF => if_pos hF
  · have := le_abs_self (S - Hr p sc q ((4 : ℝ) • (1 : M3)))
    linarith

end DetCofPos.Paper
