import DetCofPos.Paper.Prestress

/-!
# The density of Example 3

`objW` is the density `W` of Example 3. On `GL⁺(3)` it is `|F|^p + |cof F|^s + (det F)^{-q}` plus the terms
`term n F`, for `n ∈ ℕ`. The term of index `n` vanishes outside `T^n / 8 < det F < 8 T^n`, so at
most one of them is different from zero. `objW_lower` is the pointwise inequality of the proof.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q k T : ℝ}

/-! ## The affine function -/

/-- The affine function equal to `r ^ (-q)` at `1/2` and at `2`. -/
noncomputable def ell (q r : ℝ) : ℝ :=
  2 ^ q + (2 ^ (-q) - 2 ^ q) * ((r - 1 / 2) / (3 / 2))

/-- The difference `r ^ (-q) - ell q r`. -/
noncomputable def phi (q r : ℝ) : ℝ := r ^ (-q) - ell q r

theorem phi_half (q : ℝ) : phi q (1 / 2) = 0 := by
  have : ((1 : ℝ) / 2) ^ (-q) = 2 ^ q := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  rw [phi, ell, this]; ring

theorem phi_two (q : ℝ) : phi q 2 = 0 := by rw [phi, ell]; ring

theorem strictConvexOn_phi (hq : 0 < q) : StrictConvexOn ℝ (Ioi 0) (phi q) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  have h1 := strictConcaveOn_log_Ioi.2 hx hy hxy ha hb hab
  have h2 := convexOn_exp.2 (mem_univ (Real.log x * -q)) (mem_univ (Real.log y * -q)) ha.le hb.le
    hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  have h3 : 0 < a * x + b * y := by positivity
  have h4 : (a * x + b * y) ^ (-q) < a * x ^ (-q) + b * y ^ (-q) := by
    rw [Real.rpow_def_of_pos h3, Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hy']
    refine lt_of_lt_of_le (Real.exp_lt_exp.2 ?_) h2
    nlinarith
  have h5 : ell q (a * x + b * y) = a * ell q x + b * ell q y := by
    have : b = 1 - a := by linarith
    rw [this]; simp only [ell]; ring
  simp only [phi]
  rw [h5]; linarith

theorem phi_nonpos (hq : 0 < q) {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 2) : phi q r ≤ 0 := by
  have h := (strictConvexOn_phi hq).convexOn.le_max_of_mem_Icc
    (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by norm_num) ⟨h1, h2⟩
  rwa [phi_half, phi_two, max_self] at h

theorem phi_pos_quarter (hq : 0 < q) : 0 < phi q (1 / 4) := by
  by_contra h
  push Not at h
  have h1 := (strictConvexOn_phi hq).2 (show (1 / 4 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) (show (0 : ℝ) < 6 / 7 by norm_num)
    (show (0 : ℝ) < 1 / 7 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h1
  rw [show (6 / 7 * (1 / 4) + 1 / 7 * 2 : ℝ) = 1 / 2 by norm_num, phi_half, phi_two] at h1
  linarith

theorem phi_pos_four (hq : 0 < q) : 0 < phi q 4 := by
  by_contra h
  push Not at h
  have h1 := (strictConvexOn_phi hq).2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (4 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num) (show (0 : ℝ) < 4 / 7 by norm_num)
    (show (0 : ℝ) < 3 / 7 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h1
  rw [show (4 / 7 * (1 / 2) + 3 / 7 * 4 : ℝ) = 2 by norm_num, phi_half, phi_two] at h1
  linarith

/-- The convex function `phi` is bounded from below by a positive number outside `[1/4, 4]`. -/
theorem exists_phi_ge (hq : 0 < q) :
    ∃ c > 0, ∀ r : ℝ, 0 < r → (r < 1 / 4 ∨ 4 < r) → c ≤ phi q r := by
  refine ⟨min (phi q (1 / 4)) (phi q 4), lt_min (phi_pos_quarter hq) (phi_pos_four hq),
    fun r hr h => ?_⟩
  have hc := (strictConvexOn_phi hq).convexOn
  rcases h with h | h
  · refine (min_le_left _ _).trans ?_
    have h1 := hc.le_max_of_mem_Icc (show r ∈ Ioi 0 from hr)
      (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num) (z := 1 / 4) ⟨h.le, by norm_num⟩
    rw [phi_half] at h1
    exact (le_max_iff.1 h1).resolve_right (not_le.2 (phi_pos_quarter hq))
  · refine (min_le_right _ _).trans ?_
    have h1 := hc.le_max_of_mem_Icc (show (2 : ℝ) ∈ Ioi 0 by norm_num)
      (show r ∈ Ioi 0 from hr) (z := 4) ⟨by norm_num, h.le⟩
    rw [phi_two] at h1
    exact (le_max_iff.1 h1).resolve_left (not_le.2 (phi_pos_four hq))

/-- `phi` is nonnegative outside `[1/2, 2]`. -/
theorem phi_nonneg (hq : 0 < q) {r : ℝ} (hr : 0 < r) (h : r < 1 / 2 ∨ 2 < r) : 0 ≤ phi q r := by
  have hc := (strictConvexOn_phi hq).convexOn
  by_contra h0
  push Not at h0
  rcases h with h | h
  · have h1 := (strictConvexOn_phi hq).2 (show r ∈ Ioi 0 from hr)
      (show (2 : ℝ) ∈ Ioi 0 by norm_num) (by linarith)
      (show 0 < (2 - 1 / 2) / (2 - r) by apply div_pos <;> linarith)
      (show 0 < (1 / 2 - r) / (2 - r) by apply div_pos <;> linarith)
      (by have : (2 - r) ≠ 0 := by linarith
          field_simp; ring)
    have e : (2 - 1 / 2) / (2 - r) * r + (1 / 2 - r) / (2 - r) * 2 = 1 / 2 := by
      have : (2 - r) ≠ 0 := by linarith
      field_simp; ring
    simp only [smul_eq_mul] at h1
    rw [e, phi_half, phi_two] at h1
    have : 0 < (2 - 1 / 2) / (2 - r) := by apply div_pos <;> linarith
    nlinarith
  · have h1 := hc.le_max_of_mem_Icc (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show r ∈ Ioi 0 from hr) (z := 2) ⟨by norm_num, h.le⟩
    have h2 := (strictConvexOn_phi hq).2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show r ∈ Ioi 0 from hr) (by linarith)
      (show 0 < (r - 2) / (r - 1 / 2) by apply div_pos <;> linarith)
      (show 0 < (2 - 1 / 2) / (r - 1 / 2) by apply div_pos <;> linarith)
      (by have : (r - 1 / 2) ≠ 0 := by linarith
          rw [← add_div, div_eq_one_iff_eq this]; ring)
    have e : (r - 2) / (r - 1 / 2) * (1 / 2) + (2 - 1 / 2) / (r - 1 / 2) * r = 2 := by
      have : (r - 1 / 2) ≠ 0 := by linarith
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff this]; ring
    simp only [smul_eq_mul] at h2
    rw [e, phi_half, phi_two] at h2
    have : 0 < (2 - 1 / 2) / (r - 1 / 2) := by apply div_pos <;> linarith
    nlinarith

theorem ell_nonneg (hq : 0 < q) {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 2) : 0 ≤ ell q r := by
  have := phi_nonpos hq h1 h2
  rw [phi] at this
  linarith [Real.rpow_nonneg (show 0 ≤ r by linarith) (-q)]

/-- The upper bound of the negative part of `phi`. -/
theorem neg_phi_le (hq : 0 < q) {r : ℝ} (hr : 0 < r) :
    max 0 (-phi q r) ≤ 4 ^ q * r ^ (-q) := by
  have h0 : 0 ≤ 4 ^ q * r ^ (-q) := by positivity
  refine max_le h0 ?_
  by_cases h : 1 / 2 ≤ r ∧ r ≤ 2
  · have h1 : (2 : ℝ) ^ (-q) ≤ r ^ (-q) := Real.rpow_le_rpow_of_nonpos hr h.2 (by linarith)
    have h2 : (2 : ℝ) ^ (-q) ≤ 2 ^ q :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : ell q r ≤ 2 ^ q := by
      rw [ell]
      have : 0 ≤ (r - 1 / 2) / (3 / 2) := by
        apply div_nonneg <;> linarith [h.1]
      nlinarith
    have h4 : (2 : ℝ) ^ q = 4 ^ q * 2 ^ (-q) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), mul_assoc,
        ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
    have h5 : (0 : ℝ) < 4 ^ q := by positivity
    have h6 := mul_le_mul_of_nonneg_left h1 h5.le
    rw [phi]
    linarith [Real.rpow_nonneg hr.le (-q)]
  · have : 0 ≤ phi q r := phi_nonneg hq hr (by
      by_contra h'; push Not at h'; exact h h')
    linarith

/-! ## The scaling -/

/-- The factor `t ^ (-1/3)`. -/
noncomputable def rS (t : ℝ) : ℝ := t ^ (-(1 / 3) : ℝ)

/-- The matrix `t ^ (-1/3) F`. -/
noncomputable def dS (t : ℝ) (F : M3) : M3 := rS t • F

theorem rS_pos {t : ℝ} (ht : 0 < t) : 0 < rS t := Real.rpow_pos_of_pos ht _

theorem rS_cube {t : ℝ} (ht : 0 < t) : rS t ^ 3 = t⁻¹ := by
  rw [rS, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one]
  norm_num

theorem rS_sq {t : ℝ} (ht : 0 < t) : rS t ^ 2 = t ^ (-(2 / 3) : ℝ) := by
  rw [rS, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 1; norm_num

theorem one_le_rS {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : 1 ≤ rS t :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht h1 (by norm_num)

/-! ## The terms -/

/-- The cut-off function: `1` on `[1/4, 4]` and `0` outside `]1/8, 8[`. -/
noncomputable def chi (r : ℝ) : ℝ := max 0 (min 1 (min (8 * r - 1) (2 - r / 4)))

theorem chi_nonneg (r : ℝ) : 0 ≤ chi r := le_max_left _ _
theorem chi_le_one (r : ℝ) : chi r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem chi_eq_one {r : ℝ} (h1 : 1 / 4 ≤ r) (h2 : r ≤ 4) : chi r = 1 := by
  rw [chi, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

theorem chi_eq_zero {r : ℝ} (h : r ≤ 1 / 8 ∨ 8 ≤ r) : chi r = 0 := by
  refine max_eq_left ?_
  rcases h with h | h
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

/-- The constant `M` of the lower bound of `ψ`. -/
def bM : ℝ := 1000000

/-- The minimum in the definition of `U`. -/
noncomputable def cap (p : ℝ) (sc : CofExp) (q k T : ℝ) (n : ℕ) (F : M3) : ℝ :=
  min (n * (psi k (dS (T ^ n) F) + bM)) (1 + Hr p sc q F)

/-- The term of index `n`. -/
noncomputable def term (p : ℝ) (sc : CofExp) (q k T : ℝ) (n : ℕ) (F : M3) : ℝ :=
  (T ^ n) ^ (-q) * max 0 (-phi q (F.det / T ^ n)) + chi (F.det / T ^ n) * cap p sc q k T n F

/-- The real value of the density on `GL⁺(3)`. -/
noncomputable def wr (p : ℝ) (sc : CofExp) (q k T : ℝ) (F : M3) : ℝ :=
  frob F ^ p + cofN F ^ (sc : ℝ) + F.det ^ (-q) + ∑' n, term p sc q k T n F

/-- The density of Example 3. -/
noncomputable def objW (p : ℝ) (sc : CofExp) (q k T : ℝ) (F : M3) : ℝ≥0∞ :=
  if 0 < F.det then ENNReal.ofReal (wr p sc q k T F) else ⊤

section terms

variable (hq : 0 < q) (hk : 1 ≤ k) (hT : 0 < T) (hT' : T ≤ 1 / 100)
include hq hk hT

omit hq hT in
theorem cap_nonneg (n : ℕ) {F : M3} (hF : 0 < F.det) : 0 ≤ cap p sc q k T n F := by
  refine le_min (mul_nonneg n.cast_nonneg ?_) (by linarith [Hr_nonneg p sc q hF])
  have := psi_ge hk (dS (T ^ n) F)
  rw [bM]; linarith

omit hq in
theorem term_nonneg (n : ℕ) {F : M3} (hF : 0 < F.det) : 0 ≤ term p sc q k T n F :=
  add_nonneg (mul_nonneg (by positivity) (le_max_left _ _))
    (mul_nonneg (chi_nonneg _) (cap_nonneg hk n hF))

omit hk in
theorem term_eq_zero (n : ℕ) {F : M3} (hF : 0 < F.det)
    (h : F.det / T ^ n ≤ 1 / 8 ∨ 8 ≤ F.det / T ^ n) : term p sc q k T n F = 0 := by
  have h1 : 0 < F.det / T ^ n := by positivity
  have h2 : 0 ≤ phi q (F.det / T ^ n) := phi_nonneg hq h1 (by
    rcases h with h | h
    · left; linarith
    · right; linarith)
  rw [term, chi_eq_zero h, max_eq_left (by linarith)]; simp

omit hq hk in
theorem scale_rpow (n : ℕ) {d : ℝ} (hd : 0 < d) :
    (T ^ n) ^ (-q) * (d / T ^ n) ^ (-q) = d ^ (-q) := by
  rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity)]

omit hk in
theorem term_le (n : ℕ) {F : M3} (hF : 0 < F.det) :
    term p sc q k T n F ≤ 4 ^ q * F.det ^ (-q) + (1 + Hr p sc q F) := by
  have h1 : 0 < F.det / T ^ n := by positivity
  have h2 := mul_le_mul_of_nonneg_left (neg_phi_le hq h1)
    (show 0 ≤ (T ^ n) ^ (-q) by positivity)
  have h3 := scale_rpow (q := q) hT n hF
  have h4 : chi (F.det / T ^ n) * cap p sc q k T n F ≤ 1 + Hr p sc q F := by
    have h5 : cap p sc q k T n F ≤ 1 + Hr p sc q F := min_le_right _ _
    have h6 := Hr_nonneg p sc q hF
    refine (mul_le_mul_of_nonneg_left h5 (chi_nonneg _)).trans ?_
    exact mul_le_of_le_one_left (by linarith) (chi_le_one _)
  rw [term]
  have h7 : (T ^ n) ^ (-q) * (4 ^ q * (F.det / T ^ n) ^ (-q)) = 4 ^ q * F.det ^ (-q) := by
    rw [← h3]; ring
  linarith

include hT'

omit hq hk in
/-- Two different intervals are disjoint. -/
theorem interval_disjoint {m n : ℕ} (hmn : m < n) {d : ℝ} (h : 1 / 8 < d / T ^ m) :
    8 ≤ d / T ^ n := by
  have h1 : 0 < T ^ m := by positivity
  have h2 : 0 < T ^ n := by positivity
  rw [lt_div_iff₀ h1] at h
  rw [le_div_iff₀ h2]
  have h3 : T ^ n ≤ T ^ m * (1 / 100) := by
    calc T ^ n ≤ T ^ (m + 1) := pow_le_pow_of_le_one hT.le (by linarith) hmn
      _ = T ^ m * T := pow_succ _ _
      _ ≤ _ := by gcongr
  linarith

omit hk in
/-- At most one term is different from zero. -/
theorem tsum_cases {F : M3} (hF : 0 < F.det) : (∀ n, term p sc q k T n F = 0) ∨
    ∃ n, (∀ m ≠ n, term p sc q k T m F = 0) := by
  by_cases h : ∀ n, term p sc q k T n F = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨n, hn⟩ := h
  have h1 : ∀ m, term p sc q k T m F ≠ 0 → 1 / 8 < F.det / T ^ m ∧ F.det / T ^ m < 8 := fun m hm => by
    by_contra h2
    refine hm (term_eq_zero hq hT m hF ?_)
    by_contra h3; push Not at h3; exact h2 h3
  refine Or.inr ⟨n, fun m hm => ?_⟩
  by_contra h2
  rcases lt_or_gt_of_ne hm with h3 | h3
  · linarith [interval_disjoint hT hT' h3 (h1 m h2).1, (h1 n hn).2]
  · linarith [interval_disjoint hT hT' h3 (h1 n hn).1, (h1 m h2).2]

theorem tsum_bounds {F : M3} (hF : 0 < F.det) : (∀ n, term p sc q k T n F ≤ ∑' n, term p sc q k T n F) ∧
    0 ≤ ∑' n, term p sc q k T n F ∧
    ∑' n, term p sc q k T n F ≤ 4 ^ q * F.det ^ (-q) + (1 + Hr p sc q F) := by
  have h0 : 0 ≤ 4 ^ q * F.det ^ (-q) + (1 + Hr p sc q F) := by
    have := Hr_nonneg p sc q hF
    positivity
  rcases tsum_cases (p := p) (sc := sc) (k := k) hq hT hT' hF with h | ⟨n, h⟩
  · simp only [h, tsum_zero, le_refl, implies_true, true_and]; exact h0
  · rw [tsum_eq_single n h]
    refine ⟨fun m => ?_, term_nonneg hk hT n hF, term_le hq hT n hF⟩
    by_cases hm : m = n
    · rw [hm]
    · rw [h m hm]; exact term_nonneg hk hT n hF

omit hk in
/-- The value of the density at a matrix with a determinant in `[T^n / 2, 2 T^n]`. -/
theorem wr_le (n : ℕ) {F : M3} (hF : 0 < F.det) (h1 : 1 / 2 ≤ F.det / T ^ n)
    (h2 : F.det / T ^ n ≤ 2) : wr p sc q k T F ≤ frob F ^ p + cofN F ^ (sc : ℝ) +
      (T ^ n) ^ (-q) * ell q (F.det / T ^ n) +
      n * (psi k (dS (T ^ n) F) + bM) := by
  have h3 : ∑' m, term p sc q k T m F = term p sc q k T n F := tsum_eq_single n fun m hm => by
    refine term_eq_zero hq hT m hF ?_
    by_contra h4; push Not at h4
    rcases lt_or_gt_of_ne hm with h3 | h3
    · linarith [interval_disjoint hT hT' h3 h4.1]
    · linarith [interval_disjoint hT hT' h3 (show 1 / 8 < F.det / T ^ n by linarith), h4.2]
  have h4 := phi_nonpos hq h1 h2
  have h5 := scale_rpow (q := q) hT n hF
  have h6 : cap p sc q k T n F ≤ _ := min_le_left _ _
  rw [wr, h3, term, chi_eq_one (by linarith) (by linarith), one_mul, max_eq_right (by linarith),
    phi, ← h5]
  linarith

/-! ## Continuity -/

omit hq hk hT hT' in
theorem continuous_dS (t : ℝ) : Continuous (dS t) := continuous_id.const_smul (rS t)

omit hq hk hT' in
theorem continuousAt_term (hp : 0 ≤ p) (n : ℕ) {F : M3} (hF : 0 < F.det) :
    ContinuousAt (term p sc q k T n) F := by
  have hd : ContinuousAt (fun F : M3 => F.det / T ^ n) F :=
    (continuous_id.matrix_det.div_const _).continuousAt
  have h1 : 0 < F.det / T ^ n := by positivity
  have h2 : ContinuousAt (fun F : M3 => phi q (F.det / T ^ n)) F := by
    unfold phi ell
    exact (hd.rpow_const (Or.inl h1.ne')).sub (continuousAt_const.add
      (continuousAt_const.mul ((hd.sub continuousAt_const).div_const _)))
  have h3 : Continuous chi := by unfold chi; fun_prop
  have h4 : ContinuousAt (cap p sc q k T n) F := by
    unfold cap
    exact ((continuous_const.mul (((continuous_psi k).comp (continuous_dS _)).add
      continuous_const)).continuousAt).min (continuousAt_const.add (continuousAt_Hr hp hF))
  unfold term
  exact (continuousAt_const.mul (continuousAt_const.max h2.neg)).add
    ((h3.continuousAt.comp hd).mul h4)

omit hk in
theorem continuousAt_wr (hp : 0 ≤ p) {F : M3} (hF : 0 < F.det) :
    ContinuousAt (wr p sc q k T) F := by
  have hT1 : T < 1 := by linarith
  obtain ⟨N, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hT.le hT1).eventually
    (gt_mem_nhds (show 0 < F.det / 16 by positivity)))).exists
  have h1 : ∀ᶠ G : M3 in 𝓝 F, F.det / 2 < G.det :=
    continuous_id.matrix_det.continuousAt.eventually (lt_mem_nhds (by
      simp only [id]; linarith))
  have h2 : ContinuousAt (fun G => ∑ n ∈ Finset.range N, term p sc q k T n G) F :=
    tendsto_finsetSum _ fun n _ => continuousAt_term hT hp n hF
  have h3 : ContinuousAt (fun G => ∑' n, term p sc q k T n G) F := by
    refine h2.congr (h1.mono fun G hG => (tsum_eq_sum fun n hn => ?_).symm)
    have hG0 : 0 < G.det := by linarith
    refine term_eq_zero hq hT n hG0 (Or.inr ?_)
    rw [Finset.mem_range, not_lt] at hn
    rw [le_div_iff₀ (by positivity)]
    have := pow_le_pow_of_le_one hT.le hT1.le hn
    linarith
  unfold wr
  exact (continuousAt_Hr hp hF).add h3

omit hk in
theorem continuousOn_objW (hp : 0 ≤ p) : ContinuousOn (objW p sc q k T) {F : M3 | 0 < F.det} := by
  have h1 : ContinuousOn (fun F : M3 => ENNReal.ofReal (wr p sc q k T F)) {F : M3 | 0 < F.det} :=
    fun F hF => (ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_wr hq hT hT' hp hF)).continuousWithinAt
  exact h1.congr fun F hF => if_pos hF

/-! ## The growth condition -/

theorem wr_bounds {F : M3} (hF : 0 < F.det) :
    Hr p sc q F ≤ wr p sc q k T F ∧ 1 + wr p sc q k T F ≤ (2 + 4 ^ q) * (1 + Hr p sc q F) := by
  obtain ⟨-, h1, h2⟩ := tsum_bounds (p := p) hq hk hT hT' hF
  have h3 := Real.rpow_nonneg (frob_nonneg F) p
  have h4 := Real.rpow_nonneg hF.le (-q)
  have h5 : (0 : ℝ) < 4 ^ q := by positivity
  have h6 := Real.rpow_nonneg (cofN_nonneg F) (sc : ℝ)
  rw [wr]
  rw [Hr] at h2 ⊢
  constructor
  · linarith
  · nlinarith [mul_nonneg h5.le h3, mul_nonneg h5.le h6]

theorem bounds_objW (hp : 0 ≤ p) : Bounds p sc q (objW p sc q k T) := by
  refine ⟨?_, 1, (2 + 4 ^ q : ℝ).toNNReal, one_pos, fun A => ?_⟩
  · let _ : MeasurableSpace M3 := borel M3
    have : BorelSpace M3 := ⟨rfl⟩
    have hs : MeasurableSet {F : M3 | 0 < F.det} :=
      (isOpen_lt continuous_const continuous_id.matrix_det).measurableSet
    classical
    have h := (continuousOn_objW (sc := sc) (k := k) hq hT hT' hp).measurable_piecewise
      (g := fun _ => (⊤ : ℝ≥0∞)) continuousOn_const hs
    convert h using 1
    ext F
    by_cases hF : 0 < F.det
    · exact (piecewise_eq_of_mem {F : M3 | 0 < F.det} _ _ hF).symm
    · rw [objW, if_neg hF]
      exact (piecewise_eq_of_notMem {F : M3 | 0 < F.det} (objW p sc q k T) (fun _ => ⊤) hF).symm
  · by_cases hA : 0 < A.det
    · obtain ⟨h1, h2⟩ := wr_bounds (p := p) hq hk hT hT' hA
      have h0 := Hr_nonneg p sc q hA
      have hn : 0 ≤ wr p sc q k T A := h0.trans h1
      have e : 1 + objW p sc q k T A = ENNReal.ofReal (1 + wr p sc q k T A) := by
        rw [objW, if_pos hA, ENNReal.ofReal_add zero_le_one hn, ENNReal.ofReal_one]
      have h3 : 0 ≤ (4 : ℝ) ^ q := by positivity
      rw [e, one_add_H_of_pos hA]
      rw [ENNReal.coe_one, one_mul]
      change _ ∧ _ ≤ ENNReal.ofReal (2 + 4 ^ q) * _
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal h2⟩
    · have h1 : ENNReal.ofReal (2 + 4 ^ q) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
      rw [objW, if_neg hA, H_of_nonpos hA, add_top]
      refine ⟨le_top, ?_⟩
      change ⊤ ≤ ENNReal.ofReal (2 + 4 ^ q) * ⊤
      rw [ENNReal.mul_top h1]

/-! ## Frame-indifference -/

omit hq hk hT hT' in
theorem frob_rot {R : M3} (h1 : R.transpose * R = 1) (F : M3) : frob (R * F) = frob F := by
  have e : ∀ G : M3, frob G ^ 2 = (G.transpose * G).trace := fun G => by
    rw [frob_sq']
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h2 : frob (R * F) ^ 2 = frob F ^ 2 := by
    rw [e, e, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.transpose, h1,
      Matrix.one_mul]
  exact (pow_left_inj₀ (frob_nonneg _) (frob_nonneg _) two_ne_zero).1 h2

omit hq hk hT hT' in
theorem cofN_rot {R : M3} (h1 : R.transpose * R = 1) (h2 : R.det = 1) (F : M3) :
    cofN (R * F) = cofN F := by
  have e : ∀ G : M3, frob G ^ 2 = (G * G.transpose).trace := fun G => by
    rw [frob_sq']
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have h3 : R.adjugate * R.adjugate.transpose = 1 := by
    rw [Matrix.adjugate_transpose, ← Matrix.adjugate_mul_distrib, h1, Matrix.adjugate_one]
  have h4 : cofN (R * F) ^ 2 = cofN F ^ 2 := by
    rw [cofN, cofN, e, e, Matrix.adjugate_mul_distrib, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc R.adjugate, h3, Matrix.one_mul]
  exact (pow_left_inj₀ (cofN_nonneg _) (cofN_nonneg _) two_ne_zero).1 h4

omit hq hk hT hT' in
theorem dS_mul (R F : M3) (t : ℝ) : dS t (R * F) = R * dS t F := by
  rw [dS, dS, Matrix.mul_smul]

omit hq hk hT hT' in
theorem objW_rot {R : M3} (h1 : R.transpose * R = 1) (h2 : R.det = 1) (F : M3) :
    objW p sc q k T (R * F) = objW p sc q k T F := by
  have h3 : (R * F).det = F.det := by rw [Matrix.det_mul, h2, one_mul]
  have h4 : wr p sc q k T (R * F) = wr p sc q k T F := by
    simp only [wr, term, cap, Hr, h3, frob_rot h1, cofN_rot h1 h2, dS_mul, psi_mul h1 h2]
  rw [objW, objW, h3, h4]

omit hq hk hT hT' in
theorem cellZ_objW_rot {R : M3} (h1 : R.transpose * R = 1) (h2 : R.det = 1) (F : M3) :
    cellZ p (objW p sc q k T) (R * F) = cellZ p (objW p sc q k T) F := by
  simp only [cellZ, cellEnergy, Matrix.mul_assoc, objW_rot h1 h2]

/-! ## The pointwise inequality -/

omit hq hk hT hT' in
theorem Lam_le (X : M3) : bM + Lam X ≤ 1000100 * (1 + frob X ^ 2) := by
  have h : ∀ i j, |X i j| ≤ frob X := abs_le_frob X
  have h0 := frob_nonneg X
  have hp : ∀ i j k l, |X i j * X k l| ≤ frob X ^ 2 := fun i j k l => by
    rw [abs_mul, pow_two]; exact mul_le_mul (h i j) (h k l) (abs_nonneg _) h0
  have a1 := (abs_le.1 (hp 0 0 1 1)).1
  have a2 := (abs_le.1 (hp 1 1 2 2)).1
  have a3 := (abs_le.1 (hp 2 2 0 0)).1
  have a4 := (abs_le.1 (hp 1 2 2 1)).2
  have a5 := (abs_le.1 (hp 0 1 1 0)).2
  have b0 := (abs_le.1 (h 0 0)).2
  have b1 := (abs_le.1 (h 1 1)).1
  have b2 := (abs_le.1 (h 2 2)).2
  have h1 := frob_sq' X
  simp only [bM, Lam, trS, quadR]
  nlinarith [sq_nonneg (X 0 0), sq_nonneg (X 1 1), sq_nonneg (X 2 2), sq_nonneg (X 0 1),
    sq_nonneg (X 1 0), sq_nonneg (X 1 2), sq_nonneg (X 2 0), sq_nonneg (X 0 2), sq_nonneg (X 2 1),
    sq_nonneg (frob X - 1)]

omit hq hk hT hT' in
theorem frob_dS_sq (t : ℝ) (F : M3) : frob (dS t F) ^ 2 = rS t ^ 2 * frob F ^ 2 := by
  rw [dS, frob_smul, mul_pow, sq_abs]

omit hq hk hT hT' in
theorem frob_sub_one_sq (Y : M3) : frob (Y - 1) ^ 2 ≤ 2 * frob Y ^ 2 + 6 := by
  rw [frob_sq', frob_sq']
  simp [Matrix.sub_apply]
  nlinarith [sq_nonneg (Y 0 0 + 1), sq_nonneg (Y 1 1 + 1), sq_nonneg (Y 2 2 + 1),
    sq_nonneg (Y 0 1), sq_nonneg (Y 0 2), sq_nonneg (Y 1 0), sq_nonneg (Y 1 2), sq_nonneg (Y 2 0),
    sq_nonneg (Y 2 1)]

/-- The exponent `e` of Example 3. -/
noncomputable def ex (p q : ℝ) : ℝ := q * (1 - 2 / p) - 2 / 3

omit hq hk hT hT' in
/-- The square is absorbed by the power `p`. This replaces Hölder's inequality. -/
theorem sq_le_rpow (hp : 2 < p) {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) :
    t ^ 2 ≤ l ^ 2 + l ^ (2 - p) * t ^ p := by
  have h0 : 0 ≤ l ^ (2 - p) * t ^ p := by positivity
  rcases le_total t l with h | h
  · have := pow_le_pow_left₀ ht h 2; linarith
  · have t0 : 0 < t := hl.trans_le h
    have h1 : t ^ (2 - p) ≤ l ^ (2 - p) := Real.rpow_le_rpow_of_nonpos hl h (by linarith)
    have h2 : t ^ (2 - p) * t ^ p = t ^ 2 := by
      rw [← Real.rpow_add t0, ← Real.rpow_two]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht p)
    rw [h2] at h3; nlinarith [sq_nonneg l]

omit hq hk hT hT' in
/-- The estimate for the matrices with a large excess `B`. -/
theorem bad_bound (hp : 2 < p) {c' t B f x y : ℝ} (c0 : 0 < c') (t0 : 0 < t) (t1 : t ≤ 1)
    (hf : 0 ≤ f) (hbad : c' * t ^ (-q) ≤ B) (hx : x ≤ 1000100 * (1 + y))
    (hy : y ≤ 2 * (rS t ^ 2 * f ^ 2) + 6) (hq : 0 < q) :
    x ≤ 7000700 * (2 / c' + 1) * t ^ ex p q * (f ^ p + B) := by
  have r1 : 1 ≤ rS t := one_le_rS t0 t1
  have p0 : 0 < p := by linarith
  have hP := Real.rpow_nonneg hf p
  have hB0 : 0 ≤ B := le_trans (by positivity) hbad
  have h4 : 1 + y ≤ 7 * (rS t ^ 2 * (1 + f ^ 2)) := by
    have h : 1 ≤ rS t ^ 2 := by nlinarith
    have : 0 ≤ rS t ^ 2 * f ^ 2 := by positivity
    linarith
  -- the choice of the level
  obtain ⟨l, hl⟩ : ∃ l, l = t ^ (-q / p) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; positivity
  have l1 : 1 ≤ l := by
    rw [hl]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos t0 t1
      (div_nonpos_of_nonpos_of_nonneg (by linarith) p0.le)
  have e1 : l ^ 2 = t ^ (ex p q + 2 / 3) * t ^ (-q) := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul t0.le, ← Real.rpow_add t0]
    congr 1; rw [ex]; push_cast; field_simp; ring
  have e2 : l ^ (2 - p) = t ^ (ex p q + 2 / 3) := by
    rw [hl, ← Real.rpow_mul t0.le]
    congr 1; rw [ex]; field_simp; ring
  have e3 : rS t ^ 2 * t ^ (ex p q + 2 / 3) = t ^ ex p q := by
    rw [rS_sq t0, ← Real.rpow_add t0]; congr 1; ring
  have h5 := sq_le_rpow hp l0 hf
  have hs : 0 < t ^ (ex p q + 2 / 3) := by positivity
  have hE : 0 < t ^ ex p q := by positivity
  have h6 : t ^ (-q) ≤ B / c' := by rw [le_div_iff₀ c0]; linarith
  have h7 : 1 + f ^ 2 ≤ t ^ (ex p q + 2 / 3) * (2 * (B / c') + f ^ p) := by
    have h8 : 1 ≤ l ^ 2 := one_le_pow₀ l1
    have h9 := mul_le_mul_of_nonneg_left h6 hs.le
    rw [e2] at h5
    rw [mul_add]
    linarith
  have h10 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (rS t))
  rw [← mul_assoc, e3] at h10
  have h11 : 2 * (B / c') + f ^ p ≤ (2 / c' + 1) * (f ^ p + B) := by
    have h : 0 ≤ 2 / c' * f ^ p := by positivity
    have e : (2 / c' + 1) * (f ^ p + B) = 2 * (B / c') + f ^ p + (2 / c' * f ^ p + B) := by ring
    rw [e]; linarith
  have h12 := mul_le_mul_of_nonneg_left h11 hE.le
  have e : 7000700 * (2 / c' + 1) * t ^ ex p q * (f ^ p + B) =
      7000700 * (t ^ ex p q * ((2 / c' + 1) * (f ^ p + B))) := by ring
  rw [e]; linarith

/-- **The pointwise inequality.** -/
theorem wr_lower (hp : 2 < p) (hkψ : ∀ X : M3, 0 ≤ bX X + k * VG (1 + X)) :
    ∃ K > 0, ∀ (n : ℕ) (F : M3), 0 < F.det →
      (1 + n * (K * (T ^ n) ^ ex p q)) * ((T ^ n) ^ (-q) * ell q (F.det / T ^ n)) +
        n * (bM + Lam (dS (T ^ n) F - 1)) ≤
      (1 + n * (K * (T ^ n) ^ ex p q)) * wr p sc q k T F := by
  obtain ⟨c, hc, hφ⟩ := exists_phi_ge hq
  set c' := min c (4 ^ (-q)) with hc'
  have c0 : 0 < c' := lt_min hc (by positivity)
  refine ⟨7000700 * (2 / c' + 1), by positivity, fun n F hF => ?_⟩
  set K := 7000700 * (2 / c' + 1) with hK
  have K0 : 0 < K := by positivity
  obtain ⟨t, ht⟩ : ∃ t, t = T ^ n := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht]; exact pow_le_one₀ hT.le (by linarith)
  set X := dS (T ^ n) F - 1 with hX
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hr : 0 < F.det / t := by positivity
  have hP := Real.rpow_nonneg (frob_nonneg F) p
  have hQ := Real.rpow_nonneg (cofN_nonneg F) (sc : ℝ)
  have hcap := cap_nonneg (p := p) (sc := sc) (q := q) (T := T) hk n hF
  have hsc := scale_rpow (q := q) hT n hF
  rw [← ht] at hsc ⊢
  -- the excess
  set B := F.det ^ (-q) + term p sc q k T n F - t ^ (-q) * ell q (F.det / t) with hB
  have tq : 0 < t ^ (-q) := by positivity
  have hB1 : t ^ (-q) * phi q (F.det / t) ≤ B := by
    have := term_nonneg (p := p) (sc := sc) (q := q) hk hT n hF
    have e : t ^ (-q) * phi q (F.det / t) = F.det ^ (-q) - t ^ (-q) * ell q (F.det / t) := by
      rw [phi, mul_sub, hsc]
    rw [e]; linarith
  have hB2 : chi (F.det / t) * cap p sc q k T n F ≤ B := by
    have h1 := mul_le_mul_of_nonneg_left (le_max_right 0 (-phi q (F.det / t))) tq.le
    have e : t ^ (-q) * -phi q (F.det / t) = -(F.det ^ (-q) - t ^ (-q) * ell q (F.det / t)) := by
      rw [phi, ← hsc]; ring
    rw [hB, term, ← ht]; linarith
  have hB0 : 0 ≤ B := (mul_nonneg (chi_nonneg _) hcap).trans hB2
  have hE : 0 ≤ t ^ ex p q := by positivity
  -- the main estimate
  have main : n * (bM + Lam X) ≤ B + n * (K * t ^ ex p q) * (frob F ^ p + B) := by
    have bad : c' * t ^ (-q) ≤ B → n * (bM + Lam X) ≤
        B + n * (K * t ^ ex p q) * (frob F ^ p + B) := by
      intro hbad
      have h2 := frob_dS_sq t F
      have h13 := bad_bound hp c0 t0 t1 (frob_nonneg F) hbad (Lam_le X)
        ((frob_sub_one_sq (dS (T ^ n) F)).trans (by rw [← ht]; linarith)) hq
      rw [← hK] at h13
      have h14 := mul_le_mul_of_nonneg_left h13 hn
      have e : n * (K * t ^ ex p q) * (frob F ^ p + B) =
        n * (K * t ^ ex p q * (frob F ^ p + B)) := by ring
      rw [e]; linarith
    by_cases hin : 1 / 4 ≤ F.det / t ∧ F.det / t ≤ 4
    · rw [chi_eq_one hin.1 hin.2, one_mul] at hB2
      rcases le_total (n * (psi k (dS (T ^ n) F) + bM)) (1 + Hr p sc q F) with h | h
      · rw [cap, min_eq_left h] at hB2
        have h1 := Lam_le_psi hkψ X
        rw [hX, add_sub_cancel] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hn
        have : 0 ≤ n * (K * t ^ ex p q) * (frob F ^ p + B) := by positivity
        nlinarith
      · rw [cap, min_eq_right h] at hB2
        refine bad (le_trans ?_ hB2)
        have h1 : (4 : ℝ) ^ (-q) ≤ (F.det / t) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos hr hin.2 (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 tq.le
        rw [hsc] at h2
        have h3 := mul_le_mul_of_nonneg_right (min_le_right c (4 ^ (-q))) tq.le
        rw [Hr]; linarith
    · refine bad (le_trans ?_ hB1)
      have h1 := hφ _ hr (by by_contra h; push Not at h; exact hin h)
      have h2 := mul_le_mul_of_nonneg_left ((min_le_left c (4 ^ (-q))).trans h1) tq.le
      linarith
  have hw : t ^ (-q) * ell q (F.det / t) + (frob F ^ p + B) ≤ wr p sc q k T F := by
    have := (tsum_bounds (p := p) (sc := sc) hq hk hT hT' hF).1 n
    rw [wr, hB]; linarith
  have h1 : 0 ≤ n * (K * t ^ ex p q) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ 1 + n * (K * t ^ ex p q))
  linarith

end terms

end DetCofPos.Paper
