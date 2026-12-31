import DetCofPos.Weak.ReverseSetup

/-!
# The energy factor

The factor is bounded uniformly when the polyhedral charts act in the source. `gam_layer_le` is
applied with `3 * M` and `t = 2 / D k`.
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

variable {p : ℝ} {sc : CofExp} {q b M c : ℝ} {u : Sp 3 → Sp 3}

/-- The product of the two distortion factors is absorbed if `M` is replaced by `3 * M`. -/
theorem products_bound (hb : 1 < b) (hM : 1 ≤ M) (Z : SphereSystem u b M)
    {k l : ℕ} (hl : l ≤ k + 1) :
    2 * (1 / (Z.r l - Z.r (l+1))) * Z.D k ≤ Real.exp (3*M * b^(k+2)) := by
  have hb0 : 0 < b := by linarith
  have hM0 : 0 < M := by linarith
  let X := M * b ^ (k+2)
  have he : 1 ≤ X := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hb.le)
  have h1 : 2 ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  have h2 : 1 / (Z.r l - Z.r (l+1)) ≤ Real.exp X := by
    refine (Z.inv_t_le l).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le (by omega)) hM0.le
  have h3 : Z.D k ≤ Real.exp X := by
    refine (Z.D_le k).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le (by omega)) hM0.le
  have ht := Z.t_pos l
  have hd := Z.D_one k
  calc
    _ ≤ Real.exp X * Real.exp X * Real.exp X := by gcongr
    _ = _ := by rw [← Real.exp_add,← Real.exp_add]; unfold X; congr 1; ring

/-- The energy factor for the polyhedral layer `k + 1` and the radial layer `l + 2`. -/
theorem interior_budget (hp : 0 < p) (hq : 0 < q) (hb : 1 < b) (hM : 1 ≤ M)
    (hc : 0 < c) (hc2 : Real.log 2 ≤ c * (b-1))
    (hη : 3*M * (3 + p * b ^ 2 + 2 * (sc : ℝ) * b ^ 2 + 3 * q * (1 + b ^ 2)) ≤ c * etaC p sc q b)
    (Z : SphereSystem u b M) {k l : ℕ} (hk : k ≤ l+1) (hl : l ≤ k+1) :
    gam p sc q (2 * srcL Z.r (Rk c b) (l+2)) (2 / srcℓ (Rk c b) (l+2))
      (2 * Z.tgtL (Rk c b) (k+1)) (2 / Z.tgtℓ (Rk c b) (k+1)) ≤
      48 * Real.exp (3 * c) * (216 ^ p + (216 ^ 2) ^ (sc : ℝ) + 18432 ^ q) := by
  have hb0 : 0 < b := by linarith
  have hM0 : 0 < M := by linarith
  have hD : 0 < Z.D k := by linarith [Z.D_one k]
  have ht := Z.t_pos l
  have h1 := Rk_pos c b k
  have h2 := Rk_pos c b (k+1)
  have h3 := Rk_pos c b (k+2)
  have h4 := Rk_pos c b l
  have h5 := Rk_pos c b (l+1)
  have he : 1 / (2 / Z.D k) ≤ Real.exp (3*M * b^k) := by
    refine le_trans (b := Z.D k) ?_ ((Z.D_le k).trans (Real.exp_le_exp.mpr ?_))
    · rw [div_div_eq_mul_div]
      linarith
    · gcongr; linarith
  have hx : 2 * (Rk c b k * Z.D k) = 2 * (2 * Rk c b k / (2 / Z.D k)) := by
    rw [div_div_eq_mul_div]; ring
  have hRp : Rk c b l ≤ Rp c b k := by
    cases k with
    | zero =>
      have hh := (halving_Rk hb hc hc2).le_half l
      rw [Rp]
      linarith
    | succ k =>
      rw [Rp]
      exact Rk_anti hb hc hc2 (by omega)
  have hRp0 : 0 ≤ Rp c b k := h4.le.trans hRp
  have hY : (2 * (2 * Rk c b l / (Z.r l - Z.r (l+1)))) *
      (2 / (Rk c b (k+1) * (Z.D k)⁻¹)) ≤
      (2 * (Rp c b k * Real.exp (3*M * b^(k+2)))) * (2 / Rk c b (k+1)) := by
    calc
      _ = 2 * (Rk c b l * (2 * (1 / (Z.r l - Z.r (l+1))) * Z.D k)) *
            (2 / Rk c b (k+1)) := by field_simp
      _ ≤ _ := by
        have hh := products_bound hb hM Z (k := k) hl
        gcongr
  have hW : (2 / Rk c b (l+1)) * (2 * (Rk c b k * Z.D k)) ≤
      (2 * (Real.exp (3*M * b^(k+2)) / Rk c b (k+2))) *
        (2 * (2 * Rk c b k / (2 / Z.D k))) := by
    rw [← hx]
    have hle : 1 ≤ Real.exp (3*M * b^(k+2)) := Real.one_le_exp (by positivity)
    have hle' : Rk c b (k+2) ≤ Rk c b (l+1) := Rk_anti hb hc hc2 (by omega)
    rw [← mul_div_assoc]
    gcongr
    linarith
  rw [srcL, srcℓ, SphereSystem.tgtL, SphereSystem.tgtℓ]
  exact (gam_le hp hq (by positivity) (by positivity) (by positivity) (by positivity)
    hx.le hY hW).trans (gam_layer_le hp hq hb (by linarith : 1 ≤ 3*M) hc hη
      (by positivity : 0 < 2 / Z.D k) he)

-- the outer bounds, adapted from `DetCofPos.CT.FillEnergy`
theorem tgtL_le_zero {i : ℕ} (Z : SphereSystem u b M) (hR : Halving (Rk c b)) (hi : i ≤ 1) :
    Z.tgtL (Rk c b) i ≤ Real.exp M := by
  rcases i with - | m
  · exact Z.Ds_le
  · obtain rfl : m = 0 := by omega
    change Rk c b 0 * Z.D 0 ≤ _
    have a1 := Z.D_le 0
    rw [pow_zero, mul_one] at a1
    have a2 := hR.le_half 0
    have a3 := Z.D_one 0
    have a4 := Rk_pos c b 0
    nlinarith

theorem tgtℓ_le_zero {i : ℕ} (Z : SphereSystem u b M) (hR : Halving (Rk c b)) (hi : i ≤ 1) :
    2 / Z.tgtℓ (Rk c b) i ≤ 2 * (Real.exp M / Rk c b 1) := by
  have R0 := Rk_pos c b 1
  have R1 : Rk c b 1 ≤ 1 := by linarith [hR.le_half 1]
  have e0 := Real.exp_pos M
  rcases i with - | m
  · change 2 / Z.Ds⁻¹ ≤ _
    rw [div_inv_eq_mul]
    have a1 := Z.Ds_le
    have a2 : Real.exp M ≤ Real.exp M / Rk c b 1 := by rw [le_div_iff₀ R0]; nlinarith
    linarith
  · obtain rfl : m = 0 := by omega
    change 2 / (Rk c b 1 * (Z.D 0)⁻¹) ≤ _
    have hD : 0 < Z.D 0 := by linarith [Z.D_one 0]
    have e : 2 / (Rk c b 1 * (Z.D 0)⁻¹) = 2 * (Z.D 0 / Rk c b 1) := by field_simp
    rw [e]
    have a1 := Z.D_le 0
    rw [pow_zero, mul_one] at a1
    gcongr

noncomputable def outerCost (p : ℝ) (sc : CofExp) (q b M c : ℝ) : ℝ :=
  gam p sc q (14 + 4 * Real.exp M) (2 / Rk c b 1)
    (2 * Real.exp M) (2 * (Real.exp M / Rk c b 1))

theorem outer_budget (hp : 0 < p) (hq : 0 < q) (hR : Halving (Rk c b))
    (Z : SphereSystem u b M) {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 2) :
    gam p sc q (2 * srcL Z.r (Rk c b) j) (2 / srcℓ (Rk c b) j)
      (2 * Z.tgtL (Rk c b) i) (2 / Z.tgtℓ (Rk c b) i) ≤ outerCost p sc q b M c := by
  have h1 := Rk_pos c b 0
  have h2 := Rk_pos c b 1
  have h3 := hR.le_half 1
  have h4 := Real.exp_pos M
  have hd : 0 < Z.D 0 := by linarith [Z.D_one 0]
  have hds : 0 < Z.Ds := by linarith [Z.Ds_one]
  have ht := Z.t_pos 0
  have hs : 0 < srcL Z.r (Rk c b) j ∧ 2 * srcL Z.r (Rk c b) j ≤ 14 + 4 * Real.exp M ∧
      0 < srcℓ (Rk c b) j ∧ 2 / srcℓ (Rk c b) j ≤ 2 / Rk c b 1 := by
    interval_cases j
    · simp only [srcL,srcℓ]
      refine ⟨one_pos,by linarith,one_pos,?_⟩
      exact div_le_div_of_nonneg_left (by norm_num) h2 (by linarith)
    · simp only [srcL,srcℓ]
      exact ⟨by norm_num,by linarith,by norm_num,div_le_div_of_nonneg_left (by norm_num) h2 h3⟩
    · simp only [srcL,srcℓ]
      refine ⟨by positivity,?_,h2,le_rfl⟩
      have h := Z.inv_t_le 0
      rw [pow_zero,mul_one] at h
      rw [hR.zero]
      linarith
  obtain ⟨ha,hα,hb,hβ⟩ := hs
  have hT : 0 < Z.tgtL (Rk c b) i ∧ 0 < Z.tgtℓ (Rk c b) i := by
    interval_cases i <;> simp only [SphereSystem.tgtL, SphereSystem.tgtℓ] <;> constructor <;> positivity
  obtain ⟨hL,hℓ⟩ := hT
  have hx : 2 * Z.tgtL (Rk c b) i ≤ 2 * Real.exp M := by
    linarith [tgtL_le_zero Z hR hi]
  have hy := tgtℓ_le_zero Z hR hi
  exact gam_le hp hq (by positivity) (by positivity) (by positivity) (by positivity)
    hx (mul_le_mul hα hy (by positivity) (by positivity))
      (mul_le_mul hβ hx (by positivity) (by positivity))

/-- The same `c` and `C` are valid for all the systems of charts of type `b, M`. -/
theorem exists_budget (hp : 0 < p) (hq : 0 < q) (hb : b ∈ Ioo 1 (bStar p sc q))
    (hM : 1 ≤ M) :
    ∃ c C : ℝ, 0 < c ∧ Real.log 2 ≤ c * (b-1) ∧
      ∀ (u : Sp 3 → Sp 3) (Z : SphereSystem u b M), ReverseBudget p sc q b M c C Z := by
  have hη := etaC_pos hb
  have hb1 : 0 < b - 1 := by linarith [hb.1]
  set c := max 1 (max (Real.log 2 / (b - 1))
    (3*M * (3 + p * b ^ 2 + 2 * (sc : ℝ) * b ^ 2 + 3 * q * (1 + b ^ 2)) / etaC p sc q b)) with hc
  have c1 : 1 ≤ c := le_max_left _ _
  have c0 : 0 < c := by linarith
  have c2 : Real.log 2 ≤ c * (b - 1) := by
    rw [← div_le_iff₀ hb1]; exact (le_max_left _ _).trans (le_max_right _ _)
  have c3 : 3*M * (3 + p * b ^ 2 + 2 * (sc : ℝ) * b ^ 2 + 3 * q * (1 + b ^ 2)) ≤ c * etaC p sc q b := by
    rw [← div_le_iff₀ hη]; exact (le_max_right _ _).trans (le_max_right _ _)
  let C := max (outerCost p sc q b M c) (48 * Real.exp (3 * c) * (216 ^ p + (216 ^ 2) ^ (sc : ℝ) + 18432 ^ q))
  refine ⟨c,C,c0,c2,fun u Z i j hij hji => ?_⟩
  by_cases h : i = 0 ∨ j ≤ 1
  · exact (outer_budget hp hq (halving_Rk hb.1 c0 c2) Z (by omega : i ≤ 1)
      (by omega : j ≤ 2)).trans (le_max_left _ _)
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, j = l+2 := ⟨j-2,by omega⟩
  exact (interior_budget hp hq hb.1 hM c0 c2 c3 Z
    (by omega : k ≤ l+1) (by omega : l ≤ k+1)).trans (le_max_right _ _)

end DetCofPos.ReverseFilling
