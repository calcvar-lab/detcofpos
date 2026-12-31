import DetCofPos.Statements

/-!
# Constants: the regime, the radii and the growth of `D_k`

* `Regime.beta_pos`: `3/s + 2/q < 1` gives `β > 0`. The inequality `p > 3` is `Regime.three_lt`.
* `rr_strictAnti`, `tendsto_rr`, `ww_add_le`: the conditions on the radii of the shells.
* `exists_growth_bound`: the growth condition (S4), with `M` independent of `h`. The logarithms of
  the constants grow polynomially in `k` and are dominated by `b^k`.
-/

open Filter Topology Set Geometry
open scoped ENNReal NNReal

namespace DetCofPos

/-! ## The regime -/

theorem Regime.beta_pos {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q) : 0 < betaR p sc q := by
  obtain ⟨-, hq, h⟩ := h
  have hs := sc.pos
  have h1 : 3 * q + 2 * (sc : ℝ) < sc * q := by
    have h2 : 3 / (sc : ℝ) + 2 / q = (3 * q + 2 * (sc : ℝ)) / (sc * q) := by field_simp
    rwa [h2, div_lt_one (mul_pos hs hq)] at h
  have hσ : 3 < sigmaR p sc q := by
    rw [sigmaR, lt_div_iff₀ (by positivity)]
    nlinarith
  rw [betaR, sub_pos, div_lt_one (by linarith)]
  exact hσ

/-! ## The radii and the condition (S1) -/

theorem rr_sub (k : ℕ) : rr k - rr (k + 1) = 3 / (40 * (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  rw [rr, rr]; push_cast; field_simp; ring

theorem rr_sub_pos (k : ℕ) : 0 < rr k - rr (k + 1) := by rw [rr_sub]; positivity

theorem rr_strictAnti : StrictAnti rr :=
  strictAnti_nat_of_succ_lt fun k => sub_pos.1 (rr_sub_pos k)

theorem tendsto_rr : Tendsto rr atTop (𝓝 (4 / 5)) := by
  have h : Tendsto (fun k : ℕ => (4 / 5 : ℝ) + 3 / 40 * (1 / ((k : ℝ) + 1))) atTop
      (𝓝 (4 / 5 + 3 / 40 * 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, add_zero] at h
  refine h.congr fun k => ?_
  rw [rr]; field_simp

theorem rr_zero : rr 0 = 7 / 8 := by rw [rr]; norm_num

theorem ww_pos (k : ℕ) : 0 < ww k := by rw [ww]; positivity

theorem ww_zero_le : ww 0 ≤ 1 / 100 := by rw [ww]; norm_num

theorem ww_add_le (k : ℕ) : ww k + ww (k + 1) ≤ rr k - rr (k + 1) := by
  rw [rr_sub, ww, ww]
  push_cast
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (3 : ℝ) / (40 * ((k + 1) * (k + 2))) - (6 / (1000 * (k + 1) ^ 2) +
      6 / (1000 * (k + 1 + 1) ^ 2)) =
      (75 * (k + 1) * (k + 2) - 6 * (k + 2) ^ 2 - 6 * (k + 1) ^ 2) /
        (1000 * (k + 1) ^ 2 * (k + 2) ^ 2) := by
    field_simp; ring
  have h : 0 ≤ (75 * ((k : ℝ) + 1) * (k + 2) - 6 * (k + 2) ^ 2 - 6 * (k + 1) ^ 2) /
      (1000 * (k + 1) ^ 2 * (k + 2) ^ 2) := by
    apply div_nonneg _ (by positivity)
    nlinarith
  linarith

/-! ## The size of the grids -/

namespace Selection

variable {p : ℝ} {sc : CofExp} {q C : ℝ} {h : Sp 3 → Sp 3}

theorem one_le_N (Z : Selection p sc q C h) (k : ℕ) : 1 ≤ Z.N k := by
  obtain ⟨j, hj⟩ := Z.dyadic k
  have h1 : (1 : ℝ) ≤ Z.n k := by rw [hj]; push_cast; exact one_le_pow₀ one_le_two
  exact one_le_pow₀ (by linarith)

end Selection

/-- `N_k ≤ A (k + 1)^e`, with `A` and `e` depending only on `p, q` and on the constant of
Theorem 2.1. -/
theorem exists_N_le {p : ℝ} {sc : CofExp} {q C : ℝ} (hreg : Regime p sc q) (hC : 1 ≤ C) :
    ∃ (A : ℝ) (e : ℕ), 1 ≤ A ∧ ∀ (h : Sp 3 → Sp 3) (Z : Selection p sc q C h) (k : ℕ),
      Z.N k ≤ A * ((k : ℝ) + 1) ^ e := by
  have hβ := hreg.beta_pos
  set j : ℕ := ⌈1 / betaR p sc q⌉₊ with hj
  refine ⟨(4 * (C * 1000 ^ j)) ^ 3, 6 * j, ?_, fun h Z k => ?_⟩
  · have : (1 : ℝ) ≤ 1000 ^ j := one_le_pow₀ (by norm_num)
    exact one_le_pow₀ (by nlinarith)
  · have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hb : (1 : ℝ) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : ww k ^ (-(1 / betaR p sc q)) ≤ (1000 * ((k : ℝ) + 1) ^ 2) ^ j := by
      rw [Real.rpow_neg (ww_pos k).le, ← Real.inv_rpow (ww_pos k).le]
      calc (ww k)⁻¹ ^ (1 / betaR p sc q) ≤ (1000 * ((k : ℝ) + 1) ^ 2) ^ (1 / betaR p sc q) := by
            refine Real.rpow_le_rpow (inv_nonneg.2 (ww_pos k).le) ?_ (by positivity)
            rw [ww, inv_div]
            exact div_le_self (by positivity) (by norm_num)
        _ ≤ (1000 * ((k : ℝ) + 1) ^ 2) ^ (j : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    have h2 : (Z.n k : ℝ) ≤ C * (1000 * ((k : ℝ) + 1) ^ 2) ^ j :=
      (Z.n_upper k).trans (by gcongr)
    calc Z.N k = (4 * Z.n k : ℝ) ^ 3 := rfl
      _ ≤ (4 * (C * (1000 * ((k : ℝ) + 1) ^ 2) ^ j)) ^ 3 := by gcongr
      _ = _ := by
        generalize (k : ℝ) + 1 = y
        rw [mul_pow (1000 : ℝ), ← pow_mul]; ring

/-! ## The cost of the inner balls -/

/-! ## Polynomial growth against `b^k` -/

theorem exists_pow_le (m : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ k : ℕ, ((k : ℝ) + 2) ^ m ≤ M₀ * b ^ k := by
  obtain ⟨M', hM'⟩ := (tendsto_pow_const_div_const_pow_of_one_lt m hb).bddAbove_range
  have hb0 : 0 < b := by linarith
  have h0 : 0 ≤ M' := by
    have := hM' ⟨1, rfl⟩
    exact le_trans (by positivity) this
  refine ⟨M' * b ^ 2, by positivity, fun k => ?_⟩
  have h1 : (((k + 2 : ℕ) : ℝ) ^ m) / b ^ (k + 2) ≤ M' := hM' ⟨k + 2, rfl⟩
  rw [div_le_iff₀ (by positivity)] at h1
  push_cast at h1
  calc ((k : ℝ) + 2) ^ m ≤ M' * b ^ (k + 2) := h1
    _ = _ := by ring

/-- **The condition (S4), for an arbitrary exponent.** Charts whose logarithms of costs are at most
`C₃ (1 + N_k + N_{k+1}) ^ m`, corrected as in Proposition 5.3 of [CT], satisfy (S4) for every
`b > 1`, with `M` independent of `h`. -/
theorem exists_growth_bound_pow (m : ℕ) {p : ℝ} {sc : CofExp} {q C₁ C₃ b : ℝ} (hreg : Regime p sc q) (hC₁ : 1 ≤ C₁)
    (hC₃ : 1 ≤ C₃) (hb : 1 < b) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (h : Sp 3 → Sp 3) (Z : Selection p sc q C₁ h)
      (A : AnnulusCharts Z.S) (D : ℕ → ℝ) (Ds : ℝ),
      (∀ k, Real.log (A.D k) ≤ C₃ * (1 + Z.N k + Z.N (k + 1)) ^ m) →
      Real.log A.Ds ≤ C₃ * (1 + Z.N 0) ^ m → 1 ≤ Ds → (∀ k, 1 ≤ D k) → Ds ≤ A.Ds ^ 2 →
      (∀ k, D k ≤ 4 ^ (k + 1) * Ds * ∏ j ∈ Finset.range (k + 1), A.D j ^ 2) →
      Real.log Ds ≤ M ∧
        ∀ k, Real.log (D k) + Real.log (1 / (rr k - rr (k + 1))) ≤ M * b ^ k := by
  obtain ⟨A₀, e, hA₀, hN⟩ := exists_N_le (C := C₁) hreg hC₁
  obtain ⟨M₀, hM₀, hpow⟩ := exists_pow_le (m * e + 2) hb
  set B : ℝ := 1 + 2 * A₀ with hB
  have hB1 : 1 ≤ B := by linarith
  set c : ℝ := C₃ * B ^ m with hc
  have hc1 : 0 < c := by positivity
  refine ⟨1 + 2 * c + (16 + 2 * c) * M₀, by
    have : 0 ≤ (16 + 2 * c) * M₀ := by positivity
    linarith, fun h Z A D Ds hAD hADs hDs1 hD1 hDs hD => ?_⟩
  have hDsA : Real.log Ds ≤ 2 * c := by
    have h1 : Real.log Ds ≤ 2 * Real.log A.Ds := by
      calc Real.log Ds ≤ Real.log (A.Ds ^ 2) := Real.log_le_log (by linarith) hDs
        _ = _ := by rw [Real.log_pow]; norm_num
    have h2 : Z.N 0 ≤ A₀ := by simpa using hN h Z 0
    have h3 := Z.one_le_N 0
    have h4 : C₃ * (1 + Z.N 0) ^ m ≤ c := by rw [hc]; gcongr; linarith
    linarith
  refine ⟨by
    have : 0 ≤ (16 + 2 * c) * M₀ := by positivity
    linarith, fun k => ?_⟩
  -- everything is bounded by a power of `x = k + 2`
  set x : ℝ := (k : ℝ) + 2 with hx
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx1 : 1 ≤ x := by linarith
  have hNx : ∀ j ≤ k + 1, Z.N j ≤ A₀ * x ^ e := by
    intro j hj
    have : (j : ℝ) + 1 ≤ x := by
      have : (j : ℝ) ≤ k + 1 := by exact_mod_cast hj
      linarith
    exact (hN h Z j).trans (by gcongr)
  have hADx : ∀ j ∈ Finset.range (k + 1), Real.log (A.D j ^ 2) ≤ 2 * c * x ^ (m * e) := by
    intro j hj
    have hjk : j < k + 1 := Finset.mem_range.1 hj
    have h1 := hNx j hjk.le
    have h2 := hNx (j + 1) (by omega)
    have h3 := Z.one_le_N j
    have h4 := Z.one_le_N (j + 1)
    have h5 : (1 : ℝ) ≤ x ^ e := one_le_pow₀ hx1
    have h6 : 1 + Z.N j + Z.N (j + 1) ≤ B * x ^ e := by rw [hB]; nlinarith
    have h7 : C₃ * (1 + Z.N j + Z.N (j + 1)) ^ m ≤ c * x ^ (m * e) := by
      calc C₃ * (1 + Z.N j + Z.N (j + 1)) ^ m ≤ C₃ * (B * x ^ e) ^ m := by gcongr
        _ = c * x ^ (m * e) := by rw [hc, mul_pow, ← pow_mul, mul_comm e m]; ring
    rw [Real.log_pow]
    have := hAD j
    push_cast
    linarith
  have hprod : Real.log (∏ j ∈ Finset.range (k + 1), A.D j ^ 2) ≤
      (k + 1) * (2 * c * x ^ (m * e)) := by
    rw [Real.log_prod fun j _ => by have := A.D_one j; positivity]
    refine (Finset.sum_le_sum hADx).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_rfl
  have hprod1 : 1 ≤ ∏ j ∈ Finset.range (k + 1), A.D j ^ 2 :=
    Finset.prod_induction _ (fun t : ℝ => 1 ≤ t) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun j _ => one_le_pow₀ (A.D_one j)
  have hlogD : Real.log (D k) ≤ 2 * (k + 1) + 2 * c + (k + 1) * (2 * c * x ^ (m * e)) := by
    have h1 : Real.log (D k) ≤
        Real.log (4 ^ (k + 1) * Ds * ∏ j ∈ Finset.range (k + 1), A.D j ^ 2) :=
      Real.log_le_log (by linarith [hD1 k]) (hD k)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h1
    have h2 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have h3 : ((k + 1 : ℕ) : ℝ) * Real.log 4 ≤ ((k + 1 : ℕ) : ℝ) * 2 := by gcongr
    push_cast at h1 h3
    linarith
  have hlogt : Real.log (1 / (rr k - rr (k + 1))) ≤ 14 * x ^ 2 := by
    rw [rr_sub, one_div_div]
    refine (Real.log_le_self (by positivity)).trans ?_
    rw [hx]; nlinarith
  have hx2e : 1 ≤ x ^ (m * e) := one_le_pow₀ hx1
  have hfinal : 2 * ((k : ℝ) + 1) + 2 * c + (k + 1) * (2 * c * x ^ (m * e)) + 14 * x ^ 2 ≤
      (16 + 2 * c) * x ^ (m * e + 2) := by
    have e1 : (k : ℝ) + 1 = x - 1 := by rw [hx]; ring
    have e2 : x ^ (m * e + 2) = x ^ (m * e) * x ^ 2 := pow_add _ _ _
    have hxx : x ≤ x ^ 2 := by nlinarith
    have f1 : 2 * (x - 1) + 14 * x ^ 2 ≤ 16 * (x ^ (m * e) * x ^ 2) := by
      have : x ^ 2 ≤ x ^ (m * e) * x ^ 2 := le_mul_of_one_le_left (by positivity) hx2e
      nlinarith
    have f2 : 2 * c + (x - 1) * (2 * c * x ^ (m * e)) ≤ 2 * c * (x ^ (m * e) * x ^ 2) := by
      have g1 : 2 * c ≤ 2 * c * x ^ (m * e) := le_mul_of_one_le_right (by positivity) hx2e
      have g2 : x * (2 * c * x ^ (m * e)) ≤ x ^ 2 * (2 * c * x ^ (m * e)) := by gcongr
      nlinarith
    rw [e1, e2]
    linarith
  calc Real.log (D k) + Real.log (1 / (rr k - rr (k + 1)))
      ≤ (16 + 2 * c) * x ^ (m * e + 2) := by linarith
    _ ≤ (16 + 2 * c) * (M₀ * b ^ k) := by
        have := hpow k
        gcongr
    _ ≤ (1 + 2 * c + (16 + 2 * c) * M₀) * b ^ k := by
        have : 0 ≤ (1 + 2 * c) * b ^ k := by positivity
        nlinarith

/-- **The condition (S4).** Charts with the bounds of Proposition 5.1 of [v2], corrected as in
Proposition 5.3 of [CT], satisfy (S4) for every `b > 1`, with `M` independent of `h`. -/
theorem exists_growth_bound {p : ℝ} {sc : CofExp} {q C₁ C₃ b : ℝ} (hreg : Regime p sc q) (hC₁ : 1 ≤ C₁) (hC₃ : 1 ≤ C₃)
    (hb : 1 < b) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (h : Sp 3 → Sp 3) (Z : Selection p sc q C₁ h)
      (A : AnnulusCharts Z.S) (D : ℕ → ℝ) (Ds : ℝ),
      (∀ k, Real.log (A.D k) ≤ C₃ * (1 + Z.N k + Z.N (k + 1)) ^ 2) →
      Real.log A.Ds ≤ C₃ * (1 + Z.N 0) ^ 2 → 1 ≤ Ds → (∀ k, 1 ≤ D k) → Ds ≤ A.Ds ^ 2 →
      (∀ k, D k ≤ 4 ^ (k + 1) * Ds * ∏ j ∈ Finset.range (k + 1), A.D j ^ 2) →
      Real.log Ds ≤ M ∧
        ∀ k, Real.log (D k) + Real.log (1 / (rr k - rr (k + 1))) ≤ M * b ^ k :=
  exists_growth_bound_pow 2 hreg hC₁ hC₃ hb

end DetCofPos
