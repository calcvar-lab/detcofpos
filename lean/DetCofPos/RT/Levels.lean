import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Geometric levels

Let `M ≥ 1` and `q = 2 ^ (-1 / M)`. The levels are `lvl M p = 4 M q ^ p`, `p ∈ ℕ`. The surface of
index `p` is used between the levels `p + 1` and `p`. It has the scale `sc M p = 2 ^ (- kk M p)`,
where `kk M p = p / M - 1`: the scale is `1` for `p < 2 M`, and then it is halved every `M` levels.

* `lev M t`: the index of the surface used at the height `t`.
* `scale_le`, `le_scale`: `q ^ p ≤ sc M p ≤ 4 q ^ (p + 1)`.
* `exists_theta`: a smooth function equal to `c t²` for `t ≤ 5 M` and to `t` for `t ≥ 5 M + 1`.
-/

open Set Filter Topology
open scoped ContDiff

namespace DetCofPos

/-- The ratio of two consecutive levels. -/
noncomputable def qq (M : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / M)

/-- The levels. -/
noncomputable def lvl (M p : ℕ) : ℝ := 4 * M * qq M ^ p

/-- The number of halvings of the scale. -/
def kk (M p : ℕ) : ℕ := p / M - 1

/-- The scale. -/
noncomputable def sc (M p : ℕ) : ℝ := (1 / 2 : ℝ) ^ kk M p

/-- The index of the surface used at the height `t`. -/
noncomputable def lev (M : ℕ) (t : ℝ) : ℕ := sInf {p : ℕ | lvl M (p + 1) < t}

/-- The scale function. -/
noncomputable def lam (M : ℕ) (t : ℝ) : ℝ := min 1 (t / (4 * M))

section

variable {M : ℕ} (hM : 1 ≤ M)

theorem qq_pos (M : ℕ) : 0 < qq M := Real.rpow_pos_of_pos (by norm_num) _

include hM

theorem qq_pow : qq M ^ M = 1 / 2 := by
  have h : (M : ℝ) ≠ 0 := by positivity
  rw [qq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel h, Real.rpow_one]

theorem qq_lt_one : qq M < 1 := by
  have h : (0 : ℝ) < M := by exact_mod_cast hM
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

theorem half_le_qq_pow {p : ℕ} (hp : p ≤ M) : 1 / 2 ≤ qq M ^ p := by
  rw [← qq_pow hM]
  exact pow_le_pow_of_le_one (qq_pos M).le (qq_lt_one hM).le hp

theorem half_le_qq : 1 / 2 ≤ qq M := by simpa using half_le_qq_pow hM hM

theorem qq_gap : 1 / (2 * M) ≤ 1 - qq M := by
  have h : (1 : ℝ) ≤ M := by exact_mod_cast hM
  by_contra hcon
  push Not at hcon
  have h1 : 1 - 1 / (2 * (M : ℝ)) < qq M := by linarith
  have h0 : 1 / (2 * (M : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : (1 - 1 / (2 * (M : ℝ))) ^ M < qq M ^ M :=
    pow_lt_pow_left₀ h1 (by linarith) (by omega)
  have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (2 * (M : ℝ))) by linarith) M
  rw [qq_pow hM, sub_eq_add_neg] at h2
  have h4 : (M : ℝ) * -(1 / (2 * (M : ℝ))) = -(1 / 2) := by field_simp
  rw [h4] at h3
  linarith

theorem lvl_pos (p : ℕ) : 0 < lvl M p := by
  have h : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have := pow_pos (qq_pos M) p
  rw [lvl]; positivity

theorem lvl_gap (p : ℕ) : 2 * qq M ^ p ≤ lvl M p - lvl M (p + 1) := by
  have h : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 := pow_pos (qq_pos M) p
  have h1 := qq_gap hM
  calc 2 * qq M ^ p = 4 * M * qq M ^ p * (1 / (2 * M)) := by field_simp; ring
    _ ≤ 4 * M * qq M ^ p * (1 - qq M) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [lvl, lvl, pow_succ]; ring

theorem lvl_anti : StrictAnti (lvl M) := by
  refine strictAnti_nat_of_succ_lt fun p => ?_
  have h1 := lvl_gap hM p
  have h2 := pow_pos (qq_pos M) p
  linarith

theorem lvl_tendsto : Tendsto (lvl M) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (qq_pos M).le (qq_lt_one hM)).const_mul
    (4 * (M : ℝ))
  rwa [mul_zero] at h

theorem lev_spec {t : ℝ} (ht : 0 < t) :
    lvl M (lev M t + 1) < t ∧ (lev M t = 0 ∨ t ≤ lvl M (lev M t)) := by
  have hne : {p : ℕ | lvl M (p + 1) < t}.Nonempty := by
    have h := ((lvl_tendsto hM).comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds ht)
    obtain ⟨p, hp⟩ := h.exists
    exact ⟨p, hp⟩
  refine ⟨Nat.sInf_mem hne, ?_⟩
  rcases Nat.eq_zero_or_pos (lev M t) with h | h
  · exact Or.inl h
  · right
    by_contra hcon
    push Not at hcon
    have h1 : lev M t - 1 ∈ {p : ℕ | lvl M (p + 1) < t} := by
      change lvl M (lev M t - 1 + 1) < t
      rwa [Nat.sub_add_cancel h]
    have h2 : lev M t ≤ lev M t - 1 := Nat.sInf_le h1
    omega

theorem lev_eq {t : ℝ} {p : ℕ} (h1 : lvl M (p + 1) < t) (h2 : p = 0 ∨ t ≤ lvl M p) :
    lev M t = p := by
  have ht : 0 < t := (lvl_pos hM _).trans h1
  obtain ⟨h3, h4⟩ := lev_spec hM ht
  refine le_antisymm (Nat.sInf_le h1) ?_
  by_contra hcon
  push Not at hcon
  rcases h2 with h2 | h2
  · omega
  · have := (lvl_anti hM).antitone (show lev M t + 1 ≤ p by omega)
    linarith

theorem pow_eq_kk {p : ℕ} (hp : M ≤ p) : qq M ^ p = (1 / 2) ^ (kk M p + 1) * qq M ^ (p % M) := by
  have h1 : 1 ≤ p / M := (Nat.one_le_div_iff (by omega)).2 hp
  have h2 : kk M p + 1 = p / M := by rw [kk]; omega
  rw [h2, ← qq_pow hM, ← pow_mul, ← pow_add, Nat.div_add_mod]

omit hM in
theorem kk_of_lt {p : ℕ} (hp : p < M) : kk M p = 0 := by
  rw [kk, Nat.div_eq_of_lt hp]

theorem range_hi (p : ℕ) : 2 ^ kk M p * lvl M p ≤ 4 * M := by
  have h : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases lt_or_ge p M with hp | hp
  · rw [kk_of_lt hp, pow_zero, one_mul, lvl]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (qq_pos M).le (qq_lt_one hM).le)
  · have h1 : qq M ^ (p % M) ≤ 1 := pow_le_one₀ (qq_pos M).le (qq_lt_one hM).le
    have h2 : (2 : ℝ) ^ kk M p * (1 / 2) ^ (kk M p + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    calc (2 : ℝ) ^ kk M p * lvl M p
        = 4 * M * ((2 : ℝ) ^ kk M p * (1 / 2) ^ (kk M p + 1)) * qq M ^ (p % M) := by
          rw [lvl, pow_eq_kk hM hp]; ring
      _ ≤ 4 * M * (1 / 2) * 1 := by
          rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 4 * M := by linarith

theorem range_lo (p : ℕ) : M ≤ 2 ^ kk M p * lvl M (p + 1) := by
  have h : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases lt_or_ge p M with hp | hp
  · rw [kk_of_lt hp, pow_zero, one_mul, lvl]
    have h1 := half_le_qq_pow hM (show p + 1 ≤ M by omega)
    nlinarith
  · have h1 := half_le_qq_pow hM (show p % M + 1 ≤ M from Nat.mod_lt _ (by omega))
    have h2 : (2 : ℝ) ^ kk M p * (1 / 2) ^ (kk M p + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    calc (M : ℝ) = 4 * M * (1 / 2) * (1 / 2) := by ring
      _ ≤ 4 * M * (1 / 2) * qq M ^ (p % M + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * M * ((2 : ℝ) ^ kk M p * (1 / 2) ^ (kk M p + 1)) * qq M ^ (p % M + 1) := by rw [h2]
      _ = _ := by rw [lvl, pow_succ (qq M) p, pow_eq_kk hM hp, pow_succ (qq M)]; ring

omit hM in
theorem sc_mul (M p : ℕ) : sc M p * 2 ^ kk M p = 1 := by
  rw [sc, ← mul_pow]; norm_num

omit hM in
theorem sc_pos (M p : ℕ) : 0 < sc M p := by rw [sc]; positivity

omit hM in
theorem sc_le_one (M p : ℕ) : sc M p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem le_scale (p : ℕ) : qq M ^ p ≤ sc M p := by
  have h : (0 : ℝ) < 4 * M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have h1 := range_hi hM p
  have h2 := mul_le_mul_of_nonneg_left h1 (sc_pos M p).le
  rw [← mul_assoc, sc_mul, one_mul, lvl, mul_comm (sc M p)] at h2
  exact le_of_mul_le_mul_left h2 h

theorem scale_le (p : ℕ) : sc M p ≤ 4 * qq M ^ (p + 1) := by
  have h : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := range_lo hM p
  have h2 := mul_le_mul_of_nonneg_left h1 (sc_pos M p).le
  rw [← mul_assoc, sc_mul, one_mul, lvl] at h2
  have h3 : M * sc M p ≤ M * (4 * qq M ^ (p + 1)) := by linarith
  exact le_of_mul_le_mul_left h3 h

theorem lam_lvl (p : ℕ) : lam M (lvl M p) = qq M ^ p := by
  have h : (0 : ℝ) < 4 * M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  rw [lam, lvl, mul_div_cancel_left₀ _ h.ne']
  exact min_eq_right (pow_le_one₀ (qq_pos M).le (qq_lt_one hM).le)

theorem lam_mono {s t : ℝ} (h : s ≤ t) : lam M s ≤ lam M t := by
  have h0 : (0 : ℝ) < 4 * M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  exact min_le_min_left _ (by gcongr)

theorem lam_pos {t : ℝ} (ht : 0 < t) : 0 < lam M t := by
  have h0 : (0 : ℝ) < 4 * M := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  exact lt_min one_pos (by positivity)

/-- The scale function at a height `t`, compared with the powers of `q`. -/
theorem lam_bounds {t : ℝ} (ht : 0 < t) :
    qq M ^ (lev M t + 1) ≤ lam M t ∧ lam M t ≤ qq M ^ lev M t := by
  obtain ⟨h1, h2⟩ := lev_spec hM ht
  constructor
  · rw [← lam_lvl hM]; exact lam_mono hM h1.le
  · rcases h2 with h2 | h2
    · rw [h2, pow_zero]; exact min_le_left _ _
    · rw [← lam_lvl hM (lev M t)]
      exact lam_mono hM h2

end

/-- A smooth function equal to `c t²` for `t ≤ a` and to `t` for `t ≥ a + 1`. -/
theorem exists_theta {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hca : c * (a + 1) ≤ 1) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ≤ a, θ t = c * t ^ 2) ∧ (∀ t, a + 1 ≤ t → θ t = t) ∧
      (∀ t, 0 < t → deriv θ t ≠ 0) ∧ ∀ t, 0 ≤ t → |θ t - t| ≤ a + 1 := by
  set σ : ℝ → ℝ := fun t => Real.smoothTransition (t - a) with hσ
  have h1 : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h2 : Monotone σ := Real.smoothTransition.monotone.comp fun x y h => by simpa using h
  have h0 : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hct : ∀ t, 0 ≤ t → t ≤ a + 1 → c * t ^ 2 ≤ t := fun t ht hta => by
    have : c * t ≤ 1 := (mul_le_mul_of_nonneg_left hta hc.le).trans hca
    nlinarith
  refine ⟨fun t => (1 - σ t) * (c * t ^ 2) + σ t * t, ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact ((contDiff_const.sub h1).mul (contDiff_const.mul (contDiff_id.pow 2))).add
      (h1.mul contDiff_id)
  · have : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [this]
  · have : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [this]
  · rcases lt_or_ge (a + 1) t with hta | hta
    · have h3 : (fun t => (1 - σ t) * (c * t ^ 2) + σ t * t) =ᶠ[𝓝 t] fun t => t := by
        filter_upwards [lt_mem_nhds hta] with s hs
        have : σ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        simp [this]
      rw [h3.deriv_eq, deriv_id'']
      exact one_ne_zero
    have hs : HasDerivAt σ (deriv σ t) t := (h1.differentiable (by simp) t).hasDerivAt
    have hp : HasDerivAt (fun t : ℝ => c * t ^ 2) (c * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul c
    have hd : HasDerivAt (fun t => (1 - σ t) * (c * t ^ 2) + σ t * t) _ t :=
      ((hs.const_sub 1).fun_mul hp).fun_add (hs.fun_mul (hasDerivAt_id t))
    have h3 : 0 ≤ deriv σ t := h2.deriv_nonneg
    have h4 := hct t ht.le hta
    rw [hd.deriv]
    have h5 : 0 ≤ deriv σ t * (t - c * t ^ 2) := mul_nonneg h3 (by linarith)
    have h6 : 0 < (1 - σ t) * (c * (2 * t)) + σ t := by
      have h7 : 0 < c * (2 * t) := by positivity
      rcases eq_or_lt_of_le (h0 t).1 with h8 | h8
      · rw [← h8]; simpa using h7
      · have := mul_nonneg (sub_nonneg.2 (h0 t).2) h7.le
        linarith
    refine ne_of_gt ?_
    nlinarith
  · rcases le_total t (a + 1) with hta | hta
    · have h4 := hct t ht hta
      have h5 : 0 ≤ c * t ^ 2 := by positivity
      have h6 : (1 - σ t) * (c * t ^ 2) + σ t * t - t = -((1 - σ t) * (t - c * t ^ 2)) := by ring
      rw [h6, abs_neg, abs_of_nonneg (mul_nonneg (by linarith [(h0 t).2]) (by linarith))]
      have h7 : (1 - σ t) * (t - c * t ^ 2) ≤ 1 * t :=
        mul_le_mul (by linarith [(h0 t).1]) (by linarith) (by linarith) zero_le_one
      linarith
    · have : σ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp only [this]
      rw [show (1 - 1) * (c * t ^ 2) + 1 * t - t = 0 by ring, abs_zero]
      linarith

end DetCofPos
