import DetCofPos.RT.Surfaces
import DetCofPos.RT.Levels

/-!
# The sequence of surfaces

`S.sig p` is the surface used between the levels `p + 1` and `p`. For `p < n²` it is the surface
`A p`. For `p ≥ n²` it is `y ↦ (y, 0) + k B j (2 ^ i y)` with `j = p % n²` and `i = p / n² - 1`.

* `sig_step`: two consecutive surfaces differ only in small squares.
* `thk_sig`: exact self-similarity of the thickenings.
-/

open Set Function Filter Topology Metric
open scoped ContDiff

namespace DetCofPos

theorem pow_smul_iv (i : ℕ) (v : Fin 2 → ℤ) : (2 : ℝ) ^ i • iv v = iv fun l => 2 ^ i * v l := by
  funext l; simp [iv]

namespace Srf

variable {n : ℕ} (S : Srf n)

/-- The surface of index `p`. -/
noncomputable def sig (p : ℕ) (y : Sp 2) : Tgt 3 :=
  S.fam (decide (n ^ 2 ≤ p)) (p % n ^ 2) (sc (n ^ 2) p) ((2 : ℝ) ^ kk (n ^ 2) p • y)

theorem sig_low {p : ℕ} (hp : p < n ^ 2) : S.sig p = S.A p := by
  funext y
  have h1 : decide (n ^ 2 ≤ p) = false := decide_eq_false (by omega)
  rw [sig, h1, Nat.mod_eq_of_lt hp, kk_of_lt hp, pow_zero, one_smul]
  rfl

theorem sig_high {p : ℕ} (hp : n ^ 2 ≤ p) (y : Sp 2) :
    S.sig p y = incl y + S.k • S.B (p % n ^ 2) ((2 : ℝ) ^ kk (n ^ 2) p • y) := by
  have h1 : decide (n ^ 2 ≤ p) = true := decide_eq_true hp
  rw [sig, h1, fam, map_smul, smul_smul, sc_mul, one_smul]

theorem drift_mul (p : ℕ) :
    drift (decide (n ^ 2 ≤ p)) (sc (n ^ 2) p) * 2 ^ kk (n ^ 2) p = 1 := by
  rcases lt_or_ge p (n ^ 2) with hp | hp
  · rw [decide_eq_false (by omega), drift, kk_of_lt hp]; norm_num
  · rw [decide_eq_true hp, drift, sc_mul]

theorem divmod {M d r : ℕ} (hr : r < M) : (M * d + r) % M = r ∧ (M * d + r) / M = d := by
  constructor
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

/-- **Two consecutive surfaces** differ only in the squares of half-side `sc p / n` around the
points `sc p (c + v)`, `v ∈ ℤ²`. -/
theorem sig_step (hn : 1 ≤ n) (p : ℕ) (y : Sp 2)
    (h : ∀ v, 1 / n * sc (n ^ 2) p < ‖y - sc (n ^ 2) p • (ctr n (p % n ^ 2) + iv v)‖) :
    S.sig (p + 1) y = S.sig p y := by
  have hM : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h2 : ∀ v, (1 : ℝ) / n < ‖(2 : ℝ) ^ kk (n ^ 2) p • y - (ctr n (p % n ^ 2) + iv v)‖ := by
    intro v
    have h3 := mul_lt_mul_of_pos_left (h v) (show (0 : ℝ) < 2 ^ kk (n ^ 2) p by positivity)
    have h4 := sc_mul (n ^ 2) p
    have e1 : (2 : ℝ) ^ kk (n ^ 2) p * ‖y - sc (n ^ 2) p • (ctr n (p % n ^ 2) + iv v)‖
        = ‖(2 : ℝ) ^ kk (n ^ 2) p • y - (ctr n (p % n ^ 2) + iv v)‖ := by
      rw [← norm_smul_of_nonneg (by positivity), smul_sub, smul_smul, mul_comm, h4, one_smul]
    rw [e1] at h3
    calc (1 : ℝ) / n = 1 / n * (sc (n ^ 2) p * 2 ^ kk (n ^ 2) p) := by rw [h4, mul_one]
      _ = 2 ^ kk (n ^ 2) p * (1 / n * sc (n ^ 2) p) := by ring
      _ < _ := h3
  rcases lt_or_ge p (n ^ 2) with hp | hp
  · rw [Nat.mod_eq_of_lt hp, kk_of_lt hp, pow_zero, one_smul] at h2
    have h5 := S.A_step p y h2
    rcases Nat.lt_or_ge (p + 1) (n ^ 2) with hp1 | hp1
    · rw [S.sig_low hp, S.sig_low hp1, h5]
    · have e : p + 1 = n ^ 2 := by omega
      have k1 : kk (n ^ 2) (n ^ 2) = 0 := by rw [kk, Nat.div_self (by omega)]
      rw [S.sig_low hp, ← h5, e, S.sig_high le_rfl, S.A_last, k1, Nat.mod_self, pow_zero, one_smul]
  · obtain ⟨d, r, hr, rfl⟩ : ∃ d r, r < n ^ 2 ∧ p = n ^ 2 * d + r :=
      ⟨p / n ^ 2, p % n ^ 2, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
    obtain ⟨e1, e2⟩ := divmod (d := d) hr
    have hd : 1 ≤ d := by
      by_contra hcon
      have : d = 0 := by omega
      subst this
      omega
    rw [S.sig_high hp, S.sig_high (by omega : n ^ 2 ≤ n ^ 2 * d + r + 1)]
    rw [e1, kk, e2] at h2
    have h5 := S.B_step r _ h2
    rw [e1, kk, kk, e2, ← h5]
    rcases Nat.lt_or_ge (r + 1) (n ^ 2) with hr1 | hr1
    · obtain ⟨e3, e4⟩ := divmod (d := d) hr1
      rw [add_assoc, e3, e4]
    · have e : r + 1 = n ^ 2 := by omega
      obtain ⟨e3, e4⟩ := divmod (M := n ^ 2) (d := d + 1) (r := 0) (by omega)
      rw [add_assoc, e, show n ^ 2 * d + n ^ 2 = n ^ 2 * (d + 1) + 0 by ring, e3, e4, S.B_last]
      congr 3
      rw [smul_smul, ← pow_succ']
      congr 2
      omega

theorem fam_diff (b : Bool) (j : ℕ) (e : ℝ) : ContDiff ℝ ∞ (S.fam b j e) :=
  contDiff_fam (S.fam_smooth b j) e

theorem fderiv_sig (p : ℕ) (y : Sp 2) : fderiv ℝ (S.sig p) y = (2 : ℝ) ^ kk (n ^ 2) p •
    fderiv ℝ (S.fam (decide (n ^ 2 ≤ p)) (p % n ^ 2) (sc (n ^ 2) p))
      ((2 : ℝ) ^ kk (n ^ 2) p • y) := by
  have h := fderiv_comp_smul (𝕜 := ℝ) (x := y)
    (f := S.fam (decide (n ^ 2 ≤ p)) (p % n ^ 2) (sc (n ^ 2) p)) ((2 : ℝ) ^ kk (n ^ 2) p)
  exact h

theorem sc_mem (M p : ℕ) : sc M p ∈ Icc (0 : ℝ) 1 := ⟨(sc_pos M p).le, sc_le_one M p⟩

theorem sig_adm (hn : 1 ≤ n) (p : ℕ) : Adm incl (S.sig p) := by
  have hM : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  refine ⟨(S.fam_diff _ _ _).comp (contDiff_const_smul _), fun y => ?_, fun v y => ?_⟩
  · rw [fderiv_sig]
    exact injective_smul_iff (by positivity)
      (S.fam_inj _ (Nat.mod_lt _ (by omega)).le (sc_mem _ _) _)
  · rw [sig, smul_add, pow_smul_iv, fam_add, ← pow_smul_iv, map_smul, smul_smul, drift_mul,
      one_smul]
    rfl

/-- **Self-similarity** of the thickenings. -/
theorem thk_sig (c : ℝ) (p : ℕ) (z : Sp 2 × ℝ) : thk (S.sig p) (sqf c) z =
    thk (S.fam (decide (n ^ 2 ≤ p)) (p % n ^ 2) (sc (n ^ 2) p)) (sqf c)
      ((2 : ℝ) ^ kk (n ^ 2) p • z) := by
  rw [thk, thk, fderiv_sig, cr_smul, smul_smul]
  congr 2
  simp only [sqf, Prod.smul_snd, smul_eq_mul]
  ring

/-- Uniform bounds for the periodic parts of the surfaces. -/
theorem exists_bound (n : ℕ) (S : Srf n) : ∃ K, 0 ≤ K ∧ ∀ b, ∀ j ≤ n ^ 2, ∀ e ∈ Icc (0 : ℝ) 1,
    ∀ y, ‖S.fam b j e y - drift b e • incl y‖ ≤ K ∧ ‖cr (fderiv ℝ (S.fam b j e) y)‖ ≤ K := by
  have h1 : ∀ i : Bool × Fin (n ^ 2 + 1), ∃ K, ∀ e ∈ Icc (0 : ℝ) 1, ∀ y,
      ‖S.fam i.1 i.2 e y - drift i.1 e • incl y‖ ≤ K ∧
        ‖cr (fderiv ℝ (S.fam i.1 i.2 e) y)‖ ≤ K := by
    rintro ⟨b, j⟩
    have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : Sp 2) (1 / 2))
    have hdr : Continuous (drift b) := by
      cases b
      · exact continuous_const
      · exact continuous_id
    have c1 : Continuous fun p : ℝ × Sp 2 => S.fam b j p.1 p.2 - drift b p.1 • incl p.2 :=
      (S.fam_smooth b j).continuous.sub
        ((hdr.comp continuous_fst).smul (incl.continuous.comp continuous_snd))
    have c2 : Continuous fun p : ℝ × Sp 2 => cr (fderiv ℝ (S.fam b j p.1) p.2) :=
      (contDiff_fam_nrm (S.fam_smooth b j)).continuous
    obtain ⟨K₁, hK₁⟩ := hc.exists_bound_of_continuousOn c1.continuousOn
    obtain ⟨K₂, hK₂⟩ := hc.exists_bound_of_continuousOn c2.continuousOn
    refine ⟨max K₁ K₂, fun e he y => ⟨?_, ?_⟩⟩
    · have h2 := hK₁ (e, y + iv (-rd 0 y)) ⟨he, rep_zero_mem y⟩
      have h3 : S.fam b j e (y + iv (-rd 0 y)) - drift b e • incl (y + iv (-rd 0 y))
          = S.fam b j e y - drift b e • incl y := by
        rw [fam_add, map_add, smul_add]; abel
      simp only [h3] at h2
      exact h2.trans (le_max_left _ _)
    · have h2 := hK₂ (e, y + iv (-rd 0 y)) ⟨he, rep_zero_mem y⟩
      simp only [fam_per] at h2
      exact h2.trans (le_max_right _ _)
  choose f hf using h1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
  refine ⟨max 0 (f i₀), le_max_left _ _, fun b j hj e he y => ?_⟩
  obtain ⟨h2, h3⟩ := hf (b, ⟨j, by omega⟩) e he y
  exact ⟨h2.trans ((hi₀ _).trans (le_max_right _ _)), h3.trans ((hi₀ _).trans (le_max_right _ _))⟩

end Srf

end DetCofPos
