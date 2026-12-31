import DetCofPos.CT.InverseMap
import DetCofPos.CT.Energy
import DetCofPos.Annulus.Model
import DetCofPos.Growth

/-!
# The margin of the shells: the first step of Theorem 2.1 of [v2]

Let `h ∈ V(T)`. The inverse `v` of `h` is in `W^{1,σ}` with `σ > 3`, and `∫ |Dv|^σ ≤ T`. By Morrey's
inequality `v` is Hölder continuous with exponent `β = 1 - 3 / σ`. Hence the image of the middle
third of the band `{| |x| - r_k | < w_k}` stays at distance at least `c w_k ^ (1 / β)` from the
complement of the image of the band.

* `VClass.exists_holder`: the Hölder estimate for `v`, with a constant that depends on `p, q, T`.
* `exists_margin`: the second inequality of (2.1) of [v2], in the sup norm.

-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace DetCofPos

variable {p : ℝ} {sc : CofExp} {q : ℝ} {T : ℝ≥0}

theorem sigmaR_eq_sigmaC (hq : 0 < q) : sigmaR p sc q = sigmaC p sc q := by
  have hs := sc.pos
  rw [sigmaR, sigmaC]; field_simp; ring

theorem betaR_eq (hq : 0 < q) : betaR p sc q = 1 - 3 / sigmaC p sc q := by
  rw [betaR, sigmaR_eq_sigmaC hq]

/-- From the integral of `|G|^σ` to the `L^σ` norm of `G`. -/
theorem eLpNorm_le_of_lintegral_frob {σ : ℝ} (hσ : 0 < σ) {G : Sp 3 → Mat 3 3} {Y : Set (Sp 3)}
    (h : ∫⁻ y in Y, ENNReal.ofReal (frob (mt (G y)) ^ σ) ≤ T) :
    eLpNorm G (ENNReal.ofReal σ) (volume.restrict Y) ≤ ENNReal.ofReal (9 * (T : ℝ) ^ (1 / σ)) := by
  have h1 : eLpNorm G (ENNReal.ofReal σ) (volume.restrict Y) ≤
      ENNReal.ofReal 9 * eLpNorm (fun y => frob (mt (G y))) (ENNReal.ofReal σ)
        (volume.restrict Y) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Filter.Eventually.of_forall fun y => ?_) _
    rw [Real.norm_of_nonneg (by unfold frob; positivity : 0 ≤ frob (mt (G y)))]
    exact norm_le_frob _
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (by norm_num)]
  gcongr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hσ).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hσ.le,
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg T) (by positivity),
    ENNReal.ofReal_coe_nnreal]
  refine ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_) h) (by positivity)
  refine lintegral_congr fun y => ?_
  have h0 : 0 ≤ frob (mt (G y)) := by unfold frob; positivity
  rw [Real.enorm_of_nonneg h0, ENNReal.ofReal_rpow_of_nonneg h0 hσ.le]

/-- **The inverse map is Hölder continuous**, with a constant that depends only on `p, sc, q, T`. -/
theorem VClass.exists_holder (hpq : Regime p sc q) (T : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), ∃ v : Sp 3 → Sp 3,
      h.toFun '' shellO h.toFun = shellY ∧ (∀ x ∈ shellO h.toFun, v (h.toFun x) = x) ∧
      {x | 753 / 1000 < eN x ∧ eN x < 997 / 1000} ⊆ shellO h.toFun ∧
      ∀ (c : Sp 3) (ρ : ℝ), 0 < ρ → closedBall c ρ ⊆ shellY → ∀ y ∈ ball c ρ, ∀ z ∈ ball c ρ,
        ‖v y - v z‖ ≤ C * ρ ^ betaR p sc q := by
  have hσ := hpq.three_lt_sigmaC
  have hβ := betaR_eq (p := p) (sc := sc) hpq.2.1
  have hβ0 : 0 < 1 - 3 / sigmaC p sc q := hβ ▸ hpq.beta_pos
  set σ := sigmaC p sc q with hσdef
  have hσ0 : 0 < σ := by linarith
  set A : ℝ := 2 / (1 - 3 / σ) * 2 ^ (1 - 3 / σ) * (9 * (T : ℝ) ^ (1 / σ)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + 1, by linarith, fun h hh => ?_⟩
  obtain ⟨v, Dv, -, h1, -, -, h2, h3, h4, h5, -⟩ := VClass.lemma_inverse hpq ENNReal.coe_lt_top hh
  refine ⟨v, h1, h2, h3, fun c ρ hρ hc y hy z hz => ?_⟩
  have m := h4.morrey (N := 3) (by exact_mod_cast hσ) isOpen_shellY hρ hc 0 hy hz
  simp only [_root_.zero_apply, sub_zero] at m
  have n : eLpNorm Dv (ENNReal.ofReal σ) (volume.restrict (ball c ρ)) ≤
      ENNReal.ofReal (9 * (T : ℝ) ^ (1 / σ)) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_closedBall.trans hc) le_rfl)).trans
      (eLpNorm_le_of_lintegral_frob hσ0 h5)
  have hm0 : 0 ≤ morreyC 3 σ (2 * ρ) := by
    rw [morreyC]; push_cast; positivity
  have k := m.trans (mul_le_mul_right n _)
  rw [← ENNReal.ofReal_mul hm0, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
  refine k.trans ?_
  have e : morreyC 3 σ (2 * ρ) * (9 * (T : ℝ) ^ (1 / σ)) = A * ρ ^ betaR p sc q := by
    rw [morreyC, hβ, hA]; push_cast
    rw [Real.mul_rpow zero_le_two hρ.le]; ring
  rw [e]
  gcongr
  linarith

theorem rr_mem (k : ℕ) : 4 / 5 < rr k ∧ rr k ≤ 7 / 8 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · rw [rr]; have : (0 : ℝ) < 3 / (40 * (k + 1)) := by positivity
    linarith
  · rw [← rr_zero]; exact rr_strictAnti.antitone (Nat.zero_le k)

theorem ww_le (k : ℕ) : ww k ≤ 6 / 1000 := by
  have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [ww]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

/-- **The margin.** The constant `c` depends only on `p, sc, q, T`. -/
theorem exists_margin (hpq : Regime p sc q) (T : ℝ≥0) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 100 ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), ∀ (k : ℕ) (x : Sp 3), |eN x - rr k| ≤ ww k / 3 →
      ball (h.toFun x) (c * ww k ^ (1 / betaR p sc q)) ⊆ h.toFun '' band (rr k) (ww k) := by
  obtain ⟨C, hC, H⟩ := VClass.exists_holder hpq T
  have hβ := hpq.beta_pos
  set β := betaR p sc q with hβdef
  have hs0 : 0 < (1 / (4 * C)) ^ (1 / β) := by positivity
  refine ⟨min (1 / 100) ((1 / (4 * C)) ^ (1 / β)), lt_min (by norm_num) hs0, min_le_left _ _,
    fun h hh k x hx z hz => ?_⟩
  obtain ⟨v, him, hv, hO, hol⟩ := H h hh
  have hw := ww_pos k
  have hw1 := ww_le k
  obtain ⟨r1, r2⟩ := rr_mem k
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  set c := min (1 / 100) ((1 / (4 * C)) ^ (1 / β)) with hc
  have hc0 : 0 < c := lt_min (by norm_num) hs0
  set ρ := c * ww k ^ (1 / β) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hwb : ww k ^ (1 / β) ≤ 1 := Real.rpow_le_one hw.le (by linarith) (by positivity)
  have hρ1 : ρ ≤ 1 / 100 := by
    calc ρ ≤ c * 1 := by rw [hρ]; gcongr
      _ ≤ 1 / 100 := by rw [mul_one]; exact min_le_left _ _
  -- the ball is in `Y`
  have hxC : x ∈ shellC := ⟨by linarith, by linarith⟩
  obtain ⟨n1, n2⟩ := near_id (hh.2.1 x hxC)
  have hY : closedBall (h.toFun x) ρ ⊆ shellY := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have e1 : eN (y - h.toFun x) ≤ 2 * ‖y - h.toFun x‖ :=
      eN_le_two_of_abs fun i => norm_le_pi_norm (y - h.toFun x) i
    have e2 := abs_le.1 ((abs_eN_sub_le y (h.toFun x)).trans e1)
    constructor <;> linarith [e2.1, e2.2]
  obtain ⟨x', hx', rfl⟩ := him.symm.subset (hY (ball_subset_closedBall hz))
  refine ⟨x', ?_, rfl⟩
  have hxO : x ∈ shellO h.toFun := hO ⟨by linarith, by linarith⟩
  have d := hol _ ρ hρ0 hY _ (mem_ball_self hρ0) _ hz
  rw [hv x hxO, hv x' hx'] at d
  -- the power of the radius
  have pw : C * ρ ^ β ≤ ww k / 4 := by
    have h1 : c ^ β ≤ 1 / (4 * C) := by
      calc c ^ β ≤ ((1 / (4 * C)) ^ (1 / β)) ^ β :=
            Real.rpow_le_rpow hc0.le (min_le_right _ _) hβ.le
        _ = _ := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
    have h2 : (ww k ^ (1 / β)) ^ β = ww k := by
      rw [← Real.rpow_mul hw.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
    rw [hρ, Real.mul_rpow hc0.le (by positivity), h2]
    calc C * (c ^ β * ww k) ≤ C * (1 / (4 * C) * ww k) := by gcongr
      _ = _ := by field_simp
  have e1 : eN (x' - x) ≤ 2 * ‖x' - x‖ := eN_le_two_of_abs fun i => norm_le_pi_norm (x' - x) i
  rw [norm_sub_rev] at d
  have e2 := abs_le.1 ((abs_eN_sub_le x' x).trans e1)
  obtain ⟨f1, f2⟩ := e2
  change |eN x' - rr k| < ww k
  exact abs_lt.2 ⟨by linarith, by linarith⟩

end DetCofPos
