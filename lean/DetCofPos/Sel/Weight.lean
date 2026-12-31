import DetCofPos.Sel.Shell
import DetCofPos.Sel.FineCover
import DetCofPos.Sel.Translate

/-!
# Shells and spheres of small weight: the elementary part of Theorem 2.1 of [v2]

`exists_shell_weight` collects the steps that do not use the approximation theorem of Bing. For
`h ∈ V(T)`, for every `k` and every `n ≥ C w_k^(-1/β)`, there are a shell `K` of step `1/n` in the
image of the band, a radius `ρ` and a translation `u` such that the topological sphere
`F' = h (S_ρ) + u` stays at distance at least `2/n` from the complement of `K`, contains no vertex
of the lattice, and meets the lines of the lattice with the given directions in at most `C n³`
points.

What remains for Theorem 2.1 is to replace `F'` by a polyhedral sphere (Bing), to put it in normal
position, and to build the bicollar and the triangulation. This is not proved here.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace DetCofPos

variable {p : ℝ} {sc : CofExp} {q : ℝ}

theorem exists_shell_weight (hpq : Regime p sc q) (T : ℝ≥0) (Dir : Finset (Fin 3 → ℤ))
    (hDir : ∀ v ∈ Dir, v ≠ 0) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), ∀ k n : ℕ, C * ww k ^ (-(1 / betaR p sc q)) ≤ n →
      ∃ (K : Set (Sp 3)) (ρ : ℝ) (u : Sp 3), IsShell n K ∧
        K ⊆ h.toFun '' band (rr k) (ww k) ∧ h.toFun '' sph (4 / 5) ⊆ inner K ∧
        h.toFun '' band (rr (k + 1)) (ww (k + 1)) ⊆ inner K ∧
        |ρ - rr k| ≤ ww k / 3 ∧ u ∈ boxT n ∧
        inner K ⊆ inner (h.toFun '' sph ρ) ∧ outer K ⊆ outer (h.toFun '' sph ρ) ∧
        (∀ y ∈ h.toFun '' sph ρ, ball y (4 / n) ⊆ K) ∧
        (∀ y ∈ h.toFun '' sph ρ, ball (y + u) (2 / n) ⊆ K) ∧
        (∀ y ∈ h.toFun '' sph ρ, ∀ z : Fin 3 → ℤ, y + u ≠ fun i => (z i : ℝ) / n) ∧
        ((fun y => y + u) '' (h.toFun '' sph ρ) ∩ latLines n Dir).Finite ∧
        (((fun y => y + u) '' (h.toFun '' sph ρ) ∩ latLines n Dir).ncard : ℝ) ≤ C * n ^ 3 := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_shell hpq T
  obtain ⟨C₂, hC₂, H₂⟩ := exists_fine_covers hpq T
  obtain ⟨C₃, hC₃, H₃⟩ := exists_translation Dir hDir
  have hC₂₃ : 1 ≤ C₃ * C₂ := one_le_mul_of_one_le_of_one_le hC₃ hC₂
  refine ⟨C₁ + C₃ * C₂, by linarith, fun h hh k n hn => ?_⟩
  have hw := ww_pos k
  have hβ := hpq.beta_pos
  have hp0 : 0 < p := hpq.p_pos
  have hwp : 0 < ww k ^ (-(1 / betaR p sc q)) := by positivity
  have hn1 : C₁ * ww k ^ (-(1 / betaR p sc q)) ≤ n := le_trans (by gcongr; linarith) hn
  have hn2 : ww k ^ (-(1 / betaR p sc q)) ≤ n := le_trans (by nlinarith) hn1
  have h0 : (0 : ℝ) < n := hwp.trans_le hn2
  have hn0 : 0 < n := by exact_mod_cast h0
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  obtain ⟨ρ, hρ, hcov⟩ := H₂ h hh k
  obtain ⟨K, K1, K2, K3, K4, K5, K6, K7⟩ := H₁ h hh k n ρ hρ hn1
  obtain ⟨u, u1, u2, u3, u4⟩ := H₃ (h.toFun '' sph ρ) _ hcov n hn0
  refine ⟨K, ρ, u, K1, K2, K3, K4, hρ, u1, K5, K6, K7, fun y hy x hx => K7 y hy ?_, u2, u3, ?_⟩
  · have h1 : ‖u‖ ≤ 1 / n := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (u1 i).1]; exact (u1 i).2
    have h2 := mem_ball.1 hx
    have h3 := dist_triangle x (y + u) y
    rw [dist_self_add_left] at h3
    have h4 : (4 : ℝ) / n = 2 / n + 1 / n + 1 / n := by ring
    have h5 : (0 : ℝ) < 1 / n := by positivity
    exact mem_ball.2 (by linarith)
  · -- `w^(-2/p) ≤ n`, because `2 β / p < 1`
    have hβ1 : betaR p sc q ≤ 1 := by
      rw [betaR_eq (p := p) (sc := sc) hpq.2.1]
      have : 0 < 3 / sigmaC p sc q := div_pos (by norm_num) (by linarith [hpq.three_lt_sigmaC])
      linarith
    have he : 1 / betaR p sc q * (2 * betaR p sc q / p) = 2 / p := by field_simp
    have hle : 2 * betaR p sc q / p ≤ 1 := by
      rw [div_le_one hp0]; linarith [hpq.three_lt]
    have hw2 : ww k ^ (-(2 / p)) ≤ n := by
      calc ww k ^ (-(2 / p)) = (ww k ^ (-(1 / betaR p sc q))) ^ (2 * betaR p sc q / p) := by
            rw [← Real.rpow_mul hw.le, neg_mul, he]
        _ ≤ (n : ℝ) ^ (2 * betaR p sc q / p) := Real.rpow_le_rpow hwp.le hn2 (by positivity)
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1' hle
        _ = n := Real.rpow_one _
    calc _ ≤ C₃ * n ^ 2 * (C₂ * ww k ^ (-(2 / p))) := u4
      _ ≤ C₃ * n ^ 2 * (C₂ * n) := by gcongr
      _ = C₃ * C₂ * n ^ 3 := by ring
      _ ≤ (C₁ + C₃ * C₂) * n ^ 3 := by gcongr; linarith

end DetCofPos
