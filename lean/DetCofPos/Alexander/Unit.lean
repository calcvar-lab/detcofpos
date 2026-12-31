import DetCofPos.Alexander.Disc
import DetCofPos.Annulus.Model
import DetCofPos.Annulus.UnitMetric
import DetCofPos.Selection

/-!
# From the metric of the unit simplices to `Ctrl`

A simplex of `ℝ³` that is `Λ`-bi-Lipschitz to the regular simplex of side one satisfies
`Ctrl K (16 Λ)`. This is the form in which the triangulations of `Selection` are controlled.
-/

open Set Geometry

namespace DetCofPos

open IsGauge

theorem ctrl_of_unitComparable {K : SimplicialComplex ℝ (Sp 3)} {s : Finset (Sp 3)} {Λ : ℝ}
    (hΛ : 0 < Λ) (hs : s ∈ K.faces) (h : UnitComparable s Λ) : Alexander.Ctrl K (16 * Λ) s := by
  intro x hx y hy
  obtain ⟨h1, h2⟩ := h _ _ x y (coord_weight hs hx).isBary (coord_weight hs hy).isBary
  have h3 := simplexDist_le_sum s (coord K x) (coord K y)
  set D := simplexDist s (coord K x) (coord K y) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have h4 : ∑ v ∈ s, |coord K x v - coord K y v| ≤ 8 * D := by
    calc ∑ v ∈ s, |coord K x v - coord K y v| ≤ ∑ _v ∈ s, 2 * D :=
          Finset.sum_le_sum fun v hv => abs_sub_le_simplexDist hv
      _ = s.card * (2 * D) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (2 * D) := by
          have : (s.card : ℝ) ≤ 4 := by exact_mod_cast card_le_four hs
          nlinarith
      _ = 8 * D := by ring
  have h5 : eN (x - y) ≤ 2 * ‖x - y‖ := eN_le_two_of_abs fun i => norm_le_pi_norm (x - y) i
  have h6 : D ≤ Λ * eN (x - y) := by rwa [inv_mul_le_iff₀ hΛ] at h1
  constructor
  · nlinarith [norm_le_eN (x - y), mul_le_mul_of_nonneg_left h3 hΛ.le]
  · nlinarith [mul_le_mul_of_nonneg_left h5 hΛ.le]

end DetCofPos
