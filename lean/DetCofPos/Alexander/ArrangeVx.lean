import DetCofPos.Alexander.ArrangeBound
import DetCofPos.Alexander.AffCell

/-!
# Vertices of an arrangement of planes

Tools for Steps 2 and 3 of Section 4 of [Alex]. The ambient triangulation is the triangulation of
an arrangement of planes with integral coefficients (`exists_arrangement`). Its vertices are
vertices of the arrangement.

* `Fc.zero`: a plane through a point contains its closed cell.
* `isVx_of_flat`: if a function is constant on the closed cell of `w`, and takes the value `φ w`
  at one vertex of `X` at most, then `w` is a vertex.
* `ff_int`, `lin_int`: the functions of an arrangement with integral coefficients.
* `IsVx.sum`, `IsVx.of_sum`: vertices of an arrangement with more planes.
* `fc_of_near`: a rational point `v` is in the closed cell of each point near `v`. The distance is
  bounded from below by the principle of integrality.
* `IsRat.gap`, `IsRat.gap_int`: two distinct rational numbers are far from each other.
* `IsRat.pos`, `IsRat.mono`: a positive denominator, a larger bound.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

section general

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : ι → E →L[ℝ] ℝ} {b : ι → ℝ} {X : Set E} {x y : E}

/-- A plane through a point contains its closed cell. -/
theorem Fc.zero (h : Fc L b y x) {i : ι} (hi : ff L b i x = 0) : ff L b i y = 0 := by
  rcases h i with k | k
  · exact k
  · rw [hi, mul_zero] at k
    exact absurd k (lt_irrefl 0)

/-- **Flat cells.** If `φ` is constant on the closed cell of `w`, and at most one vertex of `X`
has the value `φ w`, then `w` is a vertex. -/
theorem isVx_of_flat [Finite ι] (kX : IsCompact X) (hX : ∀ x ∈ X, ∀ y, Fc L b y x → y ∈ X)
    {φ : E → ℝ} {w : E} (hw : w ∈ X) (flat : ∀ y, Fc L b y w → φ y = φ w)
    (uniq : ∀ u ∈ X, ∀ u' ∈ X, IsVx L b u → IsVx L b u' → φ u = φ w → φ u' = φ w → u = u') :
    IsVx L b w := by
  obtain ⟨u, vu, hu⟩ := exists_vx kX hX _ w hw rfl
  by_cases e : w = u
  · rw [e]; exact vu
  exfalso
  have cK : IsCompact {y | Fc L b y w} :=
    kX.of_isClosed_subset (isClosed_cell' w) fun y hy => hX w hw y hy
  obtain ⟨y, r, r0, r1, e1, hy, i, i0, i1⟩ := exists_exit cK hu e
  obtain ⟨u', vu', hu'⟩ := exists_vx kX hX _ y (hX w hw y hy) rfl
  have e2 : u = u' := uniq u (hX w hw u hu) u' (hX w hw u' (hu'.trans hy)) vu vu' (flat u hu)
    (flat u' (hu'.trans hy))
  rw [← e2] at hu'
  have h3 := (Fc.open_seg hu' (t := 1 - r) (by linarith) (by linarith)).1
  have e3 : (1 - r) • y + (1 - (1 - r)) • u = w := by
    rw [e1, sub_sub_cancel, add_comm]
  rw [e3] at h3
  rcases h3 i with k | k
  · exact i1 k
  · rw [i0, mul_zero] at k
    exact lt_irrefl 0 k

end general

variable {ι κ : Type*} {A : ι → Fin 4 → ℤ} {B : κ → Fin 4 → ℤ}

/-- The functions of an arrangement with integral coefficients. -/
theorem ff_int (A : ι → Fin 4 → ℤ) (i : ι) (x : Sp 3) :
    ff (lin A) (con A) i x = A i 0 * x 0 + A i 1 * x 1 + A i 2 * x 2 + A i 3 := by
  rw [ff, lin_apply, Fin.sum_univ_three]
  rfl

theorem lin_int (A : ι → Fin 4 → ℤ) (i : ι) (d : Sp 3) :
    lin A i d = A i 0 * d 0 + A i 1 * d 1 + A i 2 * d 2 := by
  rw [lin_apply, Fin.sum_univ_three]
  rfl

/-- A vertex remains a vertex when planes are added. -/
theorem IsVx.sum {w : Sp 3} (h : IsVx (lin A) (con A) w) (B : κ → Fin 4 → ℤ) :
    IsVx (lin (Sum.elim A B)) (con (Sum.elim A B)) w :=
  fun y hy => h y fun i => hy (Sum.inl i)

/-- A point in the closed cell for more planes is in the closed cell. -/
theorem fc_of_sum {x y : Sp 3} (h : Fc (lin (Sum.elim A B)) (con (Sum.elim A B)) y x) :
    Fc (lin A) (con A) y x := fun i => h (Sum.inl i)

/-- A vertex that is on no added plane is a vertex of the first arrangement. -/
theorem IsVx.of_sum [Finite ι] [Finite κ] {w : Sp 3}
    (h : IsVx (lin (Sum.elim A B)) (con (Sum.elim A B)) w)
    (h' : ∀ p, ff (lin B) (con B) p w ≠ 0) : IsVx (lin A) (con A) w := by
  intro y hy
  have h0 : y - w = 0 := h.ker (d := y - w) fun i hi => by
    rcases i with i | p
    · have k1 : ff (lin A) (con A) i w = 0 := hi
      have k2 := hy.zero k1
      change lin A i (y - w) = 0
      unfold ff at k1 k2
      rw [map_sub]
      linarith
    · exact absurd hi (h' p)
  exact sub_eq_zero.1 h0

/-- **Neighbourhood of a rational point.** A rational point is in the closed cell of each point
that is near it. -/
theorem fc_of_near {M D : ℝ} (hA : ∀ i k, |(A i k : ℝ)| ≤ M) {v x : Sp 3} (hv : IsRat D v)
    (hx : 3 * M * D * ‖x - v‖ < 1) : Fc (lin A) (con A) v x := by
  intro i
  by_cases h0 : ff (lin A) (con A) i v = 0
  · exact Or.inl h0
  refine Or.inr ?_
  obtain ⟨q, q0, qD, p, hp⟩ := hv
  have q1 := one_le_abs_int q0
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hA i 0)
  have D0 : 0 < D := by linarith
  -- the value at `v` is a non-zero rational number
  have e1 : (q : ℝ) * ff (lin A) (con A) i v =
      ((A i 0 * p 0 + A i 1 * p 1 + A i 2 * p 2 + A i 3 * q : ℤ) : ℝ) := by
    rw [ff_int]
    push_cast
    rw [← (hp 0).2, ← (hp 1).2, ← (hp 2).2]
    ring
  have z0 : A i 0 * p 0 + A i 1 * p 1 + A i 2 * p 2 + A i 3 * q ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at e1
    rcases mul_eq_zero.1 e1 with k | k
    · exact q0 (by exact_mod_cast k)
    · exact h0 k
  have z1 := one_le_abs_int z0
  rw [← e1, abs_mul] at z1
  have lo : 1 ≤ D * |ff (lin A) (con A) i v| :=
    z1.trans (mul_le_mul_of_nonneg_right qD (abs_nonneg _))
  -- the value at `x` is near
  have nk : ∀ k, |x k - v k| ≤ ‖x - v‖ := fun k => by
    have := norm_le_pi_norm (x - v) k
    rwa [Real.norm_eq_abs] at this
  have e2 : ff (lin A) (con A) i x - ff (lin A) (con A) i v =
      A i 0 * (x 0 - v 0) + A i 1 * (x 1 - v 1) + A i 2 * (x 2 - v 2) := by
    rw [ff_int, ff_int]; ring
  have t : ∀ k k', |(A i k : ℝ) * (x k' - v k')| ≤ M * ‖x - v‖ := fun k k' => by
    rw [abs_mul]
    exact mul_le_mul (hA i k) (nk k') (abs_nonneg _) M0
  have up : |ff (lin A) (con A) i x - ff (lin A) (con A) i v| ≤ 3 * M * ‖x - v‖ := by
    rw [e2]
    have := abs_add_three ((A i 0 : ℝ) * (x 0 - v 0)) (A i 1 * (x 1 - v 1))
      (A i 2 * (x 2 - v 2))
    linarith [t 0 0, t 1 1, t 2 2]
  have lt : |ff (lin A) (con A) i x - ff (lin A) (con A) i v| < |ff (lin A) (con A) i v| := by
    have h1 : D * |ff (lin A) (con A) i x - ff (lin A) (con A) i v| <
        D * |ff (lin A) (con A) i v| := by
      calc D * |ff (lin A) (con A) i x - ff (lin A) (con A) i v|
          ≤ D * (3 * M * ‖x - v‖) := mul_le_mul_of_nonneg_left up D0.le
        _ = 3 * M * D * ‖x - v‖ := by ring
        _ < 1 := hx
        _ ≤ D * |ff (lin A) (con A) i v| := lo
    exact lt_of_mul_lt_mul_left h1 D0.le
  set a := ff (lin A) (con A) i v
  set c := ff (lin A) (con A) i x
  have h2 : a * c = a ^ 2 + a * (c - a) := by ring
  have h3 : |a * (c - a)| < a ^ 2 := by
    rw [abs_mul, ← sq_abs a, pow_two]
    exact mul_lt_mul_of_pos_left lt (abs_pos.2 h0)
  rw [h2]
  linarith [(abs_lt.1 h3).1]

/-- Two distinct rational numbers are far from each other. -/
theorem IsRat.gap {D D' : ℝ} {v w : Sp 3} (hv : IsRat D v) (hw : IsRat D' w) {k : Fin 3}
    (h : v k ≠ w k) : 1 ≤ D * D' * |v k - w k| := by
  obtain ⟨q, q0, qD, p, hp⟩ := hv
  obtain ⟨q', q0', qD', p', hp'⟩ := hw
  have e : (q : ℝ) * q' * (v k - w k) = ((p k * q' - p' k * q : ℤ) : ℝ) := by
    push_cast
    rw [← (hp k).2, ← (hp' k).2]
    ring
  have z0 : p k * q' - p' k * q ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at e
    rcases mul_eq_zero.1 e with j | j
    · rcases mul_eq_zero.1 j with j | j
      · exact q0 (by exact_mod_cast j)
      · exact q0' (by exact_mod_cast j)
    · exact h (sub_eq_zero.1 j)
  have z1 := one_le_abs_int z0
  rw [← e, abs_mul, abs_mul] at z1
  have D0 : 0 ≤ D := (abs_nonneg _).trans qD
  refine z1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact mul_le_mul qD qD' (abs_nonneg _) D0

/-- A rational number that is not an integer `z` is far from `z`. -/
theorem IsRat.gap_int {D : ℝ} {v : Sp 3} (hv : IsRat D v) {k : Fin 3} {z : ℤ}
    (h : v k ≠ z) : 1 ≤ D * |v k - z| := by
  obtain ⟨q, q0, qD, p, hp⟩ := hv
  have e : (q : ℝ) * (v k - z) = ((p k - q * z : ℤ) : ℝ) := by
    push_cast
    rw [← (hp k).2]
    ring
  have z0 : p k - q * z ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at e
    rcases mul_eq_zero.1 e with j | j
    · exact q0 (by exact_mod_cast j)
    · exact h (sub_eq_zero.1 j)
  have z1 := one_le_abs_int z0
  rw [← e, abs_mul] at z1
  exact z1.trans (mul_le_mul_of_nonneg_right qD (abs_nonneg _))

/-- A rational point has a positive denominator. -/
theorem IsRat.pos {D : ℝ} {v : Sp 3} (h : IsRat D v) :
    ∃ q : ℤ, 0 < q ∧ (q : ℝ) ≤ D ∧ ∃ p : Fin 3 → ℤ,
      ∀ k, |(p k : ℝ)| ≤ D ∧ (q : ℝ) * v k = p k := by
  obtain ⟨q, q0, qD, p, hp⟩ := h
  rcases lt_or_gt_of_ne q0 with k | k
  · refine ⟨-q, by omega, ?_, fun i => -p i, fun i => ⟨?_, ?_⟩⟩
    · have : |(q : ℝ)| = -q := abs_of_neg (by exact_mod_cast k)
      push_cast
      linarith
    · push_cast
      rw [abs_neg]
      exact (hp i).1
    · push_cast
      linarith [(hp i).2]
  · exact ⟨q, k, (le_abs_self _).trans qD, p, hp⟩

theorem IsRat.mono {D D' : ℝ} {v : Sp 3} (h : IsRat D v) (hD : D ≤ D') : IsRat D' v := by
  obtain ⟨q, q0, qD, p, hp⟩ := h
  exact ⟨q, q0, qD.trans hD, p, fun k => ⟨(hp k).1.trans hD, (hp k).2⟩⟩

end DetCofPos.Alexander
