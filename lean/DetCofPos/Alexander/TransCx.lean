import DetCofPos.Alexander.WinBuild
import DetCofPos.Alexander.SquareCross
import DetCofPos.Alexander.WindowGood

/-!
# Transversality of a complex to the square of a window

Let `P` be a complex whose simplices have at most three vertices and are unions of closed cells
of a family of planes. If the closed cell of each point of a side of the square, at the height
`z`, contains two independent directions, and if the closed cell of each corner of the square is a
neighbourhood of the corner, then `P` is in general position with respect to the square at the
height `z` (`IsTrans`). The two assumptions are conclusions of `exists_window_at`.

* `cross_of_card_le_two`: three points of a simplex with at most two vertices are on a line.
* `isTrans_of_cells`: the statement above.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

theorem exists_sg_of_abs {t c r' : ℝ} (h : |t - c| = r') (hr' : 0 ≤ r') :
    ∃ ε : Bool, t = c + sg ε * r' := by
  rcases (abs_eq hr').1 h with k | k
  · exact ⟨true, by simp only [sg, if_true]; linarith⟩
  · exact ⟨false, by simp only [sg, Bool.false_eq_true, if_false]; linarith⟩

/-- Three points of a simplex with at most two vertices are on a line. -/
theorem cross_of_card_le_two {s : Finset (Sp 3)} (hs : s.card ≤ 2) {x d d' : Sp 3}
    (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) (hd : x + d ∈ convexHull ℝ (s : Set (Sp 3)))
    (hd' : x + d' ∈ convexHull ℝ (s : Set (Sp 3))) :
    d 1 * d' 2 - d 2 * d' 1 = 0 ∧ d 2 * d' 0 - d 0 * d' 2 = 0 ∧ d 0 * d' 1 - d 1 * d' 0 = 0 := by
  classical
  obtain ⟨a, b, hab⟩ : ∃ a b : Sp 3, convexHull ℝ (s : Set (Sp 3)) ⊆ segment ℝ a b := by
    rcases Nat.lt_or_ge s.card 2 with h | h
    · rcases Nat.lt_or_ge s.card 1 with h0 | h0
      · have e : s = ∅ := Finset.card_eq_zero.1 (by omega)
        rw [e, Finset.coe_empty, convexHull_empty] at hx
        exact absurd hx (notMem_empty x)
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by omega : s.card = 1)
        refine ⟨a, a, ?_⟩
        rw [ha, Finset.coe_singleton, convexHull_singleton, segment_same]
    · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 (by omega : s.card = 2)
      refine ⟨a, b, ?_⟩
      rw [hab, Finset.coe_pair, convexHull_pair]
  have hx' := hab hx
  have hd1 := hab hd
  have hd2 := hab hd'
  rw [segment_eq_image'] at hx' hd1 hd2
  obtain ⟨θ, -, e0⟩ := hx'
  obtain ⟨θ₁, -, e1⟩ := hd1
  obtain ⟨θ₂, -, e2⟩ := hd2
  have ek : ∀ k, d k = (θ₁ - θ) * (b k - a k) := fun k => by
    have h0 := congrFun e0 k
    have h1 := congrFun e1 k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0 h1
    linarith
  have ek' : ∀ k, d' k = (θ₂ - θ) * (b k - a k) := fun k => by
    have h0 := congrFun e0 k
    have h2 := congrFun e2 k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0 h2
    linarith
  simp only [ek, ek']
  refine ⟨by ring, by ring, by ring⟩

/-- **Transversality to the square of a window.** -/
theorem isTrans_of_cells {ι : Type} {A : ι → Fin 4 → ℤ} {P : SimplicialComplex ℝ (Sp 3)}
    (hP : P.faces.Finite) (h3 : ∀ s ∈ P.faces, s.card ≤ 3) {X : Set (Sp 3)}
    (PX : P.space ⊆ X) (cP : ∀ s ∈ P.faces, CellClosed A (convexHull ℝ (s : Set (Sp 3))))
    {q : Sp 2} {r' z : ℝ} (hr' : 0 < r')
    (side : ∀ x ∈ X, x 2 = z → ∀ p : Fin 2 × Bool, x p.1.castSucc = q p.1 + sg p.2 * r' →
      ∃ d d' : Sp 3, Fc (lin A) (con A) (x + d) x ∧ Fc (lin A) (con A) (x + d') x ∧
        (d 1 * d' 2 - d 2 * d' 1 ≠ 0 ∨ d 2 * d' 0 - d 0 * d' 2 ≠ 0 ∨
          d 0 * d' 1 - d 1 * d' 0 ≠ 0))
    (corner : ∀ x ∈ X, x 2 = z → ∀ ε ε' : Bool, x 0 = q 0 + sg ε * r' →
      x 1 = q 1 + sg ε' * r' → ∃ ρ > 0, ∀ y, dist y x < ρ → Fc (lin A) (con A) y x) :
    IsTrans P q r' z := by
  refine ⟨fun s hs hs2 x hx xz hf => ?_, fun x hx xz hc => ?_⟩
  · obtain ⟨-, i, hi⟩ := (mem_square_fr hr').1 hf
    obtain ⟨ε, hε⟩ := exists_sg_of_abs hi hr'.le
    have xX : x ∈ X := PX (SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx⟩)
    rw [hor_castSucc] at hε
    obtain ⟨d, d', h1, h2, ne⟩ := side x xX xz (i, ε) hε
    obtain ⟨c1, c2, c3⟩ := cross_of_card_le_two hs2 hx (cP s hs x hx _ h1) (cP s hs x hx _ h2)
    rcases ne with k | k | k
    exacts [k c1, k c2, k c3]
  · obtain ⟨ε, hε⟩ := exists_sg_of_abs hc.1 hr'.le
    obtain ⟨ε', hε'⟩ := exists_sg_of_abs hc.2 hr'.le
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨ρ, ρ0, hρ⟩ := corner x (PX hx) xz ε ε' hε hε'
    have sub : ball x ρ ⊆ P.space := fun y hy =>
      SimplicialComplex.mem_space_iff.2 ⟨s, hs, cP s hs x hxs y (hρ y (mem_ball.1 hy))⟩
    obtain ⟨-, -, u, hu, hu4, -⟩ := exists_open_tetra hP isOpen_ball ⟨x, mem_ball_self ρ0⟩ sub
    have := h3 u hu
    omega

end DetCofPos.Alexander
