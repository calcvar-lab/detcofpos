import DetCofPos.Alexander.WindowFloor
import DetCofPos.Alexander.VertexCut

/-!
# The surface of Step 4, slab by slab

The surface `S'` of `remove_vertices` is `(S \ ⋃ box i) ∪ (V ∩ ⋃ boxBd i)`, for the boxes of a
finite set `I` of windows. The heights of the boxes are pairwise disjoint.

* `removed_box`: the surface `removed` of `Floor.lean`, for one box, in this form.
* `mem_removed_one`: at a height that is not a height of another box, `S'` is the surface
  `removed` for the box `i`.
* `mem_removed_all`: at a height that is not a height of a box, `S'` is `S`.
* `IsWinMap.idle`: if the box of a window does not meet the initial surface, the image is vertical
  in the window.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

theorem hor_boxO (q : Sp 2) (a b : ℝ) : hor (boxO q a b) = q := by
  ext i
  fin_cases i <;> rfl

/-- The surface `removed`, with the notation of `remove_vertices`. -/
theorem removed_box {S V : Set (Sp 3)} {q : Sp 2} {r' a b : ℝ} (hr : 0 < r') :
    removed S V (closedBall q r') a b =
      (S \ box (boxO q a b) (boxR r' a b) Finset.univ) ∪
        (V ∩ boxBd (boxO q a b) (boxR r' a b)) := by
  have e := removed_eq (S := S) (V := V) (o := boxO q a b) (ρ := boxR r' a b) hr rfl rfl
  have h2 : boxO q a b 2 - boxR r' a b 2 = a := by
    change (a + b) / 2 - (b - a) / 2 = a; ring
  have h3 : boxO q a b 2 + boxR r' a b 2 = b := by
    change (a + b) / 2 + (b - a) / 2 = b; ring
  rw [hor_boxO, h2, h3] at e
  exact e

section Union

variable {S V : Set (Sp 3)} {I : Finset ℕ} {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {x : Sp 3}

/-- At a height that is not a height of a box, the surface of `remove_vertices` is `S`. -/
theorem mem_removed_all (hr' : ∀ i ∈ I, 0 ≤ r' i) (hx : ∀ j ∈ I, x 2 < a j ∨ b j < x 2) :
    x ∈ (S \ ⋃ i ∈ I, box (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) Finset.univ) ∪
        (V ∩ ⋃ i ∈ I, boxBd (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))) ↔ x ∈ S := by
  have key : ∀ j ∈ I,
      x ∉ box (boxO (q j) (a j) (b j)) (boxR (r' j) (a j) (b j)) Finset.univ := by
    intro j hj hxj
    rw [box_wall (hr' j hj)] at hxj
    rcases hx j hj with k | k
    · linarith [hxj.2.1]
    · linarith [hxj.2.2]
  have key' : ∀ j ∈ I, x ∉ boxBd (boxO (q j) (a j) (b j)) (boxR (r' j) (a j) (b j)) :=
    fun j hj hxj => key j hj (by
      rw [box_wall (hr' j hj)]; exact ((mem_boxBd_iff (hr' j hj)).1 hxj).1)
  simp only [mem_union, mem_sdiff, mem_inter_iff, mem_iUnion, exists_prop, not_exists, not_and]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, j, hj, hxj⟩)
    · exact h
    · exact absurd hxj (key' j hj)
  · exact fun h => Or.inl ⟨h, key⟩

/-- At a height that is not a height of another box, the surface of `remove_vertices` is the
surface `removed` for the box `i`. -/
theorem mem_removed_one (hr' : ∀ i ∈ I, 0 < r' i) {i : ℕ} (hi : i ∈ I)
    (hx : ∀ j ∈ I, j ≠ i → x 2 < a j ∨ b j < x 2) :
    x ∈ (S \ ⋃ i ∈ I, box (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) Finset.univ) ∪
        (V ∩ ⋃ i ∈ I, boxBd (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))) ↔
      x ∈ removed S V (closedBall (q i) (r' i)) (a i) (b i) := by
  have key : ∀ j ∈ I, j ≠ i →
      x ∉ box (boxO (q j) (a j) (b j)) (boxR (r' j) (a j) (b j)) Finset.univ := by
    intro j hj hji hxj
    rw [box_wall (hr' j hj).le] at hxj
    rcases hx j hj hji with k | k
    · linarith [hxj.2.1]
    · linarith [hxj.2.2]
  have key' : ∀ j ∈ I, j ≠ i → x ∉ boxBd (boxO (q j) (a j) (b j)) (boxR (r' j) (a j) (b j)) :=
    fun j hj hji hxj => key j hj hji (by
      rw [box_wall (hr' j hj).le]; exact ((mem_boxBd_iff (hr' j hj).le).1 hxj).1)
  rw [removed_box (hr' i hi)]
  simp only [mem_union, mem_sdiff, mem_inter_iff, mem_iUnion, exists_prop, not_exists, not_and]
  constructor
  · rintro (⟨h, hn⟩ | ⟨hV, j, hj, hxj⟩)
    · exact Or.inl ⟨h, hn i hi⟩
    · by_cases e : j = i
      · subst e; exact Or.inr ⟨hV, hxj⟩
      · exact absurd hxj (key' j hj e)
  · rintro (⟨h, hn⟩ | ⟨hV, hxi⟩)
    · refine Or.inl ⟨h, fun j hj hxj => ?_⟩
      by_cases e : j = i
      · subst e; exact hn hxj
      · exact key j hj e hxj
    · exact Or.inr ⟨hV, i, hi, hxi⟩

end Union

/-- **A window whose box does not meet the initial surface.** The image is vertical in the
window. -/
theorem IsWinMap.idle {T : SimplicialComplex ℝ (Sp 3)} {N R₀ δ r r' a b R : ℝ} {c q : Sp 2}
    {v : Sp 3} {E : Sp 3 → Sp 3} {S S₁ : Set (Sp 3)} (hE : IsWinMap T c r v q r' a b E)
    (w : IsWin T N R₀ δ c r v q r' a b)
    (hR : IsDist R E (wall (closedBall c r) a b) (wall (closedBall c r) a b))
    {K : SimplicialComplex ℝ (Sp 3)} (hK : K.faces ⊆ T.faces)
    (hKS : ∀ x ∈ wall (closedBall c r) a b, x ∈ K.space ↔ x ∈ S)
    (h₁ : ∀ x : Sp 3, a ≤ x 2 → x 2 ≤ b → (x ∈ S₁ ↔ x ∈ E '' (S ∩ wall (closedBall c r) a b)))
    (hd : Disjoint S (wall (closedBall q r') a b)) {z : ℝ} (hz : z ∈ Icc a b) {x : Sp 3}
    (h1 : a ≤ x 2) (h2 : x 2 ≤ b) : x ∈ S₁ ↔ hor x ∈ sect S₁ z := by
  have emp : ∀ y : Sp 3, a ≤ y 2 → y 2 ≤ b → hor y ∈ closedBall q r' → y ∉ S₁ := by
    intro y k1 k2 k3 hy
    obtain ⟨u, ⟨hu, huw⟩, rfl⟩ := (h₁ y k1 k2).1 hy
    have hb : E u ∈ wall (closedBall q r') a b := ⟨k3, k1, k2⟩
    exact Set.disjoint_left.1 hd hu ((hE.box u huw).1 hb)
  by_cases hx : hor x ∈ interior (closedBall q r')
  · constructor
    · intro k; exact absurd k (emp x h1 h2 (interior_subset hx))
    · intro k
      refine absurd k (emp _ ?_ ?_ ?_)
      · rw [lifted_two]; exact hz.1
      · rw [lifted_two]; exact hz.2
      · rw [hor_lifted]; exact interior_subset hx
  · exact hE.vertical w hR hK hKS h₁ hz h1 h2 hx

end DetCofPos.Alexander
