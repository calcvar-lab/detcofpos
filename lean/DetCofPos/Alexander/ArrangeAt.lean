import DetCofPos.Alexander.ArrangeBound

/-!
# A triangulation of an arrangement in which a given vertex is an apex

The triangulation of `Arrange.lean` depends on the choice of an apex in each closed cell. Here the
apex is a given vertex `v` of the arrangement, for each closed cell that contains `v`. Each simplex
of the triangulation that meets the open star of `v`, for the cells of the arrangement, contains
`v`. This fact does not depend on a bound for the distance to `v`.

* `firstAt`: the apex.
* `IsPull.mem_of_fc`: a simplex that meets a cell whose closure contains `v` contains `v`.
* `exists_arrangement_at`: the principle of integrality, with this conclusion.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

section Apex

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : ι → E →L[ℝ] ℝ} {b : ι → ℝ} {X : Set E}

open Classical in
/-- The apex of the closed cell of `x`: the point `v` if it is in this cell, and the first vertex
of the cell otherwise. -/
noncomputable def firstAt (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (v x : E) : E :=
  if Fc L b v x then v else first L b x

theorem isApex_firstAt [Finite ι] (kX : IsCompact X) (hX : ∀ x ∈ X, ∀ y, Fc L b y x → y ∈ X)
    (v : E) : IsApex L b X (firstAt L b v) := by
  have h := isApex_first (L := L) (b := b) kX hX
  refine ⟨fun x hx => ?_, fun x hx y hy hc => ?_⟩
  · unfold firstAt
    split_ifs with k
    · exact k
    · exact h.mem x hx
  · unfold firstAt at hc ⊢
    by_cases k : Fc L b v x
    · rw [if_pos k] at hc ⊢
      rw [if_pos hc]
    · rw [if_neg k] at hc ⊢
      have k' : ¬ Fc L b v y := fun k' => k (k'.trans hy)
      rw [if_neg k']
      exact h.face x hx y hy hc

/-- The vertices of the triangulation are vertices of the arrangement. -/
theorem IsPull.isVx_at [Finite ι] (kX : IsCompact X) (hX : ∀ x ∈ X, ∀ y, Fc L b y x → y ∈ X)
    {v : E} (hv : IsVx L b v) {s : Finset E} (h : IsPull L b X (firstAt L b v) s) {w : E}
    (hw : w ∈ s) : IsVx L b w := by
  have h1 := h.apex {w} (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
  have h2 : bar ({w} : Finset E) = w := by simp [bar]
  rw [h2, Finset.mem_singleton] at h1
  unfold firstAt at h1
  split_ifs at h1 with k
  · rw [← h1]; exact hv
  · rw [← h1]; exact (first_mem (exists_vx kX hX _ w (h.sub hw) rfl)).1

/-- **A simplex that meets a cell whose closure contains `v` contains `v`.** -/
theorem IsPull.mem_of_fc {v : E} {s : Finset E} (h : IsPull L b X (firstAt L b v) s) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hvx : Fc L b v x) : v ∈ s := by
  classical
  obtain ⟨w, w0, w1, w2⟩ := Finset.mem_convexHull'.1 hx
  have z : ∀ p ∈ s, p ∉ s.filter (fun p => 0 < w p) → w p = 0 := fun p hp k =>
    le_antisymm (not_lt.1 fun k' => k (Finset.mem_filter.2 ⟨hp, k'⟩)) (w0 p hp)
  have e1 : ∑ p ∈ s.filter (fun p => 0 < w p), w p = 1 := by
    rw [← w1]; exact Finset.sum_subset (Finset.filter_subset _ _) z
  have e2 : ∑ p ∈ s.filter (fun p => 0 < w p), w p • p = x := by
    rw [← w2]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun p hp k => by rw [z p hp k, zero_smul]
  have une : (s.filter fun p => 0 < w p).Nonempty := by
    by_contra k
    rw [Finset.not_nonempty_iff_eq_empty.1 k, Finset.sum_empty] at e1
    exact zero_ne_one e1
  have cu : Compat L b (s.filter fun p => 0 < w p) := h.compat.mono (Finset.filter_subset _ _)
  have r := (cu.bar_iff une (fun p hp => (Finset.mem_filter.1 hp).2) e1).2
  rw [e2] at r
  have fv : Fc L b v (bar (s.filter fun p => 0 < w p)) := hvx.trans r
  have ap := h.apex _ (Finset.filter_subset _ _) une
  unfold firstAt at ap
  rw [if_pos fv] at ap
  exact Finset.filter_subset _ _ ap

end Apex

variable {ι : Type} {A : ι → Fin 4 → ℤ}

/-- **The principle of integrality, with a given apex.** The last conclusion is: a simplex that
meets a cell whose closure contains `v` contains `v`. -/
theorem exists_arrangement_at [Fintype ι] {M : ℝ} (hM : 1 ≤ M) (hA : ∀ i k, |(A i k : ℝ)| ≤ M)
    {X : Set (Sp 3)} (kX : IsCompact X) (vX : Convex ℝ X)
    (hX : ∀ x ∈ X, ∀ y, Fc (lin A) (con A) y x → y ∈ X) {v : Sp 3}
    (hv : IsVx (lin A) (con A) v) :
    ∃ T : SimplicialComplex ℝ (Sp 3), T.space = X ∧ T.faces.Finite ∧
      T.faces.ncard ≤ (Fintype.card ι ^ 3 + 1) ^ 4 ∧
      (∀ s ∈ T.faces, Ctrl T (96 * (6 * M ^ 3) ^ 5) s) ∧
      (∀ s ∈ T.faces, ∀ i, (∀ w ∈ s, ff (lin A) (con A) i w ≤ 0) ∨
        ∀ w ∈ s, 0 ≤ ff (lin A) (con A) i w) ∧
      (∀ s ∈ T.faces, ∀ w ∈ s, IsVx (lin A) (con A) w) ∧
      (∀ Y ⊆ X, (∀ x ∈ Y, ∀ y, Fc (lin A) (con A) y x → y ∈ Y) →
        ∃ K : SimplicialComplex ℝ (Sp 3),
          (∀ s, s ∈ K.faces ↔ s ∈ T.faces ∧ convexHull ℝ (s : Set (Sp 3)) ⊆ Y) ∧ K.space = Y) ∧
      ∀ s ∈ T.faces, ∀ x ∈ convexHull ℝ (s : Set (Sp 3)), Fc (lin A) (con A) v x → v ∈ s := by
  have hc := isApex_firstAt (L := lin A) (b := con A) kX hX v
  obtain ⟨fV, cV⟩ := card_vx (A := A)
  have vx : ∀ s ∈ (pullCx (lin A) (con A) X (firstAt (lin A) (con A) v) vX hc).faces, ∀ w ∈ s,
      IsVx (lin A) (con A) w := fun s hs w hw => IsPull.isVx_at kX hX hv hs hw
  obtain ⟨h1, h2⟩ := card_faces_le
    (T := pullCx (lin A) (con A) X (firstAt (lin A) (con A) v) vX hc)
    (V := fV.toFinset) fun s hs w hw => fV.mem_toFinset.2 (vx s hs w hw)
  have M3 : 1 ≤ 6 * M ^ 3 := by have := one_le_pow₀ (n := 3) hM; linarith
  refine ⟨_, pullCx_space kX vX hX hc, h1, h2.trans ?_, fun s hs => ctrl_of_rat hs M3
    fun w hw => (vx s hs w hw).isRat hA, fun s hs i => IsPull.weak_sign hs i, vx,
    fun Y hYX hY => pullCx_union kX vX hX hc hYX hY,
    fun s hs x hx hvx => IsPull.mem_of_fc hs hx hvx⟩
  rw [← ncard_eq_toFinset_card _ fV]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right cV 1) 4

end DetCofPos.Alexander
