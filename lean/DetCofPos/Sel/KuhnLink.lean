import DetCofPos.Sel.EulerLevel

/-!
# The cliques of the lattice, and the link of an edge

The simplices of the Kuhn triangulation of `ℤ³` are the finite sets of pairwise adjacent points:
`Clq`. The common neighbours of two adjacent points form a cycle of length four or six, in the
following sense (`exists_ring`): they are the terms of a sequence of period `12`, two of them are
adjacent if and only if they are consecutive, and the terms `i` and `i + 2` are different.

This is a part of step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

namespace DetCofPos

instance (x y : Lat) : Decidable (Step x y) := by unfold Step; infer_instance

instance (x y : Lat) : Decidable (Adj x y) := by unfold Adj; infer_instance

theorem Adj.refl' (x : Lat) : Adj x x := Or.inl (Step.refl x)

/-- A set of pairwise adjacent points. -/
def Clq (s : Finset Lat) : Prop := ∀ x ∈ s, ∀ y ∈ s, Adj x y

instance (s : Finset Lat) : Decidable (Clq s) := by unfold Clq; infer_instance

theorem Clq.mono {s t : Finset Lat} (h : Clq t) (hst : s ⊆ t) : Clq s :=
  fun x hx y hy => h x (hst hx) y (hst hy)

theorem step_translate (a x y : Lat) : Step (a + x) (a + y) ↔ Step x y := by
  refine forall_congr' fun k => ?_
  simp only [Pi.add_apply]
  omega

theorem adj_translate (a x y : Lat) : Adj (a + x) (a + y) ↔ Adj x y :=
  or_congr (step_translate a x y) (step_translate a y x)

theorem step_iff_cor {x y : Lat} : Step x y ↔ ∃ i, y = x + cor i := by
  constructor
  · intro h
    have key : ∀ b : Fin 3 → Bool, ∃ i, ∀ k, cor i k = if b k then 1 else 0 := by decide
    obtain ⟨i, hi⟩ := key fun k => decide (y k = x k + 1)
    refine ⟨i, funext fun k => ?_⟩
    rw [Pi.add_apply, hi k]
    rcases h k with e | e <;> simp [e]
  · rintro ⟨i, rfl⟩ k
    have : ∀ (i : Fin 8) k, cor i k = 0 ∨ cor i k = 1 := by decide
    rcases this i k with e | e <;> simp [e]

/-- The common neighbours of `0` and of the corner `eT i`, in cyclic order. -/
def ringT : Fin 7 → Fin 12 → Lat := ![
  ![![0, -1, -1], ![0, -1, 0], ![1, 0, 1], ![1, 1, 1],
    ![1, 1, 0], ![0, 0, -1], ![0, -1, -1], ![0, -1, 0],
    ![1, 0, 1], ![1, 1, 1], ![1, 1, 0], ![0, 0, -1]],
  ![![-1, 0, -1], ![-1, 0, 0], ![0, 1, 1], ![1, 1, 1],
    ![1, 1, 0], ![0, 0, -1], ![-1, 0, -1], ![-1, 0, 0],
    ![0, 1, 1], ![1, 1, 1], ![1, 1, 0], ![0, 0, -1]],
  ![![0, 0, -1], ![0, 1, 0], ![1, 1, 1], ![1, 0, 0],
    ![0, 0, -1], ![0, 1, 0], ![1, 1, 1], ![1, 0, 0],
    ![0, 0, -1], ![0, 1, 0], ![1, 1, 1], ![1, 0, 0]],
  ![![-1, -1, 0], ![-1, 0, 0], ![0, 1, 1], ![1, 1, 1],
    ![1, 0, 1], ![0, -1, 0], ![-1, -1, 0], ![-1, 0, 0],
    ![0, 1, 1], ![1, 1, 1], ![1, 0, 1], ![0, -1, 0]],
  ![![0, -1, 0], ![0, 0, 1], ![1, 1, 1], ![1, 0, 0],
    ![0, -1, 0], ![0, 0, 1], ![1, 1, 1], ![1, 0, 0],
    ![0, -1, 0], ![0, 0, 1], ![1, 1, 1], ![1, 0, 0]],
  ![![-1, 0, 0], ![0, 0, 1], ![1, 1, 1], ![0, 1, 0],
    ![-1, 0, 0], ![0, 0, 1], ![1, 1, 1], ![0, 1, 0],
    ![-1, 0, 0], ![0, 0, 1], ![1, 1, 1], ![0, 1, 0]],
  ![![0, 0, 1], ![0, 1, 1], ![0, 1, 0], ![1, 1, 0],
    ![1, 0, 0], ![1, 0, 1], ![0, 0, 1], ![0, 1, 1],
    ![0, 1, 0], ![1, 1, 0], ![1, 0, 0], ![1, 0, 1]]]

/-- The points with coordinates in `{-1, 0, 1}`. -/
def tri3 (c : Fin 3 → Fin 3) : Lat := fun k => (c k : ℤ) - 1

theorem adj_zero_tri3 {w : Lat} (h : Adj w 0) : ∃ c, w = tri3 c := by
  have hk : ∀ k, w k = -1 ∨ w k = 0 ∨ w k = 1 := fun k => by
    rcases h with h | h
    · rcases h k with e | e <;> simp only [Pi.zero_apply] at e <;> omega
    · rcases h k with e | e <;> simp only [Pi.zero_apply] at e <;> omega
  have hk' : ∀ k, ∃ c : Fin 3, w k = (c : ℤ) - 1 := fun k => by
    rcases hk k with e | e | e
    · exact ⟨0, by simp [e]⟩
    · exact ⟨1, by simp [e]⟩
    · exact ⟨2, by simp [e]⟩
  choose c hc using hk'
  exact ⟨c, funext hc⟩

theorem ring_mem : ∀ (i : Fin 7) (c : Fin 3 → Fin 3),
    (tri3 c ≠ 0 ∧ tri3 c ≠ cor (eT i) ∧ Adj (tri3 c) 0 ∧ Adj (tri3 c) (cor (eT i))) →
      ∃ j, tri3 c = ringT i j := by decide +kernel

theorem ring_mem' : ∀ (i : Fin 7) (j : Fin 12),
    ringT i j ≠ 0 ∧ ringT i j ≠ cor (eT i) ∧ Adj (ringT i j) 0 ∧ Adj (ringT i j) (cor (eT i)) := by
  decide +kernel

theorem ring_adj : ∀ (i : Fin 7) (j k : Fin 12),
    (ringT i j ≠ ringT i k ∧ Adj (ringT i j) (ringT i k)) ↔
      (ringT i k = ringT i (j + 1) ∨ ringT i j = ringT i (k + 1)) := by decide +kernel

theorem ring_two : ∀ (i : Fin 7) (j : Fin 12), ringT i j ≠ ringT i (j + 2) := by decide +kernel

theorem ring_succ : ∀ (i : Fin 7) (j k : Fin 12), ringT i (j + 1) = ringT i (k + 1) →
    ringT i j = ringT i k := by decide +kernel

theorem fin12_aux : ∀ j : Fin 12, j - 1 + 2 = j + 1 := by decide

theorem cor_ne_zero : ∀ i : Fin 8, i ≠ 0 → ∃ j, i = eT j := by decide

theorem cor_zero : cor 0 = 0 := by decide

/-- **The link of an edge.** -/
theorem exists_ring {x y : Lat} (hxy : x ≠ y) (h : Adj x y) : ∃ z : Fin 12 → Lat,
    (∀ w, (w ≠ x ∧ w ≠ y ∧ Adj w x ∧ Adj w y) ↔ ∃ j, w = z j) ∧
    (∀ j k, (z j ≠ z k ∧ Adj (z j) (z k)) ↔ (z k = z (j + 1) ∨ z j = z (k + 1))) ∧
    (∀ j, z j ≠ z (j + 2)) ∧ ∀ j k, z (j + 1) = z (k + 1) → z j = z k := by
  wlog hs : Step x y generalizing x y with H
  · obtain ⟨z, h1, h2, h3, h4⟩ := H hxy.symm h.symm (h.resolve_left hs)
    refine ⟨z, fun w => ?_, h2, h3, h4⟩
    rw [← h1]; tauto
  obtain ⟨i, rfl⟩ := step_iff_cor.1 hs
  obtain ⟨j, rfl⟩ := cor_ne_zero i fun h0 => hxy (by rw [h0, cor_zero, add_zero])
  have inj : ∀ a b : Lat, x + a = x + b ↔ a = b := fun a b => add_right_inj x
  have hx0 : ∀ a : Lat, x + a = x ↔ a = 0 := fun a => add_eq_left
  have adj0 : ∀ a : Lat, Adj (x + a) x ↔ Adj a 0 := fun a => by
    rw [← adj_translate x a 0, add_zero]
  refine ⟨fun k => x + ringT j k, fun w => ?_, fun k l => ?_, fun k => ?_,
    fun k l => ?_⟩
  · obtain ⟨w, rfl⟩ : ∃ v, w = x + v := ⟨w - x, by abel⟩
    simp only [ne_eq, inj, hx0, adj0, adj_translate]
    constructor
    · rintro ⟨a, b, c, d⟩
      obtain ⟨e, rfl⟩ := adj_zero_tri3 c
      exact ring_mem j e ⟨a, b, c, d⟩
    · rintro ⟨k, rfl⟩
      exact ring_mem' j k
  · simp only [ne_eq, inj, adj_translate]
    exact ring_adj j k l
  · simp only [ne_eq, inj]
    exact ring_two j k
  · simp only [inj]
    exact ring_succ j k l

/-- **The two tetrahedra of a triangle**: three pairwise adjacent points have exactly two common
neighbours. -/
theorem exists_two {x y z : Lat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h1 : Adj x y)
    (h2 : Adj x z) (h3 : Adj y z) : ∃ a b, a ≠ b ∧
      ∀ w, (w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ Adj w x ∧ Adj w y ∧ Adj w z) ↔ w = a ∨ w = b := by
  obtain ⟨r, r1, r2, r3, r4⟩ := exists_ring hxy h1
  obtain ⟨j, rfl⟩ := (r1 z).1 ⟨hxz.symm, hyz.symm, h2.symm, h3.symm⟩
  have e : j - 1 + 1 = j := sub_add_cancel j 1
  refine ⟨r (j - 1), r (j + 1), ?_, fun w => ?_⟩
  · have := r3 (j - 1)
    rwa [fin12_aux] at this
  · constructor
    · rintro ⟨a, b, c, d, f, g⟩
      obtain ⟨k, rfl⟩ := (r1 w).1 ⟨a, b, d, f⟩
      rcases (r2 j k).1 ⟨c.symm, g.symm⟩ with h | h
      · exact Or.inr h
      · left
        exact r4 _ _ (by rw [e, h])
    · rintro (rfl | rfl)
      · obtain ⟨a, b, c, d⟩ := (r1 _).2 ⟨j - 1, rfl⟩
        obtain ⟨f, g⟩ := (r2 (j - 1) j).2 (Or.inl (by rw [e]))
        exact ⟨a, b, f, c, d, g⟩
      · obtain ⟨a, b, c, d⟩ := (r1 _).2 ⟨j + 1, rfl⟩
        obtain ⟨f, g⟩ := (r2 j (j + 1)).2 (Or.inl rfl)
        exact ⟨a, b, f.symm, c, d, g.symm⟩

end DetCofPos
