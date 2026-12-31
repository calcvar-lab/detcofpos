import DetCofPos.Sel.SurfCx

/-!
# The bricks: finite facts

The bricks are described at the scale `6`: the brick of `x ∈ ℤ³` is the cube of centre `ctr x` and
half side `3`, and `ctr x` has integer coordinates. Two bricks meet if and only if their indices are
adjacent. All the facts of this file are finite, up to translation.
-/

open Set

namespace DetCofPos.Brick

/-- Six times the centre of the brick of `x`. -/
def ctr (x : Lat) : Lat := ![6 * x 0 - 2 * x 1 - 2 * x 2, 6 * x 1 - 3 * x 2, 6 * x 2]

@[simp] theorem ctr_zero (x : Lat) : ctr x 0 = 6 * x 0 - 2 * x 1 - 2 * x 2 := rfl
@[simp] theorem ctr_one (x : Lat) : ctr x 1 = 6 * x 1 - 3 * x 2 := rfl
@[simp] theorem ctr_two (x : Lat) : ctr x 2 = 6 * x 2 := rfl

theorem ctr_add (x y : Lat) (i : Fin 3) : ctr (x + y) i = ctr x i + ctr y i := by
  fin_cases i <;> simp <;> ring

/-- Two bricks meet if and only if their indices are adjacent. -/
theorem adj_iff {x y : Lat} : Adj x y ↔ ∀ i, |ctr x i - ctr y i| ≤ 6 := by
  simp only [Adj, Step, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true,
    abs_le, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ctr_zero, ctr_one, ctr_two]
  omega

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
-- the decidability of these long finite statements is long to find
/-- Adding a brick to a clique makes a new coordinate degenerate. -/
theorem new_aux : ∀ (c : Finset (Fin 8)) (k : Fin 8), c.Nonempty → k ∉ c →
    (∀ i ∈ insert k c, ∀ j ∈ insert k c, Adj (cor i) (cor j)) →
    ∃ i : Fin 3, (∀ a ∈ c, ∀ b ∈ c, ctr (cor a) i - ctr (cor b) i < 6) ∧
      ∃ a ∈ c, ctr (cor k) i - ctr (cor a) i = 6 ∨ ctr (cor a) i - ctr (cor k) i = 6 := by
  decide +kernel

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
-- the decidability of these long finite statements is long to find
/-- At an end of a nondegenerate coordinate, a direction leaves all the bricks of the clique. -/
theorem exit_aux : ∀ (c : Finset (Fin 8)), c.Nonempty →
    (∀ i ∈ c, ∀ j ∈ c, Adj (cor i) (cor j)) →
    ∀ (i : Fin 3) (e : Bool), (∀ a ∈ c, ∀ b ∈ c, ctr (cor a) i - ctr (cor b) i < 6) →
    ∃ d : Fin 3 → Fin 3, ∀ y ∈ c,
      (if e then ∀ a ∈ c, ctr (cor y) i ≤ ctr (cor a) i
        else ∀ a ∈ c, ctr (cor a) i ≤ ctr (cor y) i) ∨
      ∃ j, j ≠ i ∧ ((d j = 1 ∧ ∃ a ∈ c, ctr (cor a) j - ctr (cor y) j = 6) ∨
        (d j = 2 ∧ ∃ a ∈ c, ctr (cor y) j - ctr (cor a) j = 6)) := by
  decide +kernel

end DetCofPos.Brick
