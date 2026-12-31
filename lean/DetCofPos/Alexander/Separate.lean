import DetCofPos.Alexander.Lift
import DetCofPos.Alexander.Staged

/-!
# The events are separated

Step 5 of Section 4 of [Alex]. After Step 4, the surface is vertical above and below the height `s`,
and it contains several horizontal regions `Q i` at this height. They are disjoint. A vertical
displacement moves them to different heights. The surface obtained has one event for each region.

The proof is not the one of the note. The note cuts each region by strips, in order to get discs
that meet the curves in at most two arcs, and it adds columns to the ball, with Proposition 2.6 for
each column. Here, the number of arcs is not in the definition of an event (`IsEventAt`), so no
strip is needed. The columns are replaced by one homeomorphism (`lft`), and Proposition 2.6 is not
used.

* `IsSplit`: the assumptions on the curves `Γ` below `s`, the curves `Γ'` above `s`, and `Q i`.
* `mid`: the curves after the first `j` events. `IsSplit.mid_succ`: the relation of Definition 3.1.
* `IsFloor`: the assumptions on the surface. `IsFloor.level`, `IsFloor.event`: the levels and the
  events of the new surface.

The assumptions are not proved here for the surface of Step 4.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {Γ Γ' : Set (Sp 2)} {r : ℕ} {Q : ℕ → Set (Sp 2)}

/-- The closure at a point of an open set `U` depends only on the part in `U`. -/
theorem mem_closure_congr {E : Type*} [TopologicalSpace E] {A B U : Set E} {p : E} (hU : IsOpen U)
    (hp : p ∈ U) (h : ∀ x ∈ U, x ∈ A ↔ x ∈ B) : p ∈ closure A ↔ p ∈ closure B := by
  have : ∀ {A B : Set E}, (∀ x ∈ U, x ∈ A → x ∈ B) → p ∈ closure A → p ∈ closure B := by
    intro A B h k
    rw [_root_.mem_closure_iff] at k ⊢
    intro V hV hpV
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := k (V ∩ U) (hV.inter hU) ⟨hpV, hp⟩
    exact ⟨x, h1, h x h2 h3⟩
  exact ⟨this fun x hx => (h x hx).1, this fun x hx => (h x hx).2⟩

/-- The curves `Γ` and `Γ'` differ only on the disjoint regions `Q i`, for `i < r`. On each of them,
`Γ'` is given by the relation of Definition 3.1. -/
structure IsSplit (Γ Γ' : Set (Sp 2)) (r : ℕ) (Q : ℕ → Set (Sp 2)) : Prop where
  closed : IsClosed Γ
  closed' : IsClosed Γ'
  plate : ∀ i < r, IsPlate (Q i)
  disj : ∀ i < r, ∀ j < r, i ≠ j → Disjoint (Q i) (Q j)
  int : ∀ i < r, Disjoint (interior (Q i)) (Γ ∪ Γ')
  off : ∀ p, (∀ i < r, p ∉ Q i) → (p ∈ Γ ↔ p ∈ Γ')
  on : ∀ i < r, ∀ p ∈ Q i,
    (p ∈ Γ' ↔ p ∈ closure ((Γ \ frontier (Q i)) ∪ (frontier (Q i) \ Γ)))

/-- The curves after the first `j` events. -/
def mid (Γ Γ' : Set (Sp 2)) (Q : ℕ → Set (Sp 2)) (j : ℕ) : Set (Sp 2) :=
  {p | (p ∈ Γ ∧ ∀ i < j, p ∉ Q i) ∨ (p ∈ Γ' ∧ ∃ i < j, p ∈ Q i)}

theorem mid_zero : mid Γ Γ' Q 0 = Γ := by ext p; simp [mid]

theorem mid_off {j : ℕ} {p : Sp 2} (h : ∀ i < j, p ∉ Q i) : p ∈ mid Γ Γ' Q j ↔ p ∈ Γ := by
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, i, hi, h1⟩)
    exacts [h1, absurd h1 (h i hi)]
  · exact fun h1 => Or.inl ⟨h1, h⟩

theorem mid_on {i j : ℕ} {p : Sp 2} (hi : i < j) (h : p ∈ Q i) : p ∈ mid Γ Γ' Q j ↔ p ∈ Γ' := by
  constructor
  · rintro (⟨-, h1⟩ | ⟨h1, -⟩)
    exacts [absurd h (h1 i hi), h1]
  · exact fun h1 => Or.inr ⟨h1, i, hi, h⟩

namespace IsSplit

variable (h : IsSplit Γ Γ' r Q)
include h

theorem mid_last : mid Γ Γ' Q r = Γ' := by
  ext p
  by_cases k : ∃ i < r, p ∈ Q i
  · obtain ⟨i, hi, k⟩ := k
    exact mid_on hi k
  · push Not at k
    exact (mid_off k).trans (h.off p k)

/-- The other regions are not near `Q i`. -/
theorem isOpen_others {j : ℕ} (hj : j ≤ r) (p : ℕ → Prop) :
    IsOpen {x | ∀ i < j, p i → x ∉ Q i} := by
  have : {x | ∀ i < j, p i → x ∉ Q i} = ⋂ i ∈ Finset.range j, {x | p i → x ∉ Q i} := by
    ext x; simp
  rw [this]
  refine isOpen_biInter_finset fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  by_cases k : p i
  · simp only [k, true_imp_iff]
    exact (h.plate i (by omega)).isCompact.isClosed.isOpen_compl
  · simp only [k, false_imp_iff]; exact isOpen_univ

theorem unique {i j : ℕ} (hi : i < r) (hj : j < r) {p : Sp 2} (h1 : p ∈ Q i) (h2 : p ∈ Q j) :
    i = j := by
  by_contra k
  exact disjoint_left.1 (h.disj i hi j hj k) h1 h2

theorem isClosed_mid {j : ℕ} (hj : j ≤ r) : IsClosed (mid Γ Γ' Q j) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  by_cases k : ∃ i < j, p ∈ Q i
  · obtain ⟨i, hi, k⟩ := k
    rw [mid_on hi k, ← h.closed'.closure_eq]
    refine (mem_closure_congr (h.isOpen_others le_rfl fun m => m ≠ i) (fun m hm hmi hpm =>
      hmi (h.unique hm (by omega) hpm k)) fun x hx => ?_).1 hp
    by_cases hxi : x ∈ Q i
    · exact mid_on hi hxi
    · have hx' : ∀ m < r, x ∉ Q m := fun m hm hxm => by
        by_cases e : m = i
        · exact hxi (e ▸ hxm)
        · exact hx m hm e hxm
      exact (mid_off fun m hm => hx' m (by omega)).trans (h.off x hx')
  · push Not at k
    rw [mid_off k, ← h.closed.closure_eq]
    exact (mem_closure_congr (h.isOpen_others hj fun _ => True) (fun m hm _ => k m hm)
      fun x hx => mid_off fun m hm => hx m hm trivial).1 hp

/-- **The relation between two consecutive levels.** -/
theorem mid_succ {j : ℕ} (hj : j < r) : mid Γ Γ' Q (j + 1) =
    closure ((mid Γ Γ' Q j \ frontier (Q j)) ∪ (frontier (Q j) \ mid Γ Γ' Q j)) := by
  have cQ := (h.plate j hj).isCompact.isClosed
  ext p
  by_cases k : p ∈ Q j
  · rw [mid_on (Nat.lt_succ_self j) k, h.on j hj p k]
    refine mem_closure_congr (h.isOpen_others le_rfl fun m => m ≠ j) (fun m hm hmj hpm =>
      hmj (h.unique hm hj hpm k)) fun x hx => ?_
    have := mid_off (Γ := Γ) (Γ' := Γ') (p := x) fun i (hi : i < j) => hx i (by omega) hi.ne
    simp only [mem_union, mem_sdiff, this]
  · have e : p ∈ mid Γ Γ' Q (j + 1) ↔ p ∈ mid Γ Γ' Q j := by
      by_cases k' : ∃ i < j, p ∈ Q i
      · obtain ⟨i, hi, k'⟩ := k'
        rw [mid_on hi k', mid_on (by omega : i < j + 1) k']
      · push Not at k'
        rw [mid_off k', mid_off fun i hi => ?_]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
        exacts [k' i h', k]
    rw [e]
    nth_rewrite 1 [← (h.isClosed_mid hj.le).closure_eq]
    refine mem_closure_congr cQ.isOpen_compl k fun x hx => ?_
    have : x ∉ frontier (Q j) := fun k' => hx (cQ.frontier_subset k')
    simp [this]

end IsSplit

/-! ### The surface -/

/-- Between the heights `α` and `β`, the surface `X` is made of the vertical walls over `Γ` below
`s`, of the regions `Q i` at the height `s`, and of the vertical walls over `Γ'` above `s`. The
region `Q i` will be moved to the height `t i`. -/
structure IsFloor (Γ Γ' : Set (Sp 2)) (r : ℕ) (Q : ℕ → Set (Sp 2)) (X : Set (Sp 3)) (α s β : ℝ)
    (t : ℕ → ℝ) : Prop where
  split : IsSplit Γ Γ' r Q
  surface : ∀ x : Sp 3, α ≤ x 2 → x 2 ≤ β →
    (x ∈ X ↔ (hor x ∈ Γ ∧ x 2 ≤ s) ∨ (∃ i < r, hor x ∈ Q i ∧ x 2 = s) ∨ (hor x ∈ Γ' ∧ s ≤ x 2))
  low : α < s
  up : ∀ i < r, s ≤ t i
  room : ∀ i < r, t i - s ≤ s - α
  room' : ∀ i < r, 2 * (t i - s) ≤ β - s
  mono : ∀ i < r, ∀ j < r, i < j → t i < t j

namespace IsFloor

variable {X : Set (Sp 3)} {α s β : ℝ} {t : ℕ → ℝ} {e : Sp 2 → ℝ}
  (h : IsFloor Γ Γ' r Q X α s β t) (he : ∀ i < r, ∀ p ∈ Q i, e p = t i - s)
include h he

/-- The new surface on a vertical line. -/
theorem mem_iff {y : Sp 3} (h1 : α ≤ y 2) (h2 : y 2 ≤ β) : y ∈ lft e α β '' X ↔
    (∃ i < r, hor y ∈ Q i ∧ ((hor y ∈ Γ ∧ y 2 ≤ t i) ∨ y 2 = t i ∨ (hor y ∈ Γ' ∧ t i ≤ y 2))) ∨
      ((∀ i < r, hor y ∉ Q i) ∧ hor y ∈ Γ) := by
  obtain ⟨z, z1, z2, z3⟩ := exists_lh (e (hor y)) le_rfl le_rfl h1 h2
  have key : y ∈ lft e α β '' X ↔ (hor y ∈ Γ ∧ z ≤ s) ∨ (∃ i < r, hor y ∈ Q i ∧ z = s) ∨
      (hor y ∈ Γ' ∧ s ≤ z) := by
    have := h.surface (emb (pt (hor y) z)) z1 z2
    rw [hor_emb] at this
    refine Iff.trans ?_ this
    rw [mem_lft_iff]
    constructor
    · rintro ⟨w, hw, hX⟩
      rwa [(lh_strictMono _ _ _).injective (hw.trans z3.symm)] at hX
    · exact fun hX => ⟨z, z3, hX⟩
  rw [key]
  by_cases k : ∃ i < r, hor y ∈ Q i
  · obtain ⟨i, hi, k⟩ := k
    have es : lh α β (e (hor y)) s = t i := by
      have a1 := h.up i hi
      have a2 := h.room i hi
      have a3 := h.room' i hi
      rw [he i hi _ k, lh_mid (by linarith) a2 (by linarith)]; ring
    have m := lh_strictMono α β (e (hor y))
    have m1 : z ≤ s ↔ y 2 ≤ t i := by rw [← z3, ← es]; exact m.le_iff_le.symm
    have m2 : s ≤ z ↔ t i ≤ y 2 := by rw [← z3, ← es]; exact m.le_iff_le.symm
    have m3 : z = s ↔ y 2 = t i := by rw [← z3, ← es]; exact m.injective.eq_iff.symm
    rw [m1, m2, m3]
    constructor
    · rintro (a | ⟨-, -, -, a⟩ | a)
      exacts [Or.inl ⟨i, hi, k, Or.inl a⟩, Or.inl ⟨i, hi, k, Or.inr (Or.inl a)⟩,
        Or.inl ⟨i, hi, k, Or.inr (Or.inr a)⟩]
    · rintro (⟨j, hj, k', a⟩ | ⟨a, -⟩)
      · obtain rfl := h.split.unique hi hj k k'
        rcases a with a | a | a
        exacts [Or.inl a, Or.inr (Or.inl ⟨i, hi, k, a⟩), Or.inr (Or.inr a)]
      · exact absurd k (a i hi)
  · push Not at k
    have o := h.split.off _ k
    constructor
    · rintro (⟨a, -⟩ | ⟨i, hi, a, -⟩ | ⟨a, -⟩)
      exacts [Or.inr ⟨k, a⟩, absurd a (k i hi), Or.inr ⟨k, o.2 a⟩]
    · rintro (⟨i, hi, a, -⟩ | ⟨-, a⟩)
      · exact absurd a (k i hi)
      · rcases le_total z s with b | b
        exacts [Or.inl ⟨a, b⟩, Or.inr (Or.inr ⟨o.1 a, b⟩)]

/-- **The levels of the new surface.** -/
theorem level {j : ℕ} (hj : j ≤ r) {y : Sp 3} (h1 : α ≤ y 2) (h2 : y 2 ≤ β)
    (h3 : ∀ i < j, t i < y 2) (h4 : ∀ i < r, j ≤ i → y 2 < t i) :
    y ∈ lft e α β '' X ↔ hor y ∈ mid Γ Γ' Q j := by
  rw [h.mem_iff he h1 h2]
  by_cases k : ∃ i < r, hor y ∈ Q i
  · obtain ⟨i, hi, k⟩ := k
    have : (∃ i < r, hor y ∈ Q i ∧ ((hor y ∈ Γ ∧ y 2 ≤ t i) ∨ y 2 = t i ∨
        (hor y ∈ Γ' ∧ t i ≤ y 2))) ∨ ((∀ i < r, hor y ∉ Q i) ∧ hor y ∈ Γ) ↔
        ((hor y ∈ Γ ∧ y 2 ≤ t i) ∨ y 2 = t i ∨ (hor y ∈ Γ' ∧ t i ≤ y 2)) := by
      constructor
      · rintro (⟨j, hj, k', a⟩ | ⟨a, -⟩)
        · obtain rfl := h.split.unique hi hj k k'; exact a
        · exact absurd k (a i hi)
      · exact fun a => Or.inl ⟨i, hi, k, a⟩
    rw [this]
    by_cases hij : i < j
    · have a := h3 i hij
      rw [mid_on hij k]
      constructor
      · rintro (b | b | b)
        exacts [absurd b.2 (not_le.2 a), absurd b a.ne', b.1]
      · exact fun b => Or.inr (Or.inr ⟨b, a.le⟩)
    · have a := h4 i hi (not_lt.1 hij)
      rw [mid_off fun m hm k' => by
        have := h.split.unique hi (by omega) k k'; omega]
      constructor
      · rintro (b | b | b)
        exacts [b.1, absurd b a.ne, absurd b.2 (not_le.2 a)]
      · exact fun b => Or.inl ⟨b, a.le⟩
  · push Not at k
    rw [mid_off fun m hm => k m (by omega)]
    constructor
    · rintro (⟨i, hi, a, -⟩ | ⟨-, a⟩)
      exacts [absurd a (k i hi), a]
    · exact fun a => Or.inr ⟨k, a⟩

/-- **The events of the new surface.** The region `Q j` is at the height `t j`. -/
theorem event {j : ℕ} (hj : j < r) {α' β' : ℝ} (h1 : α ≤ α') (h2 : β' ≤ β) (h3 : α' < t j)
    (h4 : t j < β') (h5 : ∀ i < j, t i < α') (h6 : ∀ i < r, j < i → β' < t i) :
    IsEventAt (mid Γ Γ' Q j) (mid Γ Γ' Q (j + 1)) (lft e α β '' X) α' β' (t j) (Q j) := by
  have Hi := h.split.int j hj
  refine ⟨⟨h3, h4⟩, h.split.plate j hj, ?_, ?_, h.split.mid_succ hj⟩
  · ext y
    have low : α' ≤ y 2 → y 2 < t j → (y ∈ lft e α β '' X ↔ hor y ∈ mid Γ Γ' Q j) := fun a b =>
      h.level he hj.le (by linarith) (by linarith) (fun i hi => (h5 i hi).trans_le a)
        fun i hi hij => by
          rcases hij.eq_or_lt with rfl | hij
          exacts [b, by linarith [h6 i hi hij]]
    have high : t j < y 2 → y 2 ≤ β' → (y ∈ lft e α β '' X ↔ hor y ∈ mid Γ Γ' Q (j + 1)) :=
      fun a b => h.level he hj (by linarith) (by linarith) (fun i hi => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          exacts [by linarith [h5 i hi], a]) fun i hi hij => b.trans_lt (h6 i hi hij)
    have same : hor y ∉ Q j → (hor y ∈ mid Γ Γ' Q (j + 1) ↔ hor y ∈ mid Γ Γ' Q j) := fun k => by
      by_cases k' : ∃ i < j, hor y ∈ Q i
      · obtain ⟨i, hi, k'⟩ := k'
        rw [mid_on hi k', mid_on (by omega : i < j + 1) k']
      · push Not at k'
        rw [mid_off k', mid_off fun i hi => ?_]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
        exacts [k' i h', k]
    constructor
    · rintro ⟨hy, a, b⟩
      rcases lt_trichotomy (y 2) (t j) with c | c | c
      · exact Or.inl (Or.inl ⟨(low a c).1 hy, a, c.le⟩)
      · by_cases k : hor y ∈ Q j
        · exact Or.inl (Or.inr ⟨k, c⟩)
        · refine Or.inl (Or.inl ⟨?_, a, c.le⟩)
          rcases (h.mem_iff he (by linarith) (by linarith)).1 hy with ⟨i, hi, k', d⟩ | ⟨k', d⟩
          · rcases lt_trichotomy i j with hij | rfl | hij
            · have := h5 i hij
              rw [mid_on hij k']
              rcases d with d | d | d
              exacts [by linarith [d.2], by linarith, d.1]
            · exact absurd k' k
            · have := h6 i hi hij
              rw [mid_off fun m hm k'' => by
                have := h.split.unique hi (by omega) k' k''; omega]
              rcases d with d | d | d
              exacts [d.1, by linarith, by linarith [d.2]]
          · exact (mid_off fun m hm => k' m (by omega)).2 d
      · exact Or.inr ⟨(high c b).1 hy, c.le, b⟩
    · have at_s : y 2 = t j → (hor y ∈ Q j ∨ hor y ∈ mid Γ Γ' Q j) →
          y ∈ lft e α β '' X := fun c d => by
        by_cases k : hor y ∈ Q j
        · exact (h.mem_iff he (by linarith) (by linarith)).2 (Or.inl ⟨j, hj, k, Or.inr (Or.inl c)⟩)
        · have d := d.resolve_left k
          rw [h.mem_iff he (by linarith) (by linarith)]
          by_cases k' : ∃ i < r, hor y ∈ Q i
          · obtain ⟨i, hi, k'⟩ := k'
            refine Or.inl ⟨i, hi, k', ?_⟩
            rcases lt_trichotomy i j with hij | rfl | hij
            · exact Or.inr (Or.inr ⟨(mid_on hij k').1 d, by linarith [h5 i hij]⟩)
            · exact absurd k' k
            · refine Or.inl ⟨(mid_off fun m hm k'' => ?_).1 d, by linarith [h6 i hi hij]⟩
              have := h.split.unique hi (by omega) k' k''; omega
          · push Not at k'
            exact Or.inr ⟨k', (mid_off fun m hm => k' m (by omega)).1 d⟩
      rintro ((⟨a, b, c⟩ | ⟨a, b⟩) | ⟨a, b, c⟩)
      · refine ⟨?_, b, by linarith⟩
        rcases c.eq_or_lt with c | c
        exacts [at_s c (Or.inr a), (low b c).2 a]
      · have b : y 2 = t j := b
        exact ⟨at_s b (Or.inl a), by linarith, by linarith⟩
      · refine ⟨?_, by linarith, c⟩
        rcases b.eq_or_lt with b | b
        · refine at_s b.symm ?_
          by_cases k : hor y ∈ Q j
          exacts [Or.inl k, Or.inr ((same k).1 a)]
        · exact (high b c).2 a
  · rw [disjoint_left] at Hi ⊢
    rintro x hx (h' | h') <;> rcases h' with h' | h'
    exacts [Hi hx (Or.inl h'.1), Hi hx (Or.inr h'.1), Hi hx (Or.inl h'.1), Hi hx (Or.inr h'.1)]

end IsFloor

end DetCofPos.Alexander
