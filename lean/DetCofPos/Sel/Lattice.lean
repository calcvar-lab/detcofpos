import DetCofPos.Sel.GridCocycle

/-!
# Cocycles on the lattice `ℤ³`

Two points of `ℤ³` are adjacent if their difference, up to the sign, has coordinates in `{0, 1}`.
These are the edges of the Kuhn triangulation. A cocycle modulo two on a set of points is a function
of the edges whose sum vanishes on the triangles.

* `lattice_trivial`: every cocycle on `ℤ³` is a coboundary.
* `fill_trivial`: let `N` be a set on which every cocycle is a coboundary, and let `U` be a set of
  points outside `N` such that the neighbours of `U` are in `U ∪ N`. Then every cocycle on the
  complement of `U` is a coboundary. In step (B5) `U` is a component of the complement of `N`.
-/

open Set

namespace DetCofPos

/-- The points of the lattice. -/
abbrev Lat := Fin 3 → ℤ

/-- `y` is obtained from `x` by adding `0` or `1` to each coordinate. -/
def Step (x y : Lat) : Prop := ∀ k, y k = x k ∨ y k = x k + 1

/-- The edges of the Kuhn triangulation, and the pairs `(x, x)`. -/
def Adj (x y : Lat) : Prop := Step x y ∨ Step y x

theorem Adj.symm {x y : Lat} (h : Adj x y) : Adj y x := Or.symm h

theorem Step.refl (x : Lat) : Step x x := fun _ => Or.inl rfl

theorem step_up (x : Lat) (k : Fin 3) : Step x (up x k) := fun i => by
  by_cases h : i = k
  · subst h; right; simp [up]
  · left; simp [up, h]

/-- `c` is a cocycle on `N`. -/
def IsCoc (N : Set Lat) (c : Lat → Lat → ZMod 2) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, Adj x y → Adj y z → Adj x z → c x y + c y z = c x z

/-- `c` is a coboundary on `N`. -/
def IsCob (N : Set Lat) (c : Lat → Lat → ZMod 2) : Prop :=
  ∃ s : Lat → ZMod 2, ∀ x ∈ N, ∀ y ∈ N, Adj x y → s x + s y = c x y

theorem lat_aux1 : ∀ a b : ZMod 2, a + a = b → b = 0 := by decide

theorem lat_aux2 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide

theorem IsCoc.self {N : Set Lat} {c : Lat → Lat → ZMod 2} (h : IsCoc N c) {x : Lat} (hx : x ∈ N) :
    c x x = 0 := by
  have a : Adj x x := Or.inl (Step.refl x)
  exact add_eq_right.1 (h x hx x hx x hx a a a)

theorem IsCoc.symm {N : Set Lat} {c : Lat → Lat → ZMod 2} (h : IsCoc N c) {x y : Lat} (hx : x ∈ N)
    (hy : y ∈ N) (a : Adj x y) : c y x = c x y := by
  have := h x hx y hy x hx a a.symm (Or.inl (Step.refl x))
  rw [h.self hx] at this
  exact lat_aux2 _ _ this

/-- A primitive on `ℤ`. -/
theorem exists_int_primitive (a : ℤ → ZMod 2) :
    ∃ b : ℤ → ZMod 2, b 0 = 0 ∧ ∀ m, b m + b (m + 1) = a m := by
  refine ⟨fun m => Int.inductionOn' (motive := fun _ => ZMod 2) m 0 0 (fun k _ x => x + a k)
    (fun k _ x => x + a (k - 1)), Int.inductionOn'_self .., fun m => ?_⟩
  beta_reduce
  rcases le_or_gt 0 m with h | h
  · rw [Int.inductionOn'_add_one h, ← add_assoc, zmod_two_add_self, zero_add]
  · have e := Int.inductionOn'_sub_one (motive := fun _ => ZMod 2) (b := 0) (zero := 0)
      (succ := fun k _ x => x + a k) (pred := fun k _ x => x + a (k - 1))
      (z := m + 1) (by omega)
    simp only [add_sub_cancel_right] at e
    rw [e, add_right_comm, zmod_two_add_self, zero_add]

/-- A function that does not change in the direction `k`. -/
theorem eq_update_zero {D : Lat → ZMod 2} {k : Fin 3} (h : ∀ x, D x = D (up x k)) (x : Lat) :
    D x = D (Function.update x k 0) := by
  have h1 : ∀ m : ℤ, D (Function.update x k m) = D (Function.update x k (m + 1)) := fun m => by
    have := h (Function.update x k m)
    rwa [up, Function.update_self, Function.update_idem] at this
  have h2 : ∀ m : ℤ, D (Function.update x k m) = D (Function.update x k 0) := fun m => by
    induction m using Int.induction_on with
    | zero => rfl
    | succ m ih => rw [← h1, ih]
    | pred m ih =>
      have := h1 (-(m : ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [this, ih]
  have := h2 (x k)
  rwa [Function.update_eq_self] at this

theorem lat_aux3 : ∀ b b' b₁ b₁' g g' h h' : ZMod 2, b + b₁ = h → b' + b₁' = h' →
    g + h' = h + g' → b + b' + g = b₁ + b₁' + g' := by decide

theorem lat_aux4 : ∀ a d e f g : ZMod 2, f + g = a + (d + e) → f + d + (g + e) = a := by decide

theorem lat_aux5 : ∀ a b b' g h : ZMod 2, b + b' + g = h → a = h → a + (b + b') = g := by decide

/-- **Every cocycle on the lattice is a coboundary.** -/
theorem lattice_trivial {c : Lat → Lat → ZMod 2} (hc : IsCoc univ c) : IsCob univ c := by
  -- the squares
  have sq : ∀ x (i j : Fin 3), c x (up x i) + c (up x i) (up (up x i) j) =
      c x (up x j) + c (up x j) (up (up x i) j) := by
    intro x i j
    by_cases hij : i = j
    · rw [hij]
    have h1 : Step x (up (up x i) j) := fun k => by
      by_cases a : k = j
      · subst a; right; simp [up, Ne.symm hij]
      · by_cases b : k = i
        · subst b; right; simp [up, a]
        · left; simp [up, a, b]
    have h2 : Step (up x j) (up (up x i) j) := fun k => by
      by_cases a : k = j
      · subst a; left; simp [up, Ne.symm hij]
      · by_cases b : k = i
        · subst b; right; simp [up, a]
        · left; simp [up, a, b]
    rw [hc x trivial _ trivial _ trivial (Or.inl (step_up x i)) (Or.inl (step_up _ j)) (Or.inl h1),
      hc x trivial _ trivial _ trivial (Or.inl (step_up x j)) (Or.inl h2) (Or.inl h1)]
  -- the primitives in the three directions
  have prim : ∀ k : Fin 3, ∃ b : Lat → ZMod 2, (∀ x, x k = 0 → b x = 0) ∧
      ∀ x, b x + b (up x k) = c x (up x k) := by
    intro k
    choose β β0 β1 using fun x : Lat => exists_int_primitive fun m =>
      c (Function.update x k m) (up (Function.update x k m) k)
    refine ⟨fun x => β (Function.update x k 0) (x k), fun x hx => by simp only [hx, β0],
      fun x => ?_⟩
    have e : Function.update (up x k) k 0 = Function.update x k 0 := by
      rw [up, Function.update_idem]
    have e1 : up x k k = x k + 1 := by simp [up]
    simp only [e, e1]
    rw [β1, Function.update_idem, Function.update_eq_self]
  choose b b0 b1 using prim
  -- the change of `b k` in another direction
  have key : ∀ (k i : Fin 3), i ≠ k → ∀ x, b k x + b k (up x i) + c x (up x i) =
      c (Function.update x k 0) (up (Function.update x k 0) i) := by
    intro k i hik x
    have h1 := eq_update_zero (D := fun x => b k x + b k (up x i) + c x (up x i)) (k := k)
      (fun x => by
        have e : up (up x i) k = up (up x k) i := by
          funext l; by_cases a : l = k <;> by_cases a' : l = i <;> simp_all [up]
        have q := sq x i k
        have := b1 k (up x i)
        rw [e] at this q
        exact lat_aux3 _ _ _ _ _ _ _ _ (b1 k x) this q) x
    rw [h1, b0 k _ (Function.update_self ..), b0 k _ (by simp [up, Ne.symm hik]), add_zero,
      zero_add]
  set p2 : Lat → Lat := fun x => Function.update x 2 0 with hp2
  set p1 : Lat → Lat := fun x => Function.update x 1 0 with hp1
  have c1 : ∀ x i, i ≠ 2 → p2 (up x i) = up (p2 x) i := fun x i hi => by
    funext l; by_cases a : l = 2 <;> by_cases a' : l = i <;> simp_all [up]
  have c2 : ∀ x i, i ≠ 1 → p1 (up x i) = up (p1 x) i := fun x i hi => by
    funext l; by_cases a : l = 1 <;> by_cases a' : l = i <;> simp_all [up]
  set s : Lat → ZMod 2 := fun x => b 0 (p1 (p2 x)) + (b 1 (p2 x) + b 2 x) with hs
  have edge : ∀ x k, s x + s (up x k) = c x (up x k) := by
    intro x k
    fin_cases k
    · simp only [Fin.zero_eta, hs]
      rw [c1 x 0 (by decide), c2 _ 0 (by decide)]
      have q2 := key 2 0 (by decide) x
      have q1 := key 1 0 (by decide) (p2 x)
      have q0 := b1 0 (p1 (p2 x))
      have q3 := lat_aux5 _ _ _ _ _ q1 q0
      have q4 := lat_aux5 _ _ _ _ _ q2 q3
      rw [← q4]; ring
    · simp only [Fin.mk_one, hs]
      have e : p1 (p2 (up x 1)) = p1 (p2 x) := by
        funext l; fin_cases l <;> simp [hp1, hp2, up]
      rw [e, c1 x 1 (by decide)]
      have q2 := key 2 1 (by decide) x
      have q4 := lat_aux5 _ _ _ _ _ q2 (b1 1 (p2 x))
      rw [← q4]
      have := zmod_two_add_self (b 0 (p1 (p2 x)))
      linear_combination this
    · simp only [Fin.reduceFinMk, hs]
      have e : p2 (up x 2) = p2 x := by
        funext l; fin_cases l <;> simp [hp2, up]
      rw [e, ← b1 2 x]
      have h1 := zmod_two_add_self (b 0 (p1 (p2 x)))
      have h2 := zmod_two_add_self (b 1 (p2 x))
      linear_combination h1 + h2
  -- one coordinate
  have one : ∀ (x : Lat) (k : Fin 3) (m : ℤ), m = x k ∨ m = x k + 1 →
      s x + s (Function.update x k m) = c x (Function.update x k m) := by
    rintro x k m (rfl | rfl)
    · rw [Function.update_eq_self, hc.self trivial, zmod_two_add_self]
    · exact edge x k
  have stp : ∀ x y, Step x y → s x + s y = c x y := by
    intro x y h
    set x1 := Function.update x 0 (y 0) with hx1
    set x2 := Function.update x1 1 (y 1) with hx2
    have e3 : Function.update x2 2 (y 2) = y := by
      funext l; fin_cases l <;> simp [hx1, hx2]
    have t1 := one x 0 (y 0) (h 0)
    have t2 := one x1 1 (y 1) (by simpa [hx1] using h 1)
    have t3 := one x2 2 (y 2) (by simpa [hx1, hx2] using h 2)
    rw [e3] at t3
    have s1 : Step x x1 := fun l => by
      fin_cases l
      · simpa [hx1] using h 0
      · left; simp [hx1]
      · left; simp [hx1]
    have s2 : Step x1 x2 := fun l => by
      fin_cases l
      · left; simp [hx1, hx2]
      · simpa [hx1, hx2] using h 1
      · left; simp [hx1, hx2]
    have s3 : Step x2 y := fun l => by
      fin_cases l
      · left; simp [hx1, hx2]
      · left; simp [hx1, hx2]
      · simpa [hx1, hx2] using h 2
    have s12 : Step x x2 := fun l => by
      fin_cases l
      · simpa [hx1, hx2] using h 0
      · simpa [hx1, hx2] using h 1
      · left; simp [hx1, hx2]
    rw [← hc x trivial x2 trivial y trivial (Or.inl s12) (Or.inl s3) (Or.inl h),
      ← hc x trivial x1 trivial x2 trivial (Or.inl s1) (Or.inl s2) (Or.inl s12), ← t1, ← t2, ← t3]
    have h1 := zmod_two_add_self (s x1)
    have h2 := zmod_two_add_self (s x2)
    linear_combination -h1 - h2
  refine ⟨s, fun x _ y _ a => ?_⟩
  rcases a with a | a
  · exact stp x y a
  · rw [add_comm, stp y x a, hc.symm trivial trivial (Or.inl a)]

/-- **Filling the holes.** -/
theorem fill_trivial {N U : Set Lat} (hN : ∀ c, IsCoc N c → IsCob N c)
    (hUN : ∀ x ∈ U, x ∉ N) (hU : ∀ x ∈ U, ∀ y, Adj x y → y ∈ U ∪ N) {c : Lat → Lat → ZMod 2}
    (hc : IsCoc Uᶜ c) : IsCob Uᶜ c := by
  classical
  have hNU : N ⊆ Uᶜ := fun x hx h => hUN x h hx
  obtain ⟨s, hs⟩ := hN c fun x hx y hy z hz => hc x (hNU hx) y (hNU hy) z (hNU hz)
  -- after a change of gauge the cocycle vanishes on `N`, and it is extended by zero
  set t : Lat → ZMod 2 := fun x => if x ∈ N then s x else 0 with ht
  set c' : Lat → Lat → ZMod 2 := fun x y =>
    if x ∈ U ∨ y ∈ U then 0 else c x y + (t x + t y) with hc'
  have hz : ∀ x ∈ U ∪ N, ∀ y ∈ U ∪ N, Adj x y → c' x y = 0 := by
    intro x hx y hy a
    by_cases h : x ∈ U ∨ y ∈ U
    · simp only [hc', if_pos h]
    · have h1 := hx.resolve_left fun h' => h (Or.inl h')
      have h2 := hy.resolve_left fun h' => h (Or.inr h')
      simp only [hc', if_neg h, ht, if_pos h1, if_pos h2]
      rw [hs x h1 y h2 a, zmod_two_add_self]
  obtain ⟨r, hr⟩ := lattice_trivial (c := c') fun x _ y _ z _ a1 a2 a3 => by
    by_cases h : x ∈ U ∨ y ∈ U ∨ z ∈ U
    · have h3 : x ∈ U ∪ N ∧ y ∈ U ∪ N ∧ z ∈ U ∪ N := by
        rcases h with h | h | h
        · exact ⟨Or.inl h, hU x h y a1, hU x h z a3⟩
        · exact ⟨hU y h x a1.symm, Or.inl h, hU y h z a2⟩
        · exact ⟨hU z h x a3.symm, hU z h y a2.symm, Or.inl h⟩
      rw [hz x h3.1 y h3.2.1 a1, hz y h3.2.1 z h3.2.2 a2, hz x h3.1 z h3.2.2 a3, add_zero]
    · push Not at h
      simp only [hc', h.1, h.2.1, h.2.2, or_self, if_false]
      rw [← hc x h.1 y h.2.1 z h.2.2 a1 a2 a3]
      generalize c x y = a, c y z = b, t x = d, t y = e, t z = f
      revert a b d e f; decide
  refine ⟨fun x => r x + t x, fun x hx y hy a => ?_⟩
  have h := hr x trivial y trivial a
  have hxy : ¬ (x ∈ U ∨ y ∈ U) := fun h => h.elim hx hy
  simp only [hc', if_neg hxy] at h
  exact lat_aux4 _ _ _ _ _ h

end DetCofPos
