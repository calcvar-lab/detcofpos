import DetCofPos.Sel.Frame

/-!
# Patterns on the boundary of a face or of a cube, and their filling

A `Pattern` is a finite family of disjoint sets `Γ c` on the boundary `Lay I m 0` of a face or of a
cube. The filling `P c` of `Γ c` is made of the points above `Γ c` at depth at most `d c`, and of
the points at depth `d c` above `H c`. Here `H c` is the complement of the region `U c` of the first
corner in the complement of `Γ c`.

* `Pattern.exists_depth`: the depths can be chosen, at most `2 * card ι`, such that a pattern that
  meets `H c` is filled before `Γ c`.
* `Pattern.nonadj`: two different fillings are not adjacent.
* `Pattern.linked`: two adjacent points of a filling are joined in it, in the box that they span.
* `Pattern.exists_label`: a label of the complement of the pattern in the boundary extends to the
  complement of the filling, if points that no `Γ c` separates have the same label.

This is a part of steps (4b) and (4d) of the proof of Theorem 2.1 of [v2] without the theorem of
Bing.
-/

open Set

namespace DetCofPos

/-- A finite family of sets on the boundary of a face or of a cube. -/
structure Pattern (I : Finset (Fin 3)) (m D : ℤ) (ι : Type*) where
  Γ : ι → Set Lat
  hI : ∃ i ∈ I, ∃ j ∈ I, i ≠ j
  hD : 0 < D
  hm : 2 * D < m
  sub : ∀ c, Γ c ⊆ Lay I m 0
  str : ∀ c, Straight I m D (Γ c)
  ne : ∀ c, (Γ c).Nonempty
  /-- the corners are free -/
  cor : ∀ c, ∀ x ∈ Γ c, ∃ i ∈ I, D < x i ∧ x i < m - D
  sep : ∀ c c', c ≠ c' → ∀ x ∈ Γ c, ∀ y ∈ Γ c', ¬ KAdj x y
  link : ∀ c, Linked (Γ c)
  /-- `Γ c` does not separate two points of `Γ c'` -/
  nc : ∀ c c', c ≠ c' → ∀ x ∈ Γ c', ∀ y ∈ Γ c', Conn (Lay I m 0 \ Γ c) x y

/-- The boundary is connected. -/
theorem lay_conn {I : Finset (Fin 3)} {m : ℤ} (hm : 0 ≤ m) (hI : ∃ i ∈ I, ∃ j ∈ I, i ≠ j) {x : Lat}
    (hx : x ∈ Lay I m 0) : Conn (Lay I m 0) x (fun _ => 0) := by
  -- a coordinate can be moved to zero when another one is at an end
  have key : ∀ (y : Lat) (i j : Fin 3), i ∈ I → i ≠ j → (y i = 0 ∨ y i = m) → y ∈ InB I m 0 →
      Function.update y j 0 ∈ InB I m 0 ∧ Conn (Lay I m 0) y (Function.update y j 0) := by
    intro y i j hi hij hyi hy
    have hr := InB.range hy hm j
    have all : ∀ r, 0 ≤ r → r ≤ y j → Function.update y j r ∈ InB I m 0 := fun r h1 h2 k => by
      by_cases hk : k = j
      · subst hk
        have := hy k
        rw [Function.update_self]; split_ifs at this ⊢ <;> omega
      · rw [Function.update_of_ne hk]; exact hy k
    refine ⟨all 0 le_rfl hr.1, Conn.line y j 0 fun r h1 h2 =>
      ⟨all r (by omega) (by omega), i, hi, ?_⟩⟩
    rw [Function.update_of_ne hij]; omega
  obtain ⟨h1, i, hi, h2⟩ := hx
  obtain ⟨j, hj, hij⟩ : ∃ j ∈ I, i ≠ j := by
    obtain ⟨a, ha, b, hb, hab⟩ := hI
    by_cases h : i = a
    · exact ⟨b, hb, h ▸ hab⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, ∀ l, l = i ∨ l = j ∨ l = k := by
    clear hi hj h2; revert i j; decide
  obtain ⟨a1, a2⟩ := key x i j hi hij (by omega) h1
  obtain ⟨b1, b2⟩ := key _ j i hj hij.symm (by rw [Function.update_self]; exact Or.inl rfl) a1
  by_cases hik : k = i ∨ k = j
  · have := a2.trans b2
    convert this using 1
    funext l
    rcases hk l with rfl | rfl | rfl
    · simp
    · simp [Function.update_of_ne hij.symm]
    · rcases hik with rfl | rfl
      · simp
      · simp [Function.update_of_ne hij.symm]
  · push Not at hik
    obtain ⟨c1, c2⟩ := key _ i k hi hik.1.symm (by rw [Function.update_self]; exact Or.inl rfl) b1
    have := a2.trans (b2.trans c2)
    convert this using 1
    funext l
    rcases hk l with rfl | rfl | rfl
    · rw [Function.update_of_ne hik.1.symm, Function.update_self]
    · rw [Function.update_of_ne hik.2.symm, Function.update_of_ne hij.symm, Function.update_self]
    · rw [Function.update_self]

namespace Pattern

variable {I : Finset (Fin 3)} {m D : ℤ} {ι : Type*} (Q : Pattern I m D ι)

/-- The boundary. -/
abbrev X (_ : Pattern I m D ι) : Set Lat := Lay I m 0

/-- The region of the first corner outside `Γ c`. -/
def U (c : ι) : Set Lat := {y | y ∈ Q.X \ Q.Γ c ∧ Conn (Q.X \ Q.Γ c) (fun _ => 0) y}

/-- The complement of this region. -/
def H (c : ι) : Set Lat := Q.X \ Q.U c

theorem zero_mem : (fun _ => 0 : Lat) ∈ Q.X := by
  obtain ⟨i, hi, -⟩ := Q.hI
  have := Q.hD; have := Q.hm
  exact ⟨fun j => by beta_reduce; split_ifs <;> omega, i, hi, Or.inl rfl⟩

theorem zero_mem_U (c : ι) : (fun _ => 0 : Lat) ∈ Q.U c := by
  refine ⟨⟨Q.zero_mem, fun h => ?_⟩, Conn.refl _ _⟩
  obtain ⟨i, -, h1, -⟩ := Q.cor c _ h
  have := Q.hD; omega

variable {Q}

theorem U_step {c : ι} {x : Lat} (hx : x ∈ Q.U c) {δ : Fin 3 × Bool} (h : nb x δ ∈ Q.X)
    (h' : nb x δ ∉ Q.Γ c) : nb x δ ∈ Q.U c := ⟨⟨h, h'⟩, hx.2.trans (Conn.step ⟨h, h'⟩)⟩

theorem U_conn {c : ι} {x y : Lat} (hx : x ∈ Q.U c) (h : Conn (Q.X \ Q.Γ c) x y) : y ∈ Q.U c :=
  ⟨h.mem hx.1, hx.2.trans h⟩

theorem Γ_subset_H (c : ι) : Q.Γ c ⊆ Q.H c := fun _ hx => ⟨Q.sub c hx, fun h => h.1.2 hx⟩

theorem H_step {c : ι} {x : Lat} (hx : x ∈ Q.H c) (h' : x ∉ Q.Γ c) {δ : Fin 3 × Bool}
    (h : nb x δ ∈ Q.X) : nb x δ ∈ Q.H c := ⟨h, fun hU => hx.2 (by
  have := U_step (δ := opp δ) hU (by rw [nb_opp]; exact hx.1) (by rw [nb_opp]; exact h')
  rwa [nb_opp] at this)⟩

theorem straight_compl (c : ι) : Straight I m D (Q.Γ c)ᶜ := fun x hx => not_congr (Q.str c x hx)

theorem straight_U (c : ι) : Straight I m D (Q.U c) := by
  intro x hx
  have hD := Q.hD.le
  by_cases h : x ∈ Q.Γ c
  · exact ⟨fun h' => absurd h h'.1.2, fun h' => absurd ((Q.str c x hx).1 h) h'.1.2⟩
  · have := (straight_compl c).conn hD Q.hm hx h
    exact ⟨fun h' => U_conn h' this, fun h' => U_conn h' (this.symm ⟨hx, h⟩)⟩

theorem straight_H (c : ι) : Straight I m D (Q.H c) := fun x hx =>
  and_congr (iff_of_true hx (prj_mem Q.hD.le Q.hm le_rfl Q.hD.le hx))
    (not_congr (straight_U c x hx))

/-- **The order.** If `Γ c'` meets `H c`, then `H c'` lies in `H c`, outside `Γ c`. -/
theorem H_subset {c c' : ι} (hcc : c ≠ c') (h : (Q.Γ c' ∩ Q.H c).Nonempty) :
    Q.H c' ⊆ Q.H c \ Q.Γ c := by
  obtain ⟨x, hx, hxH⟩ := h
  -- `Γ c'` does not meet the outer region of `c`
  have h1 : ∀ y ∈ Q.Γ c', y ∉ Q.U c := fun y hy hyU =>
    hxH.2 (U_conn hyU (Q.nc c c' hcc y hy x hx))
  -- so this region lies in the outer region of `c'`
  have h2 : Q.U c ⊆ Q.U c' := by
    intro y hy
    have := hy.2 {z | z ∈ Q.U c ∧ z ∈ Q.U c'} ⟨Q.zero_mem_U c, Q.zero_mem_U c'⟩ fun z hz δ hδ => by
      have h3 := U_step hz.1 hδ.1 hδ.2
      exact ⟨h3, U_step hz.2 hδ.1 fun h => h1 _ h h3⟩
    exact this.2
  -- a point of `Γ c` is next to the outer region
  have h3 : ∃ p ∈ Q.Γ c, p ∈ Q.U c' := by
    by_contra! hcon
    obtain ⟨p, hp⟩ := Q.ne c
    have h0 := (lay_conn (by have := Q.hD; have := Q.hm; omega) Q.hI (Q.sub c hp)).symm (Q.sub c hp)
    have := h0 (Q.U c) (Q.zero_mem_U c) fun z hz δ hδ => U_step hz hδ fun hΓ =>
      hcon _ hΓ (U_step (h2 hz) hδ fun h => Q.sep c c' hcc _ hΓ _ h (KAdj.refl _))
    exact this.1.2 hp
  obtain ⟨p, hp, hpU⟩ := h3
  have h4 : Q.Γ c ⊆ Q.U c' := fun y hy => U_conn hpU (Q.nc c' c hcc.symm p hp y hy)
  exact fun y hy => ⟨⟨hy.1, fun h => hy.2 (h2 h)⟩, fun h => hy.2 (h4 h)⟩

/-- If neither set meets the other region, the regions are disjoint. -/
theorem H_disjoint {c c' : ι} (h : ¬ (Q.Γ c' ∩ Q.H c).Nonempty) (h' : ¬ (Q.Γ c ∩ Q.H c').Nonempty) :
    Q.H c ⊆ Q.U c' := by
  intro x hx
  by_contra hxU
  -- the set of the points of `H c` outside `U c'` would be the whole boundary
  have := (lay_conn (by have := Q.hD; have := Q.hm; omega) Q.hI hx.1)
    {z | z ∈ Q.H c ∧ z ∈ Q.H c'} ⟨hx, hx.1, hxU⟩ fun z hz δ hδ =>
      ⟨H_step hz.1 (fun hΓ => h' ⟨z, hΓ, hz.2⟩) hδ, H_step hz.2 (fun hΓ => h ⟨z, hΓ, hz.1⟩) hδ⟩
  exact this.1.2 (Q.zero_mem_U c)

/-- **The depths.** -/
theorem exists_depth [Fintype ι] : ∃ d : ι → ℤ, (∀ c, 1 ≤ d c ∧ d c ≤ 2 * Fintype.card ι) ∧
    ∀ c c', c ≠ c' → (Q.Γ c' ∩ Q.H c).Nonempty → d c' + 2 ≤ d c := by
  classical
  let F : ι → Finset ι := fun c => Finset.univ.filter fun c' => (Q.Γ c' ∩ Q.H c).Nonempty
  have self : ∀ c, c ∈ F c := fun c => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    obtain ⟨x, hx⟩ := Q.ne c; exact ⟨x, hx, Γ_subset_H c hx⟩⟩
  refine ⟨fun c => 2 * (F c).card, fun c => ⟨?_, ?_⟩, fun c c' hcc h => ?_⟩
  · have := Finset.card_pos.2 ⟨c, self c⟩; beta_reduce; omega
  · have := Finset.card_le_univ (F c); beta_reduce; omega
  · have h1 := H_subset hcc h
    have h2 : F c' ⊂ F c := by
      refine Finset.ssubset_iff_of_subset (fun e he => ?_) |>.2 ⟨c, self c, fun hc => ?_⟩
      · obtain ⟨x, hx, hx'⟩ := (Finset.mem_filter.1 he).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, (h1 hx').1⟩
      · obtain ⟨x, hx, hx'⟩ := (Finset.mem_filter.1 hc).2
        exact (h1 hx').2 hx
    have := Finset.card_lt_card h2
    beta_reduce
    omega

/-! ### The filling -/

/-- Admissible depths. -/
structure IsDepth (Q : Pattern I m D ι) (d : ι → ℤ) : Prop where
  one : ∀ c, 1 ≤ d c
  top : ∀ c, d c + 1 ≤ D
  order : ∀ c c', c ≠ c' → (Q.Γ c' ∩ Q.H c).Nonempty → d c' + 2 ≤ d c

/-- **The filling of `Γ c`.** -/
def P (Q : Pattern I m D ι) (d : ι → ℤ) (c : ι) : Set Lat :=
  {x | ∃ s, 0 ≤ s ∧ s ≤ d c ∧ x ∈ Lay I m s ∧ prj m D x ∈ Q.H c ∧ (prj m D x ∈ Q.Γ c ∨ s = d c)}

theorem fin3_third : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide

/-- Two adjacent points of the boundary on the same side: the first step from one to the other. -/
theorem side_step {x y : Lat} (hx : x ∈ Lay I m 0) (hy : y ∈ Lay I m 0) (h : KAdj x y)
    (hne : x ≠ y) (hs : ∃ i ∈ I, x i = y i ∧ (x i = 0 ∨ x i = m)) :
    ∃ δ, nb x δ ∈ Lay I m 0 ∧ nb x δ δ.1 = y δ.1 ∧ (nb x δ = y ∨ ∃ ε, nb x δ = nb y ε) := by
  obtain ⟨i, hi, h1, h2⟩ := hs
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hij : i ≠ j := by rintro rfl; exact hj h1
  have hadj := fun l => abs_le.1 (h l)
  have a1 := hadj j
  let δ : Fin 3 × Bool := (j, decide (y j = x j + 1))
  have e1 : nb x δ j = y j := by
    rw [show j = δ.1 from rfl, nb_self]
    simp only [δ, decide_eq_true_eq]
    split_ifs <;> omega
  have e2 : ∀ l, l ≠ j → nb x δ l = x l := fun l hl => nb_ne x δ hl
  refine ⟨δ, ⟨fun l => ?_, i, hi, ?_⟩, e1, ?_⟩
  · by_cases hl : l = j
    · subst hl; rw [e1]; exact hy.1 l
    · rw [e2 l hl]; exact hx.1 l
  · rw [e2 i hij]; omega
  · obtain ⟨k, hkj, hk⟩ := fin3_third i j hij
    by_cases hkk : x k = y k
    · left
      funext l
      by_cases hl : l = j
      · subst hl; exact e1
      · rw [e2 l hl]
        rcases hk l with rfl | rfl | rfl
        exacts [h1, absurd rfl hl, hkk]
    · right
      have a2 := hadj k
      refine ⟨(k, decide (x k = y k + 1)), funext fun l => ?_⟩
      by_cases hl : l = k
      · subst hl
        rw [e2 l hkj, show nb y (l, decide (x l = y l + 1)) l = _ from
          nb_self y (l, decide (x l = y l + 1))]
        simp only [decide_eq_true_eq]
        split_ifs <;> omega
      · rw [nb_ne y (k, decide (x k = y k + 1)) hl]
        rcases hk l with rfl | rfl | rfl
        exacts [(e2 l hij).trans h1, e1, absurd rfl hl]

theorem lay_kAdj {s s' : ℤ} {x y : Lat} (hx : x ∈ Lay I m s) (hy : y ∈ Lay I m s')
    (h : KAdj x y) : s' ≤ s + 1 ∧ s ≤ s' + 1 := by
  obtain ⟨h1, i, hi, h2⟩ := hx
  obtain ⟨h3, j, hj, h4⟩ := hy
  have a1 := InB.in h1 hj; have a2 := InB.in h3 hi
  have a3 := abs_le.1 (h i); have a4 := abs_le.1 (h j)
  omega

variable {d : ι → ℤ}

/-- A point of the boundary outside `H c`, next to a point of `H c` outside `Γ c`, is next to
`Γ c`. -/
theorem exists_between {c : ι} {x y : Lat} (hx : x ∈ Q.X) (hxH : x ∉ Q.H c) (hy : y ∈ Q.H c)
    (hyΓ : y ∉ Q.Γ c) (h : KAdj x y) (hs : ∃ i ∈ I, x i = y i ∧ (x i = 0 ∨ x i = m)) :
    ∃ δ, nb x δ ∈ Q.Γ c := by
  have hne : x ≠ y := by rintro rfl; exact hxH hy
  obtain ⟨δ, h1, -, h2⟩ := side_step hx hy.1 h hne hs
  have h3 : nb x δ ∈ Q.H c := by
    rcases h2 with h2 | ⟨ε, h2⟩
    · rw [h2]; exact hy
    · rw [h2] at h1 ⊢; exact H_step hy hyΓ h1
  refine ⟨δ, by_contra fun h4 => hxH ?_⟩
  have := H_step h3 h4 (δ := opp δ) (by rw [nb_opp]; exact hx)
  rwa [nb_opp] at this

/-- **Different fillings are not adjacent.** -/
theorem nonadj (hd : Q.IsDepth d) {c c' : ι} (hcc : c ≠ c') {x y : Lat} (hx : x ∈ Q.P d c)
    (hy : y ∈ Q.P d c') : ¬ KAdj x y := by
  intro h
  have hD := Q.hD.le
  have hm := Q.hm
  -- the case where the second point is not above `Γ c'`
  have key : ∀ (c c' : ι) (x y : Lat), c ≠ c' → KAdj x y → x ∈ Q.H c → y ∈ Q.H c' → y ∉ Q.Γ c' →
      (∃ i ∈ I, x i = y i ∧ (x i = 0 ∨ x i = m)) → x ∉ Q.H c' →
      (x ∈ Q.Γ c ∨ Q.H c' ⊆ Q.U c) → False := by
    intro c c' x y hcc h hx hy hyΓ hs hxH h1
    obtain ⟨δ, h2⟩ := exists_between hx.1 hxH hy hyΓ h hs
    by_cases hxΓ : x ∈ Q.Γ c
    · exact Q.sep c c' hcc _ hxΓ _ h2 (kAdj_nb x δ)
    · exact (H_step hx hxΓ (Q.sub c' h2)).2 (h1.resolve_left hxΓ (Γ_subset_H c' h2))
  obtain ⟨s, s0, s1, xL, xH, xΓ⟩ := hx
  obtain ⟨s', s0', s1', yL, yH, yΓ⟩ := hy
  have t := hd.top c; have t' := hd.top c'
  obtain ⟨b1, b2⟩ := lay_kAdj xL yL h
  have n1 : Near I m D x y := near_of_lay (by omega) xL h
  have n2 := n1.symm
  have xB := InB.mono xL.1 s0; have yB := InB.mono yL.1 s0'
  have k := lf_kAdj (m := m) (D := D) h
  have sd := lf_side hm n1
  have sd' := lf_side hm n2
  rw [← (straight_H c).lf hD hm xB n1] at xH
  rw [← (straight_H c').lf hD hm yB n2] at yH
  rw [← (Q.str c).lf hD hm xB n1] at xΓ
  rw [← (Q.str c').lf hD hm yB n2] at yΓ
  by_cases e : lf m D x y ∈ Q.Γ c ∧ lf m D y x ∈ Q.Γ c'
  · exact Q.sep c c' hcc _ e.1 _ e.2 k
  by_cases h1 : (Q.Γ c' ∩ Q.H c).Nonempty
  · have o := hd.order c c' hcc h1
    have a1 := xΓ.resolve_right (by omega)
    have a2 : lf m D y x ∉ Q.Γ c' := fun h => e ⟨a1, h⟩
    exact key c c' _ _ hcc k xH yH a2 sd (fun h => (H_subset hcc h1 h).2 a1) (Or.inl a1)
  by_cases h2 : (Q.Γ c ∩ Q.H c').Nonempty
  · have o := hd.order c' c hcc.symm h2
    have a1 := yΓ.resolve_right (by omega)
    have a2 : lf m D x y ∉ Q.Γ c := fun h => e ⟨h, a1⟩
    exact key c' c _ _ hcc.symm k.symm yH xH a2 sd' (fun h => (H_subset hcc.symm h2 h).2 a1)
      (Or.inl a1)
  · have d1 := H_disjoint h1 h2
    have d2 := H_disjoint h2 h1
    by_cases a : lf m D y x ∈ Q.Γ c'
    · have a2 : lf m D x y ∉ Q.Γ c := fun h => e ⟨h, a⟩
      exact key c' c _ _ hcc.symm k.symm yH xH a2 sd' (fun h => h.2 (d2 yH)) (Or.inr d1)
    · exact key c c' _ _ hcc k xH yH a sd (fun h => h.2 (d1 xH)) (Or.inr d2)

/-! ### The filling is linked -/

/-- The step from `x` to `y` in the direction `j`. -/
def toward (x y : Lat) (j : Fin 3) : Fin 3 × Bool := (j, decide (y j = x j + 1))

theorem nb_toward {x y : Lat} (h : KAdj x y) {j : Fin 3} (hj : x j ≠ y j) :
    nb x (toward x y j) j = y j := by
  have := abs_le.1 (h j)
  rw [show nb x (toward x y j) j = _ from nb_self x (toward x y j)]
  simp only [toward, decide_eq_true_eq]
  split_ifs <;> omega

theorem nb_toward_ne (x y : Lat) {j l : Fin 3} (hl : l ≠ j) : nb x (toward x y j) l = x l :=
  nb_ne x (toward x y j) hl

/-- A step between two points at the same depth that stays at this depth. -/
theorem lay_step {s : ℤ} {x y : Lat} (hx : x ∈ Lay I m s) (hy : y ∈ Lay I m s) (h : KAdj x y)
    (hne : x ≠ y) : ∃ j, x j ≠ y j ∧ nb x (toward x y j) ∈ Lay I m s := by
  obtain ⟨h1, -⟩ := hx
  obtain ⟨h3, i, hi, h4⟩ := hy
  have inb : ∀ j, x j ≠ y j → nb x (toward x y j) ∈ InB I m s := fun j hj l => by
    by_cases hl : l = j
    · subst hl; rw [nb_toward h hj]; exact h3 l
    · rw [nb_toward_ne x y hl]; exact h1 l
  by_cases hxi : x i = y i
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    exact ⟨j, hj, inb j hj, i, hi, by
      rw [nb_toward_ne x y (by rintro rfl; exact hj hxi), hxi]; exact h4⟩
  · exact ⟨i, hxi, inb i hxi, i, hi, by rw [nb_toward h hxi]; exact h4⟩

/-- The projection does not see a step near an end. -/
theorem prj_step (hm : 2 * D < m) {x y : Lat} (h : KAdj x y) {j : Fin 3} (hj : x j ≠ y j)
    (he : lf m D x y j = lf m D y x j) : prj m D (nb x (toward x y j)) = prj m D x := by
  have a := abs_le.1 (h j)
  have b := nb_toward h hj
  funext l
  by_cases hl : l = j
  · subst hl
    simp only [prj, lf, b] at he ⊢
    split_ifs at he ⊢ <;> omega
  · simp only [prj, nb_toward_ne x y hl]

/-- Two adjacent points of a filling at the same depth. -/
theorem linked_lay (hd : Q.IsDepth d) {c : ι} {s : ℤ} (s0 : 0 ≤ s) (s1 : s ≤ d c) {x y : Lat}
    (xL : x ∈ Lay I m s) (yL : y ∈ Lay I m s) (xH : prj m D x ∈ Q.H c) (yH : prj m D y ∈ Q.H c)
    (xΓ : prj m D x ∈ Q.Γ c ∨ s = d c) (yΓ : prj m D y ∈ Q.Γ c ∨ s = d c) (h : KAdj x y)
    (hne : x ≠ y) : ∃ δ, nb x δ ∈ Q.P d c ∧ nb x δ δ.1 = y δ.1 := by
  have hD := Q.hD.le
  have hm := Q.hm
  have t := hd.top c
  have n1 : Near I m D x y := near_of_lay (by omega) xL h
  have n2 := n1.symm
  have xB := InB.mono xL.1 s0; have yB := InB.mono yL.1 s0
  by_cases e : lf m D x y = lf m D y x
  · obtain ⟨j, hj, hL⟩ := lay_step xL yL h hne
    refine ⟨toward x y j, ⟨s, s0, s1, hL, ?_⟩, nb_toward h hj⟩
    rw [prj_step hm h hj (congrFun e j)]
    exact ⟨xH, xΓ⟩
  · have k := lf_kAdj (m := m) (D := D) h
    have x0 := lf_mem hD hm xB n1
    have y0 := lf_mem hD hm yB n2
    rw [← (straight_H c).lf hD hm xB n1] at xH
    rw [← (straight_H c).lf hD hm yB n2] at yH
    rw [← (Q.str c).lf hD hm xB n1] at xΓ
    rw [← (Q.str c).lf hD hm yB n2] at yΓ
    -- a step on the boundary
    obtain ⟨δ, h1, h2, h3, h4⟩ : ∃ δ, nb (lf m D x y) δ ∈ Q.X ∧ nb (lf m D x y) δ ∈ Q.H c ∧
        (nb (lf m D x y) δ ∈ Q.Γ c ∨ s = d c) ∧ nb (lf m D x y) δ δ.1 = lf m D y x δ.1 := by
      by_cases hΓ : lf m D x y ∈ Q.Γ c ∧ lf m D y x ∈ Q.Γ c
      · obtain ⟨δ, h1, h2⟩ := Q.link c _ hΓ.1 _ hΓ.2 k e
        exact ⟨δ, Q.sub c h1, Γ_subset_H c h1, Or.inl h1, h2⟩
      · obtain ⟨δ, h1, h2, h3⟩ := side_step x0 y0 k e (lf_side hm n1)
        have hs : s = d c := by
          by_contra hs
          exact hΓ ⟨xΓ.resolve_right hs, yΓ.resolve_right hs⟩
        refine ⟨δ, h1, ?_, Or.inr hs, h2⟩
        by_cases hx : lf m D x y ∈ Q.Γ c
        · have hy : lf m D y x ∉ Q.Γ c := fun hy => hΓ ⟨hx, hy⟩
          rcases h3 with h3 | ⟨ε, h3⟩
          · rw [h3]; exact yH
          · rw [h3] at h1 ⊢; exact H_step yH hy h1
        · exact H_step xH hx h1
    -- the same step at depth `s`
    have ne : lf m D x y δ.1 ≠ lf m D y x δ.1 := by
      rw [← h4, nb_self]; split_ifs <;> omega
    obtain ⟨g1, g2⟩ := lf_ne ne
    have g3 : nb x δ δ.1 = y δ.1 := by
      rw [← g2, ← h4, nb_self, nb_self, g1]
    refine ⟨δ, ⟨s, s0, s1, ⟨fun l => ?_, ?_⟩, ?_⟩, g3⟩
    · by_cases hl : l = δ.1
      · rw [hl, g3]; exact yL.1 _
      · rw [nb_ne _ _ hl]; exact xL.1 l
    · obtain ⟨-, i, hi, h5⟩ := xL
      refine ⟨i, hi, ?_⟩
      rw [nb_ne]
      · exact h5
      · rintro rfl
        have := abs_le.1 (h δ.1)
        refine ne ?_
        simp only [lf]
        split_ifs <;> omega
    · have g4 : prj m D (nb x δ) = prj m D (nb (lf m D x y) δ) := by
        funext l
        by_cases hl : l = δ.1
        · subst hl; simp only [prj]; rw [nb_self, nb_self, g1]
        · simp only [prj]; rw [nb_ne _ _ hl, nb_ne _ _ hl]
          simp only [lf]; split_ifs <;> omega
      rw [g4, ← straight_H c _ h1, ← Q.str c _ h1]
      exact ⟨h2, h3⟩

/-- **The filling is linked.** -/
theorem linked (hd : Q.IsDepth d) (c : ι) : Linked (Q.P d c) := by
  rintro x ⟨s, s0, s1, xL, xH, xΓ⟩ y ⟨s', s0', s1', yL, yH, yΓ⟩ h hne
  have hD := Q.hD.le
  have hm := Q.hm
  have t := hd.top c
  obtain ⟨b1, b2⟩ := lay_kAdj xL yL h
  -- a step near an end, above `Γ c`
  have key : prj m D x ∈ Q.Γ c → ∀ i ∈ I, x i ≠ y i →
      ((x i ≤ D ∧ y i ≤ D) ∨ (m - D ≤ x i ∧ m - D ≤ y i)) →
      (∃ r, 0 ≤ r ∧ r ≤ d c ∧ nb x (toward x y i) ∈ Lay I m r) →
      ∃ δ, nb x δ ∈ Q.P d c ∧ nb x δ δ.1 = y δ.1 := by
    rintro hΓ i hi hxy hends ⟨r, r0, r1, hL⟩
    refine ⟨toward x y i, ⟨r, r0, r1, hL, ?_⟩, nb_toward h hxy⟩
    rw [prj_step hm h hxy (by simp only [lf]; split_ifs <;> omega)]
    exact ⟨Γ_subset_H c hΓ, Or.inl hΓ⟩
  rcases lt_trichotomy s s' with hs | hs | hs
  · -- `y` is deeper
    obtain ⟨hx1, i, hi, h2⟩ := id xL
    have a1 := InB.in yL.1 hi
    have a2 := abs_le.1 (h i)
    have hxy : x i ≠ y i := by omega
    have hz : nb x (toward x y i) ∈ InB I m s := fun l => by
      by_cases hl : l = i
      · subst hl; rw [nb_toward h hxy]; have := yL.1 l; split_ifs at this ⊢; omega
      · rw [nb_toward_ne x y hl]; exact hx1 l
    obtain ⟨r, r0, hr⟩ := exists_lay (InB.mono hz s0) ⟨i, hi⟩
    have a3 := InB.in hr.1 hi
    rw [nb_toward h hxy] at a3
    exact key (xΓ.resolve_right (by omega)) i hi hxy (by omega) ⟨r, r0, by omega, hr⟩
  · subst hs
    exact linked_lay hd s0 s1 xL yL xH yH xΓ yΓ h hne
  · -- `x` is deeper
    obtain ⟨hy1, i, hi, h2⟩ := id yL
    have yΓ' := yΓ.resolve_right (by omega)
    have a1 := InB.in xL.1 hi
    have a2 := abs_le.1 (h i)
    have hxy : x i ≠ y i := by omega
    by_cases hΓ : prj m D x ∈ Q.Γ c
    · refine key hΓ i hi hxy (by omega) ⟨s', s0', s1', fun l => ?_, i, hi, ?_⟩
      · by_cases hl : l = i
        · subst hl; rw [nb_toward h hxy]; exact hy1 l
        · rw [nb_toward_ne x y hl]; have := xL.1 l; split_ifs at this ⊢ <;> omega
      · rw [nb_toward h hxy]; exact h2
    · -- the point below `y`
      have hsd := xΓ.resolve_left hΓ
      let z : Lat := fun l => if l ∈ I then max s (min (m - s) (y l)) else 0
      have zL : z ∈ Lay I m s := by
        have := InB.in xL.1 hi
        refine ⟨fun l => ?_, i, hi, ?_⟩
        · simp only [z]; split_ifs <;> omega
        · simp only [z, if_pos hi]; omega
      have zp : prj m D z = prj m D y := by
        funext l
        have := hy1 l
        simp only [prj, z]
        split_ifs at this ⊢ <;> omega
      have hz : ∀ l, z l ≠ y l → x l = z l := fun l => by
        have h3 := hy1 l; have h4 := xL.1 l; have h5 := abs_le.1 (h l)
        simp only [z]
        split_ifs at h3 h4 ⊢ <;> omega
      have hk : KAdj x z := fun l => by
        by_cases hl : z l = y l
        · rw [hl]; exact h l
        · rw [hz l hl]; simp
      have hxz : x ≠ z := by rintro e; exact hΓ (by rw [e, zp]; exact yΓ')
      obtain ⟨δ, h6, h7⟩ := linked_lay hd s0 s1 xL zL xH (by rw [zp]; exact yH) xΓ
        (by rw [zp]; exact Or.inl yΓ') hk hxz
      refine ⟨δ, h6, h7.trans ?_⟩
      by_contra hl
      have := hz _ hl
      rw [← h7, nb_self] at this
      split_ifs at this <;> omega

/-- On the boundary, the filling is the pattern. -/
theorem P_boundary (hd : Q.IsDepth d) {c : ι} {x : Lat} (hx : x ∈ Q.X) :
    x ∈ Q.P d c ↔ x ∈ Q.Γ c := by
  constructor
  · rintro ⟨s, -, -, xL, -, xΓ⟩
    have := lay_unique hx xL
    have h1 := hd.one c
    exact (Q.str c x hx).2 (xΓ.resolve_right (by omega))
  · intro h
    have h1 := (Q.str c x hx).1 h
    exact ⟨0, le_rfl, by have := hd.one c; omega, hx, Γ_subset_H c h1, Or.inl h1⟩

/-! ### Labels -/

/-- **The extension of a label.** -/
theorem exists_label {α : Type*} [Inhabited α] (hd : Q.IsDepth d) {χ : Lat → α}
    (hχ : ∀ x ∈ Q.X, ∀ y ∈ Q.X, (∀ c, x ∉ Q.Γ c) → (∀ c, y ∉ Q.Γ c) →
      (∀ c, Conn (Q.X \ Q.Γ c) x y) → χ x = χ y) :
    ∃ χ' : Lat → α, (∀ x ∈ Q.X, (∀ c, x ∉ Q.Γ c) → χ' x = χ x) ∧
      ∀ z ∈ InB I m 0, ∀ δ, nb z δ ∈ InB I m 0 → (∀ c, z ∉ Q.P d c) → (∀ c, nb z δ ∉ Q.P d c) →
        χ' z = χ' (nb z δ) := by
  classical
  have hD := Q.hD.le
  have hm := Q.hm
  have hI : I.Nonempty := by obtain ⟨i, hi, -⟩ := Q.hI; exact ⟨i, hi⟩
  let W : Set Lat := {z | z ∈ InB I m 0 ∧ ∀ c, z ∉ Q.P d c}
  -- two points of the boundary joined outside the filling are not separated by `Γ c`
  have key : ∀ x ∈ Q.X, ∀ y ∈ Q.X, (∀ c, x ∉ Q.Γ c) → (∀ c, y ∉ Q.Γ c) →
      Conn W x y → χ x = χ y := by
    intro x hx y hy hxΓ hyΓ hxy
    refine hχ x hx y hy hxΓ hyΓ fun c => ?_
    have t := hd.top c
    have o := hd.one c
    -- the region of a point
    let T : Set Lat := {z | z ∈ W ∧ ((∃ s, s < d c ∧ z ∈ Lay I m s) →
      Conn (Q.X \ Q.Γ c) (prj m D x) (prj m D z)) ∧ ((∀ s, z ∈ Lay I m s → d c ≤ s) →
      prj m D x ∈ Q.U c)}
    have xW : x ∈ W := ⟨hx.1, fun c h => hxΓ c ((P_boundary hd hx).1 h)⟩
    have hT : y ∈ T := by
      refine hxy T ⟨xW, fun _ => Conn.refl _ _, fun h => ?_⟩ ?_
      · have := h 0 hx; omega
      rintro z ⟨zW, z1, z2⟩ δ hδ
      obtain ⟨s, s0, zL⟩ := exists_lay zW.1 hI
      obtain ⟨s', s0', zL'⟩ := exists_lay hδ.1 hI
      have hk := kAdj_nb z δ
      obtain ⟨b1, b2⟩ := lay_kAdj zL zL' hk
      -- a point outside the filling is not above `Γ c`, and at depth `d c` it is above `U c`
      have out : ∀ w ∈ W, ∀ s, 0 ≤ s → s ≤ d c → w ∈ Lay I m s → prj m D w ∈ Q.X \ Q.Γ c :=
        fun w hw s s0 s1 hL => ⟨prj_mem hD hm s0 (by omega) hL, fun hΓ =>
          hw.2 c ⟨s, s0, s1, hL, Γ_subset_H c hΓ, Or.inl hΓ⟩⟩
      have out' : ∀ w ∈ W, w ∈ Lay I m (d c) → prj m D w ∈ Q.U c := fun w hw hL => by
        by_contra hU
        exact hw.2 c ⟨d c, by omega, le_rfl, hL,
          ⟨prj_mem hD hm (by omega) (by omega) hL, hU⟩, Or.inr rfl⟩
      -- the projections are joined
      have join : s ≤ d c → s' ≤ d c → (s < D ∨ s' < D) →
          Conn (Q.X \ Q.Γ c) (prj m D z) (prj m D (nb z δ)) := by
        intro h1 h2 h3
        have n1 : Near I m D z (nb z δ) := h3.elim (fun h => near_of_lay h zL hk)
          fun h => (near_of_lay h zL' hk.symm).symm
        have o1 := out z zW s s0 h1 zL
        have o2 := out _ hδ s' s0' h2 zL'
        have l1 := lf_mem hD hm zW.1 n1
        have l2 := lf_mem hD hm hδ.1 n1.symm
        have g1 : lf m D z (nb z δ) ∉ Q.Γ c := fun h => o1.2 (((Q.str c).lf hD hm zW.1 n1).1 h)
        have g2 : lf m D (nb z δ) z ∉ Q.Γ c := fun h =>
          o2.2 (((Q.str c).lf hD hm hδ.1 n1.symm).1 h)
        have c1 := (straight_compl c).conn hD hm l1 g1
        have c2 := (straight_compl c).conn hD hm l2 g2
        rw [prj_lf hD hm] at c1 c2
        refine (c1.symm ⟨l1, g1⟩).trans (Conn.trans ?_ c2)
        rcases lf_nb (m := m) (D := D) z δ with e | e
        · rw [e]; exact Conn.refl _ _
        · rw [e] at l2 g2 ⊢; exact Conn.step ⟨l2, g2⟩
      refine ⟨hδ, ?_, ?_⟩
      · rintro ⟨r, hr, hrL⟩
        obtain rfl := lay_unique hrL zL'
        by_cases hs : s < d c
        · exact (z1 ⟨s, hs, zL⟩).trans (join (by omega) (by omega) (by omega))
        · have hs : s = d c := by omega
          subst hs
          have h1 := z2 fun r hr => (lay_unique zL hr).le
          have h2 := out' z zW zL
          exact ((h1.2.symm (Q.zero_mem_U c).1).trans h2.2).trans
            (join le_rfl (by omega) (by omega))
      · intro h
        have h1 := h s' zL'
        by_cases hs : s < d c
        · have hs' : s' = d c := by omega
          subst hs'
          have h2 := out' _ hδ zL'
          have h3 := (z1 ⟨s, hs, zL⟩).trans (join (by omega) le_rfl (by omega))
          have xX : prj m D x ∈ Q.X \ Q.Γ c :=
            ⟨prj_mem hD hm le_rfl hD hx, fun h => hxΓ c ((Q.str c x hx).2 h)⟩
          exact U_conn h2 (h3.symm xX)
        · exact z2 fun r hr => by rw [lay_unique hr zL]; omega
    have h1 := hT.2.1 ⟨0, by omega, hy⟩
    have h2 := (straight_compl c).conn hD hm hx (hxΓ c)
    have h3 := (straight_compl c).conn hD hm hy (hyΓ c)
    exact h2.trans (h1.trans (h3.symm ⟨hy, hyΓ c⟩))
  let good : Lat → Lat → Prop := fun z x => x ∈ Q.X ∧ (∀ c, x ∉ Q.Γ c) ∧ Conn W z x
  have gW : ∀ x, x ∈ Q.X → (∀ c, x ∉ Q.Γ c) → x ∈ W := fun x hx h =>
    ⟨hx.1, fun c h' => h c ((P_boundary hd hx).1 h')⟩
  let χ' : Lat → α := fun z => if h : ∃ x, good z x then χ h.choose else default
  have val : ∀ z ∈ W, ∀ x, good z x → χ' z = χ x := fun z hz x hx => by
    have h : ∃ x, good z x := ⟨x, hx⟩
    simp only [χ', dif_pos h]
    obtain ⟨a1, a2, a3⟩ := h.choose_spec
    exact key _ a1 x hx.1 a2 hx.2.1 ((a3.symm hz).trans hx.2.2)
  refine ⟨χ', fun x hx h => val x (gW x hx h) x ⟨hx, h, Conn.refl _ _⟩, fun z hz δ hδ h1 h2 => ?_⟩
  have zW : z ∈ W := ⟨hz, h1⟩
  have zW' : nb z δ ∈ W := ⟨hδ, h2⟩
  have st : Conn W z (nb z δ) := Conn.step zW'
  by_cases h : ∃ x, good (nb z δ) x
  · obtain ⟨x, hx⟩ := h
    rw [val _ zW' x hx, val z zW x ⟨hx.1, hx.2.1, st.trans hx.2.2⟩]
  · have h' : ¬ ∃ x, good z x := fun ⟨x, hx⟩ => h ⟨x, hx.1, hx.2.1, (st.symm zW).trans hx.2.2⟩
    simp only [χ', dif_neg h, dif_neg h']

end Pattern

end DetCofPos
