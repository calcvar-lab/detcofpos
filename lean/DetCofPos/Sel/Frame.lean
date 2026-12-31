import DetCofPos.Sel.Cubic

/-!
# The frame of a face or of a cube

`I` is the set of the free directions: three for a cube, two for a face. The other coordinates are
zero. `Lay I m s` is the boundary of the face, or cube, `[s, m - s]` in the directions of `I`.

* `prj m D x`: the coordinates of `x` at distance at most `D` from an end are sent to this end.
* `lf m D x y`: the same, only for the coordinates where `x` and `y` are both near the same end. Two
  adjacent points near the boundary have adjacent images on the boundary: `lf_kAdj`, `lf_mem`.
* `Conn W x y`: `x` and `y` are joined by a path of `W` along the axes.

This is a part of steps (4b) and (4d) of the proof of Theorem 2.1 of [v2] without the theorem of
Bing.
-/

open Set

namespace DetCofPos

/-! ### Paths along the axes -/

/-- `x` and `y` are joined by a path of `W` along the axes. -/
def Conn (W : Set Lat) (x y : Lat) : Prop :=
  ∀ V : Set Lat, x ∈ V → (∀ z ∈ V, ∀ δ, nb z δ ∈ W → nb z δ ∈ V) → y ∈ V

theorem Conn.refl (W : Set Lat) (x : Lat) : Conn W x x := fun _ h _ => h

theorem Conn.trans {W : Set Lat} {x y z : Lat} (h : Conn W x y) (h' : Conn W y z) : Conn W x z :=
  fun V hx hV => h' V (h V hx hV) hV

theorem Conn.step {W : Set Lat} {x : Lat} {δ : Fin 3 × Bool} (h : nb x δ ∈ W) :
    Conn W x (nb x δ) := fun _ hx hV => hV x hx δ h

theorem Conn.mono {W W' : Set Lat} {x y : Lat} (h : Conn W x y) (hW : W ⊆ W') : Conn W' x y :=
  fun V hx hV => h V hx fun z hz δ hδ => hV z hz δ (hW hδ)

theorem Conn.mem {W : Set Lat} {x y : Lat} (h : Conn W x y) (hx : x ∈ W) : y ∈ W :=
  h W hx fun _ _ _ h => h

/-- The opposite direction. -/
def opp (δ : Fin 3 × Bool) : Fin 3 × Bool := (δ.1, !δ.2)

theorem nb_opp (x : Lat) (δ : Fin 3 × Bool) : nb (nb x δ) (opp δ) = x := by
  obtain ⟨i, σ⟩ := δ
  cases σ <;> simp [nb, opp, up_dn, dn_up]

theorem Conn.symm {W : Set Lat} {x y : Lat} (h : Conn W x y) (hx : x ∈ W) : Conn W y x := by
  have := h {z | z ∈ W ∧ Conn W z x} ⟨hx, Conn.refl W x⟩ fun z hz δ hδ => ⟨hδ, by
    refine Conn.trans ?_ hz.2
    have h1 : nb (nb z δ) (opp δ) ∈ W := by rw [nb_opp]; exact hz.1
    have h2 := Conn.step h1
    rwa [nb_opp] at h2⟩
  exact this.2

/-- A function that does not change along the axes is constant along a path. -/
theorem Conn.eq {W : Set Lat} {x y : Lat} (h : Conn W x y) (hx : x ∈ W) {α : Type*} {s : Lat → α}
    (hs : ∀ z ∈ W, ∀ δ, nb z δ ∈ W → s z = s (nb z δ)) : s x = s y := by
  have := h {z | z ∈ W ∧ s x = s z} ⟨hx, rfl⟩ fun z hz δ hδ => ⟨hδ, hz.2.trans (hs z hz.1 δ hδ)⟩
  exact this.2

/-- One can move along an axis when the points between are in `W`. -/
theorem Conn.line {W : Set Lat} (x : Lat) (j : Fin 3) (t : ℤ)
    (h : ∀ r, min (x j) t ≤ r → r ≤ max (x j) t → Function.update x j r ∈ W) :
    Conn W x (Function.update x j t) := by
  have nbu : ∀ r σ, nb (Function.update x j r) (j, σ) =
      Function.update x j (if σ then r + 1 else r - 1) := fun r σ => by
    cases σ <;> simp [nb, up, dn]
  rcases le_total (x j) t with ht | ht
  · have key : ∀ k : ℕ, x j + k ≤ t → Conn W x (Function.update x j (x j + k)) := by
      intro k
      induction k with
      | zero => intro _; rw [Nat.cast_zero, add_zero, Function.update_eq_self]; exact Conn.refl W x
      | succ k ih =>
        intro hk
        push_cast at hk
        refine (ih (by omega)).trans ?_
        have := Conn.step (W := W) (x := Function.update x j (x j + k)) (δ := (j, true)) (by
          rw [nbu]; exact h _ (by simp only [if_true]; omega) (by simp only [if_true]; omega))
        rw [nbu] at this
        rwa [Nat.cast_succ, ← add_assoc]
    have := key (t - x j).toNat (by omega)
    rwa [show x j + ((t - x j).toNat : ℤ) = t by omega] at this
  · have key : ∀ k : ℕ, t ≤ x j - k → Conn W x (Function.update x j (x j - k)) := by
      intro k
      induction k with
      | zero => intro _; rw [Nat.cast_zero, sub_zero, Function.update_eq_self]; exact Conn.refl W x
      | succ k ih =>
        intro hk
        push_cast at hk
        refine (ih (by omega)).trans ?_
        have := Conn.step (W := W) (x := Function.update x j (x j - k)) (δ := (j, false)) (by
          rw [nbu]; exact h _ (by simp; omega) (by simp; omega))
        rw [nbu] at this
        rwa [Nat.cast_succ, ← sub_sub]
    have := key (x j - t).toNat (by omega)
    rwa [show x j - ((x j - t).toNat : ℤ) = t by omega] at this

/-! ### Layers -/

variable (I : Finset (Fin 3)) (m D : ℤ)

/-- The points at depth at least `s`. -/
def InB (s : ℤ) : Set Lat := {x | ∀ i, if i ∈ I then s ≤ x i ∧ x i ≤ m - s else x i = 0}

/-- The points at depth `s`. -/
def Lay (s : ℤ) : Set Lat := {x | x ∈ InB I m s ∧ ∃ i ∈ I, x i = s ∨ x i = m - s}

/-- The coordinates near an end are sent to this end. -/
def prj (x : Lat) : Lat := fun i => if x i ≤ D then 0 else if m - D ≤ x i then m else x i

/-- The coordinates where `x` and `y` are near the same end are sent to this end. -/
def lf (x y : Lat) : Lat := fun i =>
  if x i ≤ D ∧ y i ≤ D then 0 else if m - D ≤ x i ∧ m - D ≤ y i then m else x i

variable {I m D}

theorem InB.in {s : ℤ} {x : Lat} (h : x ∈ InB I m s) {i : Fin 3} (hi : i ∈ I) :
    s ≤ x i ∧ x i ≤ m - s := by have := h i; rwa [if_pos hi] at this

theorem InB.out {s : ℤ} {x : Lat} (h : x ∈ InB I m s) {i : Fin 3} (hi : i ∉ I) : x i = 0 := by
  have := h i; rwa [if_neg hi] at this

theorem InB.mono {s s' : ℤ} {x : Lat} (h : x ∈ InB I m s) (hs : s' ≤ s) : x ∈ InB I m s' :=
  fun i => by
    have := h i
    split_ifs at this ⊢ <;> omega

theorem InB.range {x : Lat} (h : x ∈ InB I m 0) (hm : 0 ≤ m) (i : Fin 3) : 0 ≤ x i ∧ x i ≤ m := by
  have := h i
  split_ifs at this <;> omega

/-- Every point has a depth. -/
theorem exists_lay {x : Lat} (h : x ∈ InB I m 0) (hI : I.Nonempty) :
    ∃ s, 0 ≤ s ∧ x ∈ Lay I m s := by
  obtain ⟨i, hi, hmin⟩ := I.exists_min_image (fun i => min (x i) (m - x i)) hI
  have h1 := InB.in h hi
  refine ⟨min (x i) (m - x i), by omega, fun j => ?_, i, hi, by omega⟩
  split_ifs with hj
  · have := hmin j hj; omega
  · exact InB.out h hj

theorem lay_unique {s s' : ℤ} {x : Lat} (h : x ∈ Lay I m s) (h' : x ∈ Lay I m s') : s = s' := by
  obtain ⟨h1, i, hi, h2⟩ := h
  obtain ⟨h3, j, hj, h4⟩ := h'
  have a1 := InB.in h1 hj; have a2 := InB.in h3 hi
  omega

theorem prj_mem (hD : 0 ≤ D) (hm : 2 * D < m) {s : ℤ} (h0 : 0 ≤ s) (hs : s ≤ D) {x : Lat}
    (h : x ∈ Lay I m s) : prj m D x ∈ Lay I m 0 := by
  obtain ⟨h1, i, hi, h2⟩ := h
  refine ⟨fun j => ?_, i, hi, ?_⟩
  · have := h1 j
    simp only [prj]
    split_ifs at this ⊢ <;> omega
  · simp only [prj]
    split_ifs <;> omega

theorem prj_prj (hD : 0 ≤ D) (hm : 2 * D < m) (x : Lat) : prj m D (prj m D x) = prj m D x := by
  funext i; simp only [prj]; split_ifs <;> omega

/-- `x` and `y` are near the same side. -/
def Near (I : Finset (Fin 3)) (m D : ℤ) (x y : Lat) : Prop :=
  ∃ i ∈ I, (x i ≤ D ∧ y i ≤ D) ∨ (m - D ≤ x i ∧ m - D ≤ y i)

theorem Near.symm {x y : Lat} (h : Near I m D x y) : Near I m D y x := by
  obtain ⟨i, hi, h⟩ := h; exact ⟨i, hi, h.imp And.symm And.symm⟩

theorem near_of_lay {s : ℤ} (hs : s < D) {x y : Lat} (h : x ∈ Lay I m s) (hxy : KAdj x y) :
    Near I m D x y := by
  obtain ⟨-, i, hi, h2⟩ := h
  have := abs_le.1 (hxy i)
  exact ⟨i, hi, by omega⟩

theorem lf_mem (hD : 0 ≤ D) (hm : 2 * D < m) {x y : Lat} (h : x ∈ InB I m 0)
    (hn : Near I m D x y) : lf m D x y ∈ Lay I m 0 := by
  obtain ⟨i, hi, h2⟩ := hn
  refine ⟨fun j => ?_, i, hi, ?_⟩
  · have := h j
    simp only [lf]
    split_ifs at this ⊢ <;> omega
  · simp only [lf]
    split_ifs <;> omega

theorem prj_lf (hD : 0 ≤ D) (hm : 2 * D < m) (x y : Lat) :
    prj m D (lf m D x y) = prj m D x := by
  funext i; simp only [prj, lf]; split_ifs <;> omega

theorem lf_kAdj {x y : Lat} (h : KAdj x y) : KAdj (lf m D x y) (lf m D y x) := fun i => by
  have := abs_le.1 (h i)
  rw [abs_le]; simp only [lf]; split_ifs <;> omega

/-- Where the images differ, they are the points. -/
theorem lf_ne {x y : Lat} {i : Fin 3} (h : lf m D x y i ≠ lf m D y x i) :
    lf m D x y i = x i ∧ lf m D y x i = y i := by
  simp only [lf] at h ⊢; split_ifs at h ⊢ <;> omega

/-- The two images are on the same side. -/
theorem lf_side (hm : 2 * D < m) {x y : Lat} (hn : Near I m D x y) :
    ∃ i ∈ I, lf m D x y i = lf m D y x i ∧ (lf m D x y i = 0 ∨ lf m D x y i = m) := by
  obtain ⟨i, hi, h2⟩ := hn
  refine ⟨i, hi, ?_⟩
  simp only [lf]
  split_ifs <;> omega

theorem lf_nb (x : Lat) (δ : Fin 3 × Bool) :
    lf m D (nb x δ) x = lf m D x (nb x δ) ∨ lf m D (nb x δ) x = nb (lf m D x (nb x δ)) δ := by
  by_cases h : lf m D x (nb x δ) δ.1 = lf m D (nb x δ) x δ.1
  · left
    funext i
    by_cases hi : i = δ.1
    · subst hi; exact h.symm
    · simp only [lf, nb_ne _ _ hi]
  · right
    obtain ⟨h1, h2⟩ := lf_ne h
    funext i
    by_cases hi : i = δ.1
    · subst hi; rw [h2, nb_self, nb_self, h1]
    · rw [nb_ne _ _ hi]; simp only [lf, nb_ne _ _ hi]

/-! ### Straight sets -/

/-- The set does not depend on the coordinates near the ends. -/
def Straight (I : Finset (Fin 3)) (m D : ℤ) (A : Set Lat) : Prop :=
  ∀ x ∈ Lay I m 0, x ∈ A ↔ prj m D x ∈ A

theorem Straight.lf (hD : 0 ≤ D) (hm : 2 * D < m) {A : Set Lat} (hA : Straight I m D A) {x y : Lat}
    (h : x ∈ InB I m 0) (hn : Near I m D x y) : lf m D x y ∈ A ↔ prj m D x ∈ A := by
  rw [hA _ (lf_mem hD hm h hn), prj_lf hD hm]

/-- Inside a straight set, a point is joined to its projection. -/
theorem Straight.conn (hD : 0 ≤ D) (hm : 2 * D < m) {A : Set Lat} (hA : Straight I m D A)
    {x : Lat} (hx : x ∈ Lay I m 0) (hxA : x ∈ A) : Conn (Lay I m 0 ∩ A) x (prj m D x) := by
  -- the coordinates are moved one by one
  have key : ∀ (y : Lat) (j : Fin 3), y ∈ Lay I m 0 → prj m D y = prj m D x →
      Function.update y j (prj m D y j) ∈ Lay I m 0 ∧
      prj m D (Function.update y j (prj m D y j)) = prj m D x ∧
      Conn (Lay I m 0 ∩ A) y (Function.update y j (prj m D y j)) := by
    intro y j hy hyx
    have hr := InB.range hy.1 (by omega) j
    have all : ∀ r, min (y j) (prj m D y j) ≤ r → r ≤ max (y j) (prj m D y j) →
        Function.update y j r ∈ Lay I m 0 ∧ prj m D (Function.update y j r) = prj m D x := by
      intro r h1 h2
      have h3 : prj m D (Function.update y j r) = prj m D y := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp only [prj, Function.update_self] at h1 h2 ⊢
          split_ifs at h1 h2 ⊢ <;> omega
        · simp only [prj, Function.update_of_ne hi]
      refine ⟨⟨fun i => ?_, ?_⟩, h3.trans hyx⟩
      · by_cases hi : i = j
        · subst hi
          have := hy.1 i
          simp only [prj, Function.update_self] at h1 h2 ⊢
          split_ifs at this h1 h2 ⊢ <;> omega
        · rw [Function.update_of_ne hi]; exact hy.1 i
      · obtain ⟨-, i, hi, h4⟩ := hy
        refine ⟨i, hi, ?_⟩
        by_cases hij : i = j
        · subst hij
          simp only [prj, Function.update_self] at h1 h2 ⊢
          split_ifs at h1 h2 <;> omega
        · rwa [Function.update_of_ne hij]
    obtain ⟨a1, a2⟩ := all (prj m D y j) (by omega) (by omega)
    refine ⟨a1, a2, Conn.line y j _ fun r h1 h2 => ?_⟩
    obtain ⟨b1, b2⟩ := all r h1 h2
    exact ⟨b1, (hA _ b1).2 (b2 ▸ (hA x hx).1 hxA)⟩
  obtain ⟨a1, a2, a3⟩ := key x 0 hx rfl
  obtain ⟨b1, b2, b3⟩ := key _ 1 a1 a2
  obtain ⟨c1, c2, c3⟩ := key _ 2 b1 b2
  have := a3.trans (b3.trans c3)
  convert this using 1
  funext i
  fin_cases i
  · simp [prj, Function.update]
  · simp [prj, Function.update]
  · simp [prj, Function.update]

end DetCofPos
