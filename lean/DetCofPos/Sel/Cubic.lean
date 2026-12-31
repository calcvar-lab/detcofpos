import DetCofPos.Sel.King

/-!
# Cocycles on the edges parallel to the axes, and the boundary of a cube

A cochain is a function `a`: `a x i` is its value on the edge from `x` to `up x i`.

* `QCoc W a`: the sum of `a` around each unit square with its four corners in `W` is zero.
* `QTriv W`: every such cochain on `W` is a coboundary.
* `QTriv.kTriv`: if two adjacent points of `W` are always joined by a path of `W` in the box that
  they span, then `QTriv W` gives `KTriv W`.
* `shell_trivial`: let `U` be a part of the boundary of a cube, connected along the axes, that
  contains the first corner. Then its complement in the boundary satisfies `QTriv`.

This is step (4c) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

/-- The sum of `a` around each unit square of `W` is zero. -/
def QCoc (W : Set Lat) (a : Lat → Fin 3 → ZMod 2) : Prop :=
  ∀ x i j, i ≠ j → x ∈ W → up x i ∈ W → up x j ∈ W → up (up x i) j ∈ W →
    a x i + a (up x i) j = a x j + a (up x j) i

/-- `s` is a primitive of `a` on `W`. -/
def QPrim (W : Set Lat) (a : Lat → Fin 3 → ZMod 2) (s : Lat → ZMod 2) : Prop :=
  ∀ x i, x ∈ W → up x i ∈ W → s x + s (up x i) = a x i

/-- Every cochain with sum zero around the squares is a coboundary. -/
def QTriv (W : Set Lat) : Prop := ∀ a, QCoc W a → ∃ s, QPrim W a s

theorem QCoc.mono {W W' : Set Lat} {a : Lat → Fin 3 → ZMod 2} (h : QCoc W' a) (hW : W ⊆ W') :
    QCoc W a := fun x i j hij h1 h2 h3 h4 => h x i j hij (hW h1) (hW h2) (hW h3) (hW h4)

theorem up_comm (x : Lat) {i j : Fin 3} (h : i ≠ j) : up (up x i) j = up (up x j) i := by
  funext k
  by_cases h1 : k = i
  · subst h1; simp [up, h]
  · by_cases h2 : k = j
    · subst h2; simp [up, h1]
    · simp [up, h1, h2]

theorem up_self (x : Lat) (i : Fin 3) : up x i i = x i + 1 := by simp [up]

theorem up_ne (x : Lat) {i j : Fin 3} (h : j ≠ i) : up x i j = x j := by simp [up, h]

theorem up_inj {x y : Lat} {i : Fin 3} (h : up x i = up y i) : x = y := funext fun j => by
  have := congrFun h j
  by_cases hj : j = i
  · subst hj; rw [up_self, up_self] at this; omega
  · rwa [up_ne _ hj, up_ne _ hj] at this

/-- The neighbour of `x` below it along the axis `i`. -/
def dn (x : Lat) (i : Fin 3) : Lat := Function.update x i (x i - 1)

theorem up_dn (x : Lat) (i : Fin 3) : up (dn x i) i = x := by
  funext j; by_cases h : j = i
  · subst h; simp [up, dn]
  · simp [up, dn, h]

theorem dn_up (x : Lat) (i : Fin 3) : dn (up x i) i = x := up_inj (up_dn _ i)

/-! ### Adding a level -/

/-- The sum of the coordinates. -/
def sumL (x : Lat) : ℤ := x 0 + x 1 + x 2

theorem sumL_up (x : Lat) (i : Fin 3) : sumL (up x i) = sumL x + 1 := by
  fin_cases i <;> simp [sumL, up] <;> ring

theorem cub_aux3 : ∀ t t' r r' : ZMod 2, t + t' = r + r' → t + r = t' + r' := by decide
theorem cub_aux4 : ∀ t t' r r' : ZMod 2, t + t' = r + r' → r + t = r' + t' := by decide
theorem cub_aux5 : ∀ t r : ZMod 2, t + r = 0 → t = r := by decide
theorem cub_aux6 : ∀ x y z : ZMod 2, x + y = x + z + (z + y) := by decide
theorem cub_aux2 : ∀ m r f p q u v : ZMod 2, p + u = q + v → m + f = u → r + f = v →
    m + p + r = q := by decide

/-- One level: each new point `x` has a direction `m` such that all its upper neighbours in `W` are
joined to `up x m` by a square of `W`. -/
theorem QTriv.level {W : Set Lat} {n : ℤ} (h : QTriv {x ∈ W | n + 1 ≤ sumL x})
    (hm : ∀ x ∈ W, sumL x = n → ∃ m, ∀ i, i ≠ m → up x i ∈ W → up x m ∈ W ∧ up (up x m) i ∈ W) :
    QTriv {x ∈ W | n ≤ sumL x} := by
  classical
  intro a ha
  obtain ⟨s, hs⟩ := h a (ha.mono fun x hx => ⟨hx.1, by have := hx.2; omega⟩)
  choose! m hm using hm
  refine ⟨fun x => if sumL x = n then s (up x (m x)) + a x (m x) else s x, fun x i hx hxi => ?_⟩
  have hu := sumL_up x i
  have hx2 : n ≤ sumL x := hx.2
  beta_reduce
  rw [if_neg (show sumL (up x i) ≠ n by omega)]
  split_ifs with h1
  · by_cases him : i = m x
    · subst him; rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    · obtain ⟨h2, h3⟩ := hm x hx.1 h1 i him hxi.1
      have e1 := ha x (m x) i (Ne.symm him) hx ⟨h2, by rw [sumL_up]; omega⟩ hxi
        ⟨h3, by rw [sumL_up, sumL_up]; omega⟩
      have e2 := hs (up x (m x)) i ⟨h2, by rw [sumL_up]; omega⟩
        ⟨h3, by rw [sumL_up, sumL_up]; omega⟩
      have e3 := hs (up x i) (m x) ⟨hxi.1, by rw [sumL_up]; omega⟩
        ⟨by rw [up_comm x him]; exact h3, by rw [sumL_up, sumL_up]; omega⟩
      rw [up_comm x him] at e3
      exact cub_aux2 _ _ _ _ _ _ _ e1 e2 e3
  · exact hs x i ⟨hx.1, by omega⟩ ⟨hxi.1, by omega⟩

/-! ### The boundary of a cube -/

/-- The boundary of the cube `[p, q]³`. -/
def shell (p q : ℤ) : Set Lat := {x | (∀ i, p ≤ x i ∧ x i ≤ q) ∧ ∃ i, x i = p ∨ x i = q}

/-- The position of a coordinate: at the lower end, inside, at the upper end. -/
def pos3 (p q t : ℤ) : Fin 3 := if t = p then 0 else if t = q then 2 else 1

/-- The neighbour of `x` in the direction `δ`. -/
def nb (x : Lat) (δ : Fin 3 × Bool) : Lat := if δ.2 then up x δ.1 else dn x δ.1

/-- One can move in the direction `δ` and stay on the boundary. -/
def okD (τ : Fin 3 → Fin 3) (δ : Fin 3 × Bool) : Prop :=
  τ δ.1 ≠ (if δ.2 then 2 else 0) ∧ ∃ j, j ≠ δ.1 ∧ τ j ≠ 1

/-- The square given by two directions lies on the boundary. -/
def okS (τ : Fin 3 → Fin 3) (δ δ' : Fin 3 × Bool) : Prop :=
  δ.1 ≠ δ'.1 ∧ okD τ δ ∧ okD τ δ' ∧ ∃ l, l ≠ δ.1 ∧ l ≠ δ'.1 ∧ τ l ≠ 1

instance (τ : Fin 3 → Fin 3) (δ : Fin 3 × Bool) : Decidable (okD τ δ) := by
  unfold okD; infer_instance

instance (τ : Fin 3 → Fin 3) (δ δ' : Fin 3 × Bool) : Decidable (okS τ δ δ') := by
  unfold okS; infer_instance

/-- The positions of the coordinates of `x`. -/
def posL (p q : ℤ) (x : Lat) : Fin 3 → Fin 3 := fun i => pos3 p q (x i)

theorem nb_self (x : Lat) (δ : Fin 3 × Bool) :
    nb x δ δ.1 = if δ.2 then x δ.1 + 1 else x δ.1 - 1 := by
  unfold nb; split_ifs <;> simp [up, dn]

theorem nb_ne (x : Lat) (δ : Fin 3 × Bool) {j : Fin 3} (h : j ≠ δ.1) : nb x δ j = x j := by
  unfold nb; split_ifs <;> simp [up, dn, h]

theorem pos3_zero {p q t : ℤ} : pos3 p q t = 0 ↔ t = p := by
  unfold pos3; split_ifs <;> simp_all

theorem pos3_two {p q t : ℤ} (h : p < q) : pos3 p q t = 2 ↔ t = q := by
  unfold pos3; split_ifs with h1 h2 <;> simp <;> omega

theorem pos3_one {p q t : ℤ} : pos3 p q t = 1 ↔ t ≠ p ∧ t ≠ q := by
  unfold pos3; split_ifs with h1 h2 <;> simp_all

theorem mem_shell_nb {p q : ℤ} (hpq : p + 2 ≤ q) {x : Lat} (hx : x ∈ shell p q)
    (δ : Fin 3 × Bool) : nb x δ ∈ shell p q ↔ okD (posL p q x) δ := by
  obtain ⟨h1, k, hk⟩ := hx
  have hi := h1 δ.1
  have e1 : (posL p q x δ.1 ≠ if δ.2 then 2 else 0) ↔
      p ≤ nb x δ δ.1 ∧ nb x δ δ.1 ≤ q := by
    rw [nb_self]
    simp only [posL]
    split_ifs with h
    · rw [Ne, pos3_two (by omega)]; omega
    · rw [Ne, pos3_zero]; omega
  have e2 : ∀ j, posL p q x j ≠ 1 ↔ x j = p ∨ x j = q := fun j => by
    simp only [posL]; rw [Ne, pos3_one]; tauto
  unfold okD
  rw [e1]
  simp only [e2]
  constructor
  · rintro ⟨a1, j, hj⟩
    refine ⟨a1 δ.1, ?_⟩
    by_cases h : j = δ.1
    · -- the moved coordinate is at an end after the move, so not before
      subst h
      by_cases hkd : k = δ.1
      · exfalso
        subst hkd
        rw [nb_self] at hj
        have := a1 δ.1
        rw [nb_self] at this
        split_ifs at hj this <;> omega
      · exact ⟨k, hkd, hk⟩
    · exact ⟨j, h, by rwa [nb_ne _ _ h] at hj⟩
  · rintro ⟨a1, j, hj, a2⟩
    refine ⟨fun l => ?_, j, by rwa [nb_ne _ _ hj]⟩
    by_cases h : l = δ.1
    · subst h; exact a1
    · rw [nb_ne _ _ h]; exact h1 l

theorem mem_shell_sq {p q : ℤ} (hpq : p + 2 ≤ q) {x : Lat} (hx : x ∈ shell p q)
    {δ δ' : Fin 3 × Bool} (hδ : δ.1 ≠ δ'.1) :
    (nb x δ ∈ shell p q ∧ nb x δ' ∈ shell p q ∧ nb (nb x δ) δ' ∈ shell p q) ↔
      okS (posL p q x) δ δ' := by
  unfold okS
  rw [← mem_shell_nb hpq hx, ← mem_shell_nb hpq hx, and_iff_right hδ, and_congr_right_iff]
  intro h1
  rw [and_congr_right_iff]
  intro h2
  have e2 : ∀ j, posL p q x j ≠ 1 ↔ x j = p ∨ x j = q := fun j => by
    simp only [posL]; rw [Ne, pos3_one]; tauto
  rw [mem_shell_nb hpq h1]
  unfold okD
  have e3 : ∀ j, posL p q (nb x δ) j ≠ 1 ↔ nb x δ j = p ∨ nb x δ j = q := fun j => by
    simp only [posL]; rw [Ne, pos3_one]; tauto
  have e4 : posL p q (nb x δ) δ'.1 = posL p q x δ'.1 := by
    simp only [posL]; rw [nb_ne _ _ hδ.symm]
  rw [e4, and_iff_right ((mem_shell_nb hpq hx δ').1 h2).1]
  simp only [e2, e3]
  constructor
  · rintro ⟨j, h3, h4⟩
    by_cases h : j = δ.1
    · -- then `x` is at an end for the third coordinate, or for `δ'.1`
      subst h
      obtain ⟨l, l1, l2⟩ := (mem_shell_nb hpq hx δ').1 h2 |>.2
      rw [e2] at l2
      by_cases hl : l = δ.1
      · exfalso
        subst hl
        rw [nb_self] at h4
        have := h1.1 δ.1
        rw [nb_self] at this
        split_ifs at h4 this <;> omega
      · exact ⟨l, hl, l1, l2⟩
    · exact ⟨j, h, h3, by rwa [nb_ne _ _ h] at h4⟩
  · rintro ⟨l, l1, l2, l3⟩
    exact ⟨l, l2, by rwa [nb_ne _ _ l1]⟩

/-- The squares around a point that avoid the direction `δ₀` contain the direction `m`. -/
def fanD (τ : Fin 3 → Fin 3) (δ₀ m : Fin 3 × Bool) : Prop :=
  ∀ δ δ', (δ ≠ δ₀ ∧ δ' ≠ δ₀ ∧ okS τ δ δ') → δ = m ∨ δ' = m

instance (τ : Fin 3 → Fin 3) (δ₀ m : Fin 3 × Bool) : Decidable (fanD τ δ₀ m) := by
  unfold fanD; infer_instance

/-- Around a point, the squares that avoid one direction have a common direction. -/
theorem fan_dir : ∀ (τ : Fin 3 → Fin 3) (δ₀ : Fin 3 × Bool), okD τ δ₀ → ∃ m, fanD τ δ₀ m := by
  decide +kernel

/-- Except at the first corner, the upper neighbours of a point are joined by squares. -/
theorem level_dir : ∀ τ : Fin 3 → Fin 3, (∃ i, τ i ≠ 0) → ∃ m, ∀ i, i ≠ m → okD τ (i, true) →
    okS τ (m, true) (i, true) := by decide +kernel

/-- **The boundary of a cube without its first corner.** -/
theorem shell_corner {p q : ℤ} (hpq : p + 2 ≤ q) : QTriv (shell p q \ {fun _ => p}) := by
  have key : ∀ k : ℕ, QTriv {x ∈ shell p q \ {fun _ => p} | 3 * q + 1 - k ≤ sumL x} := by
    intro k
    induction k with
    | zero =>
      refine fun a _ => ⟨0, fun x i hx _ => ?_⟩
      have h0 := hx.1.1.1 0; have h1 := hx.1.1.1 1; have h2 := hx.1.1.1 2
      have h3 := hx.2
      simp only [sumL] at h3
      omega
    | succ k ih =>
      have e : (3 * q + 1 - (k + 1 : ℕ) : ℤ) + 1 = 3 * q + 1 - k := by push_cast; ring
      rw [← e] at ih
      refine ih.level fun x hx _ => ?_
      have hne : ∃ i, posL p q x i ≠ 0 := by
        by_contra! hcon
        exact hx.2 (funext fun i => pos3_zero.1 (hcon i))
      obtain ⟨m, hm⟩ := level_dir _ hne
      have nc : ∀ y ∈ shell p q, ∀ i, up y i ∉ ({fun _ => p} : Set Lat) := fun y hy i h => by
        have := congrFun (mem_singleton_iff.1 h) i
        rw [up_self] at this
        have := (hy.1 i).1
        omega
      refine ⟨m, fun i him hi => ?_⟩
      have h1 := hm i him ((mem_shell_nb hpq hx.1 (i, true)).1 hi.1)
      obtain ⟨a1, -, a3⟩ := (mem_shell_sq hpq hx.1 (δ := (m, true)) (δ' := (i, true))
        (Ne.symm him)).2 h1
      exact ⟨⟨a1, nc _ hx.1 _⟩, a3, nc _ a1 _⟩
  intro a ha
  obtain ⟨s, hs⟩ := key (3 * (q - p) + 1).toNat a (ha.mono fun x hx => hx.1)
  have big : ∀ x ∈ shell p q, 3 * q + 1 - ((3 * (q - p) + 1).toNat : ℤ) ≤ sumL x := fun x hx => by
    have h0 := hx.1 0; have h1 := hx.1 1; have h2 := hx.1 2
    simp only [sumL]
    omega
  exact ⟨s, fun x i hx hxi => hs x i ⟨hx, big x hx.1⟩ ⟨hxi, big _ hxi.1⟩⟩

/-! ### Adding a point -/

/-- The value of `a` on the edge from `x` in the direction `δ`. -/
def edv (a : Lat → Fin 3 → ZMod 2) (x : Lat) (δ : Fin 3 × Bool) : ZMod 2 :=
  if δ.2 then a x δ.1 else a (dn x δ.1) δ.1

/-- `a` with new values on the edges at `v`. -/
def setAt (a : Lat → Fin 3 → ZMod 2) (v : Lat) (t : Fin 3 × Bool → ZMod 2) (x : Lat) (i : Fin 3) :
    ZMod 2 := if x = v then t (i, true) else if up x i = v then t (i, false) else a x i

theorem up_ne_self (x : Lat) (i : Fin 3) : up x i ≠ x := fun h => by
  have := congrFun h i; rw [up_self] at this; omega

theorem up_up_ne (x : Lat) (i j : Fin 3) : up (up x i) j ≠ x := fun h => by
  have := congrArg sumL h; rw [sumL_up, sumL_up] at this; omega

theorem up_ne_up (x : Lat) {i j : Fin 3} (h : i ≠ j) : up x i ≠ up x j := fun e => by
  have := congrFun e i; rw [up_self, up_ne _ h] at this; omega

/-- A cochain extends to a new point `v` if the relations given by the squares at `v` have a
solution. -/
theorem qCoc_setAt {W : Set Lat} {v : Lat} {a : Lat → Fin 3 → ZMod 2} (ha : QCoc W a)
    {t : Fin 3 × Bool → ZMod 2}
    (ht : ∀ δ δ' : Fin 3 × Bool, δ.1 ≠ δ'.1 → nb v δ ∈ W → nb v δ' ∈ W → nb (nb v δ) δ' ∈ W →
      t δ + t δ' = edv a (nb v δ) δ' + edv a (nb v δ') δ) : QCoc (insert v W) (setAt a v t) := by
  intro x i j hij h1 h2 h3 h4
  have n1 := up_ne_self x i
  have n2 := up_ne_self x j
  have n3 := up_up_ne x i j
  have n4 := up_ne_up x hij
  have n5 := up_ne_self (up x i) j
  have n6 : up (up x i) j ≠ up x j := by rw [up_comm x hij]; exact up_ne_self _ _
  have cm := up_comm x hij
  have mem : ∀ y, y ∈ insert v W → y ≠ v → y ∈ W := fun y hy h => hy.resolve_left h
  by_cases e1 : x = v
  · subst e1
    have := ht (i, true) (j, true) hij (mem _ h2 n1) (mem _ h3 n2) (mem _ h4 n3)
    simp only [nb, edv, if_true] at this
    simp only [setAt, if_true, if_neg n1, if_neg n2, if_neg n3, if_neg (cm ▸ n3)]
    exact cub_aux3 _ _ _ _ this
  by_cases e2 : up x i = v
  · subst e2
    have hd : dn (up x i) i = x := dn_up x i
    have hd' : dn (up (up x i) j) i = up x j := by rw [cm, dn_up]
    have := ht (i, false) (j, true) hij
      (by simp only [nb]; rw [if_neg (by simp), hd]; exact mem _ h1 e1)
      (mem _ h4 n5) (by
        simp only [nb, if_true]; rw [if_neg (by simp), hd]; exact mem _ h3 n4.symm)
    simp only [nb, edv, if_true, Bool.false_eq_true, if_false, hd, hd'] at this
    simp only [setAt, if_true, if_neg e1, if_neg n4.symm, if_neg n5, ← cm]
    exact this
  by_cases e3 : up x j = v
  · subst e3
    have hd : dn (up x j) j = x := dn_up x j
    have hd' : dn (up (up x j) i) j = up x i := by rw [← cm, dn_up]
    have := ht (j, false) (i, true) hij.symm
      (by simp only [nb]; rw [if_neg (by simp), hd]; exact mem _ h1 e1)
      (mem _ (by rw [cm] at h4; exact h4) (by rw [cm] at n6; exact n6)) (by
        simp only [nb, if_true]; rw [if_neg (by simp), hd]; exact mem _ h2 n4)
    simp only [nb, edv, if_true, Bool.false_eq_true, if_false, hd, hd'] at this
    simp only [setAt, if_true, if_neg e1, if_neg n4, if_neg n6]
    exact this.symm
  by_cases e4 : up (up x i) j = v
  · subst e4
    have hd : dn (up (up x i) j) j = up x i := dn_up _ j
    have hd' : dn (up (up x i) j) i = up x j := by rw [cm, dn_up]
    have := ht (j, false) (i, false) hij.symm
      (by simp only [nb]; rw [if_neg (by simp), hd]; exact mem _ h2 e2)
      (by simp only [nb]; rw [if_neg (by simp), hd']; exact mem _ h3 e3)
      (by simp only [nb]; rw [if_neg (by simp), if_neg (by simp), hd, dn_up]; exact mem _ h1 e1)
    simp only [nb, edv, Bool.false_eq_true, if_false, hd, hd', dn_up] at this
    simp only [setAt, if_neg e1, if_neg e2, if_neg e3, if_true, ← cm]
    exact cub_aux4 _ _ _ _ this
  · simp only [setAt, if_neg e1, if_neg e2, if_neg e3, if_neg e4, ← cm]
    exact ha x i j hij (mem _ h1 e1) (mem _ h2 e2) (mem _ h3 e3) (mem _ h4 e4)

/-- **The complement of a connected region that contains the first corner.** -/
theorem shell_trivial {p q : ℤ} (hpq : p + 2 ≤ q) {U : Set Lat} (hU : U ⊆ shell p q)
    (hb : (fun _ => p) ∈ U)
    (hconn : ∀ V ⊆ U, (fun _ => p) ∈ V → (∀ x ∈ V, ∀ δ, nb x δ ∈ U → nb x δ ∈ V) → V = U) :
    QTriv (shell p q \ U) := by
  classical
  have hfin : U.Finite := by
    refine ((Set.finite_Icc (fun _ => p : Lat) fun _ => q).subset fun x hx => ?_)
    exact ⟨fun i => ((hU hx).1 i).1, fun i => ((hU hx).1 i).2⟩
  -- a largest part of `U` for which the result is true
  let good : Set (Finset Lat) := {V | (V : Set Lat) ⊆ U ∧ (fun _ => p) ∈ V ∧
    QTriv (shell p q \ (V : Set Lat))}
  have gfin : good.Finite := (hfin.toFinset.powerset.finite_toSet).subset fun V hV =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx => hfin.mem_toFinset.2 (hV.1 hx))
  have gne : good.Nonempty := ⟨{fun _ => p}, by simpa using hb, by simp, by
    rw [Finset.coe_singleton]; exact shell_corner hpq⟩
  obtain ⟨V, ⟨V1, V2, V3⟩, hmax⟩ := Set.exists_max_image good Finset.card gfin gne
  suffices h : (V : Set Lat) = U by rwa [← h]
  refine hconn _ V1 V2 fun x hx δ hδ => ?_
  by_contra hv
  -- one more point
  set v := nb x δ with hvd
  have hvs := hU hδ
  have hxv : nb v (δ.1, !δ.2) = x := by
    rw [hvd]; unfold nb
    cases h : δ.2 <;> simp [up_dn, dn_up]
  obtain ⟨m, hm⟩ := fan_dir (posL p q v) (δ.1, !δ.2)
    ((mem_shell_nb hpq hvs _).1 (by rw [hxv]; exact hU (V1 hx)))
  have e : shell p q \ (V : Set Lat) =
      insert v (shell p q \ ((insert v V : Finset Lat) : Set Lat)) := by
    ext y
    simp only [mem_sdiff, mem_insert_iff, Finset.coe_insert, not_or]
    by_cases hy : y = v
    · subst hy; simp [hvs, hv]
    · simp [hy]
  have : insert v V ∈ good := by
    refine ⟨?_, Finset.mem_insert_of_mem V2, fun a ha => ?_⟩
    · rw [Finset.coe_insert]; exact insert_subset hδ V1
    obtain ⟨s, hs⟩ := V3 (setAt a v fun δ =>
      if δ = m then 0 else edv a (nb v m) δ + edv a (nb v δ) m) (by
        rw [e]
        refine qCoc_setAt ha fun δ₁ δ₂ h12 h1 h2 h3 => ?_
        have h4 : ∀ δ', nb v δ' ∈ shell p q \ ((insert v V : Finset Lat) : Set Lat) →
            δ' ≠ (δ.1, !δ.2) := by
          rintro δ' h' rfl
          rw [hxv] at h'
          exact h'.2 (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
        have h5 := hm δ₁ δ₂ ⟨h4 _ h1, h4 _ h2,
          (mem_shell_sq hpq hvs h12).1 ⟨h1.1, h2.1, h3.1⟩⟩
        rcases h5 with rfl | rfl
        · rw [if_pos rfl, if_neg fun h => h12 (by rw [h]), zero_add]
        · rw [if_pos rfl, if_neg fun h => h12 (by rw [h]), add_zero, add_comm])
    refine ⟨s, fun y i hy hyi => ?_⟩
    have ne : ∀ z, z ∈ shell p q \ ((insert v V : Finset Lat) : Set Lat) → z ≠ v := by
      rintro z hz rfl
      exact hz.2 (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    have := hs y i (by rw [e]; exact Or.inr hy) (by rw [e]; exact Or.inr hyi)
    rwa [setAt, if_neg (ne y hy), if_neg (ne _ hyi)] at this
  have := hmax _ this
  rw [Finset.card_insert_of_notMem hv] at this
  omega

/-! ### Back to the large adjacency -/

/-- Two adjacent points of `W` are joined by a path along the axes in `W` and in the box that they
span. The first step is given. -/
def Linked (W : Set Lat) : Prop := ∀ x ∈ W, ∀ y ∈ W, KAdj x y → x ≠ y →
  ∃ δ, nb x δ ∈ W ∧ nb x δ δ.1 = y δ.1

theorem IsKCoc.self {N : Set Lat} {c : Lat → Lat → ZMod 2} (h : IsKCoc N c) {x : Lat}
    (hx : x ∈ N) : c x x = 0 := by
  have := h x hx x hx x hx (KAdj.refl x) (KAdj.refl x) (KAdj.refl x)
  rw [CharTwo.add_self_eq_zero] at this
  exact this.symm

theorem IsKCoc.symm {N : Set Lat} {c : Lat → Lat → ZMod 2} (h : IsKCoc N c) {x y : Lat}
    (hx : x ∈ N) (hy : y ∈ N) (hxy : KAdj x y) : c x y = c y x := by
  have := h x hx y hy x hx hxy hxy.symm (KAdj.refl x)
  rw [h.self hx] at this
  exact cub_aux5 _ _ this

theorem kAdj_nb (x : Lat) (δ : Fin 3 × Bool) : KAdj x (nb x δ) := fun i => by
  by_cases h : i = δ.1
  · subst h; rw [nb_self]; split_ifs <;> simp
  · rw [nb_ne _ _ h]; simp

theorem QTriv.kTriv {W : Set Lat} (h : QTriv W) (hW : Linked W) : KTriv W := by
  classical
  intro c hc
  have kup : ∀ x i, KAdj x (up x i) := fun x i => kAdj_nb x (i, true)
  obtain ⟨s, hs⟩ := h (fun x i => c x (up x i)) (by
    intro x i j hij h1 h2 h3 h4
    have k : KAdj x (up (up x i) j) := fun l => by
      by_cases hl : l = i
      · subst hl; rw [up_ne _ hij, up_self]; simp
      · by_cases hl' : l = j
        · subst hl'; rw [up_self, up_ne _ hl]; simp
        · rw [up_ne _ hl', up_ne _ hl]; simp
    have a1 := hc x h1 _ h2 _ h4 (kup _ _) (kup _ _) k
    have a2 := hc x h1 _ h3 _ h4 (kup _ _) (by rw [up_comm x hij]; exact kup _ _) k
    beta_reduce
    rw [a1, ← a2, up_comm x hij])
  have edge : ∀ x δ, x ∈ W → nb x δ ∈ W → s x + s (nb x δ) = c x (nb x δ) := by
    rintro x ⟨i, σ⟩ hx hn
    cases σ
    · have := hs (dn x i) i hn (by rw [up_dn]; exact hx)
      rw [up_dn] at this
      have e : nb x (i, false) = dn x i := rfl
      rw [e] at hn ⊢
      rw [add_comm, this]
      beta_reduce
      rw [up_dn]
      refine hc.symm hn hx ?_
      have := kup (dn x i) i
      rwa [up_dn] at this
    · exact hs x i hx hn
  have key : ∀ n : ℕ, ∀ x ∈ W, ∀ y ∈ W, KAdj x y →
      (Finset.univ.filter fun i => x i ≠ y i).card = n → s x + s y = c x y := by
    intro n
    induction n with
    | zero =>
      intro x hx y hy _ hn
      have : x = y := funext fun i => by
        by_contra hi
        have h1 : i ∈ Finset.univ.filter fun i => x i ≠ y i := by simpa using hi
        rw [Finset.card_eq_zero.1 hn] at h1
        exact absurd h1 (Finset.notMem_empty _)
      subst this
      rw [CharTwo.add_self_eq_zero, hc.self hx]
    | succ n ih =>
      intro x hx y hy hxy hn
      have hne : x ≠ y := by rintro rfl; simp at hn
      obtain ⟨δ, h1, h2⟩ := hW x hx y hy hxy hne
      have h3 : KAdj (nb x δ) y := fun i => by
        by_cases h : i = δ.1
        · subst h; rw [h2]; simp
        · rw [nb_ne _ _ h]; exact hxy i
      have h4 : (Finset.univ.filter fun i => x i ≠ y i).erase δ.1 =
          Finset.univ.filter fun i => nb x δ i ≠ y i := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : i = δ.1
        · subst h; simp [h2]
        · rw [nb_ne _ _ h]; simp [h]
      have h5 : δ.1 ∈ Finset.univ.filter fun i => x i ≠ y i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← h2, nb_self]; split_ifs <;> omega
      have h6 := ih (nb x δ) h1 y hy h3 (by rw [← h4, Finset.card_erase_of_mem h5, hn]; rfl)
      rw [← hc x hx _ h1 y hy (kAdj_nb x δ) h3 hxy, ← h6, ← edge x δ hx h1]
      exact cub_aux6 _ _ _
  exact ⟨s, fun x hx y hy hxy => key _ x hx y hy hxy rfl⟩

end DetCofPos
