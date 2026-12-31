import DetCofPos.Sel.Pattern

/-!
# The pieces of the filling of a cube have no first cohomology

* `QTriv.push`: points can be added to a set, each one with a direction towards the old set.
* `Pattern.qTriv`: the filling of `Γ c` in a cube has no first cohomology. The points at depth `d c`
  are given by `shell_trivial`, and the other layers are added one by one, first the points on the
  faces, then the points on the edges.
* `Pattern.conn`: the filling of `Γ c` is connected when `H c` is connected.

This is a part of steps (4b) and (4d) of the proof of Theorem 2.1 of [v2] without the theorem of
Bing.
-/

open Set

namespace DetCofPos

/-! ### Adding points -/

theorem nb_comm (x : Lat) {δ ε : Fin 3 × Bool} (h : δ.1 ≠ ε.1) :
    nb (nb x δ) ε = nb (nb x ε) δ := by
  funext l
  by_cases h1 : l = δ.1
  · subst h1; rw [nb_ne _ _ h, nb_self, nb_self, nb_ne _ _ h]
  · rw [nb_ne _ δ h1]
    by_cases h2 : l = ε.1
    · subst h2; rw [nb_self, nb_self, nb_ne _ _ h1]
    · rw [nb_ne _ _ h2, nb_ne _ _ h2, nb_ne _ _ h1]

theorem edv_opp (a : Lat → Fin 3 → ZMod 2) (x : Lat) (δ : Fin 3 × Bool) :
    edv a (nb x δ) (opp δ) = edv a x δ := by
  obtain ⟨i, σ⟩ := δ
  cases σ <;> simp [edv, nb, opp, dn_up]

theorem QPrim.nb {W : Set Lat} {a : Lat → Fin 3 → ZMod 2} {s : Lat → ZMod 2} (h : QPrim W a s)
    {x : Lat} (hx : x ∈ W) {δ : Fin 3 × Bool} (hδ : nb x δ ∈ W) :
    s x + s (nb x δ) = edv a x δ := by
  obtain ⟨i, σ⟩ := δ
  cases σ
  · have := h (dn x i) i (by simpa [DetCofPos.nb] using hδ) (by rw [up_dn]; exact hx)
    rw [up_dn] at this
    simpa [DetCofPos.nb, edv, add_comm] using this
  · simpa [DetCofPos.nb, edv] using h x i hx (by simpa [DetCofPos.nb] using hδ)

theorem QPrim.of_nb {W : Set Lat} {a : Lat → Fin 3 → ZMod 2} {s : Lat → ZMod 2}
    (h : ∀ x ∈ W, ∀ δ, DetCofPos.nb x δ ∈ W → s x + s (DetCofPos.nb x δ) = edv a x δ) : QPrim W a s :=
  fun x i hx hi => by
    have := h x hx (i, true) (by simpa [DetCofPos.nb] using hi)
    simpa [DetCofPos.nb, edv] using this

theorem fil_aux1 : ∀ a b c d : ZMod 2, a + b = c + d → a + c = b + d := by decide
theorem fil_aux3 : ∀ a b c d : ZMod 2, a + b = c + d → d + b = c + a := by decide

theorem QCoc.nb {W : Set Lat} {a : Lat → Fin 3 → ZMod 2} (h : QCoc W a) {x : Lat}
    {δ ε : Fin 3 × Bool} (hne : δ.1 ≠ ε.1) (h1 : x ∈ W) (h2 : DetCofPos.nb x δ ∈ W)
    (h3 : DetCofPos.nb x ε ∈ W) (h4 : DetCofPos.nb (DetCofPos.nb x δ) ε ∈ W) :
    edv a x δ + edv a (DetCofPos.nb x δ) ε = edv a x ε + edv a (DetCofPos.nb x ε) δ := by
  have dc : ∀ (y : Lat) {i j : Fin 3}, i ≠ j → dn (dn y i) j = dn (dn y j) i :=
    fun y i j hij => nb_comm y (δ := (i, false)) (ε := (j, false)) hij
  have ud : ∀ (y : Lat) {i j : Fin 3}, i ≠ j → up (dn y i) j = dn (up y j) i :=
    fun y i j hij => nb_comm y (δ := (i, false)) (ε := (j, true)) hij
  obtain ⟨i, σ⟩ := δ
  obtain ⟨j, τ⟩ := ε
  simp only at hne
  cases σ <;> cases τ <;> simp only [DetCofPos.nb, edv, if_true, Bool.false_eq_true, if_false] at *
  · have := h (dn (dn x i) j) i j hne h4 (by rw [dc x hne, up_dn]; exact h3)
      (by rw [up_dn]; exact h2) (by rw [dc x hne, up_dn, up_dn]; exact h1)
    rw [up_dn, dc x hne, up_dn] at this
    rw [dc x hne]
    rw [add_comm, ← this, add_comm]
  · have := h (dn x i) i j hne h2 (by rw [up_dn]; exact h1) h4 (by rw [up_dn]; exact h3)
    rw [up_dn, ud x hne] at this
    exact fil_aux1 _ _ _ _ this
  · have := h (dn x j) i j hne h3 (by rw [ud x hne.symm]; exact h4) (by rw [up_dn]; exact h1)
      (by rw [ud x hne.symm, up_dn]; exact h2)
    rw [up_dn, ud x hne.symm] at this
    exact fil_aux3 _ _ _ _ this
  · exact h x i j hne h1 h2 h3 h4

/-- **Adding points.** Each new point `x` has a direction `dir x` towards the old set, and the
square given by `dir x` and by another direction lies in the new set. -/
theorem QTriv.push {V W : Set Lat} (hV : QTriv V) (hVW : V ⊆ W) (dir : Lat → Fin 3 × Bool)
    (h1 : ∀ x ∈ W, x ∉ V → nb x (dir x) ∈ V)
    (h2 : ∀ x ∈ W, x ∉ V → ∀ ε, ε ≠ dir x → nb x ε ∈ W →
      nb (nb x ε) (dir x) ∈ V ∧ (nb x ε ∉ V → dir (nb x ε) = dir x)) : QTriv W := by
  classical
  intro a ha
  obtain ⟨s, hs⟩ := hV a (ha.mono hVW)
  let s' : Lat → ZMod 2 := fun x => if x ∈ V then s x else s (nb x (dir x)) + edv a x (dir x)
  have old : ∀ x ∈ V, s' x = s x := fun x hx => if_pos hx
  have new : ∀ x, x ∉ V → s' x = s (nb x (dir x)) + edv a x (dir x) := fun x hx => if_neg hx
  have key : ∀ x ∈ W, x ∉ V → ∀ ε, nb x ε ∈ W → s' x + s' (nb x ε) = edv a x ε := by
    intro x hx hxV ε hε
    have hp := h1 x hx hxV
    by_cases he : ε = dir x
    · subst he
      rw [new x hxV, old _ hp]
      exact (by decide : ∀ p q : ZMod 2, p + q + p = q) _ _
    · obtain ⟨hq, hdir⟩ := h2 x hx hxV ε he hε
      have hne : (dir x).1 ≠ ε.1 := fun h => by
        have : dir x = opp ε := by
          refine Prod.ext h ?_
          have : ε.2 ≠ (dir x).2 := fun h' => he (Prod.ext h.symm h')
          revert this; simp only [opp]; cases ε.2 <;> cases (dir x).2 <;> simp
        rw [this, nb_opp] at hq
        exact hxV hq
      have hq' : nb (nb x (dir x)) ε ∈ V := by rw [nb_comm x hne]; exact hq
      have sq := ha.nb hne hx (hVW hp) hε (hVW hq')
      have e1 := hs.nb hp hq'
      rw [nb_comm x hne] at e1
      have e2 : s' (nb x ε) = s (nb (nb x ε) (dir x)) + edv a (nb x ε) (dir x) := by
        by_cases hy : nb x ε ∈ V
        · rw [old _ hy, ← hs.nb hy hq]
          exact (by decide : ∀ p q : ZMod 2, p = q + (p + q)) _ _
        · rw [new _ hy, hdir hy]
      rw [new x hxV, e2]
      rw [← e1] at sq
      exact (by decide : ∀ p q u v w : ZMod 2, u + (p + q) = w + v → p + u + (q + v) = w)
        _ _ _ _ _ sq
  refine ⟨s', QPrim.of_nb fun x hx δ hδ => ?_⟩
  by_cases hxV : x ∈ V
  · by_cases hyV : nb x δ ∈ V
    · rw [old x hxV, old _ hyV]; exact hs.nb hxV hyV
    · have := key _ hδ hyV (opp δ) (by rw [nb_opp]; exact hx)
      rw [nb_opp, edv_opp] at this
      rw [add_comm]; exact this
  · exact key x hx hxV δ hδ

/-! ### Moving a layer -/

variable {I : Finset (Fin 3)} {m D : ℤ}

/-- The point at depth at least `s` nearest to `x`. -/
def clp (I : Finset (Fin 3)) (m s : ℤ) (x : Lat) : Lat :=
  fun i => if i ∈ I then max s (min (m - s) (x i)) else 0

/-- The point of the boundary above a point at depth `s`. -/
def lftB (I : Finset (Fin 3)) (m s : ℤ) (x : Lat) : Lat :=
  fun i => if i ∈ I then (if x i = s then 0 else if x i = m - s then m else x i) else 0

theorem clp_mem {s : ℤ} (hs : 0 ≤ s) (hm : 2 * s < m) {x : Lat} (hx : x ∈ Lay I m 0) :
    clp I m s x ∈ Lay I m s := by
  obtain ⟨h1, i, hi, h2⟩ := hx
  refine ⟨fun j => ?_, i, hi, ?_⟩
  · simp only [clp]; split_ifs <;> omega
  · simp only [clp, if_pos hi]; omega

theorem prj_clp {s : ℤ} (hs : 0 ≤ s) (hD : s ≤ D) (hm : 2 * D < m) {x : Lat}
    (hx : x ∈ InB I m 0) : prj m D (clp I m s x) = prj m D x := by
  funext i
  have := hx i
  simp only [prj, clp]
  split_ifs at this ⊢ <;> omega

theorem clp_nb {s : ℤ} (hm : 2 * s < m) (x : Lat) (δ : Fin 3 × Bool) :
    clp I m s (nb x δ) = clp I m s x ∨ clp I m s (nb x δ) = nb (clp I m s x) δ := by
  by_cases h : clp I m s (nb x δ) δ.1 = clp I m s x δ.1
  · left
    funext l
    by_cases hl : l = δ.1
    · subst hl; exact h
    · simp only [clp, nb_ne _ _ hl]
  · right
    funext l
    by_cases hl : l = δ.1
    · subst hl
      rw [nb_self]
      have h3 := nb_self x δ
      simp only [clp] at h ⊢
      split_ifs at h h3 ⊢ <;> omega
    · rw [nb_ne _ _ hl]; simp only [clp, nb_ne _ _ hl]

theorem lftB_mem {s : ℤ} (hs : 0 ≤ s) (hm : 2 * s < m) {x : Lat} (hx : x ∈ Lay I m s) :
    lftB I m s x ∈ Lay I m 0 := by
  obtain ⟨h1, i, hi, h2⟩ := hx
  refine ⟨fun j => ?_, i, hi, ?_⟩
  · have := h1 j
    simp only [lftB]; split_ifs at this ⊢ <;> omega
  · simp only [lftB, if_pos hi]; split_ifs <;> omega

theorem clp_lftB {s : ℤ} (hs : 0 ≤ s) (hm : 2 * s < m) {x : Lat} (hx : x ∈ Lay I m s) :
    clp I m s (lftB I m s x) = x := by
  funext i
  have := hx.1 i
  simp only [clp, lftB]
  split_ifs at this ⊢ <;> omega

/-- A path of the boundary can be moved to depth `s`. -/
theorem Conn.clp {s : ℤ} (hs : 0 ≤ s) (hD : s ≤ D) (hm : 2 * D < m) {A : Set Lat}
    (hA : A ⊆ Lay I m 0) (hstr : Straight I m D A) {x y : Lat} (hx : x ∈ A) (h : Conn A x y) :
    Conn {z | z ∈ Lay I m s ∧ prj m D z ∈ A} (DetCofPos.clp I m s x) (DetCofPos.clp I m s y) := by
  have := h {z | z ∈ A ∧ Conn {z | z ∈ Lay I m s ∧ prj m D z ∈ A} (DetCofPos.clp I m s x)
    (DetCofPos.clp I m s z)} ⟨hx, Conn.refl _ _⟩ fun z hz δ hδ => ⟨hδ, hz.2.trans ?_⟩
  · exact this.2
  · have h1 := clp_mem hs (by omega : 2 * s < m) (hA hδ)
    have h2 : prj m D (DetCofPos.clp I m s (nb z δ)) ∈ A := by
      rw [prj_clp hs hD hm (hA hδ).1]; exact (hstr _ (hA hδ)).1 hδ
    rcases clp_nb (I := I) (m := m) (s := s) (by omega) z δ with e | e
    · rw [e]; exact Conn.refl _ _
    · rw [e] at h1 h2 ⊢; exact Conn.step ⟨h1, h2⟩

/-- A connected straight set of the boundary is connected at depth `s`. -/
theorem conn_lay {s : ℤ} (hs : 0 ≤ s) (hD : s ≤ D) (hm : 2 * D < m) {A : Set Lat}
    (hA : A ⊆ Lay I m 0) (hstr : Straight I m D A) (h : ∀ x ∈ A, ∀ y ∈ A, Conn A x y) {x y : Lat}
    (hx : x ∈ Lay I m s ∧ prj m D x ∈ A) (hy : y ∈ Lay I m s ∧ prj m D y ∈ A) :
    Conn {z | z ∈ Lay I m s ∧ prj m D z ∈ A} x y := by
  have key : ∀ x, x ∈ Lay I m s ∧ prj m D x ∈ A → lftB I m s x ∈ A := fun x hx => by
    have h1 := lftB_mem hs (by omega) hx.1
    rw [hstr _ h1, ← prj_clp hs hD hm h1.1, clp_lftB hs (by omega) hx.1]
    exact hx.2
  have := (h _ (key x hx) _ (key y hy)).clp hs hD hm hA hstr (key x hx)
  rwa [clp_lftB hs (by omega) hx.1, clp_lftB hs (by omega) hy.1] at this

/-! ### The filling -/

namespace Pattern

variable {ι : Type*} {Q : Pattern I m D ι} {d : ι → ℤ}

/-- The plateau. -/
theorem P_inB (hd : Q.IsDepth d) (c : ι) :
    {x ∈ Q.P d c | x ∈ InB I m (d c)} = {x | x ∈ Lay I m (d c) ∧ prj m D x ∈ Q.H c} := by
  have hm := Q.hm; have h1 := hd.one c; have h2 := hd.top c
  ext x
  constructor
  · rintro ⟨⟨s, s0, s1, xL, xH, -⟩, hx⟩
    obtain ⟨-, i, hi, h⟩ := id xL
    have := InB.in hx hi
    obtain rfl : s = d c := by omega
    exact ⟨xL, xH⟩
  · rintro ⟨xL, xH⟩
    exact ⟨⟨d c, by omega, le_rfl, xL, xH, Or.inr rfl⟩, xL.1⟩

/-- One step inwards from a point at depth less than `d c`. -/
theorem P_inward (hd : Q.IsDepth d) {c : ι} {k : ℤ} (k0 : 0 ≤ k) (hk : k < d c) {x : Lat}
    (hx : x ∈ Q.P d c) (hxk : x ∈ InB I m k) {i : Fin 3} (hi : i ∈ I) (h : x i = k ∨ x i = m - k) :
    nb x (i, decide (x i = k)) ∈ Q.P d c ∧ nb x (i, decide (x i = k)) ∈ InB I m k ∧
      prj m D x ∈ Q.Γ c := by
  have hm := Q.hm; have h2 := hd.top c
  obtain ⟨s, s0, s1, xL, xH, xΓ⟩ := hx
  have e0 : s = k := lay_unique xL ⟨hxk, i, hi, h⟩
  subst e0
  have hΓ := xΓ.resolve_right (by omega)
  have e1 : nb x (i, decide (x i = s)) i = if x i = s then x i + 1 else x i - 1 := by
    rw [show nb x (i, decide (x i = s)) i = _ from nb_self x (i, decide (x i = s))]; simp
  have e2 : ∀ l, l ≠ i → nb x (i, decide (x i = s)) l = x l := fun l hl => nb_ne _ _ hl
  have hB : nb x (i, decide (x i = s)) ∈ InB I m s := fun l => by
    have := hxk l
    by_cases hl : l = i
    · subst hl; rw [e1]; split_ifs at this ⊢ <;> omega
    · rw [e2 l hl]; exact this
  have hp : prj m D (nb x (i, decide (x i = s))) = prj m D x := by
    funext l
    by_cases hl : l = i
    · subst hl; simp only [prj, e1]; split_ifs <;> omega
    · simp only [prj, e2 l hl]
  obtain ⟨r, r0, rL⟩ := exists_lay (InB.mono hB s0) ⟨i, hi⟩
  have := InB.in rL.1 hi
  rw [e1] at this
  refine ⟨⟨r, r0, ?_, rL, by rw [hp]; exact xH, Or.inl (by rw [hp]; exact hΓ)⟩, hB, hΓ⟩
  split_ifs at this <;> omega

/-- **The filling is connected** when `H c` is. -/
theorem conn (hd : Q.IsDepth d) {c : ι} (hH : ∀ x ∈ Q.H c, ∀ y ∈ Q.H c, Conn (Q.H c) x y)
    {x y : Lat} (hx : x ∈ Q.P d c) (hy : y ∈ Q.P d c) : Conn (Q.P d c) x y := by
  have hm := Q.hm; have h1 := hd.one c; have h2 := hd.top c
  -- every point is joined to the plateau
  have key : ∀ n : ℕ, ∀ x ∈ Q.P d c, x ∈ InB I m (d c - n) → (n : ℤ) ≤ d c →
      ∃ y ∈ {x ∈ Q.P d c | x ∈ InB I m (d c)}, Conn (Q.P d c) x y := by
    intro n
    induction n with
    | zero => intro x hx hB _; exact ⟨x, ⟨hx, by simpa using hB⟩, Conn.refl _ _⟩
    | succ n ih =>
      -- the coordinates at an end are moved one by one
      have step : ∀ t : ℕ, ∀ x ∈ Q.P d c, x ∈ InB I m (d c - (n + 1 : ℕ)) →
          ((n + 1 : ℕ) : ℤ) ≤ d c →
          (I.filter fun i => x i = d c - (n + 1 : ℕ) ∨ x i = m - (d c - (n + 1 : ℕ))).card ≤ t →
          ∃ y ∈ {x ∈ Q.P d c | x ∈ InB I m (d c)}, Conn (Q.P d c) x y := by
        intro t
        induction t with
        | zero =>
          intro x hx hB hn ht
          refine ih x hx (fun i => ?_) (by push_cast at hn; omega)
          have h3 := hB i
          have h4 := Finset.card_eq_zero.1 (Nat.le_zero.1 ht)
          have h5 : i ∈ I → ¬ (x i = d c - (n + 1 : ℕ) ∨ x i = m - (d c - (n + 1 : ℕ))) :=
            fun hi h => by
              exact (Finset.filter_eq_empty_iff.1 h4) hi h
          push_cast at h3 h5
          split_ifs at h3 ⊢ with hi
          · have := h5 hi; omega
          · exact h3
        | succ t iht =>
          intro x hx hB hn ht
          by_cases he : ∃ i ∈ I, x i = d c - (n + 1 : ℕ) ∨ x i = m - (d c - (n + 1 : ℕ))
          · obtain ⟨i, hi, h⟩ := he
            obtain ⟨g1, g2, -⟩ := P_inward hd (by omega) (by push_cast; omega) hx hB hi h
            obtain ⟨y, hy, hxy⟩ := iht _ g1 g2 hn (by
              refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) ht)
              refine (Finset.ssubset_iff_of_subset fun l hl => ?_).2
                ⟨i, Finset.mem_filter.2 ⟨hi, h⟩, fun hl => ?_⟩
              · obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hl
                by_cases hli : l = i
                · subst hli; exact Finset.mem_filter.2 ⟨hi, h⟩
                · rw [nb_ne _ _ hli] at a2; exact Finset.mem_filter.2 ⟨a1, a2⟩
              · obtain ⟨-, a2⟩ := Finset.mem_filter.1 hl
                rw [show nb x (i, decide (x i = d c - (n + 1 : ℕ))) i = _ from
                  nb_self x (i, decide (x i = d c - (n + 1 : ℕ)))] at a2
                simp only [decide_eq_true_eq] at a2
                split_ifs at a2 <;> push_cast at * <;> omega)
            exact ⟨y, hy, (Conn.step g1).trans hxy⟩
          · refine iht x hx hB hn ?_
            rw [Finset.filter_eq_empty_iff.2 fun i hi h => he ⟨i, hi, h⟩]; simp
      exact fun x hx hB hn => step _ x hx hB hn le_rfl
  have all : ∀ x ∈ Q.P d c, ∃ y ∈ {x ∈ Q.P d c | x ∈ InB I m (d c)}, Conn (Q.P d c) x y :=
    fun x hx => key (d c).toNat x hx (by
      obtain ⟨s, s0, -, xL, -⟩ := hx
      exact InB.mono xL.1 (by omega)) (by omega)
  obtain ⟨x', hx', cx⟩ := all x hx
  obtain ⟨y', hy', cy⟩ := all y hy
  have e := P_inB hd c
  have hx2 := hx'; have hy2 := hy'
  rw [e] at hx2 hy2
  have := conn_lay (by omega) (by omega) hm (A := Q.H c) (fun _ h => h.1) (straight_H c) hH hx2 hy2
  refine cx.trans ((this.mono ?_).trans (cy.symm hy))
  exact fun z hz => ((Set.ext_iff.1 e z).2 hz).1

/-! ### The filling in a cube -/

theorem lay_univ (m s : ℤ) : Lay Finset.univ m s = shell s (m - s) := by
  ext x; simp [Lay, InB, shell]

/-- The outer region is connected. -/
theorem U_conn_U (c : ι) {x y : Lat} (hx : x ∈ Q.U c) (hy : y ∈ Q.U c) : Conn (Q.U c) x y := by
  have key : ∀ y ∈ Q.U c, Conn (Q.U c) (fun _ => 0) y := fun y hy => by
    have := hy.2 {z | z ∈ Q.U c ∧ Conn (Q.U c) (fun _ => 0) z} ⟨Q.zero_mem_U c, Conn.refl _ _⟩
      fun z hz δ hδ => by
        have h1 := U_step hz.1 hδ.1 hδ.2
        exact ⟨h1, hz.2.trans (Conn.step h1)⟩
    exact this.2
  exact ((key x hx).symm (Q.zero_mem_U c)).trans (key y hy)

/-- The first index with the property `E`. -/
def fstI (E : Fin 3 → Prop) [DecidablePred E] : Fin 3 := if E 0 then 0 else if E 1 then 1 else 2

theorem fstI_spec {E : Fin 3 → Prop} [DecidablePred E] (h : ∃ i, E i) : E (fstI E) := by
  obtain ⟨i, hi⟩ := h
  unfold fstI
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · fin_cases i
    exacts [absurd hi h0, absurd hi h1, hi]

theorem fstI_congr {E E' : Fin 3 → Prop} [DecidablePred E] [DecidablePred E']
    (h : ∀ i, E i ↔ E' i) : fstI E = fstI E' := by
  unfold fstI; simp only [h]

theorem fin3_two : ∀ a z l l' : Fin 3, a ≠ z → l ≠ a → l ≠ z → l' ≠ a → l' ≠ z → l = l' := by
  decide

/-- One layer. -/
theorem qTriv_layer {Q : Pattern Finset.univ m D ι} (hd : Q.IsDepth d) {c : ι} {k : ℤ}
    (k0 : 0 ≤ k) (hk : k < d c) (h : QTriv {x ∈ Q.P d c | x ∈ InB Finset.univ m (k + 1)}) :
    QTriv {x ∈ Q.P d c | x ∈ InB Finset.univ m k} := by
  have hm := Q.hm; have h2 := hd.top c
  let W : Set Lat := {x ∈ Q.P d c | x ∈ InB Finset.univ m k}
  let E : Lat → Fin 3 → Prop := fun x i => x i = k ∨ x i = m - k
  have : ∀ x, DecidablePred (E x) := fun x i => by simp only [E]; infer_instance
  let dir : Lat → Fin 3 × Bool := fun x => (fstI (E x), decide (x (fstI (E x)) = k))
  let A : Set Lat := {x ∈ W | ∀ i j, E x i → E x j → i = j}
  have rg : ∀ x ∈ W, ∀ i, k ≤ x i ∧ x i ≤ m - k := fun x hx i => InB.in hx.2 (Finset.mem_univ i)
  -- a point without end is deeper
  have deep : ∀ x ∈ W, (∀ i, ¬ E x i) → x ∈ {x ∈ Q.P d c | x ∈ InB Finset.univ m (k + 1)} := by
    intro x hx hE
    refine ⟨hx.1, fun i => ?_⟩
    have h1 := rg x hx i
    have h3 := hE i
    simp only [E] at h3
    rw [if_pos (Finset.mem_univ i)]; omega
  have deep' : ∀ x ∈ {x ∈ Q.P d c | x ∈ InB Finset.univ m (k + 1)}, x ∈ W ∧ ∀ i, ¬ E x i := by
    intro x hx
    refine ⟨⟨hx.1, InB.mono hx.2 (by omega)⟩, fun i hi => ?_⟩
    have h1 := InB.in hx.2 (Finset.mem_univ i)
    simp only [E] at hi; omega
  -- a point has a coordinate that is not at an end
  have free : ∀ x ∈ W, ∃ i, ¬ E x i := by
    intro x hx
    by_cases hE : ∃ i, E x i
    · obtain ⟨i, hi⟩ := hE
      obtain ⟨-, -, hΓ⟩ := P_inward hd k0 hk hx.1 hx.2 (Finset.mem_univ i) hi
      obtain ⟨j, -, h3, h4⟩ := Q.cor c _ hΓ
      refine ⟨j, fun hj => ?_⟩
      simp only [E] at hj; simp only [prj] at h3 h4
      split_ifs at h3 h4 <;> omega
    · exact ⟨0, fun h => hE ⟨0, h⟩⟩
  -- the step inwards
  have inw : ∀ x ∈ W, ∀ i, E x i → nb x (i, decide (x i = k)) ∈ W ∧
      ∀ l, E (nb x (i, decide (x i = k))) l → l ≠ i ∧ E x l := by
    intro x hx i hi
    obtain ⟨h3, h4, -⟩ := P_inward hd k0 hk hx.1 hx.2 (Finset.mem_univ i) hi
    refine ⟨⟨h3, h4⟩, fun l hl => ?_⟩
    by_cases hli : l = i
    · subst hli
      exfalso
      simp only [E] at hl hi
      rw [show nb x (l, decide (x l = k)) l = _ from nb_self x (l, decide (x l = k))] at hl
      simp only [decide_eq_true_eq] at hl
      split_ifs at hl <;> omega
    · refine ⟨hli, ?_⟩
      simp only [E] at hl ⊢
      rwa [nb_ne x (i, decide (x i = k)) hli] at hl
  -- the other steps do not move the coordinate at the end
  have oth : ∀ x ∈ W, ∀ ε, nb x ε ∈ W → ∀ i, E x i → ε ≠ (i, decide (x i = k)) → i ≠ ε.1 := by
    rintro x - ε hy i hi hε rfl
    have h3 := rg _ hy ε.1
    rw [nb_self] at h3
    refine hε (Prod.ext rfl ?_)
    simp only [E] at hi
    cases h4 : ε.2 <;> simp only [h4, Bool.false_eq_true, if_true, if_false] at h3 <;>
      simp <;> omega
  have hWA : A ⊆ W := fun _ h => h.1
  -- first the points with one coordinate at an end
  have hA : QTriv A := by
    refine h.push (W := A)
      (fun x hx => ⟨(deep' x hx).1, fun i _ hi => absurd hi ((deep' x hx).2 i)⟩)
      dir (fun x hx hxV => ?_) fun x hx hxV ε hε hy => ?_
    · have hE : ∃ i, E x i := by by_contra! hcon; exact hxV (deep x hx.1 hcon)
      have h3 := fstI_spec hE
      obtain ⟨h4, h5⟩ := inw x hx.1 _ h3
      exact deep _ h4 fun l hl => (h5 l hl).1 (hx.2 _ _ (h5 l hl).2 h3)
    · have hE : ∃ i, E x i := by by_contra! hcon; exact hxV (deep x hx.1 hcon)
      have h3 := fstI_spec hE
      have h4 := oth x hx.1 ε hy.1 _ h3 hε
      have h5 : nb x ε (fstI (E x)) = x (fstI (E x)) := nb_ne _ _ h4
      have h6 : E (nb x ε) (fstI (E x)) := by simp only [E] at h3 ⊢; rw [h5]; exact h3
      have h7 : fstI (E (nb x ε)) = fstI (E x) := hy.2 _ _ (fstI_spec ⟨_, h6⟩) h6
      have h8 : dir (nb x ε) = dir x := by simp only [dir]; rw [h7, h5]
      refine ⟨?_, fun _ => h8⟩
      obtain ⟨g1, g2⟩ := inw _ hy.1 _ h6
      rw [h5] at g1 g2
      exact deep _ g1 fun l hl => (g2 l hl).1 (hy.2 _ _ (g2 l hl).2 h6)
  -- then the points with two coordinates at an end
  have uniq : ∀ x ∈ W, ∀ i, E x i → nb x (i, decide (x i = k)) ∈ A := by
    intro x hx i hi
    obtain ⟨h4, h5⟩ := inw x hx i hi
    obtain ⟨z, hz⟩ := free x hx
    refine ⟨h4, fun l l' hl hl' => fin3_two i z l l' ?_ (h5 l hl).1 ?_ (h5 l' hl').1 ?_⟩
    · rintro rfl; exact hz hi
    · rintro rfl; exact hz (h5 _ hl).2
    · rintro rfl; exact hz (h5 _ hl').2
  have exE : ∀ x ∈ W, x ∉ A → ∃ i, E x i := fun x hx hxA => by
    by_contra! hcon; exact hxA ⟨hx, fun i _ hi => absurd hi (hcon i)⟩
  refine hA.push (W := W) hWA dir (fun x hx hxA => ?_) fun x hx hxA ε hε hy => ?_
  · have hE := exE x hx hxA
    exact uniq x hx _ (fstI_spec hE)
  · have hE := exE x hx hxA
    have h3 := fstI_spec hE
    have h4 := oth x hx ε hy _ h3 hε
    have h5 : nb x ε (fstI (E x)) = x (fstI (E x)) := nb_ne _ _ h4
    have h6 : E (nb x ε) (fstI (E x)) := by simp only [E] at h3 ⊢; rw [h5]; exact h3
    have h7 := uniq _ hy _ h6
    rw [h5] at h7
    refine ⟨h7, fun hyA => ?_⟩
    have same : ∀ l, l ≠ ε.1 → (E (nb x ε) l ↔ E x l) := fun l hl => by
      simp only [E]; rw [nb_ne _ _ hl]
    obtain ⟨z, hz⟩ := free x hx
    obtain ⟨z', hz'⟩ := free _ hy
    have h8 : fstI (E (nb x ε)) = fstI (E x) := by
      refine fstI_congr fun l => ?_
      by_cases hl : l = ε.1
      · subst hl
        constructor
        · intro h9
          by_contra h10
          -- the two other coordinates of `nb x ε` are at an end
          refine hxA ⟨hx, fun i j hi hj => ?_⟩
          have hi' : i ≠ ε.1 := by rintro rfl; exact h10 hi
          have hj' : j ≠ ε.1 := by rintro rfl; exact h10 hj
          exact fin3_two ε.1 z' i j (by rintro rfl; exact hz' h9) hi'
            (by rintro rfl; exact hz' ((same _ hi').2 hi)) hj'
            (by rintro rfl; exact hz' ((same _ hj').2 hj))
        · intro h9
          by_contra h10
          refine hyA ⟨hy, fun i j hi hj => ?_⟩
          have hi' : i ≠ ε.1 := by rintro rfl; exact h10 hi
          have hj' : j ≠ ε.1 := by rintro rfl; exact h10 hj
          exact fin3_two ε.1 z i j (by rintro rfl; exact hz h9) hi'
            (by rintro rfl; exact hz ((same _ hi').1 hi)) hj'
            (by rintro rfl; exact hz ((same _ hj').1 hj))
      · exact same l hl
    simp only [dir]; rw [h8, h5]

/-- **The filling in a cube has no first cohomology.** -/
theorem qTriv {Q : Pattern Finset.univ m D ι} (hd : Q.IsDepth d) (c : ι) : QTriv (Q.P d c) := by
  have hm := Q.hm; have h1 := hd.one c; have h2 := hd.top c
  -- the plateau
  have base : QTriv {x ∈ Q.P d c | x ∈ InB Finset.univ m (d c)} := by
    rw [P_inB hd c]
    let U' : Set Lat := {x | x ∈ Lay Finset.univ m (d c) ∧ prj m D x ∈ Q.U c}
    have hb : (fun _ => d c : Lat) ∈ U' := by
      refine ⟨⟨fun i => by rw [if_pos (Finset.mem_univ i)]; beta_reduce; omega, 0,
        Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
      have : prj m D (fun _ => d c) = fun _ => 0 := by
        funext i; simp only [prj]; rw [if_pos (by omega)]
      rw [this]; exact Q.zero_mem_U c
    have e : {x | x ∈ Lay Finset.univ m (d c) ∧ prj m D x ∈ Q.H c} =
        shell (d c) (m - d c) \ U' := by
      rw [← lay_univ]
      ext x
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨h3, fun h5 => h4.2 h5.2⟩
      · rintro ⟨h3, h4⟩
        exact ⟨h3, prj_mem (by omega) hm (by omega) (by omega) h3, fun h5 => h4 ⟨h3, h5⟩⟩
    rw [e]
    refine shell_trivial (by omega) (fun x hx => by rw [← lay_univ]; exact hx.1) hb
      fun V hV hbV hst => Subset.antisymm hV fun x hx => ?_
    exact conn_lay (by omega) (by omega) hm (A := Q.U c) (fun _ h => h.1.1) (straight_U c)
      (fun x hx y hy => U_conn_U c hx hy) hb hx V hbV hst
  -- the layers
  have key : ∀ n : ℕ, (n : ℤ) ≤ d c → QTriv {x ∈ Q.P d c | x ∈ InB Finset.univ m (d c - n)} := by
    intro n
    induction n with
    | zero => intro _; simpa using base
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      refine qTriv_layer hd (by omega) (by omega) ?_
      rw [show d c - ((n : ℤ) + 1) + 1 = d c - n by ring]
      exact ih (by omega)
  have h3 := key (d c).toNat (by omega)
  rwa [show {x ∈ Q.P d c | x ∈ InB Finset.univ m (d c - ((d c).toNat : ℤ))} = Q.P d c from
    Set.ext fun x => and_iff_left_of_imp fun hx => by
      obtain ⟨s, s0, -, xL, -⟩ := hx
      exact InB.mono xL.1 (by omega)] at h3

end Pattern

end DetCofPos
