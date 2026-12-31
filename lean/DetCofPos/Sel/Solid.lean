import DetCofPos.Sel.KuhnSphere
import DetCofPos.Sel.King

/-!
# From a separating set without cocycles to a solid

`exists_solid`: let `N` be a finite set of points of the lattice on which every cocycle modulo 2 is
trivial. If `N` separates the point `a` from the points outside a cube, then there is a finite set
`A` that contains `a`, connected, with a connected complement, on which every cocycle is trivial,
and whose points with a neighbour outside `A` belong to `N`.

* `exists_connected_sep`: a connected part of `N` separates the two points. This is the discrete
  form of the theorem of Janiszewski. It uses `lattice_trivial`.
* `exists_solid_king`: the same with the adjacencies of `DetCofPos/Sel/King.lean`, in a lattice three
  times finer.

This is a part of step (B4) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

/-- `s` does not change along the edges of `N`. -/
def LocC (N : Set Lat) (s : Lat → ZMod 2) : Prop := ∀ x ∈ N, ∀ y ∈ N, Adj x y → s x = s y

theorem LocC.mono {N N' : Set Lat} {s : Lat → ZMod 2} (h : LocC N' s) (hN : N ⊆ N') : LocC N s :=
  fun x hx y hy => h x (hN hx) y (hN hy)

theorem adj_update (x : Lat) (i : Fin 3) (t : ℤ) :
    Adj (Function.update x i t) (Function.update x i (t + 1)) :=
  Or.inl fun k => by
    by_cases h : k = i
    · subst h; right; simp
    · left; simp [h]

/-- One can move along a line in `N`. -/
theorem LocC.line {N : Set Lat} {s : Lat → ZMod 2} (h : LocC N s) (x : Lat) (i : Fin 3)
    (hN : ∀ t, Function.update x i t ∈ N) (t : ℤ) : s (Function.update x i t) = s x := by
  have key : ∀ t, s (Function.update x i t) = s (Function.update x i 0) := by
    intro t
    induction t using Int.induction_on with
    | zero => rfl
    | succ t ih => rw [← ih]; exact (h _ (hN _) _ (hN _) (adj_update x i t)).symm
    | pred t ih =>
      rw [← ih]
      have := h _ (hN _) _ (hN _) (adj_update x i (-(t : ℤ) - 1))
      rwa [sub_add_cancel] at this
  rw [key, ← key (x i), Function.update_eq_self]

/-- The points outside the cube `[-r, r]³`. -/
def farS (r : ℕ) : Set Lat := {x | ∃ i, (r : ℤ) < |x i|}

theorem fin3_others : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ∀ l, l = i ∨ l = j ∨ l = k := by decide

theorem LocC.far {r : ℕ} {s : Lat → ZMod 2} (h : LocC (farS r) s) {x y : Lat} (hx : x ∈ farS r)
    (hy : y ∈ farS r) : s x = s y := by
  have step : ∀ (x : Lat) (i j : Fin 3), j ≠ i → (r : ℤ) < |x j| → ∀ t,
      s (Function.update x i t) = s x := fun x i j hji hj t =>
    h.line x i (fun t => ⟨j, by rwa [Function.update_of_ne hji]⟩) t
  have hr : (r : ℤ) < |(r : ℤ) + 1| := by rw [abs_of_nonneg (by positivity)]; omega
  have key : ∀ x ∈ farS r, s x = s fun _ => (r : ℤ) + 1 := by
    rintro x ⟨i, hi⟩
    obtain ⟨j, k, hj, hk, hjk, hall⟩ := fin3_others i
    rw [← step x j i hj.symm hi (r + 1),
      ← step _ i j hj (by rw [Function.update_self]; exact hr) (r + 1),
      ← step _ k j hjk (by rw [Function.update_of_ne hj, Function.update_self]; exact hr) (r + 1)]
    congr 1
    funext l
    rcases hall l with rfl | rfl | rfl
    · rw [Function.update_of_ne hk.symm, Function.update_self]
    · rw [Function.update_of_ne hjk, Function.update_of_ne hj, Function.update_self]
    · rw [Function.update_self]
  rw [key x hx, key y hy]

/-- The lattice is connected. -/
theorem LocC.univ_eq {s : Lat → ZMod 2} (h : LocC univ s) (x y : Lat) : s x = s y :=
  univ_const (fun x y => h x (mem_univ _) y (mem_univ _)) x y

theorem sol_aux1 : ∀ a b : ZMod 2, a = b → a + b = 0 := by decide
theorem sol_aux2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
theorem sol_aux3 : ∀ a b c a' b' c' : ZMod 2, (a + a') + (b + b') = c + c' →
    a + b + c = a' + b' + c' := by decide
theorem sol_aux4 : ∀ a b c a' b' c' : ZMod 2, a + b + c = a' + b' + c' → a = a' → b = b' →
    c = c' := by decide
theorem sol_aux5 : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
theorem sol_aux6 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- The part of the coboundary of `χ` near a union `P` of components of `N`. -/
theorem exists_part {N : Finset Lat} {χ : Lat → ZMod 2} (hχ : LocC (N : Set Lat)ᶜ χ)
    (P : Lat → Prop)
    (hP' : ∀ x, P x → ∀ y ∈ N, Adj x y → P y) :
    ∃ ψ : Lat → ZMod 2, (∀ x y, Adj x y → P x ∨ P y → ψ x + ψ y = χ x + χ y) ∧
      ∀ x y, Adj x y → ¬ P x → ¬ P y → ψ x = ψ y := by
  classical
  let c : Lat → Lat → ZMod 2 := fun x y => if P x ∨ P y then χ x + χ y else 0
  -- `c` is the coboundary of `χ` on the edges with a neighbour in `P`
  have key : ∀ x y z, Adj x y → Adj x z → Adj y z → P x → c y z = χ y + χ z := by
    intro x y z hxy hxz hyz hx
    simp only [c]
    split_ifs with h
    · rfl
    · push Not at h
      have hy : y ∉ N := fun h' => h.1 (hP' x hx y h' hxy)
      have hz : z ∉ N := fun h' => h.2 (hP' x hx z h' hxz)
      exact (sol_aux1 _ _ (hχ y (by simpa using hy) z (by simpa using hz) hyz)).symm
  have c1 : ∀ x y, P x ∨ P y → c x y = χ x + χ y := fun x y h => if_pos h
  have hc : IsCoc univ c := by
    intro x _ y _ z _ hxy hyz hxz
    by_cases h : P x ∨ P y ∨ P z
    · have e : c x y = χ x + χ y ∧ c y z = χ y + χ z ∧ c x z = χ x + χ z := by
        rcases h with h | h | h
        · exact ⟨c1 _ _ (Or.inl h), key x y z hxy hxz hyz h, c1 _ _ (Or.inl h)⟩
        · exact ⟨c1 _ _ (Or.inr h), c1 _ _ (Or.inl h), key y x z hxy.symm hyz hxz h⟩
        · exact ⟨key z x y hxz.symm hyz.symm hxy h, c1 _ _ (Or.inr h), c1 _ _ (Or.inr h)⟩
      rw [e.1, e.2.1, e.2.2, sol_aux5]
    · push Not at h
      simp [c, h.1, h.2.1, h.2.2]
  obtain ⟨ψ, hψ⟩ := lattice_trivial hc
  refine ⟨ψ, fun x y hxy h => ?_, fun x y hxy hx hy => sol_aux2 _ _ ?_⟩
  · rw [hψ x (mem_univ _) y (mem_univ _) hxy, c1 x y h]
  · rw [hψ x (mem_univ _) y (mem_univ _) hxy]; simp [c, hx, hy]

/-- **A connected part of a separating set separates.** -/
theorem exists_connected_sep (k : ℕ) : ∀ (N : Finset Lat) (χ : Lat → ZMod 2), N.card ≤ k →
    LocC (N : Set Lat)ᶜ χ → ∀ a o, a ∉ N → o ∉ N → χ a ≠ χ o → ∃ C ⊆ N, ∃ ψ : Lat → ZMod 2,
      LatConn (C : Set Lat) ∧ LocC (C : Set Lat)ᶜ ψ ∧ ψ a ≠ ψ o ∧
      ∀ x ∈ C, ∀ y ∈ N, Adj x y → y ∈ C := by
  classical
  induction k with
  | zero =>
    intro N χ hk hχ a o _ _ hne
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hk), Finset.coe_empty, compl_empty] at hχ
    exact absurd (hχ.univ_eq a o) hne
  | succ k ih =>
    intro N χ hk hχ a o ha ho hne
    by_cases hN : LatConn (N : Set Lat)
    · exact ⟨N, Finset.Subset.refl _, χ, hN, hχ, hne, fun _ _ y hy _ => hy⟩
    unfold LatConn at hN
    push Not at hN
    obtain ⟨s, hs, x₀, hx₀, y₀, hy₀, hxy⟩ := hN
    have part := fun i : ZMod 2 => exists_part hχ (fun x => x ∈ N ∧ s x = i)
      fun x hx y hy h => ⟨hy, (hs x hx.1 y hy h).symm.trans hx.2⟩
    choose ψ p1 p2 using part
    -- the sum of the parts
    have hsum : LocC univ fun x => ψ 0 x + ψ 1 x + χ x := by
      intro x _ y _ h
      refine sol_aux3 _ _ _ _ _ _ ?_
      by_cases hx : x ∈ N ∨ y ∈ N
      · have h3 : ∃ i, (x ∈ N ∧ s x = i) ∨ (y ∈ N ∧ s y = i) := by
          rcases hx with hx | hx
          · exact ⟨_, Or.inl ⟨hx, rfl⟩⟩
          · exact ⟨_, Or.inr ⟨hx, rfl⟩⟩
        obtain ⟨i, hi⟩ := h3
        have h4 : ∀ j, j ≠ i → ψ j x = ψ j y := fun j hj => p2 j x y h
          (fun h5 => by
            rcases hi with hi | hi
            · exact hj (h5.2.symm.trans hi.2)
            · exact hj (h5.2.symm.trans ((hs x h5.1 y hi.1 h).trans hi.2)))
          (fun h5 => by
            rcases hi with hi | hi
            · exact hj (h5.2.symm.trans ((hs x hi.1 y h5.1 h).symm.trans hi.2))
            · exact hj (h5.2.symm.trans hi.2))
        have h5 := p1 i x y h hi
        rcases sol_aux6 i with rfl | rfl
        · rw [h5, sol_aux1 _ _ (h4 1 (by decide)), add_zero]
        · rw [h5, sol_aux1 _ _ (h4 0 (by decide)), zero_add]
      · push Not at hx
        have h4 : ∀ j, ψ j x = ψ j y := fun j =>
          p2 j x y h (fun h => hx.1 h.1) fun h => hx.2 h.1
        rw [sol_aux1 _ _ (h4 0), sol_aux1 _ _ (h4 1), add_zero,
          sol_aux1 _ _ (hχ x (by simpa using hx.1) y (by simpa using hx.2) h)]
    have h2 : ∃ i, ψ i a ≠ ψ i o := by
      by_contra! hcon
      exact hne (sol_aux4 _ _ _ _ _ _ (hsum.univ_eq a o) (hcon 0) (hcon 1))
    obtain ⟨i, hi⟩ := h2
    have hlt : (N.filter fun x => s x = i).card < N.card := by
      refine Finset.card_lt_card (Finset.filter_ssubset.2 ?_)
      by_contra! hcon
      exact hxy ((hcon x₀ hx₀).trans (hcon y₀ hy₀).symm)
    obtain ⟨C, hC, φ, c1, c2, c3, c4⟩ := ih (N.filter fun x => s x = i) (ψ i) (by omega)
      (fun x hx y hy h => p2 i x y h (fun h => hx (by simpa using h))
        fun h => hy (by simpa using h))
      a o (fun h => ha (Finset.mem_filter.1 h).1) (fun h => ho (Finset.mem_filter.1 h).1) hi
    refine ⟨C, hC.trans (Finset.filter_subset _ _), φ, c1, c2, c3, fun x hx y hy h => ?_⟩
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 (hC hx)
    exact c4 x hx y (Finset.mem_filter.2 ⟨hy, (hs x h5 y hy h).symm.trans h6⟩) h

/-- **From a separating set to a solid**, with the connected part `C` of `N` that
contains the points of `A` with a neighbour outside `A`. -/
theorem exists_solid_core {N : Finset Lat} (hN : ∀ c, IsCoc (N : Set Lat) c → IsCob (N : Set Lat) c)
    {χ : Lat → ZMod 2} (hχ : LocC (N : Set Lat)ᶜ χ) {r : ℕ} (hr : ∀ x ∈ N, x ∉ farS r) {a o : Lat}
    (ha : a ∉ N) (ho : o ∈ farS r) (hne : χ a ≠ χ o) :
    ∃ A C : Finset Lat, C ⊆ N ∧ C ⊆ A ∧ LatConn (C : Set Lat) ∧
      (∀ x ∈ C, ∀ y ∈ N, Adj x y → y ∈ C) ∧ a ∈ A ∧ (∀ x ∈ A, x ∉ farS r) ∧ LatConn (A : Set Lat) ∧
      LatConn (A : Set Lat)ᶜ ∧ (∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) ∧
      ∀ x ∈ A, ∀ y ∉ A, Adj x y → x ∈ C := by
  classical
  obtain ⟨C, hCN, ψ, c1, c2, c3, c4⟩ := exists_connected_sep N.card N χ le_rfl hχ a o ha
    (fun h => hr o h ho) hne
  -- the component of `o` in the complement of `C`
  set U : Set Lat := {x | x ∉ C ∧ ∀ s, LocC (C : Set Lat)ᶜ s → s x = s o} with hU
  have oU : o ∈ U := ⟨fun h => hr o (hCN h) ho, fun _ _ => rfl⟩
  have far : farS r ⊆ U := fun x hx => ⟨fun h => hr x (hCN h) hx, fun s hs =>
    (hs.mono fun y hy h => hr y (hCN h) hy).far hx ho⟩
  have aU : a ∉ U := fun h => c3 (h.2 ψ c2)
  have clo : ∀ x ∈ U, ∀ y, Adj x y → y ∉ C → y ∈ U := fun x hx y h hy =>
    ⟨hy, fun s hs => (hs x hx.1 y hy h).symm.trans (hx.2 s hs)⟩
  have hfin : (Uᶜ : Set Lat).Finite := by
    refine (Set.finite_Icc (fun _ => -(r : ℤ) : Lat) fun _ => (r : ℤ)).subset fun x hx => ?_
    have : ∀ i, |x i| ≤ r := fun i => not_lt.1 fun h => hx (far ⟨i, h⟩)
    exact ⟨fun i => (abs_le.1 (this i)).1, fun i => (abs_le.1 (this i)).2⟩
  have hA : (hfin.toFinset : Set Lat) = Uᶜ := hfin.coe_toFinset
  have mA : ∀ x, x ∈ hfin.toFinset ↔ x ∉ U := fun x => by simp
  have CA : ∀ x ∈ C, x ∉ U := fun x hx h => h.1 hx
  -- `C` is not empty
  obtain ⟨p, hp⟩ : C.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.coe_empty, compl_empty] at c2
    exact c3 (c2.univ_eq a o)
  refine ⟨hfin.toFinset, C, hCN, fun x hx => (mA x).2 (CA x hx), c1, c4, (mA a).2 aU,
    fun x hx h => (mA x).1 hx (far h), ?_, ?_, ?_, ?_⟩
  · -- `A` is connected
    rw [hA]
    intro s hs
    have key : ∀ x ∈ Uᶜ, s x = s p := by
      intro x hx
      by_cases hxC : x ∈ C
      · exact c1 s (LocC.mono hs CA) x hxC p hp
      let t : Lat → ZMod 2 := fun y => if y ∈ U then 0 else s y + s p
      have tC : ∀ y ∈ C, t y = 0 := fun y hy => by
        simp only [t, if_neg (CA y hy)]
        exact sol_aux1 _ _ (c1 s (LocC.mono hs CA) y hy p hp)
      have ht : LocC univ t := by
        intro y _ z _ h
        by_cases hy : y ∈ U <;> by_cases hz : z ∈ U
        · simp [t, hy, hz]
        · have : z ∈ C := by
            by_contra hzC; exact hz (clo y hy z h hzC)
          rw [tC z this]; simp [t, hy]
        · have : y ∈ C := by
            by_contra hyC; exact hy (clo z hz y h.symm hyC)
          rw [tC y this]; simp [t, hz]
        · simp only [t, if_neg hy, if_neg hz, hs y hy z hz h]
      have := (ht.univ_eq x p).trans (tC p hp)
      simp only [t, if_neg hx] at this
      exact sol_aux2 _ _ this
    exact fun x hx y hy => (key x hx).trans (key y hy).symm
  · -- its complement is connected
    rw [hA, compl_compl]
    intro s hs
    have key : ∀ x ∈ U, s x = s o := by
      intro x hx
      let t : Lat → ZMod 2 := fun y => if y ∈ U then s y + s o else 0
      have ht : LocC (C : Set Lat)ᶜ t := by
        intro y hy z hz h
        by_cases hyU : y ∈ U
        · have hzU := clo y hyU z h hz
          simp only [t, if_pos hyU, if_pos hzU, hs y hyU z hzU h]
        · have hzU : z ∉ U := fun hzU => hyU (clo z hzU y h.symm hy)
          simp [t, hyU, hzU]
      have := hx.2 t ht
      simp only [t, if_pos hx, if_pos oU] at this
      exact sol_aux2 _ _ (this.trans (sol_aux1 _ _ rfl))
    exact fun x hx y hy => (key x hx).trans (key y hy).symm
  · -- the cocycles
    rw [hA]
    intro c hc
    refine fill_trivial (N := (C : Set Lat)) ?_ (fun x hx h => hx.1 h) (fun x hx y h => ?_) hc
    · intro c hc
      let c' : Lat → Lat → ZMod 2 := fun x y => if x ∈ C ∧ y ∈ C then c x y else 0
      obtain ⟨s, hs⟩ := hN c' (by
        intro x hx y hy z hz hxy hyz hxz
        by_cases h : x ∈ C
        · have h1 := c4 x h y hy hxy
          have h2 := c4 x h z hz hxz
          simp only [c', h, h1, h2, and_self, if_true]
          exact hc x h y h1 z h2 hxy hyz hxz
        · have h1 : y ∉ C := fun h' => h (c4 y h' x hx hxy.symm)
          simp [c', h, h1])
      exact ⟨s, fun x hx y hy h => by
        have := hs x (hCN hx) y (hCN hy) h
        rwa [show c' x y = c x y from if_pos ⟨hx, hy⟩] at this⟩
    · by_cases hy : y ∈ C
      · exact Or.inr hy
      · exact Or.inl (clo x hx y h hy)
  · intro x hx y hy h
    rw [mA] at hx hy
    push Not at hy
    by_contra hxC
    exact hx (clo y hy x h.symm hxC)

/-- **From a separating set to a solid.** -/
theorem exists_solid {N : Finset Lat} (hN : ∀ c, IsCoc (N : Set Lat) c → IsCob (N : Set Lat) c)
    {χ : Lat → ZMod 2} (hχ : LocC (N : Set Lat)ᶜ χ) {r : ℕ} (hr : ∀ x ∈ N, x ∉ farS r) {a o : Lat}
    (ha : a ∉ N) (ho : o ∈ farS r) (hne : χ a ≠ χ o) :
    ∃ A : Finset Lat, a ∈ A ∧ (∀ x ∈ A, x ∉ farS r) ∧ LatConn (A : Set Lat) ∧
      LatConn (A : Set Lat)ᶜ ∧ (∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) ∧
      ∀ x ∈ A, ∀ y ∉ A, Adj x y → x ∈ N := by
  obtain ⟨A, C, h1, -, -, -, h2, h3, h4, h5, h6, h7⟩ := exists_solid_core hN hχ hr ha ho hne
  exact ⟨A, h2, h3, h4, h5, h6, fun x hx y hy h => h1 (h7 x hx y hy h)⟩

/-- **From a separating set to a solid, in a finer lattice**, with the part `C`. -/
theorem exists_solid_king_core {N : Finset Lat} (hN : KTriv (N : Set Lat)) {χ : Lat → ZMod 2}
    (hχ : LocF (N : Set Lat)ᶜ χ) {r : ℕ} (hr : ∀ x ∈ N, ∀ i, |x i| ≤ r) {a o : Lat} (ha : a ∉ N)
    (ho : ∃ i, (r : ℤ) < |o i|) (hne : χ a ≠ χ o) :
    ∃ A C : Finset Lat, (C : Set Lat) ⊆ thick (N : Set Lat) ∧ C ⊆ A ∧ LatConn (C : Set Lat) ∧
      (∀ x ∈ C, ∀ y ∈ thick (N : Set Lat), Adj x y → y ∈ C) ∧ (fun i => 3 * a i) ∈ A ∧
      (∀ x ∈ A, ∀ i, |x i| ≤ 3 * r + 2) ∧
      LatConn (A : Set Lat) ∧ LatConn (A : Set Lat)ᶜ ∧
      (∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) ∧
      ∀ x ∈ A, ∀ y ∉ A, Adj x y → x ∈ C := by
  classical
  have box : ∀ y ∈ thick (N : Set Lat), ∀ i, |y i| ≤ 3 * r + 2 := by
    rintro y ⟨x, hx, hy⟩ i
    have h1 := abs_le.1 (hr x hx i)
    have h2 := abs_le.1 (hy i)
    rw [abs_le]; omega
  have hfin : (thick (N : Set Lat)).Finite := by
    refine (Set.finite_Icc (fun _ => -(3 * r + 2 : ℤ) : Lat) fun _ => (3 * r + 2 : ℤ)).subset
      fun x hx => ?_
    exact ⟨fun i => (abs_le.1 (box x hx i)).1, fun i => (abs_le.1 (box x hx i)).2⟩
  have e : (hfin.toFinset : Set Lat) = thick (N : Set Lat) := hfin.coe_toFinset
  have near3 : ∀ x : Lat, near (fun i => 3 * x i) = x := fun x => funext fun i => by
    simp only [near]; omega
  have ha' : (fun i => 3 * a i) ∉ thick (N : Set Lat) := by
    rintro ⟨x, hx, h⟩
    refine ha ?_
    rw [show a = x from funext fun i => by
      have := abs_le.1 (h i); beta_reduce at this; omega]
    exact hx
  obtain ⟨A, C, g1, g2, g3, g4, h1, h2, h3, h4, h5, h6⟩ := exists_solid_core (N := hfin.toFinset)
    (χ := fun y => χ (near y)) (r := 3 * r + 2) (a := fun i => 3 * a i) (o := fun i => 3 * o i)
    (by rw [e]; exact fun c hc => thick_trivial hN hc)
    (by rw [e]; exact fun x hx y hy h => thick_locC hχ hx hy h)
    (fun x hx => by
      rintro ⟨i, hi⟩
      have := box x (by simpa using hx) i
      push_cast at hi; omega)
    (by simpa using ha')
    (by
      obtain ⟨i, hi⟩ := ho
      refine ⟨i, ?_⟩
      rw [abs_mul]; push_cast
      rw [show |(3 : ℤ)| = 3 from rfl]; omega)
    (by rw [near3, near3]; exact hne)
  refine ⟨A, C, fun x hx => by simpa using g1 hx, g2, g3, fun x hx y hy h => g4 x hx y
    (by simpa using hy) h, h1, fun x hx i => ?_, h3, h4, h5, h6⟩
  have := h2 x hx
  simp only [farS, mem_ofPred_eq, not_exists, not_lt] at this
  exact_mod_cast this i

/-- **From a separating set to a solid, in a finer lattice.** -/
theorem exists_solid_king {N : Finset Lat} (hN : KTriv (N : Set Lat)) {χ : Lat → ZMod 2}
    (hχ : LocF (N : Set Lat)ᶜ χ) {r : ℕ} (hr : ∀ x ∈ N, ∀ i, |x i| ≤ r) {a o : Lat} (ha : a ∉ N)
    (ho : ∃ i, (r : ℤ) < |o i|) (hne : χ a ≠ χ o) :
    ∃ A : Finset Lat, (fun i => 3 * a i) ∈ A ∧ (∀ x ∈ A, ∀ i, |x i| ≤ 3 * r + 2) ∧
      LatConn (A : Set Lat) ∧ LatConn (A : Set Lat)ᶜ ∧
      (∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) ∧
      ∀ x ∈ A, ∀ y ∉ A, Adj x y → x ∈ thick (N : Set Lat) := by
  obtain ⟨A, C, h1, -, -, -, h2, h3, h4, h5, h6, h7⟩ := exists_solid_king_core hN hχ hr ha ho hne
  exact ⟨A, h2, h3, h4, h5, h6, fun x hx y hy h => h1 (h7 x hx y hy h)⟩

end DetCofPos
