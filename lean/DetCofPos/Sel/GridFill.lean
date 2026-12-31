import DetCofPos.Sel.CubePat

/-!
# The filling of the whole grid

The lattice is divided in cubes of side `m`. `GridFaces` is a family of fillings of all the faces
that agree on the edges, where they are given by a set `N1`. The filling of the cubes gives a set
`GridFaces.N`.

* `GridFaces.mem_N_iff`: in each cube, `N` is the filling of this cube.
* `GridFaces.kTriv`: `N` has no first cohomology if every function on the pieces of the faces that
  has a potential at each point of `N1` has a potential on the pieces of the cubes. This hypothesis
  is proved elsewhere from the topological sphere.

This is a part of step (4e) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

/-- The coordinates in the cube `z`. -/
def loc (m : ℤ) (z x : Lat) : Lat := fun l => x l - m * z l

theorem loc_cube {m a b u : ℤ} (hm : 0 < m) (h1 : 0 ≤ u - m * a) (h2 : u - m * a ≤ m)
    (h3 : 0 ≤ u - m * b) (h4 : u - m * b ≤ m) (hab : a ≠ b) :
    (b = a + 1 ∧ u - m * a = m ∧ u - m * b = 0) ∨ (a = b + 1 ∧ u - m * a = 0 ∧ u - m * b = m) := by
  rcases lt_or_gt_of_ne hab with h | h
  · left
    have h5 : b = a + 1 := by
      by_contra h6
      have : a + 2 ≤ b := by omega
      nlinarith
    subst h5
    rw [mul_add, mul_one] at h3 ⊢
    exact ⟨rfl, by omega, by omega⟩
  · right
    have h5 : a = b + 1 := by
      by_contra h6
      have : b + 2 ≤ a := by omega
      nlinarith
    subst h5
    rw [mul_add, mul_one] at h1 ⊢
    exact ⟨rfl, by omega, by omega⟩

/-- The lower corner of the face `s` of the cube `z`. -/
def fz (z : Lat) (s : Fin 3 × Bool) : Lat := if s.2 then up z s.1 else z

theorem flatL_loc {m : ℤ} {z x : Lat} {s : Fin 3 × Bool} (h : loc m z x ∈ OnF m s) :
    flatL s.1 (loc m z x) = loc m (fz z s) x := by
  obtain ⟨k, σ⟩ := s
  have h1 := h.2
  funext l
  by_cases hl : l = k
  · subst hl
    rw [flatL_self]
    cases σ
    · simp only [Bool.false_eq_true, if_false] at h1
      simp only [fz, Bool.false_eq_true, if_false]; exact h1.symm
    · simp only [if_true, loc] at h1
      simp only [fz, if_true, loc, up_self, mul_add]; omega
  · rw [flatL_ne hl]
    cases σ
    · simp [fz]
    · simp only [fz, if_true, loc, up_ne _ hl]

/-- Fillings of all the faces of the grid. -/
structure GridFaces (m D D' : ℤ) where
  ι : Lat → Fin 3 → Type
  Q : ∀ z k, Pattern (fI k) m D' (ι z k)
  d : ∀ z k, ι z k → ℤ
  hd : ∀ z k, (Q z k).IsDepth (d z k)
  hD : 0 < D
  hDD : D + 2 < D'
  hm : 2 * D' < m
  deep : ∀ z k c, D + 1 < d z k c
  conn : ∀ z k c, ∀ x ∈ (Q z k).P (d z k) c, ∀ y ∈ (Q z k).P (d z k) c,
    Conn ((Q z k).P (d z k) c) x y
  /-- the points on the edges -/
  N1 : Set Lat
  edge : ∀ z k x, loc m z x ∈ Lay (fI k) m 0 → ((∃ c, loc m z x ∈ (Q z k).Γ c) ↔ x ∈ N1)

namespace GridFaces

variable {m D D' : ℤ} (𝓖 : GridFaces m D D')

/-- The filling of a piece. -/
abbrev PF (z : Lat) (k : Fin 3) (c : 𝓖.ι z k) : Set Lat := (𝓖.Q z k).P (𝓖.d z k) c

include 𝓖 in
theorem m_pos : 0 < m := by have := 𝓖.hD; have := 𝓖.hDD; have := 𝓖.hm; omega

theorem PF_sub {z : Lat} {k : Fin 3} {c : 𝓖.ι z k} {y : Lat} (hy : y ∈ 𝓖.PF z k c) :
    y ∈ InB (fI k) m 0 := by
  obtain ⟨s, s0, -, h, -⟩ := hy; exact InB.mono h.1 s0

/-- On an edge, the filling is given by `N1`. -/
theorem edge_iff {z : Lat} {k : Fin 3} {x : Lat} (h : loc m z x ∈ Lay (fI k) m 0) :
    (∃ c, loc m z x ∈ 𝓖.PF z k c) ↔ x ∈ 𝓖.N1 :=
  (exists_congr fun _ => Pattern.P_boundary (𝓖.hd z k) h).trans (𝓖.edge z k x h)

/-- A point in two faces: the two fillings agree. -/
theorem face_iff {z z' : Lat} {k k' : Fin 3} {x : Lat} (h : loc m z x ∈ InB (fI k) m 0)
    (h' : loc m z' x ∈ InB (fI k') m 0) :
    (∃ c, loc m z x ∈ 𝓖.PF z k c) → ∃ c, loc m z' x ∈ 𝓖.PF z' k' c := by
  have hm := 𝓖.m_pos
  have r := fun l => InB.range h hm.le l
  have r' := fun l => InB.range h' hm.le l
  have key : ∀ l, z l ≠ z' l → (loc m z x l = 0 ∨ loc m z x l = m) ∧
      (loc m z' x l = 0 ∨ loc m z' x l = m) := fun l hl => by
    have := loc_cube hm (r l).1 (r l).2 (r' l).1 (r' l).2 hl
    simp only [loc]; omega
  have z1 := InB.out h (i := k) (fun h => mem_fI.1 h rfl)
  have z2 := InB.out h' (i := k') (fun h => mem_fI.1 h rfl)
  by_cases hk : k = k'
  · subst hk
    by_cases hz : z = z'
    · subst hz; exact id
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 hz
      have hlk : l ≠ k := by
        rintro rfl
        have := loc_cube hm (r l).1 (r l).2 (r' l).1 (r' l).2 hl
        simp only [loc] at z1 z2; omega
      have h1 := key l hl
      rw [𝓖.edge_iff ⟨h, l, mem_fI.2 hlk, by omega⟩, 𝓖.edge_iff ⟨h', l, mem_fI.2 hlk, by omega⟩]
      exact id
  · have a1 : loc m z x k' = 0 ∨ loc m z x k' = m := by
      by_cases hl : z k' = z' k'
      · left; simp only [loc] at z2 ⊢; rw [hl]; exact z2
      · exact (key k' hl).1
    have a2 : loc m z' x k = 0 ∨ loc m z' x k = m := by
      by_cases hl : z k = z' k
      · left; simp only [loc] at z1 ⊢; rw [← hl]; exact z1
      · exact (key k hl).2
    rw [𝓖.edge_iff ⟨h, k', mem_fI.2 (Ne.symm hk), by omega⟩,
      𝓖.edge_iff ⟨h', k, mem_fI.2 hk, by omega⟩]
    exact id

theorem loc_add (z y : Lat) : loc m z (fun l => y l + m * z l) = y := by
  funext l; simp [loc]

/-- The six faces of a cube. -/
def cube (z : Lat) : CubeFaces m D D' where
  ι s := 𝓖.ι (fz z s) s.1
  Q s := 𝓖.Q (fz z s) s.1
  d s := 𝓖.d (fz z s) s.1
  hd s := 𝓖.hd _ _
  hD := 𝓖.hD
  hDD := 𝓖.hDD
  hm := 𝓖.hm
  deep s c := 𝓖.deep _ _ c
  compat s s' y h h' := by
    rw [← loc_add (m := m) z y] at h h' ⊢
    rw [flatL_loc h, flatL_loc h']
    exact 𝓖.face_iff (by rw [← flatL_loc h]; exact flatL_mem h.1)
      (by rw [← flatL_loc h']; exact flatL_mem h'.1)

/-- The filling on the boundary of a cube. -/
theorem mem_B {z x : Lat} {s : Fin 3 × Bool} (h : loc m z x ∈ OnF m s) :
    loc m z x ∈ (𝓖.cube z).B ↔ ∃ c, loc m (fz z s) x ∈ 𝓖.PF (fz z s) s.1 c := by
  rw [(𝓖.cube z).mem_B h, flatL_loc h]; exact Iff.rfl

/-- The fillings on the boundaries of two cubes agree. -/
theorem B_iff {z z' x : Lat} (h : loc m z x ∈ Lay Finset.univ m 0)
    (h' : loc m z' x ∈ Lay Finset.univ m 0) (hB : loc m z x ∈ (𝓖.cube z).B) :
    loc m z' x ∈ (𝓖.cube z').B := by
  obtain ⟨s, hs⟩ := CubeFaces.exists_onF h
  obtain ⟨s', hs'⟩ := CubeFaces.exists_onF h'
  rw [𝓖.mem_B hs] at hB
  rw [𝓖.mem_B hs']
  exact 𝓖.face_iff (by rw [← flatL_loc hs]; exact flatL_mem hs.1)
    (by rw [← flatL_loc hs']; exact flatL_mem hs'.1) hB

/-- Depths for all the cubes. -/
def IsDep (e : ∀ z, Comps (𝓖.cube z).B → ℤ) : Prop := ∀ z, (𝓖.cube z).pat.IsDepth (e z)

variable {𝓖} {e : ∀ z, Comps (𝓖.cube z).B → ℤ}

variable (𝓖 e) in
/-- **The filling of the grid.** -/
def N : Set Lat := {x | ∃ z C, loc m z x ∈ (𝓖.cube z).pat.P (e z) C}

theorem PC_sub {z : Lat} {C : Comps (𝓖.cube z).B} {y : Lat} (hy : y ∈ (𝓖.cube z).pat.P (e z) C) :
    y ∈ InB Finset.univ m 0 := by
  obtain ⟨s, s0, -, h, -⟩ := hy; exact InB.mono h.1 s0

/-- Two distinct cubes meet on their boundaries. -/
theorem lay_of_ne {z z' x : Lat} (hm : 0 < m) (h : loc m z x ∈ InB Finset.univ m 0)
    (h' : loc m z' x ∈ InB Finset.univ m 0) (hz : z ≠ z') : loc m z x ∈ Lay Finset.univ m 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hz
  have r := InB.range h hm.le l; have r' := InB.range h' hm.le l
  have := loc_cube hm r.1 r.2 r'.1 r'.2 hl
  exact ⟨h, l, Finset.mem_univ _, by simp only [loc]; omega⟩

/-- **In each cube, `N` is the filling of the cube.** -/
theorem mem_N_iff (he : 𝓖.IsDep e) {z x : Lat} (h : loc m z x ∈ InB Finset.univ m 0) :
    x ∈ 𝓖.N e ↔ ∃ C, loc m z x ∈ (𝓖.cube z).pat.P (e z) C := by
  refine ⟨?_, fun ⟨C, hC⟩ => ⟨z, C, hC⟩⟩
  rintro ⟨z', C', hC'⟩
  by_cases hz : z' = z
  · subst hz; exact ⟨C', hC'⟩
  have hm := 𝓖.m_pos
  have h1 := lay_of_ne hm (PC_sub hC') h hz
  have h2 := lay_of_ne hm h (PC_sub hC') (Ne.symm hz)
  have h3 : loc m z' x ∈ (𝓖.cube z').B := C'.sub ((Pattern.P_boundary (he z') h1).1 hC')
  have h4 := 𝓖.B_iff h1 h2 h3
  exact ⟨Comps.of h4, (Pattern.P_boundary (he z) h2).2 (Comps.mem_of h4)⟩

/-- On the boundary of a cube, `N` is given by the faces. -/
theorem mem_N_boundary (he : 𝓖.IsDep e) {z x : Lat} (h : loc m z x ∈ Lay Finset.univ m 0) :
    x ∈ 𝓖.N e ↔ loc m z x ∈ (𝓖.cube z).B := by
  rw [mem_N_iff he h.1]
  constructor
  · rintro ⟨C, hC⟩; exact C.sub ((Pattern.P_boundary (he z) h).1 hC)
  · intro h4; exact ⟨Comps.of h4, (Pattern.P_boundary (he z) h).2 (Comps.mem_of h4)⟩

/-- A point of the space is in a cube. -/
theorem exists_loc (hm : 0 < m) (x : Lat) : loc m (fun l => x l / m) x ∈ InB Finset.univ m 0 :=
  fun l => by
    rw [if_pos (Finset.mem_univ l)]
    have h1 := Int.emod_nonneg (x l) hm.ne'
    have h2 := Int.emod_lt_of_pos (x l) hm
    have h3 := Int.mul_ediv_add_emod (x l) m
    simp only [loc]; omega

/-- Two adjacent points are in a common cube. -/
theorem exists_loc_pair (hm : 0 < m) {x y : Lat} (h : KAdj x y) :
    ∃ z, loc m z x ∈ InB Finset.univ m 0 ∧ loc m z y ∈ InB Finset.univ m 0 := by
  refine ⟨fun l => min (x l) (y l) / m, fun l => ?_, fun l => ?_⟩ <;>
  · rw [if_pos (Finset.mem_univ l)]
    have h0 := abs_le.1 (h l)
    have h1 := Int.emod_nonneg (min (x l) (y l)) hm.ne'
    have h2 := Int.emod_lt_of_pos (min (x l) (y l)) hm
    have h3 := Int.mul_ediv_add_emod (min (x l) (y l)) m
    simp only [loc]; omega

/-! ### The pieces of the faces in the cubes -/

variable (𝓖) in
/-- The points of a piece of a face, in the coordinates of the space. -/
theorem piece_mem {z : Lat} {s : Fin 3 × Bool} {c : 𝓖.ι (fz z s) s.1} {x : Lat}
    (hx : loc m (fz z s) x ∈ 𝓖.PF (fz z s) s.1 c) :
    loc m z x ∈ OnF m s ∧ loc m z x ∈ (𝓖.cube z).B := by
  have h1 := 𝓖.PF_sub hx
  have hm := 𝓖.m_pos
  have h2 : loc m z x ∈ OnF m s := by
    obtain ⟨k, σ⟩ := s
    have hk := InB.out h1 (i := k) fun h => mem_fI.1 h rfl
    refine ⟨fun l => ?_, ?_⟩
    · rw [if_pos (Finset.mem_univ l)]
      have h3 := InB.range h1 hm.le l
      by_cases hl : l = k
      · subst hl
        cases σ
        · simp only [fz, Bool.false_eq_true, if_false] at h3; omega
        · simp only [fz, if_true, loc, up_self, mul_add] at hk ⊢; omega
      · cases σ
        · simp only [fz, Bool.false_eq_true, if_false] at h3; omega
        · simp only [fz, if_true, loc, up_ne _ hl] at h3 ⊢; omega
    · cases σ
      · simp only [fz, Bool.false_eq_true, if_false] at hk ⊢; exact hk
      · simp only [fz, if_true, loc, up_self, mul_add] at hk ⊢; omega
  exact ⟨h2, (𝓖.mem_B h2).2 ⟨c, hx⟩⟩

/-! ### The cohomology -/

theorem fz_false (z : Lat) (k : Fin 3) : fz z (k, false) = z := by simp [fz]
theorem fz_dn (z : Lat) (k : Fin 3) : fz (dn z k) (k, true) = z := by simp [fz, up_dn]

theorem loc_kAdj {m : ℤ} (z : Lat) {x y : Lat} (h : KAdj x y) : KAdj (loc m z x) (loc m z y) :=
  fun l => by simp only [loc, sub_sub_sub_cancel_right]; exact h l

/-- The piece of a point is unique. -/
theorem piece_unique (he : 𝓖.IsDep e) {z y : Lat} {C C' : Comps (𝓖.cube z).B}
    (h : y ∈ (𝓖.cube z).pat.P (e z) C) (h' : y ∈ (𝓖.cube z).pat.P (e z) C') : C = C' := by
  by_contra hne
  exact Pattern.nonadj (he z) hne h h' (KAdj.refl y)

theorem dn_self (z : Lat) (k : Fin 3) : dn z k k = z k - 1 := by simp [dn]
theorem dn_ne (z : Lat) {k l : Fin 3} (h : l ≠ k) : dn z k l = z l := by simp [dn, h]

/-- A point of a face is in the two cubes. -/
theorem face_two {z x : Lat} {k : Fin 3} (h : loc m z x ∈ InB Finset.univ m 0)
    (h' : loc m (dn z k) x ∈ InB Finset.univ m 0) (hm : 0 < m) :
    loc m z x ∈ OnF m (k, false) ∧ loc m (dn z k) x ∈ OnF m (k, true) := by
  have r := InB.range h hm.le k; have r' := InB.range h' hm.le k
  have := loc_cube hm r.1 r.2 r'.1 r'.2 (by rw [dn_self]; omega)
  rw [dn_self] at this
  exact ⟨⟨h, by simp only [loc, Bool.false_eq_true, if_false]; omega⟩,
    h', by simp only [loc, if_true, dn_self]; omega⟩

/-- **`N` has no first cohomology, locally.** A cocycle on the part of `N` in the cubes of `Z'` is
trivial on the points of `N` that are only in cubes of `Z`. -/
theorem kTriv_on (he : 𝓖.IsDep e) {Z Z' : Set Lat} (hZZ : Z ⊆ Z')
    (hpot : ∀ G : ∀ z k, 𝓖.ι z k → ZMod 2,
      (∀ x ∈ 𝓖.N1, ∃ τ : Lat → ZMod 2, ∀ z ∈ Z', ∀ k, dn z k ∈ Z' → ∀ c, loc m z x ∈ 𝓖.PF z k c →
        τ z + τ (dn z k) = G z k c) →
      ∃ σ : ∀ z, Comps (𝓖.cube z).B → ZMod 2, ∀ z ∈ Z, ∀ k, dn z k ∈ Z → ∀ c x C C',
        loc m z x ∈ 𝓖.PF z k c → loc m z x ∈ C.1 → loc m (dn z k) x ∈ C'.1 →
          σ z C + σ (dn z k) C' = G z k c) :
    ∀ a, IsKCoc {x | x ∈ 𝓖.N e ∧ ∃ z ∈ Z', loc m z x ∈ InB Finset.univ m 0} a →
      IsKCob {x | x ∈ 𝓖.N e ∧ ∀ z, loc m z x ∈ InB Finset.univ m 0 → z ∈ Z} a := by
  classical
  intro a ha
  have hm := 𝓖.m_pos
  -- the primitives on the pieces of the cubes
  have ht : ∀ z ∈ Z', ∀ C, ∃ t : Lat → ZMod 2, ∀ x y, loc m z x ∈ (𝓖.cube z).pat.P (e z) C →
      loc m z y ∈ (𝓖.cube z).pat.P (e z) C → KAdj x y → t x + t y = a x y := by
    intro z hz C
    have un : ∀ x, (fun l => loc m z x l + m * z l) = x := fun x => by funext l; simp [loc]
    have ad : ∀ {u v : Lat}, KAdj u v → KAdj (fun l => u l + m * z l) (fun l => v l + m * z l) :=
      fun h l => by simpa using h l
    have mem : ∀ u ∈ (𝓖.cube z).pat.P (e z) C, (fun l => u l + m * z l) ∈
        {x | x ∈ 𝓖.N e ∧ ∃ z ∈ Z', loc m z x ∈ InB Finset.univ m 0} := fun u hu =>
      ⟨⟨z, C, by rw [loc_add]; exact hu⟩, z, hz, by rw [loc_add]; exact PC_sub hu⟩
    obtain ⟨t, h⟩ := (Pattern.qTriv (he z) C).kTriv (Pattern.linked (he z) C)
      (fun u v => a (fun l => u l + m * z l) (fun l => v l + m * z l))
      (fun u hu v hv w hw h1 h2 h3 => ha _ (mem u hu) _ (mem v hv) _ (mem w hw) (ad h1) (ad h2)
        (ad h3))
    refine ⟨fun x => t (loc m z x), fun x y hx hy hxy => ?_⟩
    have := h _ hx _ hy (loc_kAdj z hxy)
    beta_reduce at this ⊢
    rwa [un, un] at this
  choose! t ht using ht
  -- the values in a cube, with a constant on each piece
  let val : (∀ z, Comps (𝓖.cube z).B → ZMod 2) → Lat → Lat → ZMod 2 := fun σ z x =>
    if h : ∃ C, loc m z x ∈ (𝓖.cube z).pat.P (e z) C then t z h.choose x + σ z h.choose else 0
  have val_eq : ∀ σ z x C, loc m z x ∈ (𝓖.cube z).pat.P (e z) C → val σ z x = t z C x + σ z C := by
    intro σ z x C hC
    have h : ∃ C, loc m z x ∈ (𝓖.cube z).pat.P (e z) C := ⟨C, hC⟩
    have := piece_unique he h.choose_spec hC
    simp only [val, dif_pos h]; rw [this]
  -- a piece of a face lies in a piece of each of the two cubes
  have two : ∀ z k c x, loc m z x ∈ 𝓖.PF z k c →
      loc m z x ∈ (𝓖.cube z).B ∧ loc m (dn z k) x ∈ (𝓖.cube (dn z k)).B := by
    intro z k c x hx
    refine ⟨?_, ?_⟩
    · have h1 : ∃ c, loc m (fz z (k, false)) x ∈ 𝓖.PF (fz z (k, false)) k c := by
        rw [fz_false]; exact ⟨c, hx⟩
      obtain ⟨c', hc'⟩ := h1
      exact (𝓖.piece_mem (s := (k, false)) hc').2
    · have h1 : ∃ c, loc m (fz (dn z k) (k, true)) x ∈ 𝓖.PF (fz (dn z k) (k, true)) k c := by
        rw [fz_dn]; exact ⟨c, hx⟩
      obtain ⟨c', hc'⟩ := h1
      exact (𝓖.piece_mem (s := (k, true)) hc').2
  have toP : ∀ z x (C : Comps (𝓖.cube z).B), loc m z x ∈ C.1 →
      loc m z x ∈ (𝓖.cube z).pat.P (e z) C := fun z x C h =>
    (Pattern.P_boundary (he z) ((𝓖.cube z).B_sub (C.sub h))).2 h
  -- two adjacent points of a face
  have stp : ∀ z ∈ Z', ∀ x y, loc m z x ∈ (𝓖.cube z).B → loc m z y ∈ (𝓖.cube z).B → KAdj x y →
      val 0 z x + val 0 z y = a x y := by
    intro z hz x y hx hy h
    have h1 := Comps.mem_of hx
    have h2 : loc m z y ∈ (Comps.of hx).1 :=
      ((Comps.of hx).mem_iff h1).2 ((𝓖.cube z).B_link.conn hx hy (loc_kAdj z h))
    rw [val_eq 0 z x _ (toP z x _ h1), val_eq 0 z y _ (toP z y _ h2)]
    simp only [Pi.zero_apply, add_zero]
    exact ht z hz _ x y (toP z x _ h1) (toP z y _ h2) h
  -- the difference on a piece of a face
  have hG : ∀ z k c, ∃ g : ZMod 2, z ∈ Z' → dn z k ∈ Z' → ∀ x, loc m z x ∈ 𝓖.PF z k c →
      val 0 z x + val 0 (dn z k) x = g := by
    intro z k c
    by_cases hne : ∃ x, loc m z x ∈ 𝓖.PF z k c
    · obtain ⟨x, hx⟩ := hne
      refine ⟨val 0 z x + val 0 (dn z k) x, fun hz hz' y hy => ?_⟩
      have key := (𝓖.conn z k c _ hy _ hx).eq hy (s := fun u =>
        val 0 z (fun l => u l + m * z l) + val 0 (dn z k) (fun l => u l + m * z l)) (by
          intro u hu δ hδ
          have hu' : loc m z (fun l => u l + m * z l) ∈ 𝓖.PF z k c := by rw [loc_add]; exact hu
          have hv' : loc m z (fun l => nb u δ l + m * z l) ∈ 𝓖.PF z k c := by
            rw [loc_add]; exact hδ
          have ad : KAdj (fun l => u l + m * z l) (fun l => nb u δ l + m * z l) := fun l => by
            simpa using kAdj_nb u δ l
          have h1 := two z k c _ hu'; have h2 := two z k c _ hv'
          have h3 := stp z hz _ _ h1.1 h2.1 ad
          have h4 := stp (dn z k) hz' _ _ h1.2 h2.2 ad
          exact (by decide : ∀ p q u v a : ZMod 2, p + q = a → u + v = a → p + u = q + v)
            _ _ _ _ _ h3 h4)
      have un : ∀ x, (fun l => loc m z x l + m * z l) = x := fun x => by funext l; simp [loc]
      beta_reduce at key
      rw [un, un] at key
      exact key
    · exact ⟨0, fun _ _ x hx => absurd ⟨x, hx⟩ hne⟩
  choose G hG using hG
  obtain ⟨σ, hσ⟩ := hpot G fun x _ => ⟨fun z => val 0 z x,
    fun z hz k hz' c hc => hG z k c hz hz' x hc⟩
  -- the values in two neighbouring cubes agree
  have agree1 : ∀ z ∈ Z, ∀ k, dn z k ∈ Z → ∀ x, x ∈ 𝓖.N e → loc m z x ∈ InB Finset.univ m 0 →
      loc m (dn z k) x ∈ InB Finset.univ m 0 → val σ z x = val σ (dn z k) x := by
    intro z hz k hz' x hx h h'
    obtain ⟨f1, f2⟩ := face_two h h' hm
    have b1 : loc m z x ∈ (𝓖.cube z).B := (mem_N_boundary he
      ⟨h, k, Finset.mem_univ _, by have := f1.2; simp only [Bool.false_eq_true, if_false] at this
                                   exact Or.inl this⟩).1 hx
    have h1 := (𝓖.mem_B f1).1 b1
    rw [fz_false] at h1
    obtain ⟨c, hc⟩ := h1
    obtain ⟨-, b2⟩ := two z k c x hc
    have m1 := Comps.mem_of b1; have m2 := Comps.mem_of b2
    have p1 := toP z x _ m1; have p2 := toP (dn z k) x _ m2
    have e1 := hG z k c (hZZ hz) (hZZ hz') x hc
    have e2 := hσ z hz k hz' c x _ _ hc m1 m2
    rw [val_eq 0 z x _ p1, val_eq 0 _ x _ p2] at e1
    rw [val_eq σ z x _ p1, val_eq σ _ x _ p2]
    simp only [Pi.zero_apply, add_zero] at e1
    exact (by decide : ∀ p q u v g : ZMod 2, p + q = g → u + v = g → p + u = q + v)
      _ _ _ _ _ e1 e2
  have agree2 : ∀ z ∈ Z, ∀ k b, Function.update z k b ∈ Z → ∀ x, x ∈ 𝓖.N e →
      loc m z x ∈ InB Finset.univ m 0 →
      loc m (Function.update z k b) x ∈ InB Finset.univ m 0 →
      val σ z x = val σ (Function.update z k b) x := by
    intro z hz k b hz' x hx h h'
    by_cases hb : z k = b
    · rw [← hb, Function.update_eq_self]
    have r := InB.range h hm.le k; have r' := InB.range h' hm.le k
    have := loc_cube hm r.1 r.2 r'.1 r'.2 (by rw [Function.update_self]; exact hb)
    rw [Function.update_self] at this
    rcases this with h1 | h1
    · have e1 : dn (Function.update z k b) k = z := by
        simp only [dn, Function.update_self, Function.update_idem]
        rw [show b - 1 = z k by omega, Function.update_eq_self]
      have := agree1 (Function.update z k b) hz' k (by rw [e1]; exact hz) x hx h'
        (by rw [e1]; exact h)
      rw [e1] at this; exact this.symm
    · have e1 : Function.update z k b = dn z k := by rw [dn, show z k - 1 = b by omega]
      rw [e1] at h' hz' ⊢
      exact agree1 z hz k hz' x hx h h'
  have agree : ∀ z z' x, x ∈ 𝓖.N e →
      (∀ z, loc m z x ∈ InB Finset.univ m 0 → z ∈ Z) → loc m z x ∈ InB Finset.univ m 0 →
      loc m z' x ∈ InB Finset.univ m 0 → val σ z x = val σ z' x := by
    intro z z' x hx hx' h h'
    have up1 : ∀ w k, loc m w x ∈ InB Finset.univ m 0 →
        loc m (Function.update w k (z' k)) x ∈ InB Finset.univ m 0 := fun w k hw l => by
      by_cases hl : l = k
      · subst hl; simp only [loc, Function.update_self]; exact h' l
      · simp only [loc, Function.update_of_ne hl]; exact hw l
    have h1 := up1 z 0 h
    have h2 := up1 _ 1 h1
    have h3 := up1 _ 2 h2
    rw [agree2 z (hx' _ h) 0 _ (hx' _ h1) x hx h h1, agree2 _ (hx' _ h1) 1 _ (hx' _ h2) x hx h1 h2,
      agree2 _ (hx' _ h2) 2 _ (hx' _ h3) x hx h2 h3]
    congr 1
    funext l
    fin_cases l <;> simp [Function.update]
  -- the primitive
  refine ⟨fun x => val σ (fun l => x l / m) x, fun x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ h => ?_⟩
  obtain ⟨z, zx, zy⟩ := exists_loc_pair hm h
  beta_reduce
  rw [agree _ z x hx hx' (exists_loc hm x) zx, agree _ z y hy hy' (exists_loc hm y) zy]
  obtain ⟨C, hC⟩ := (mem_N_iff he zx).1 hx
  obtain ⟨C', hC'⟩ := (mem_N_iff he zy).1 hy
  have hCC : C = C' := by
    by_contra hne
    exact Pattern.nonadj (he z) hne hC hC' (loc_kAdj z h)
  subst hCC
  rw [val_eq σ z x C hC, val_eq σ z y C hC', ← ht z (hZZ (hx' z zx)) C x y hC hC' h]
  exact (by decide : ∀ p q u : ZMod 2, p + u + (q + u) = p + q) _ _ _

/-- **`N` has no first cohomology.** -/
theorem kTriv (he : 𝓖.IsDep e)
    (hpot : ∀ G : ∀ z k, 𝓖.ι z k → ZMod 2,
      (∀ x ∈ 𝓖.N1, ∃ τ : Lat → ZMod 2, ∀ z k c, loc m z x ∈ 𝓖.PF z k c →
        τ z + τ (dn z k) = G z k c) →
      ∃ σ : ∀ z, Comps (𝓖.cube z).B → ZMod 2, ∀ z k c x C C', loc m z x ∈ 𝓖.PF z k c →
        loc m z x ∈ C.1 → loc m (dn z k) x ∈ C'.1 → σ z C + σ (dn z k) C' = G z k c) :
    KTriv (𝓖.N e) := by
  intro a ha
  obtain ⟨s, hs⟩ := kTriv_on he (Z := univ) (Z' := univ) Subset.rfl (fun G hG => by
    obtain ⟨σ, h⟩ := hpot G fun x hx => by
      obtain ⟨τ, h⟩ := hG x hx
      exact ⟨τ, fun z k c => h z (mem_univ _) k (mem_univ _) c⟩
    exact ⟨σ, fun z _ k _ c x C C' => h z k c x C C'⟩) a
    fun x hx y hy z hz => ha x hx.1 y hy.1 z hz.1
  exact ⟨s, fun x hx y hy => hs x ⟨hx, fun _ _ => mem_univ _⟩ y ⟨hy, fun _ _ => mem_univ _⟩⟩

end GridFaces

end DetCofPos
