import DetCofPos.Sel.FacePat

/-!
# The pattern on the boundary of a cube

* `Comps B`: the components of a set `B` of lattice points, for the paths along the axes.
* `compPat`: the components of a set `B` on the boundary of a cube form a `Pattern`, if `B` is
  straight near the edges of the cube, linked, and avoids the corners.
* `CubeFaces`: fillings of the six faces of a cube that agree on the edges. Their union satisfies
  these conditions: `CubeFaces.pat`.

This is a part of step (4d) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

/-! ### Components -/

/-- The components of `B`. -/
def Comps (B : Set Lat) : Type := {C : Set Lat // ∃ x ∈ B, C = {y | Conn B x y}}

namespace Comps

variable {B : Set Lat}

/-- The component of a point. -/
def of {x : Lat} (hx : x ∈ B) : Comps B := ⟨{y | Conn B x y}, x, hx, rfl⟩

theorem mem_of {x : Lat} (hx : x ∈ B) : x ∈ (of hx).1 := Conn.refl B x

theorem sub (C : Comps B) : C.1 ⊆ B := by
  obtain ⟨_, x, hx, rfl⟩ := C
  exact fun y hy => hy.mem hx

theorem conn (C : Comps B) {x y : Lat} (hx : x ∈ C.1) (hy : y ∈ C.1) : Conn B x y := by
  obtain ⟨_, z, hz, rfl⟩ := C
  exact (Conn.symm hx hz).trans hy

theorem mem_iff (C : Comps B) {x y : Lat} (hx : x ∈ C.1) : y ∈ C.1 ↔ Conn B x y := by
  refine ⟨C.conn hx, fun h => ?_⟩
  obtain ⟨_, z, hz, rfl⟩ := C
  exact Conn.trans hx h

theorem eq_of (C C' : Comps B) {x : Lat} (hx : x ∈ C.1) (hx' : x ∈ C'.1) : C = C' :=
  Subtype.ext (Set.ext fun _ => (C.mem_iff hx).trans (C'.mem_iff hx').symm)

theorem ne (C : Comps B) : C.1.Nonempty := by
  obtain ⟨_, x, hx, rfl⟩ := C
  exact ⟨x, Conn.refl B x⟩

/-- A component is connected in itself. -/
theorem conn_self (C : Comps B) {x y : Lat} (hx : x ∈ C.1) (hy : y ∈ C.1) : Conn C.1 x y := by
  have := C.conn hx hy {z | z ∈ C.1 ∧ Conn C.1 x z} ⟨hx, Conn.refl _ _⟩ fun z hz δ hδ => by
    have h1 : nb z δ ∈ C.1 := (C.mem_iff hz.1).2 (Conn.step hδ)
    exact ⟨h1, hz.2.trans (Conn.step h1)⟩
  exact this.2

theorem finite (hB : B.Finite) : Finite (Comps B) := by
  have : Finite B := hB
  exact Finite.of_surjective (fun x : B => of x.2) fun C => by
    obtain ⟨x, hx⟩ := C.ne
    exact ⟨⟨x, C.sub hx⟩, eq_of _ _ (mem_of (C.sub hx)) hx⟩

end Comps

/-- In a linked set, two adjacent points are joined. -/
theorem Linked.conn {B : Set Lat} (hB : Linked B) {x y : Lat} (hx : x ∈ B) (hy : y ∈ B)
    (h : KAdj x y) : Conn B x y := by
  classical
  have key : ∀ n : ℕ, ∀ x ∈ B, KAdj x y → (Finset.univ.filter fun i => x i ≠ y i).card ≤ n →
      Conn B x y := by
    intro n
    induction n with
    | zero =>
      intro x _ _ hn
      have h1 := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
      have : x = y := funext fun i => by
        by_contra h2
        exact (Finset.filter_eq_empty_iff.1 h1) (Finset.mem_univ i) h2
      rw [this]; exact Conn.refl _ _
    | succ n ih =>
      intro x hx h hn
      by_cases hxy : x = y
      · rw [hxy]; exact Conn.refl _ _
      obtain ⟨δ, h1, h2⟩ := hB x hx y hy h hxy
      have h3 : x δ.1 ≠ y δ.1 := by rw [← h2, nb_self]; split_ifs <;> omega
      refine (Conn.step h1).trans (ih _ h1 (fun i => ?_) ?_)
      · by_cases hi : i = δ.1
        · subst hi; rw [h2]; simp
        · rw [nb_ne _ _ hi]; exact h i
      · refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
        refine (Finset.ssubset_iff_of_subset fun i hi => ?_).2
          ⟨δ.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩, fun hi =>
            (Finset.mem_filter.1 hi).2 h2⟩
        have h4 := (Finset.mem_filter.1 hi).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases hi' : i = δ.1
        · subst hi'; exact h3
        · rwa [nb_ne _ _ hi'] at h4
  exact key _ x hx h le_rfl

/-- **The components of a set on the boundary of a cube.** -/
def compPat {m D : ℤ} {B : Set Lat} (hD : 0 < D) (hm : 2 * D < m)
    (hB : B ⊆ Lay Finset.univ m 0) (str : Straight Finset.univ m D B)
    (cor : ∀ x ∈ B, ∃ i, D < x i ∧ x i < m - D) (lnk : Linked B) :
    Pattern Finset.univ m D (Comps B) where
  Γ C := C.1
  hI := ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by decide⟩
  hD := hD
  hm := hm
  sub C := C.sub.trans hB
  str C := by
    intro x hx
    have key : ∀ h : x ∈ B, Conn B x (prj m D x) := fun h =>
      (str.conn hD.le hm hx h).mono fun _ h => h.2
    constructor
    · intro h; exact (C.mem_iff h).2 (key (C.sub h))
    · intro h
      have h1 : x ∈ B := (str x hx).2 (C.sub h)
      exact (C.mem_iff h).2 ((key h1).symm h1)
  ne C := C.ne
  cor C x hx := by
    obtain ⟨i, hi⟩ := cor x (C.sub hx)
    exact ⟨i, Finset.mem_univ i, hi⟩
  sep C C' hC x hx y hy h := hC (Comps.eq_of C C'
    ((C.mem_iff hx).2 (lnk.conn (C.sub hx) (C'.sub hy) h)) hy)
  link C x hx y hy h hne := by
    obtain ⟨δ, h1, h2⟩ := lnk x (C.sub hx) y (C.sub hy) h hne
    exact ⟨δ, (C.mem_iff hx).2 (Conn.step h1), h2⟩
  nc C C' hC x hx y hy := (C'.conn_self hx hy).mono fun z hz =>
    ⟨hB (C'.sub hz), fun h => hC (Comps.eq_of C C' h hz)⟩

/-! ### The six faces -/

/-- The first direction of the faces orthogonal to `k`. -/
def fi : Fin 3 → Fin 3 := ![1, 0, 0]

/-- The second direction of the faces orthogonal to `k`. -/
def fj : Fin 3 → Fin 3 := ![2, 2, 1]

theorem fi_ne_fj (k : Fin 3) : fi k ≠ fj k := by revert k; decide

/-- The directions of the faces orthogonal to `k`. -/
def fI (k : Fin 3) : Finset (Fin 3) := {fi k, fj k}

theorem mem_fI {k l : Fin 3} : l ∈ fI k ↔ l ≠ k := by revert k l; decide

/-- The projection on the face `x k = 0`. -/
def flatL (k : Fin 3) (x : Lat) : Lat := Function.update x k 0

theorem flatL_self (k : Fin 3) (x : Lat) : flatL k x k = 0 := by simp [flatL]
theorem flatL_ne {k l : Fin 3} (h : l ≠ k) (x : Lat) : flatL k x l = x l := by simp [flatL, h]

/-- The face of the cube `[0, m]³` where the coordinate `s.1` is `0` or `m`. -/
def OnF (m : ℤ) (s : Fin 3 × Bool) : Set Lat :=
  {x | x ∈ InB Finset.univ m 0 ∧ x s.1 = if s.2 then m else 0}

theorem flatL_mem {m : ℤ} {k : Fin 3} {x : Lat} (hx : x ∈ InB Finset.univ m 0) :
    flatL k x ∈ InB (fI k) m 0 := fun l => by
  have := InB.in hx (Finset.mem_univ l)
  by_cases hl : l = k
  · subst hl; rw [if_neg (fun h => mem_fI.1 h rfl), flatL_self]
  · rw [if_pos (mem_fI.2 hl), flatL_ne hl]; exact this

theorem prj_flatL {m D : ℤ} (hD : 0 ≤ D) (k : Fin 3) (x : Lat) :
    prj m D (flatL k x) = flatL k (prj m D x) := by
  funext l
  by_cases hl : l = k
  · subst hl; simp only [prj, flatL_self]; rw [if_pos hD]
  · simp only [prj, flatL_ne hl]

/-- Fillings of the six faces of a cube that agree on the edges. -/
structure CubeFaces (m D D' : ℤ) where
  ι : Fin 3 × Bool → Type
  Q : ∀ s, Pattern (fI s.1) m D' (ι s)
  d : ∀ s, ι s → ℤ
  hd : ∀ s, (Q s).IsDepth (d s)
  hD : 0 < D
  hDD : D + 2 < D'
  hm : 2 * D' < m
  /-- near the edges the fillings are straight -/
  deep : ∀ s c, D + 1 < d s c
  compat : ∀ s s' x, x ∈ OnF m s → x ∈ OnF m s' → (∃ c, flatL s.1 x ∈ (Q s).P (d s) c) →
    ∃ c, flatL s'.1 x ∈ (Q s').P (d s') c

/-- At depth less than `d c`, the filling is given by the projection. -/
theorem Pattern.mem_P_iff {I : Finset (Fin 3)} {m D : ℤ} {ι : Type*} {Q : Pattern I m D ι}
    {d : ι → ℤ} {c : ι} {s : ℤ} {x : Lat} (hx : x ∈ Lay I m s) (h0 : 0 ≤ s) (h : s < d c) :
    x ∈ Q.P d c ↔ prj m D x ∈ Q.Γ c := by
  constructor
  · rintro ⟨s', -, -, h1, -, h2⟩
    have := lay_unique hx h1
    exact h2.resolve_right (by omega)
  · intro h1; exact ⟨s, h0, h.le, hx, Pattern.Γ_subset_H c h1, Or.inl h1⟩

namespace CubeFaces

variable {m D D' : ℤ} (𝓕 : CubeFaces m D D')

/-- The union of the fillings. -/
def B : Set Lat := {x | ∃ s, x ∈ OnF m s ∧ ∃ c, flatL s.1 x ∈ (𝓕.Q s).P (𝓕.d s) c}

theorem mem_B {s : Fin 3 × Bool} {x : Lat} (hx : x ∈ OnF m s) :
    x ∈ 𝓕.B ↔ ∃ c, flatL s.1 x ∈ (𝓕.Q s).P (𝓕.d s) c :=
  ⟨fun ⟨s', h1, h2⟩ => 𝓕.compat s' s x h1 hx h2, fun h => ⟨s, hx, h⟩⟩

theorem B_sub : 𝓕.B ⊆ Lay Finset.univ m 0 := by
  rintro x ⟨s, ⟨h1, h2⟩, -⟩
  exact ⟨h1, s.1, Finset.mem_univ _, by split_ifs at h2 <;> omega⟩

theorem exists_onF {x : Lat} (hx : x ∈ Lay Finset.univ m 0) : ∃ s, x ∈ OnF m s := by
  obtain ⟨h1, i, -, h2 | h2⟩ := hx
  · exact ⟨(i, false), h1, by simpa using h2⟩
  · exact ⟨(i, true), h1, by simpa using h2⟩

/-- A point of a face, near an edge: the filling is given by the projection. -/
theorem near_iff {s : Fin 3 × Bool} (c : 𝓕.ι s) {x : Lat} (hx : x ∈ OnF m s) {l : Fin 3}
    (hl : l ≠ s.1) (h : x l ≤ D + 1 ∨ m - (D + 1) ≤ x l) :
    flatL s.1 x ∈ (𝓕.Q s).P (𝓕.d s) c ↔ flatL s.1 (prj m D' x) ∈ (𝓕.Q s).Γ c := by
  have h1 := flatL_mem (k := s.1) hx.1
  have hf := mem_fI.2 hl
  obtain ⟨r, r0, hr⟩ := exists_lay h1 ⟨l, hf⟩
  have h2 := InB.in hr.1 hf
  rw [flatL_ne hl] at h2
  have := 𝓕.deep s c
  rw [Pattern.mem_P_iff hr r0 (by omega), prj_flatL (by have := 𝓕.hDD; have := 𝓕.hD; omega)]

include 𝓕 in
theorem prj_onF {s : Fin 3 × Bool} {x : Lat} (hx : x ∈ OnF m s) :
    prj m D x ∈ OnF m s := by
  have hD := 𝓕.hD; have hDD := 𝓕.hDD; have hm := 𝓕.hm
  refine ⟨fun l => ?_, ?_⟩
  · have := InB.in hx.1 (Finset.mem_univ l)
    rw [if_pos (Finset.mem_univ l)]
    simp only [prj]; split_ifs <;> omega
  · have h := hx.2
    simp only [prj]; rw [h]; split_ifs <;> omega

theorem B_str : Straight Finset.univ m D 𝓕.B := by
  intro x hx
  obtain ⟨s, hs⟩ := exists_onF hx
  have hD := 𝓕.hD
  have hDD := 𝓕.hDD
  have hm := 𝓕.hm
  have hs' := 𝓕.prj_onF hs
  rw [𝓕.mem_B hs, 𝓕.mem_B hs']
  by_cases hn : ∃ l, l ≠ s.1 ∧ (x l ≤ D ∨ m - D ≤ x l)
  · obtain ⟨l, hl, h⟩ := hn
    refine exists_congr fun c => ?_
    rw [𝓕.near_iff c hs hl (by omega), 𝓕.near_iff c hs' hl (by
      simp only [prj]; split_ifs <;> omega)]
    rw [show prj m D' (prj m D x) = prj m D' x from funext fun l => by
      simp only [prj]; split_ifs <;> omega]
  · push Not at hn
    rw [show flatL s.1 (prj m D x) = flatL s.1 x from funext fun l => by
      by_cases hl : l = s.1
      · subst hl; rw [flatL_self, flatL_self]
      · rw [flatL_ne hl, flatL_ne hl]
        have := hn l hl
        simp only [prj]; split_ifs <;> omega]

theorem B_cor : ∀ x ∈ 𝓕.B, ∃ i, D < x i ∧ x i < m - D := by
  rintro x ⟨s, hs, c, hc⟩
  have hDD := 𝓕.hDD; have hm := 𝓕.hm; have hD := 𝓕.hD
  by_cases hn : ∃ l, l ≠ s.1 ∧ (x l ≤ D ∨ m - D ≤ x l)
  · obtain ⟨l, hl, h⟩ := hn
    have h1 := (𝓕.near_iff c hs hl (by omega)).1 hc
    obtain ⟨i, hi, h2, h3⟩ := (𝓕.Q s).cor c _ h1
    rw [flatL_ne (mem_fI.1 hi)] at h2 h3
    simp only [prj] at h2 h3
    refine ⟨i, ?_, ?_⟩ <;> split_ifs at h2 h3 <;> omega
  · push Not at hn
    have h := hn (fi s.1) (mem_fI.1 (by simp [fI]))
    exact ⟨fi s.1, by omega, by omega⟩

/-- Two adjacent points of the same face. -/
theorem link_face {s : Fin 3 × Bool} {x y : Lat} (hx : x ∈ 𝓕.B) (hy : y ∈ 𝓕.B) (h : KAdj x y)
    (hne : x ≠ y) (hs : x ∈ OnF m s) (hys : y ∈ OnF m s) :
    ∃ δ, nb x δ ∈ 𝓕.B ∧ nb x δ δ.1 = y δ.1 := by
  obtain ⟨c, hc⟩ := (𝓕.mem_B hs).1 hx
  obtain ⟨c', hc'⟩ := (𝓕.mem_B hys).1 hy
  have hk : KAdj (flatL s.1 x) (flatL s.1 y) := fun l => by
    by_cases hl : l = s.1
    · subst hl; simp [flatL_self]
    · rw [flatL_ne hl, flatL_ne hl]; exact h l
  have hcc : c = c' := by
    by_contra hcc
    exact Pattern.nonadj (𝓕.hd s) hcc hc hc' hk
  subst hcc
  have hne' : flatL s.1 x ≠ flatL s.1 y := fun e => hne (funext fun l => by
    by_cases hl : l = s.1
    · subst hl; rw [hs.2, hys.2]
    · have := congrFun e l; rwa [flatL_ne hl, flatL_ne hl] at this)
  obtain ⟨δ, h1, h2⟩ := Pattern.linked (𝓕.hd s) c _ hc _ hc' hk hne'
  have hδ : δ.1 ≠ s.1 := fun e => by
    have h3 := nb_self (flatL s.1 x) δ
    rw [h2, e, flatL_self, flatL_self] at h3
    split_ifs at h3 <;> omega
  have e : flatL s.1 (nb x δ) = nb (flatL s.1 x) δ := by
    funext l
    by_cases hl : l = s.1
    · subst hl; rw [flatL_self, nb_ne _ _ hδ.symm, flatL_self]
    · by_cases hl' : l = δ.1
      · subst hl'; rw [flatL_ne hl, nb_self, nb_self, flatL_ne hl]
      · rw [flatL_ne hl, nb_ne _ _ hl', nb_ne _ _ hl', flatL_ne hl]
  have h3 : nb x δ δ.1 = y δ.1 := by
    have := congrFun e δ.1
    rw [flatL_ne hδ, h2, flatL_ne hδ] at this
    exact this
  refine ⟨δ, ⟨s, ⟨fun l => ?_, ?_⟩, c, by rw [e]; exact h1⟩, h3⟩
  · by_cases hl : l = δ.1
    · subst hl; rw [h3]; exact hys.1 _
    · rw [nb_ne _ _ hl]; exact hs.1 l
  · rw [nb_ne _ _ hδ.symm]; exact hs.2

theorem B_link : Linked 𝓕.B := by
  rintro x hx y hy h hne
  obtain ⟨s, hs⟩ := exists_onF (𝓕.B_sub hx)
  have hDD := 𝓕.hDD; have hm := 𝓕.hm; have hD := 𝓕.hD
  by_cases hys : y ∈ OnF m s
  · exact 𝓕.link_face hx hy h hne hs hys
  · -- two faces with a common edge
    obtain ⟨c, hc⟩ := (𝓕.mem_B hs).1 hx
    obtain ⟨s', hs'⟩ := exists_onF (𝓕.B_sub hy)
    have a1 := abs_le.1 (h s.1)
    have a2 := abs_le.1 (h s'.1)
    have b1 := hs.2; have b2 := hs'.2
    have r1 := InB.in hs.1 (Finset.mem_univ s'.1)
    have r2 := InB.in hs'.1 (Finset.mem_univ s.1)
    have b3 : y s.1 ≠ if s.2 then m else 0 := fun e => hys ⟨hs'.1, e⟩
    have hk : s'.1 ≠ s.1 := fun e => by
      rw [e] at b2 a2
      split_ifs at b1 b2 b3 <;> omega
    by_cases hxs : x s'.1 = y s'.1
    · -- `x` is also on the second face
      exact 𝓕.link_face hx hy h hne ⟨hs.1, by rw [hxs]; exact b2⟩ hs'
    · let δ : Fin 3 × Bool := (s'.1, s'.2)
      have h3 : nb x δ s'.1 = y s'.1 := by
        rw [show nb x δ s'.1 = _ from nb_self x δ]
        simp only [δ]
        split_ifs at b2 ⊢ <;> omega
      have hn : nb x δ ∈ OnF m s := by
        refine ⟨fun l => ?_, ?_⟩
        · by_cases hl : l = s'.1
          · subst hl; rw [h3]; exact hs'.1 _
          · rw [nb_ne x δ hl]; exact hs.1 l
        · rw [nb_ne x δ hk.symm]; exact hs.2
      refine ⟨δ, (𝓕.mem_B hn).2 ⟨c, ?_⟩, h3⟩
      rw [𝓕.near_iff c hn hk (by rw [h3, b2]; split_ifs <;> omega)]
      rw [𝓕.near_iff c hs hk (by split_ifs at b2 <;> omega)] at hc
      rwa [show prj m D' (nb x δ) = prj m D' x from funext fun l => by
        by_cases hl : l = s'.1
        · subst hl; simp only [prj]; rw [h3]
          split_ifs at b2 ⊢ <;> omega
        · simp only [prj]; rw [nb_ne x δ hl]]

theorem B_finite : 𝓕.B.Finite := by
  refine (finite_Icc (fun _ => 0 : Lat) fun _ => m).subset fun x hx => ?_
  have h := (𝓕.B_sub hx).1
  exact ⟨fun l => (InB.in h (Finset.mem_univ l)).1, fun l => by
    have := (InB.in h (Finset.mem_univ l)).2; simpa using this⟩

/-- **The pattern on the boundary of a cube.** -/
def pat : Pattern Finset.univ m D (Comps 𝓕.B) :=
  compPat 𝓕.hD (by have := 𝓕.hDD; have := 𝓕.hm; omega) 𝓕.B_sub 𝓕.B_str 𝓕.B_cor 𝓕.B_link

theorem pat_Γ (C : Comps 𝓕.B) : 𝓕.pat.Γ C = C.1 := rfl

end CubeFaces

end DetCofPos
