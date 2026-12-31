import DetCofPos.Alexander.Covering
import DetCofPos.Alexander.Inside

/-!
# A sphere bounds a region

`T` is a finite simplicial complex in `ℝ³` such that the complement of `T.space` is connected. This
is the case if `T.space` is convex (`isPreconnected_compl_of_convex`).

* `IsCyc T Z`: `Z` is a set of triangles of `T`, contained in the interior of `T.space`, and each
  edge is in an even number of triangles of `Z`.
* `local_potential`: near an interior vertex `v`, the set `Z` is the boundary of a set of
  tetrahedra.
* `IsCyc.bounds`: `Z` is the boundary of a set of tetrahedra contained in the interior of `T.space`.
* `exists_region`: two discs of `T` with the same boundary, disjoint elsewhere and contained in the
  interior of `T.space`, bound a region.
* `theta_fill_sphere`: Proposition 2.6 of [Alex] for three discs in the interior of `T.space`,
  without a hypothesis on the existence of the regions.

At a vertex, the link is a sphere and an even set of edges of the link is the boundary of a set of
triangles of the link. Two local solutions differ by a constant modulo two. These constants define a
covering of `ℝ³` with two sheets. It has a section (`exists_section`), which gives the global
solution. No separation theorem is cited.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

variable {T F D D₁ D₂ B : SimplicialComplex ℝ (Sp 3)} {Z : Set (Finset (Sp 3))}

/-- A set of triangles in the interior, with an even number of triangles at each edge. -/
structure IsCyc (T : SimplicialComplex ℝ (Sp 3)) (Z : Set (Finset (Sp 3))) : Prop where
  sub : Z ⊆ T.faces
  tri : ∀ τ ∈ Z, τ.card = 3
  int : ∀ τ ∈ Z, convexHull ℝ (τ : Set (Sp 3)) ⊆ interior T.space
  even : ∀ e : Finset (Sp 3), e.card = 2 → Even {τ ∈ Z | e ⊆ τ}.ncard

/-- The union of the triangles of `Z`. -/
def cycSp (Z : Set (Finset (Sp 3))) : Set (Sp 3) := {x | ∃ τ ∈ Z, x ∈ convexHull ℝ (τ : Set (Sp 3))}

theorem isClosed_cycSp (hT : T.faces.Finite) (hZ : Z ⊆ T.faces) : IsClosed (cycSp Z) := by
  have e : cycSp Z = ⋃ τ ∈ Z, convexHull ℝ (τ : Set (Sp 3)) := by
    ext x; simp [cycSp]
  rw [e]
  exact ((hT.subset hZ).isCompact_biUnion fun s _ =>
    (Finset.finite_toSet s).isCompact_convexHull ℝ).isClosed

/-- A point of the interior is in a tetrahedron. -/
theorem exists_tetra_mem (hT : T.faces.Finite) {x : Sp 3} (hx : x ∈ interior T.space) :
    ∃ u ∈ T.faces, u.card = 4 ∧ x ∈ convexHull ℝ (u : Set (Sp 3)) := by
  by_contra! hcon
  have h1 : IsClosed (tetraSp T univ) := (isCompact_tetraSp hT).isClosed
  obtain ⟨z, hz, u, hu, h4, hzu, -⟩ := exists_open_tetra hT
    (h1.isOpen_compl.inter isOpen_interior)
    ⟨x, fun ⟨u, hu, h4, _, hxu⟩ => hcon u hu h4 hxu, hx⟩ fun z hz => interior_subset hz.2
  exact hz.1 ⟨u, hu, h4, mem_univ _, hzu⟩

/-- **The local solution**, at a vertex. -/
theorem local_potential (hT : T.faces.Finite) (z : IsCyc T Z) {v : Sp 3} (hv : {v} ∈ T.faces)
    (hvi : v ∈ interior T.space) : ∃ Q : Set (Finset (Sp 3)), ∀ τ ∈ T.faces, τ.card = 3 → v ∈ τ →
      ∀ u ∈ T.faces, ∀ u' ∈ T.faces, u.card = 4 → u'.card = 4 → τ ⊆ u → τ ⊆ u' → u ≠ u' →
        ((u ∈ Q ↔ u' ∉ Q) ↔ τ ∈ Z) := by
  classical
  have hbar : bar ({v} : Finset (Sp 3)) = v := by
    have := bar_mem (Finset.singleton_nonempty v)
    simpa using this
  have hc : bar ({v} : Finset (Sp 3)) ∈ interior T.space := by rw [hbar]; exact hvi
  -- the link without a triangle is a disc
  obtain ⟨u₀, hu₀, h40, hvu₀⟩ := exists_tetra_mem hT hvi
  have hv₀ : {v} ⊆ u₀ := subset_of_pos hu₀ hvu₀ fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    have := coord_bar hv (Finset.mem_singleton_self v)
    rw [hbar] at this
    rw [this]; simp
  obtain ⟨h₀, h30⟩ := link_tri hu₀ h40 hv₀ (Finset.mem_singleton_self v)
  set t₀ := u₀.erase v with ht₀
  obtain ⟨C⟩ := nonempty_sqChart_link hT hv hc h₀ h30
  set L := eraseCx (linkCx T {v}) t₀ (maximal_triangle h30) with hLdef
  have hL : L.faces.Finite := eraseCx_finite (linkCx_finite hT)
  set P := C.polySphere hL with hP
  have memL : ∀ t, t ∈ L.faces ↔ t ∈ (linkCx T {v}).faces ∧ t ≠ t₀ := fun t => Iff.rfl
  -- the edges of the link that come from `Z`
  set z₀ : Finset (edgeSet hL) := Finset.univ.filter fun e => insert v e.1 ∈ Z with hz₀
  have hve : ∀ e ∈ L.faces, v ∉ e := fun e he h =>
    he.1.2.1 (Finset.singleton_subset_iff.2 h)
  have hedge : ∀ τ ∈ T.faces, τ.card = 3 → v ∈ τ → τ.erase v ∈ edgeSet hL := by
    intro τ hτ h3 hvτ
    have h2 : (τ.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvτ, h3]
    refine (mem_edgeSet hL).2 ⟨(memL _).2 ⟨⟨T.down_closed hτ (Finset.erase_subset _ _)
      (Finset.card_pos.1 (by omega)), fun h => Finset.notMem_erase v τ (h (by simp)), τ, hτ,
        by simpa using hvτ, Finset.erase_subset _ _⟩, fun h => ?_⟩, h2⟩
    rw [h, h30] at h2; omega
  have heven : ∀ x, Even {e ∈ z₀ | x ∈ P.ends e}.card := by
    intro x
    by_cases hxv : x = v
    · rw [Finset.filter_eq_empty_iff.2 fun e _ h => ?_]
      · simp
      · have h : x ∈ e.1 := h
        exact hve e.1 ((mem_edgeSet hL).1 e.2).1 (hxv ▸ h)
    · have h1 : {τ ∈ Z | {v, x} ⊆ τ} =
          (fun e : edgeSet hL => insert v e.1) '' ({e ∈ z₀ | x ∈ P.ends e} : Finset _) := by
        ext τ
        constructor
        · rintro ⟨hτ, hsub⟩
          have hvτ : v ∈ τ := hsub (by simp)
          refine ⟨⟨τ.erase v, hedge τ (z.sub hτ) (z.tri τ hτ) hvτ⟩, ?_, Finset.insert_erase hvτ⟩
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_erase.2 ⟨hxv, hsub (by simp)⟩⟩)
          change insert v (τ.erase v) ∈ Z
          rwa [Finset.insert_erase hvτ]
        · rintro ⟨e, he, rfl⟩
          obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
          have h3 : x ∈ e.1 := h3
          exact ⟨(Finset.mem_filter.1 h2).2, Finset.insert_subset (Finset.mem_insert_self _ _)
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem h3))⟩
      have h2 := z.even {v, x} (Finset.card_pair (Ne.symm hxv))
      rw [h1, InjOn.ncard_image, ncard_coe_finset] at h2
      · exact h2
      · intro e _ e' _ h
        have h : insert v e.1 = insert v e'.1 := h
        have a := hve e.1 ((mem_edgeSet hL).1 e.2).1
        have a' := hve e'.1 ((mem_edgeSet hL).1 e'.2).1
        exact Subtype.ext (by rw [← Finset.erase_insert a, h, Finset.erase_insert a'])
  obtain ⟨A, hA⟩ := P.bounds z₀ heven
  -- the polygon of a triangle of the link
  let fc : Finset (Sp 3) → Option (triSet hL) := fun t =>
    if h : t ∈ triSet hL then some ⟨t, h⟩ else none
  refine ⟨{u | fc (u.erase v) ∈ A}, fun τ hτ h3 hvτ u hu u' hu' h4 h4' hτu hτu' hne => ?_⟩
  have hlink : ∀ s ∈ T.faces, s.card = 4 → τ ⊆ s → s.erase v ∈ (linkCx T {v}).faces ∧
      (s.erase v).card = 3 ∧ τ.erase v ⊆ s.erase v := fun s hs hs4 hτs => by
    obtain ⟨a, b⟩ := link_tri hs hs4 (by simpa using hτs hvτ) (Finset.mem_singleton_self v)
    exact ⟨a, b, Finset.erase_subset_erase _ hτs⟩
  obtain ⟨a1, a2, a3⟩ := hlink u hu h4 hτu
  obtain ⟨b1, b2, b3⟩ := hlink u' hu' h4' hτu'
  have htne : u.erase v ≠ u'.erase v := fun h => hne (by
    rw [← Finset.insert_erase (hτu hvτ), h, Finset.insert_erase (hτu' hvτ)])
  set e : edgeSet hL := ⟨τ.erase v, hedge τ hτ h3 hvτ⟩ with he
  obtain ⟨heL, he2⟩ := (mem_edgeSet hL).1 e.2
  obtain ⟨t₁, t₂, -, h12⟩ := link_two hT hv hc heL.1 he2
  have hfc : ∀ t ∈ (linkCx T {v}).faces, t.card = 3 → e.1 ⊆ t → e ∈ P.edges (fc t) := by
    intro t ht ht3 het
    by_cases h : t ∈ triSet hL
    · simp only [fc, dif_pos h]
      exact (mem_polyEdges_some hL).2 het
    · simp only [fc, dif_neg h]
      refine (mem_polyEdges_none hL).2 ((C.card_trisOf hL e.2).resolve_right fun h2 => ?_)
      have ht0 : t = t₀ := by
        by_contra h'
        exact h ((mem_triSet hL).2 ⟨(memL t).2 ⟨ht, h'⟩, ht3⟩)
      obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 h2
      have key : ∀ s ∈ trisOf hL e.1, s ≠ t ∧ (s = t₁ ∨ s = t₂) := fun s hs => by
        obtain ⟨c1, c2⟩ := (mem_trisOf hL).1 hs
        obtain ⟨c3, c4⟩ := (mem_triSet hL).1 c1
        exact ⟨ht0 ▸ c3.2, (h12 s).1 ⟨c3.1, c4, c2⟩⟩
      obtain ⟨d1, d2⟩ := key a (by rw [hs]; simp)
      obtain ⟨d3, d4⟩ := key b (by rw [hs]; simp)
      have d5 := (h12 t).1 ⟨ht, ht3, het⟩
      grind
  have hfne : fc (u.erase v) ≠ fc (u'.erase v) := by
    intro h
    by_cases h1 : u.erase v ∈ triSet hL <;> by_cases h2 : u'.erase v ∈ triSet hL
    · simp only [fc, dif_pos h1, dif_pos h2, Option.some.injEq, Subtype.mk.injEq] at h
      exact htne h
    · simp [fc, h1, h2] at h
    · simp [fc, h1, h2] at h
    · have key : ∀ t ∈ (linkCx T {v}).faces, t.card = 3 → t ∉ triSet hL → t = t₀ :=
        fun t ht ht3 h => by
          by_contra h'
          exact h ((mem_triSet hL).2 ⟨(memL t).2 ⟨ht, h'⟩, ht3⟩)
      exact htne ((key _ a1 a2 h1).trans (key _ b1 b2 h2).symm)
  have hez : τ ∈ Z ↔ e ∈ z₀ := by
    rw [hz₀, Finset.mem_filter]
    change _ ↔ _ ∧ insert v (τ.erase v) ∈ Z
    rw [Finset.insert_erase hvτ]; simp
  rw [hez, hA e, mem_ofPred_eq, mem_ofPred_eq]
  obtain ⟨φ, ψ, hφψ, h2⟩ := P.two_faces e
  have k1 := (h2 _).1 (hfc _ a1 a2 a3)
  have k2 := (h2 _).1 (hfc _ b1 b2 b3)
  have e1 := hfc _ a1 a2 a3
  have e2 := hfc _ b1 b2 b3
  constructor
  · intro h
    by_cases h5 : fc (u.erase v) ∈ A
    · exact ⟨_, h5, _, h.1 h5, e1, e2⟩
    · exact ⟨_, not_not.1 fun h6 => h5 (h.2 h6), _, h5, e2, e1⟩
  · rintro ⟨α, hα, β, hβ, m1, m2⟩
    have m1 := (h2 _).1 m1
    have m2 := (h2 _).1 m2
    have hαβ : α ≠ β := fun h => hβ (h ▸ hα)
    generalize fc (u.erase v) = p at k1 hfne ⊢
    generalize fc (u'.erase v) = q at k2 hfne ⊢
    clear * - k1 k2 hfne m1 m2 hαβ hα hβ
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl <;> rcases m1 with rfl | rfl <;>
      rcases m2 with rfl | rfl <;> simp_all

/-! ### The charts of the covering -/

/-- The interior vertices, and one more index for the complement of the sphere. -/
abbrev Idx (T : SimplicialComplex ℝ (Sp 3)) : Type :=
  Option {v : Sp 3 // {v} ∈ T.faces ∧ v ∈ interior T.space}

/-- The open sets of the covering. -/
def base (T : SimplicialComplex ℝ (Sp 3)) (Z : Set (Finset (Sp 3))) : Idx T → Set (Sp 3)
  | none => (cycSp Z)ᶜ
  | some v => {x ∈ interior T.space | 0 < coord T x v.1}

theorem isOpen_base (hT : T.faces.Finite) (z : IsCyc T Z) : ∀ i, IsOpen (base T Z i)
  | none => (isClosed_cycSp hT z.sub).isOpen_compl
  | some v => by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hpos⟩
    filter_upwards [isOpen_interior.mem_nhds hx, near_carrier hT hx (σ := {v.1}) fun w hw => by
      rwa [Finset.mem_singleton.1 hw]] with y h1 h2
    exact ⟨h1, h2.2 _ (Finset.mem_singleton_self _)⟩

theorem exists_base (z : IsCyc T Z) (x : Sp 3) : ∃ i, x ∈ base T Z i := by
  by_cases h : x ∈ cycSp Z
  · obtain ⟨τ, hτ, hx⟩ := h
    have hxi := z.int τ hτ hx
    obtain ⟨ρ, hρ, -, hpos⟩ := exists_carrier (interior_subset hxi)
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hρ
    have hvτ := subset_of_pos (z.sub hτ) hx (fun w hw => (hpos w).2 hw) hv
    exact ⟨some ⟨v, singleton_mem_faces hρ hv, z.int τ hτ (subset_convexHull ℝ _ hvτ)⟩, hxi,
      (hpos v).2 hv⟩
  · exact ⟨none, h⟩

/-- A choice of the local solutions. -/
theorem exists_pot (hT : T.faces.Finite) (z : IsCyc T Z) : ∃ P : Idx T → Set (Finset (Sp 3)),
    P none = ∅ ∧ ∀ i, ∀ x ∈ base T Z i, ∀ τ ∈ T.faces, τ.card = 3 →
      x ∈ convexHull ℝ (τ : Set (Sp 3)) → ∀ u ∈ T.faces, ∀ u' ∈ T.faces, u.card = 4 →
        u'.card = 4 → τ ⊆ u → τ ⊆ u' → u ≠ u' → ((u ∈ P i ↔ u' ∉ P i) ↔ τ ∈ Z) := by
  choose Q hQ using fun v : {v : Sp 3 // {v} ∈ T.faces ∧ v ∈ interior T.space} =>
    local_potential hT z v.2.1 v.2.2
  refine ⟨fun i => i.elim ∅ Q, rfl, ?_⟩
  rintro (_ | v) x hx τ hτ h3 hxτ u hu u' hu' h4 h4' h5 h5' hne
  · have h1 : τ ∉ Z := fun h => hx ⟨τ, h, hxτ⟩
    simp [h1]
  · refine hQ v τ hτ h3 ?_ u hu u' hu' h4 h4' h5 h5' hne
    exact subset_of_pos (σ := {v.1}) hτ hxτ (fun w hw => by
      rw [Finset.mem_singleton.1 hw]; exact hx.2) (Finset.mem_singleton_self _)

theorem int_or_none {i j : Idx T} {x : Sp 3} (hi : x ∈ base T Z i) (hj : x ∈ base T Z j) :
    x ∈ interior T.space ∨ i = none ∧ j = none := by
  rcases i with _ | v
  · rcases j with _ | w
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl hj.1
  · exact Or.inl hi.1

/-- Two local solutions differ by a constant near each point. -/
theorem pot_const (hT : T.faces.Finite) {P : Idx T → Set (Finset (Sp 3))}
    (hP : ∀ i, ∀ x ∈ base T Z i, ∀ τ ∈ T.faces, τ.card = 3 →
      x ∈ convexHull ℝ (τ : Set (Sp 3)) → ∀ u ∈ T.faces, ∀ u' ∈ T.faces, u.card = 4 →
        u'.card = 4 → τ ⊆ u → τ ⊆ u' → u ≠ u' → ((u ∈ P i ↔ u' ∉ P i) ↔ τ ∈ Z))
    {i j : Idx T} {x : Sp 3} (hi : x ∈ base T Z i) (hj : x ∈ base T Z j) {u u' : Finset (Sp 3)}
    (hu : u ∈ T.faces) (h4 : u.card = 4) (hxu : x ∈ convexHull ℝ (u : Set (Sp 3)))
    (hu' : u' ∈ T.faces) (h4' : u'.card = 4) (hxu' : x ∈ convexHull ℝ (u' : Set (Sp 3))) :
    (u ∈ P i ↔ u ∈ P j) ↔ (u' ∈ P i ↔ u' ∈ P j) := by
  rcases int_or_none hi hj with hx | ⟨rfl, rfl⟩
  swap
  · simp
  by_contra hcon
  obtain ⟨ρ, hρ, hw, hpos⟩ := exists_carrier (interior_subset hx)
  have hp : ∀ v ∈ ρ, 0 < coord T x v := fun v hv => (hpos v).2 hv
  obtain ⟨τ, hτ, h3, hρτ, ⟨w, hw1, hw4, hτw, hwQ⟩, w', hw1', hw4', hτw', hwQ'⟩ :=
    exists_crossing_at (Q := {w | (w ∈ P i ↔ w ∈ P j) ↔ (u ∈ P i ↔ u ∈ P j)}) hT hx hw.mem hp hu h4
      (subset_of_pos hu hxu hp) Iff.rfl hu' h4' (subset_of_pos hu' hxu' hp) fun h => hcon h.symm
  have hne : w ≠ w' := fun h => hwQ' (h ▸ hwQ)
  have hxτ := hull_mono hρτ hw.mem
  have a := hP i x hi τ hτ h3 hxτ w hw1 w' hw1' hw4 hw4' hτw hτw' hne
  have b := hP j x hj τ hτ h3 hxτ w hw1 w' hw1' hw4 hw4' hτw hτw' hne
  rw [mem_ofPred_eq] at hwQ hwQ'
  clear * - a b hwQ hwQ'
  by_cases c1 : w ∈ P i <;> by_cases c2 : w ∈ P j <;> by_cases c3 : w' ∈ P i <;>
    by_cases c4 : w' ∈ P j <;> by_cases c5 : τ ∈ Z <;> simp_all

/-- **A cycle is a boundary.** -/
theorem IsCyc.bounds (hT : T.faces.Finite) (hTc : IsPreconnected T.spaceᶜ) (z : IsCyc T Z) :
    ∃ Q : Set (Finset (Sp 3)), tetraSp T Q ⊆ interior T.space ∧
      ∀ τ ∈ T.faces, τ.card = 3 → bar τ ∈ interior T.space → (Sep hT Q τ ↔ τ ∈ Z) := by
  classical
  obtain ⟨P, hP0, hP⟩ := exists_pot hT z
  -- the cocycle
  let c : Idx T → Idx T → Sp 3 → Bool := fun i j x => decide (¬ ∀ u ∈ T.faces, u.card = 4 →
    x ∈ convexHull ℝ (u : Set (Sp 3)) → (u ∈ P i ↔ u ∈ P j))
  have hc : ∀ {i j x u}, x ∈ base T Z i → x ∈ base T Z j → u ∈ T.faces → u.card = 4 →
      x ∈ convexHull ℝ (u : Set (Sp 3)) → c i j x = decide (¬ (u ∈ P i ↔ u ∈ P j)) := by
    intro i j x u hi hj hu h4 hxu
    refine decide_eq_decide.2 (not_congr ⟨fun h => h u hu h4 hxu, fun h u' hu' h4' hxu' => ?_⟩)
    exact (pot_const hT hP hi hj hu h4 hxu hu' h4' hxu').1 h
  have hcn : ∀ x, c none none x = false := fun x => by simp [c]
  have hcont : ∀ i j, ContinuousOn (c i j) (base T Z i ∩ base T Z j) := by
    intro i j x hx
    rcases int_or_none hx.1 hx.2 with hxi | ⟨rfl, rfl⟩
    · obtain ⟨ρ, hρ, hw, hpos⟩ := exists_carrier (interior_subset hxi)
      have h1 : ∀ᶠ y in 𝓝[base T Z i ∩ base T Z j] x, c i j y = c i j x := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_interior.mem_nhds hxi),
          nhdsWithin_le_nhds (near_carrier hT hxi fun v (hv : v ∈ ρ) => (hpos v).2 hv)]
          with y hy hyi hyρ
        obtain ⟨u, hu, h4, hyu⟩ := exists_tetra_mem hT hyi
        rw [hc hy.1 hy.2 hu h4 hyu, hc hx.1 hx.2 hu h4
          (hull_mono (subset_of_pos hu hyu hyρ.2) hw.mem)]
      exact (tendsto_const_nhds (x := c i j x)).congr' (h1.mono fun _ h => h.symm)
    · exact continuousWithinAt_const.congr (fun y _ => hcn y) (hcn x)
  have hcomp : ∀ i j k, ∀ x ∈ base T Z i ∩ base T Z j ∩ base T Z k,
      (c i j x ^^ c j k x) = c i k x := by
    intro i j k x hx
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    by_cases hxi : x ∈ interior T.space
    · obtain ⟨u, hu, h4, hxu⟩ := exists_tetra_mem hT hxi
      rw [hc hi hj hu h4 hxu, hc hj hk hu h4 hxu, hc hi hk hu h4 hxu]
      by_cases a : u ∈ P i <;> by_cases b : u ∈ P j <;> by_cases d : u ∈ P k <;> simp [a, b, d]
    · obtain ⟨rfl, rfl⟩ := (int_or_none hi hj).resolve_left hxi
      obtain ⟨-, rfl⟩ := (int_or_none hj hk).resolve_left hxi
      simp [hcn]
  obtain ⟨s, hs, hsc⟩ := exists_section (isOpen_base hT z) (exists_base z) c hcont
    (fun i x _ => by simp [c]) hcomp
  set a := s none with ha
  -- the open tetrahedra are in the complement of the sphere
  have hopen : ∀ u ∈ T.faces, u.card = 4 → openAt T u u ⊆ base T Z none := by
    rintro u hu h4 y ⟨-, hy⟩ ⟨τ, hτ, hyτ⟩
    have := Finset.card_le_card (subset_of_pos (z.sub hτ) hyτ hy)
    have := z.tri τ hτ
    omega
  -- the value in a tetrahedron, seen from a point of the closed tetrahedron
  have hval : ∀ {i p u}, p ∈ base T Z i → u ∈ T.faces → u.card = 4 →
      p ∈ convexHull ℝ (u : Set (Sp 3)) → a (bar u) = (s i p ^^ decide (u ∈ P i)) := by
    intro i p u hp hu h4 hpu
    have hun := T.nonempty_of_mem_faces hu
    have h1 : ∀ᶠ y in 𝓝 p, y ∈ base T Z i ∧ s i y = s i p := by
      have hn := (isOpen_base hT z i).mem_nhds hp
      exact (eventually_mem_nhds_iff.2 hn |>.mono fun _ h => mem_of_mem_nhds h).and
        (((hs i).continuousAt hn).eventually (isOpen_discrete {s i p} |>.mem_nhds rfl))
    have h2 : Tendsto (fun d : ℝ => (1 - d) • p + d • bar u) (𝓝[>] 0) (𝓝 p) := by
      have h3 : Continuous fun d : ℝ => (1 - d) • p + d • bar u := by fun_prop
      have h4 := h3.tendsto 0
      rw [sub_zero, one_smul, zero_smul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨d, ⟨hd, hds⟩, hd0, hd1⟩ := ((h2.eventually h1).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    set q := (1 - d) • p + d • bar u with hq
    have hqu : q ∈ openAt T u u := by
      refine ⟨convex_convexHull ℝ _ hpu (bar_mem hun) (by linarith) hd0.le (by ring),
        fun v hv => ?_⟩
      rw [hq, coord_combo hu hpu (bar_mem hun) (by linarith) hd0.le (by ring), coord_bar hu hv]
      have h5 : (0 : ℝ) < (u.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hun.card_pos)
      have := mul_nonneg (by linarith : 0 ≤ 1 - d) (coord_nonneg T p v)
      have := mul_pos hd0 h5
      linarith
    have hq0 := hopen u hu h4 hqu
    have h5 : a (bar u) = a q := (convex_openAt hu).isPreconnected.constant
      ((hs none).mono (hopen u hu h4)) (bar_openAt hu subset_rfl) hqu
    rw [h5, ha, hsc i none q ⟨hd, hq0⟩, hds, hc hd hq0 hu h4 hqu.1, hP0]
    simp
  -- the outer value
  obtain ⟨y₀, hy₀⟩ : (T.spaceᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact noncompact_univ (Sp 3) (h ▸ isCompact_space hT)
  have hout : T.spaceᶜ ⊆ base T Z none := by
    rintro y hy ⟨τ, hτ, hyτ⟩
    exact hy (interior_subset (z.int τ hτ hyτ))
  refine ⟨{u | a (bar u) ≠ a y₀}, ?_, fun τ hτ h3 hbτ => ?_⟩
  · rintro x ⟨u, hu, h4, huQ, hxu⟩
    by_contra hx
    have hx0 : x ∈ base T Z none := fun ⟨τ, hτ, h⟩ => hx (z.int τ hτ h)
    refine huQ ?_
    rw [hval hx0 hu h4 hxu, hP0]
    have h1 : ∀ᶠ y in 𝓝 x, a y = a x :=
      ((hs none).continuousAt ((isOpen_base hT z none).mem_nhds hx0)).eventually
        (isOpen_discrete {a x} |>.mem_nhds rfl)
    have h2 : x ∈ closure T.spaceᶜ := by rw [closure_compl]; exact hx
    obtain ⟨y, hy, hyT⟩ := mem_closure_iff_nhds.1 h2 _ h1
    have h3 : a y = a y₀ := hTc.constant ((hs none).mono hout) hyT hy₀
    have hy : a y = a x := hy
    simp [← ha, ← hy, h3]
  · obtain ⟨u, u', hne, hu, hsep⟩ := sep_iff hT hτ h3 hbτ
    obtain ⟨a1, a2, a3⟩ := (hu u).2 (Or.inl rfl)
    obtain ⟨b1, b2, b3⟩ := (hu u').2 (Or.inr rfl)
    obtain ⟨i, hi⟩ := exists_base z (bar τ)
    have hb := bar_mem (T.nonempty_of_mem_faces hτ)
    rw [hsep, ← hP i _ hi τ hτ h3 hb u a1 u' b1 a2 b2 a3 b3 hne, mem_ofPred_eq, mem_ofPred_eq,
      hval hi a1 a2 (hull_mono a3 hb), hval hi b1 b2 (hull_mono b3 hb)]
    by_cases k1 : u ∈ P i <;> by_cases k2 : u' ∈ P i <;> cases s i (bar τ) <;> cases a y₀ <;>
      simp [k1, k2]

/-! ### Two discs -/

theorem IsDiscCx.even_tri (hT : T.faces.Finite) (d : IsDiscCx T D B) {e : Finset (Sp 3)}
    (h2 : e.card = 2) : (e ∈ B.faces → {t ∈ D.faces | t.card = 3 ∧ e ⊆ t}.ncard = 1) ∧
      (e ∉ B.faces → Even {t ∈ D.faces | t.card = 3 ∧ e ⊆ t}.ncard) := by
  classical
  have hD := hT.subset d.sub
  refine ⟨fun h => (d.bd e (d.bdSub h) h2).1 h, fun h => ?_⟩
  by_cases he : e ∈ D.faces
  · obtain ⟨C⟩ := d.chart
    rw [IsDiscCx.ncard_eq hD]
    rcases C.card_trisOf hD ((mem_edgeSet hD).2 ⟨he, h2⟩) with h3 | h3
    · exact absurd ((d.bd e he h2).2 (by rw [IsDiscCx.ncard_eq hD, h3])) h
    · rw [h3]; exact even_two
  · have h3 : {t ∈ D.faces | t.card = 3 ∧ e ⊆ t} = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => he ?_
      exact D.down_closed ht.1 ht.2.2 (Finset.card_pos.1 (by omega))
    rw [h3]; simp

/-- The triangles of two discs with the same boundary form a cycle. -/
theorem isCyc_discs (hT : T.faces.Finite) (dF : IsDiscCx T F B) (dD : IsDiscCx T D B)
    (hFD : ∀ s ∈ F.faces, s ∈ D.faces → s ∈ B.faces)
    (hS : F.space ∪ D.space ⊆ interior T.space) :
    IsCyc T {τ | (τ ∈ F.faces ∨ τ ∈ D.faces) ∧ τ.card = 3} := by
  refine ⟨fun τ h => h.1.elim (fun h => dF.sub h) fun h => dD.sub h, fun τ h => h.2,
    fun τ h x hx => hS (h.1.imp (fun h => SimplicialComplex.mem_space_iff.2 ⟨τ, h, hx⟩)
      fun h => SimplicialComplex.mem_space_iff.2 ⟨τ, h, hx⟩), fun e h2 => ?_⟩
  have e1 : {τ ∈ {τ | (τ ∈ F.faces ∨ τ ∈ D.faces) ∧ τ.card = 3} | e ⊆ τ} =
      {t ∈ F.faces | t.card = 3 ∧ e ⊆ t} ∪ {t ∈ D.faces | t.card = 3 ∧ e ⊆ t} := by
    ext τ
    simp only [mem_ofPred_eq, mem_union]
    tauto
  have hdisj : Disjoint {t ∈ F.faces | t.card = 3 ∧ e ⊆ t} {t ∈ D.faces | t.card = 3 ∧ e ⊆ t} := by
    refine disjoint_left.2 fun t h h' => ?_
    have := dF.card_le (hFD t h.1 h'.1)
    have := h.2.1
    omega
  rw [e1, ncard_union_eq hdisj ((hT.subset dF.sub).subset fun _ h => h.1)
    ((hT.subset dD.sub).subset fun _ h => h.1)]
  obtain ⟨a1, a2⟩ := dF.even_tri hT h2
  obtain ⟨b1, b2⟩ := dD.even_tri hT h2
  by_cases he : e ∈ B.faces
  · rw [a1 he, b1 he]; exact even_two
  · exact (a2 he).add (b2 he)

/-- **A sphere bounds a region**: two discs of `T` with the same boundary, disjoint elsewhere and
contained in the interior of `T.space`, bound a union of tetrahedra of `T`. -/
theorem exists_region (hT : T.faces.Finite) (hTc : IsPreconnected T.spaceᶜ) (dF : IsDiscCx T F B)
    (dD : IsDiscCx T D B) (hFD : ∀ s ∈ F.faces, s ∈ D.faces → s ∈ B.faces)
    (hS : F.space ∪ D.space ⊆ interior T.space) : ∃ K, IsRegion T K F D := by
  obtain ⟨Q, hQ, hsep⟩ := (isCyc_discs hT dF dD hFD hS).bounds hT hTc
  have hint : (genCx T Q).space ⊆ interior T.space := by
    intro x hx
    obtain ⟨t, ⟨-, s, h1, h2, h3, h4⟩, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact hQ ⟨s, h1, h2, h3, hull_mono h4 hxt⟩
  refine ⟨genCx T Q, genCx_sub, hint, ?_, fun τ h3 => ?_⟩
  · rintro t ⟨-, s, h1, h2, h5, h4⟩
    exact ⟨s, (mem_genCx h1 h2).2 h5, h2, h4⟩
  rw [bdryTri_iff_sep hT genCx_sub hint h3]
  have key : τ ∈ T.faces → bar τ ∈ interior T.space →
      (Sep hT (genCx T Q).faces τ ↔ τ ∈ F.faces ∨ τ ∈ D.faces) := fun hτ hb => by
    obtain ⟨u, u', -, hu, h⟩ := sep_iff hT hτ h3 hb
    obtain ⟨a1, a2, -⟩ := (hu u).2 (Or.inl rfl)
    obtain ⟨b1, b2, -⟩ := (hu u').2 (Or.inr rfl)
    rw [h, mem_genCx a1 a2, mem_genCx b1 b2, ← h, hsep τ hτ h3 hb]
    exact and_iff_left h3
  constructor
  · intro h
    obtain ⟨s, -, -, hs, hτs⟩ := h.exists_tetra
    have hτ := (genCx T Q).down_closed hs hτs (Finset.card_pos.1 (by omega))
    exact (key (genCx_sub hτ) (bar_int hint hτ)).1 h
  · intro h
    have hτ : τ ∈ T.faces := h.elim (fun h => dF.sub h) fun h => dD.sub h
    have hb := bar_mem (T.nonempty_of_mem_faces hτ)
    exact (key hτ (hS (h.imp (fun h => SimplicialComplex.mem_space_iff.2 ⟨τ, h, hb⟩)
      fun h => SimplicialComplex.mem_space_iff.2 ⟨τ, h, hb⟩))).2 h

/-- The complement of a compact convex set of `ℝⁿ` is connected, if `n ≥ 2`. -/
theorem isPreconnected_compl_of_convex_of_lt {n : ℕ} (hn : 1 < n) {X : Set (Sp n)}
    (hX : IsCompact X) (hc : Convex ℝ X) : IsPreconnected Xᶜ := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [compl_empty]; exact isPreconnected_univ
  obtain ⟨R, hR⟩ := hX.isBounded.subset_closedBall x₀
  have hR0 : 0 ≤ R := dist_nonneg.trans (hR hx₀)
  have hne : ∀ y ∈ Xᶜ, y ≠ x₀ := fun y hy h => hy (h ▸ hx₀)
  let φ : Sp n → Sp n := fun y => x₀ + (1 + R / ‖y - x₀‖) • (y - x₀)
  have hφc : ContinuousOn φ {x₀}ᶜ := by
    have h1 : Continuous fun y : Sp n => y - x₀ := by fun_prop
    exact continuousOn_const.add ((continuousOn_const.add (continuousOn_const.div
      h1.norm.continuousOn fun y hy => norm_ne_zero_iff.2 (sub_ne_zero.2 hy))).smul
        h1.continuousOn)
  have hW : IsPreconnected (φ '' {x₀}ᶜ) :=
    (isPathConnected_compl_singleton_of_one_lt_rank (by simpa using hn)
      x₀).isConnected.isPreconnected.image φ hφc
  have hWX : φ '' {x₀}ᶜ ⊆ Xᶜ := by
    rintro _ ⟨y, hy, rfl⟩ h
    have h1 : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    have h2 := hR h
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (by positivity), add_mul, one_mul, div_mul_cancel₀ _ h1.ne'] at h2
    linarith
  have hseg : ∀ y ∈ Xᶜ, segment ℝ y (φ y) ⊆ Xᶜ := by
    intro y hy p hp hpX
    obtain ⟨r, hr, rfl⟩ := (segment_eq_image' ℝ y (φ y)) ▸ hp
    have h1 : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne y hy))
    set l := 1 + r * (R / ‖y - x₀‖) with hl
    have hl1 : 1 ≤ l := by have := mul_nonneg hr.1 (div_nonneg hR0 h1.le); linarith
    have e : y + r • (φ y - y) = x₀ + l • (y - x₀) := by
      simp only [φ, hl]; module
    have hpX : y + r • (φ y - y) ∈ X := hpX
    rw [e] at hpX
    apply hy
    have h2 := hc hx₀ hpX (sub_nonneg.2 (inv_le_one_of_one_le₀ hl1))
      (inv_nonneg.2 (zero_le_one.trans hl1)) (by ring)
    have h3 : (1 - l⁻¹) • x₀ + l⁻¹ • (x₀ + l • (y - x₀)) = y := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ (by linarith)]; module
    rwa [h3] at h2
  rcases (Xᶜ).eq_empty_or_nonempty with h | ⟨y₀, hy₀⟩
  · rw [h]; exact isPreconnected_empty
  refine isPreconnected_of_forall (φ y₀) fun y hy => ⟨φ '' {x₀}ᶜ ∪ segment ℝ y (φ y),
    union_subset hWX (hseg y hy), Or.inl ⟨y₀, hne y₀ hy₀, rfl⟩, Or.inr (left_mem_segment ℝ _ _),
    hW.union (φ y) ⟨y, hne y hy, rfl⟩ (right_mem_segment ℝ _ _)
      (convex_segment _ _).isPreconnected⟩

/-- The complement of a compact convex set of `ℝ³` is connected. -/
theorem isPreconnected_compl_of_convex {X : Set (Sp 3)} (hX : IsCompact X) (hc : Convex ℝ X) :
    IsPreconnected Xᶜ :=
  isPreconnected_compl_of_convex_of_lt (by norm_num) hX hc

/-- **Proposition 2.6 of [Alex]**, for three discs in the interior of `T.space`. -/
theorem theta_fill_sphere {N R : ℝ} (hT : T.faces.Finite) (hTc : IsPreconnected T.spaceᶜ)
    (θ : IsTheta T D D₁ D₂ B) (hD : D.space ⊆ interior T.space)
    (hD₁ : D₁.space ⊆ interior T.space) (hD₂ : D₂.space ⊆ interior T.space) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) {L₁ L₂ : ℝ}
    (h₁ : Filled (Dbl ℝ) (bdConst N) L₁ (inside (D₁.space ∪ D.space)) (D₁.space ∪ D.space))
    (h₂ : Filled (Dbl ℝ) (bdConst N) L₂ (inside (D₂.space ∪ D.space)) (D₂.space ∪ D.space)) :
    Filled (Dbl ℝ) (bdConst N) (thetaConst N * (L₁ * L₂)) (inside (D₁.space ∪ D₂.space))
      (D₁.space ∪ D₂.space) := by
  obtain ⟨K₁, r₁⟩ := exists_region hT hTc θ.d₁ θ.d θ.h₁ (union_subset hD₁ hD)
  obtain ⟨K₂, r₂⟩ := exists_region hT hTc θ.d₂ θ.d θ.h₂ (union_subset hD₂ hD)
  exact theta_fill_inside hT θ r₁ r₂ hN1 hN hR hRN hc h₁ h₂

end DetCofPos.Alexander
