import DetCofPos.Alexander.Theta
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A region is the ball bounded by its boundary

In [Alex], `B(S)` is the union of a sphere `S` and of the bounded component of its complement.

* `inside S`: the union of `S` and of the bounded components of the complement of `S`.
* `IsRegion.inner_connected`, `IsRegion.outer_connected`: let `K` be a region whose boundary is the
  union `S` of two discs `F` and `D` with the same boundary. Then `K.space \ S` and the complement
  of `K.space` are connected, so the complement of `S` has exactly two components.
* `IsRegion.space_eq_inside`: `K.space = inside S`.
* `theta_fill_inside`: Proposition 2.6 of [Alex], stated with `inside`.

The proof uses no separation theorem. Let `C` be a component of the complement of `S`. The
tetrahedra whose barycentre is in `C` have a boundary contained in `S`, and the count modulo two of
`Parity` shows that this boundary is the whole of `S` (`comp_sep`).

That a region exists is a hypothesis here (`IsRegion`). It is proved in `Exists`, if the complement
of `T.space` is connected.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

/-- The union of `S` and of the bounded components of its complement. -/
def inside (S : Set (Sp 3)) : Set (Sp 3) :=
  S ∪ {x ∈ Sᶜ | Bornology.IsBounded (connectedComponentIn Sᶜ x)}

variable {T K K₁ K₂ F D D₁ D₂ B : SimplicialComplex ℝ (Sp 3)}

theorem isCompact_space (hT : T.faces.Finite) : IsCompact T.space :=
  hT.isCompact_biUnion fun s _ => (Finset.finite_toSet s).isCompact_convexHull ℝ

/-- An open subset of `T.space` contains a point of the interior of a tetrahedron. -/
theorem exists_open_tetra (hT : T.faces.Finite) {O : Set (Sp 3)} (hO : IsOpen O) (hne : O.Nonempty)
    (hOT : O ⊆ T.space) : ∃ z ∈ O, ∃ u ∈ T.faces, u.card = 4 ∧ z ∈ convexHull ℝ (u : Set (Sp 3)) ∧
      ∀ v ∈ u, 0 < coord T z v := by
  by_contra! hcon
  have h1 : O ⊆ ⋃ s ∈ {s | s ∈ T.faces ∧ s.card ≤ 3},
      (affineSpan ℝ (s : Set (Sp 3)) : Set (Sp 3)) := by
    intro z hz
    obtain ⟨u, hu, hw, hpos⟩ := exists_carrier (hOT hz)
    have h4 := card_le_four hu
    refine mem_biUnion (show u ∈ {s | s ∈ T.faces ∧ s.card ≤ 3} from ⟨hu, ?_⟩)
      (convexHull_subset_affineSpan _ hw.mem)
    by_contra h5
    obtain ⟨v, hv, h6⟩ := hcon z hz u hu (by omega) hw.mem
    exact absurd ((hpos v).2 hv) (not_lt.2 h6)
  have h2 : MeasureTheory.volume
      (⋃ s ∈ {s | s ∈ T.faces ∧ s.card ≤ 3}, (affineSpan ℝ (s : Set (Sp 3)) : Set (Sp 3))) = 0 := by
    refine (MeasureTheory.measure_biUnion_null_iff (hT.subset fun _ h => h.1).countable).2
      fun s hs => MeasureTheory.Measure.addHaar_affineSubspace _ _ fun h => ?_
    have hc := (T.nonempty_of_mem_faces hs.1).card_pos
    have h3 := (T.indep hs.1).finrank_vectorSpan (n := s.card - 1) (by
      rw [Fintype.card_coe]; omega)
    have h4 : vectorSpan ℝ (range ((↑) : s → Sp 3)) = ⊤ := by
      rw [Subtype.range_coe, ← direction_affineSpan]
      rw [h, AffineSubspace.direction_top]
    rw [h4, finrank_top] at h3
    have h5 := hs.2
    simp at h3
    omega
  exact (hO.measure_pos MeasureTheory.volume hne).ne' (MeasureTheory.measure_mono_null h1 h2)

/-! ### The complement of the sphere -/

section

variable (hT : T.faces.Finite) (r : IsRegion T K F D) (dF : IsDiscCx T F B) (dD : IsDiscCx T D B)

/-- The points with positive coordinates on `ρ`. -/
def openAt (T : SimplicialComplex ℝ (Sp 3)) (ρ u : Finset (Sp 3)) : Set (Sp 3) :=
  {z ∈ convexHull ℝ (u : Set (Sp 3)) | ∀ v ∈ ρ, 0 < coord T z v}

theorem convex_openAt {ρ u : Finset (Sp 3)} (hu : u ∈ T.faces) : Convex ℝ (openAt T ρ u) := by
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
  refine ⟨convex_convexHull ℝ _ hx hy ha hb hab, fun v hv => ?_⟩
  rw [coord_combo hu hx hy ha hb hab]
  rcases ha.eq_or_lt with h | h
  · have : b = 1 := by linarith
    rw [← h, this]; linarith [hy' v hv]
  · nlinarith [mul_pos h (hx' v hv), mul_nonneg hb (hy' v hv).le]

theorem bar_openAt {ρ u : Finset (Sp 3)} (hu : u ∈ T.faces) (hρu : ρ ⊆ u) :
    bar u ∈ openAt T ρ u := by
  have hun := T.nonempty_of_mem_faces hu
  refine ⟨bar_mem hun, fun v hv => ?_⟩
  rw [coord_bar hu (hρu hv)]; exact inv_pos.2 (by exact_mod_cast hun.card_pos)

theorem bar_openAt_self {ρ u : Finset (Sp 3)} (hρ : ρ ∈ T.faces) (hρu : ρ ⊆ u) :
    bar ρ ∈ openAt T ρ u :=
  ⟨hull_mono hρu (bar_mem (T.nonempty_of_mem_faces hρ)), (bar_openAt hρ subset_rfl).2⟩

/-- A simplex with positive coordinates at a point of a subcomplex is in the subcomplex. -/
theorem mem_of_pos {X : SimplicialComplex ℝ (Sp 3)} (hX : X.faces ⊆ T.faces) {ρ : Finset (Sp 3)}
    (hρ : ρ.Nonempty) {z : Sp 3} (hz : z ∈ X.space) (h : ∀ v ∈ ρ, 0 < coord T z v) :
    ρ ∈ X.faces := by
  obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
  exact X.down_closed hs (subset_of_pos (hX hs) hzs h) hρ

theorem openAt_sub {ρ u : Finset (Sp 3)} (hFT : F.faces ⊆ T.faces) (hDT : D.faces ⊆ T.faces)
    (hρ : ρ.Nonempty) (h1 : ρ ∉ F.faces) (h2 : ρ ∉ D.faces) :
    openAt T ρ u ⊆ (F.space ∪ D.space)ᶜ := by
  rintro z ⟨-, hz⟩ (h | h)
  exacts [h1 (mem_of_pos hFT hρ h hz), h2 (mem_of_pos hDT hρ h hz)]

/-- A component contains the convex parts of the complement that it meets. -/
theorem comp_mem {S A : Set (Sp 3)} (hA : Convex ℝ A) (hAS : A ⊆ Sᶜ) {x y z : Sp 3} (hy : y ∈ A)
    (hz : z ∈ A) (h : y ∈ connectedComponentIn Sᶜ x) : z ∈ connectedComponentIn Sᶜ x := by
  rw [connectedComponentIn_eq h]
  exact hA.isPreconnected.subset_connectedComponentIn hy hAS hz

theorem IsDiscCx.not_tetra (d : IsDiscCx T F B) {u : Finset (Sp 3)} (h4 : u.card = 4) :
    u ∉ F.faces := fun h => by
  obtain ⟨C⟩ := d.chart
  have := C.card_le_three h
  omega

include hT r dF dD

omit dF dD in
/-- The points of `K` outside the sphere are in the interior of `K`. -/
theorem IsRegion.sub_interior : K.space \ (F.space ∪ D.space) ⊆ interior K.space := by
  rintro x ⟨hx, hxS⟩
  by_contra hcon
  have hxT := r.int hx
  obtain ⟨σ, hσ, hw, hpos⟩ := exists_carrier (interior_subset hxT)
  have hσK : σ ∈ K.faces :=
    mem_of_pos r.sub (T.nonempty_of_mem_faces hσ) hx fun v hv => (hpos v).2 hv
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1
    (near_carrier hT hxT fun v (hv : v ∈ σ) => (hpos v).2 hv)
  have hK : IsClosed K.space := (isCompact_space (hT.subset r.sub)).isClosed
  have hne : (V ∩ K.spaceᶜ).Nonempty := by
    by_contra h
    refine hcon (mem_interior.2 ⟨V, fun z hz => ?_, hVo, hxV⟩)
    by_contra hz'
    exact h ⟨z, hz, hz'⟩
  obtain ⟨z, ⟨hzV, hzK⟩, u, hu, hu4, hzu, -⟩ := exists_open_tetra hT
    (hVo.inter hK.isOpen_compl) hne fun z hz => (hV z hz.1).1
  have h1 := r.mem_bdry hT hσK hu hu4 (subset_of_pos hu hzu (hV z hzV).2) fun h =>
    hzK (SimplicialComplex.mem_space_iff.2 ⟨u, h, hzu⟩)
  exact hxS (h1.imp (fun h => SimplicialComplex.mem_space_iff.2 ⟨σ, h, hw.mem⟩)
    fun h => SimplicialComplex.mem_space_iff.2 ⟨σ, h, hw.mem⟩)

omit dF dD in
/-- A component is contained in `K` or in its complement. -/
theorem IsRegion.comp_cases (x : Sp 3) :
    connectedComponentIn (F.space ∪ D.space)ᶜ x ⊆ K.space ∨
      connectedComponentIn (F.space ∪ D.space)ᶜ x ⊆ K.spaceᶜ := by
  have hK : IsClosed K.space := (isCompact_space (hT.subset r.sub)).isClosed
  refine (isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior hK.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) fun z hz => ?_).imp_left
      fun h => h.trans interior_subset
  by_cases h : z ∈ K.space
  · exact Or.inl (r.sub_interior hT ⟨h, connectedComponentIn_subset _ _ hz⟩)
  · exact Or.inr h

omit dF dD in
/-- The two tetrahedra at a triangle of the sphere. -/
theorem IsRegion.two_sides {τ : Finset (Sp 3)} (h3 : τ.card = 3)
    (hτ : τ ∈ F.faces ∨ τ ∈ D.faces) : ∃ u ∈ T.faces, ∃ u' ∈ T.faces, u.card = 4 ∧ u'.card = 4 ∧
      τ ⊆ u ∧ τ ⊆ u' ∧ bar u ∈ K.space ∧ bar u' ∉ K.space ∧
      ∀ Q, Sep hT Q τ ↔ (u ∈ Q ↔ u' ∉ Q) := by
  have hb := (r.bd τ h3).2 hτ
  obtain ⟨u, u', -, hu, hsep⟩ := sep_iff hT (r.sub hb.1) h3 (bar_int r.int hb.1)
  have h1 := (hsep _).1 ((bdryTri_iff_sep hT r.sub r.int h3).1 hb)
  obtain ⟨a1, a2, a3⟩ := (hu u).2 (Or.inl rfl)
  obtain ⟨b1, b2, b3⟩ := (hu u').2 (Or.inr rfl)
  have inK : ∀ s ∈ K.faces, bar s ∈ K.space := fun s hs =>
    SimplicialComplex.mem_space_iff.2 ⟨s, hs, bar_mem (K.nonempty_of_mem_faces hs)⟩
  have notK : ∀ s ∈ T.faces, s ∉ K.faces → bar s ∉ K.space := fun s hs hsK h =>
    hsK (mem_of_pos r.sub (T.nonempty_of_mem_faces hs) h (bar_openAt hs subset_rfl).2)
  by_cases h : u ∈ K.faces
  · exact ⟨u, a1, u', b1, a2, b2, a3, b3, inK u h, notK u' b1 (h1.1 h), hsep⟩
  · have h' : u' ∈ K.faces := by by_contra h2; exact h (h1.2 h2)
    exact ⟨u', b1, u, a1, b2, a2, b3, a3, inK u' h', notK u a1 h, fun Q => by
      rw [hsep]; tauto⟩

/-- The boundary of the tetrahedra of a component is in the sphere. -/
theorem IsRegion.sep_sub (x : Sp 3) {e τ : Finset (Sp 3)} (he : e ∈ F.faces ∨ e ∈ D.faces)
    (hτ : τ ∈ T.faces) (h3 : τ.card = 3) (heτ : e ⊆ τ)
    (hs : Sep hT {u | bar u ∈ connectedComponentIn (F.space ∪ D.space)ᶜ x} τ) :
    τ ∈ F.faces ∨ τ ∈ D.faces := by
  classical
  by_contra! hcon
  have heK : e ∈ K.faces := he.elim (fun h => r.disc_sub hT dF h) fun h => r.symm.disc_sub hT dD h
  obtain ⟨u, u', hne, hu⟩ := tetra_two_of hT (r.sub heK) (bar_int r.int heK) hτ h3 heτ
  have hτn := T.nonempty_of_mem_faces hτ
  have key : ∀ s ∈ T.faces, τ ⊆ s →
      (bar s ∈ connectedComponentIn (F.space ∪ D.space)ᶜ x ↔
        bar τ ∈ connectedComponentIn (F.space ∪ D.space)ᶜ x) := fun s hs hτs =>
    have hA := openAt_sub (u := s) dF.sub dD.sub hτn hcon.1 hcon.2
    ⟨comp_mem (convex_openAt hs) hA (bar_openAt hs hτs) (bar_openAt_self hτ hτs),
      comp_mem (convex_openAt hs) hA (bar_openAt_self hτ hτs) (bar_openAt hs hτs)⟩
  obtain ⟨s, hsT, -, hsQ, hτs⟩ := hs.exists_tetra
  have hb := (key s hsT hτs).1 hsQ
  have h2 : {s ∈ tet hT {u | bar u ∈ connectedComponentIn (F.space ∪ D.space)ᶜ x} | τ ⊆ s} =
      {u, u'} := by
    ext s
    rw [Finset.mem_filter, mem_tet, Finset.mem_insert, Finset.mem_singleton, ← hu]
    exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, (key s h.1 h.2.2).2 hb⟩, h.2.2⟩⟩
  rw [Sep, h2, Finset.card_pair hne] at hs
  exact absurd hs (by decide)

variable (hFD : ∀ s ∈ F.faces, s ∈ D.faces → s ∈ B.faces)
include hFD

/-- If the boundary contains `F`, it contains `D`. -/
theorem IsRegion.sep_other (x : Sp 3)
    (h : ∀ t ∈ F.faces, t.card = 3 →
      Sep hT {u | bar u ∈ connectedComponentIn (F.space ∪ D.space)ᶜ x} t) :
    ∀ t ∈ D.faces, t.card = 3 →
      Sep hT {u | bar u ∈ connectedComponentIn (F.space ∪ D.space)ᶜ x} t := by
  classical
  refine (dD.dichotomy hT _ fun e he h2 heB τ hτ h3 heτ hs => ?_).resolve_right fun hnone => ?_
  · refine (r.sep_sub hT dF dD x (Or.inr he) hτ h3 heτ hs).resolve_left fun hF => heB ?_
    exact hFD e (F.down_closed hF heτ (D.nonempty_of_mem_faces he)) he
  · obtain ⟨e, he, h2⟩ := dF.exists_edge (hT.subset dF.sub)
    obtain ⟨t, ht, ht3, het, huniq⟩ := dF.exists_unique_tri he h2
    have h4 : {τ ∈ triSet hT | e ⊆ τ ∧
        Sep hT {u | bar u ∈ connectedComponentIn (F.space ∪ D.space)ᶜ x} τ} = {t} := by
      ext τ
      rw [Finset.mem_filter, Finset.mem_singleton, mem_triSet]
      constructor
      · rintro ⟨⟨h5, h6⟩, h7, h8⟩
        rcases r.sep_sub hT dF dD x (Or.inl (dF.bdSub he)) h5 h6 h7 h8 with h9 | h9
        · exact huniq τ h9 h6 h7
        · exact absurd h8 (hnone τ h9 h6)
      · rintro rfl
        exact ⟨⟨dF.sub ht, ht3⟩, het, h τ ht ht3⟩
    have h5 := even_sep hT {u | bar u ∈ connectedComponentIn (F.space ∪ D.space)ᶜ x} h2
    rw [h4, Finset.card_singleton] at h5
    exact absurd h5 (by decide)

/-- **The boundary of a component is the whole sphere.** -/
theorem IsRegion.comp_sep {x : Sp 3} (hx : x ∈ (F.space ∪ D.space)ᶜ) {τ : Finset (Sp 3)}
    (h3 : τ.card = 3) (hτ : τ ∈ F.faces ∨ τ ∈ D.faces) :
    Sep hT {u | bar u ∈ connectedComponentIn (F.space ∪ D.space)ᶜ x} τ := by
  have hSc : IsClosed (F.space ∪ D.space) :=
    (isCompact_space (hT.subset dF.sub)).isClosed.union
      (isCompact_space (hT.subset dD.sub)).isClosed
  set C := connectedComponentIn (F.space ∪ D.space)ᶜ x with hC
  have hCo : IsOpen C := hSc.isOpen_compl.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCS : C ⊆ (F.space ∪ D.space)ᶜ := connectedComponentIn_subset _ _
  have hFne : (F.space).Nonempty := by
    obtain ⟨e, he, -⟩ := dF.exists_edge (hT.subset dF.sub)
    exact ⟨bar e, SimplicialComplex.mem_space_iff.2
      ⟨e, dF.bdSub he, bar_mem (B.nonempty_of_mem_faces he)⟩⟩
  -- a point of the sphere in the closure of the component
  obtain ⟨p, hp⟩ : (frontier C).Nonempty := nonempty_frontier_iff.2 ⟨⟨x, hxC⟩, fun h => by
    obtain ⟨y, hy⟩ := hFne
    exact hCS (h ▸ mem_univ y) (Or.inl hy)⟩
  have hpC : p ∉ C := fun h => by
    rw [hCo.frontier_eq] at hp; exact hp.2 h
  have hpS : p ∈ F.space ∪ D.space := by
    by_contra h
    have h1 : IsOpen (connectedComponentIn (F.space ∪ D.space)ᶜ p) :=
      hSc.isOpen_compl.connectedComponentIn
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (frontier_subset_closure hp) _ h1
      (mem_connectedComponentIn h)
    apply hpC
    rw [hC, connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
    exact mem_connectedComponentIn h
  have hpK : p ∈ K.space := hpS.elim (fun h => space_mono (r.disc_sub hT dF) h)
    fun h => space_mono (r.symm.disc_sub hT dD) h
  have hpT := r.int hpK
  obtain ⟨ρ, hρ, -, hpos⟩ := exists_carrier (interior_subset hpT)
  have hρn := T.nonempty_of_mem_faces hρ
  have hρS : ρ ∈ F.faces ∨ ρ ∈ D.faces := hpS.imp
    (fun h => mem_of_pos dF.sub hρn h fun v hv => (hpos v).2 hv)
    fun h => mem_of_pos dD.sub hρn h fun v hv => (hpos v).2 hv
  have hρK : ρ ∈ K.faces := mem_of_pos r.sub hρn hpK fun v hv => (hpos v).2 hv
  -- a tetrahedron of the component at this point
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1
    (near_carrier hT hpT fun v (hv : v ∈ ρ) => (hpos v).2 hv)
  obtain ⟨z, ⟨hzV, hzC⟩, u, hu, hu4, hzu, hzpos⟩ := exists_open_tetra hT (hVo.inter hCo)
    (mem_closure_iff.1 (frontier_subset_closure hp) V hVo hpV) fun z hz => (hV z hz.1).1
  have hρu : ρ ⊆ u := subset_of_pos hu hzu (hV z hzV).2
  have huC : bar u ∈ C := comp_mem (convex_openAt hu)
    (openAt_sub (u := u) dF.sub dD.sub (T.nonempty_of_mem_faces hu) (dF.not_tetra hu4)
      (dD.not_tetra hu4)) ⟨hzu, hzpos⟩ (bar_openAt hu subset_rfl) hzC
  -- a tetrahedron outside the component
  obtain ⟨u', hu', hu4', hρu', huC'⟩ : ∃ u' ∈ T.faces, u'.card = 4 ∧ ρ ⊆ u' ∧ bar u' ∉ C := by
    obtain ⟨t, ht, h4, hρt⟩ : ∃ t, t.card = 3 ∧ (t ∈ F.faces ∨ t ∈ D.faces) ∧ ρ ⊆ t := by
      rcases hρS with h | h
      · obtain ⟨X⟩ := dF.chart
        obtain ⟨t, ht, h4⟩ := X.exists_triangle_of_mem (hT.subset dF.sub) h
        obtain ⟨h5, h6⟩ := (mem_triSet _).1 ht
        exact ⟨t, h6, Or.inl h5, h4⟩
      · obtain ⟨X⟩ := dD.chart
        obtain ⟨t, ht, h4⟩ := X.exists_triangle_of_mem (hT.subset dD.sub) h
        obtain ⟨h5, h6⟩ := (mem_triSet _).1 ht
        exact ⟨t, h6, Or.inr h5, h4⟩
    obtain ⟨w, hw, w', hw', a1, a2, a3, a4, a5, a6, -⟩ := r.two_sides hT ht h4
    rcases r.comp_cases hT x with h | h
    · exact ⟨w', hw', a2, hρt.trans a4, fun h' => a6 (h h')⟩
    · exact ⟨w, hw, a1, hρt.trans a3, fun h' => h h' a5⟩
  -- a triangle between the two
  obtain ⟨t, ht, ht3, hρt, ⟨w, hw, hw4, htw, hwC⟩, w', hw', hw4', htw', hwC'⟩ :=
    exists_crossing (Q := {u | bar u ∈ C}) hT hρ (bar_int r.int hρK) hu hu4 hρu huC hu' hu4' hρu'
      huC'
  have htn := T.nonempty_of_mem_faces ht
  have htS : t ∈ F.faces ∨ t ∈ D.faces := by
    by_contra! hcon
    have hA := fun s => openAt_sub (u := s) dF.sub dD.sub htn hcon.1 hcon.2
    exact hwC' (comp_mem (convex_openAt hw') (hA w') (bar_openAt_self ht htw')
      (bar_openAt hw' htw') (comp_mem (convex_openAt hw) (hA w) (bar_openAt hw htw)
        (bar_openAt_self ht htw) hwC))
  have hts : Sep hT {u | bar u ∈ C} t := by
    have htK := ((r.bd t ht3).2 htS).1
    obtain ⟨v, v', -, hv, hsep⟩ := sep_iff hT ht ht3 (bar_int r.int htK)
    rw [hsep]
    rcases (hv w).1 ⟨hw, hw4, htw⟩ with rfl | rfl <;>
      rcases (hv w').1 ⟨hw', hw4', htw'⟩ with rfl | rfl <;> tauto
  -- the whole of the two discs
  have hall : (∀ t ∈ F.faces, t.card = 3 → Sep hT {u | bar u ∈ C} t) ∧
      ∀ t ∈ D.faces, t.card = 3 → Sep hT {u | bar u ∈ C} t := by
    have hDF : ∀ s ∈ D.faces, s ∈ F.faces → s ∈ B.faces := fun s h h' => hFD s h' h
    rcases htS with h | h
    · have h1 := (dF.dichotomy hT {u | bar u ∈ C} fun e he h2 heB τ hτ h3 heτ hs =>
        (r.sep_sub hT dF dD x (Or.inl he) hτ h3 heτ hs).resolve_right fun hD => heB
          (hFD e he (D.down_closed hD heτ (F.nonempty_of_mem_faces he)))).resolve_right
            fun hn => hn t h ht3 hts
      exact ⟨h1, r.sep_other hT dF dD hFD x h1⟩
    · have h1 := (dD.dichotomy hT {u | bar u ∈ C} fun e he h2 heB τ hτ h3 heτ hs =>
        (r.sep_sub hT dF dD x (Or.inr he) hτ h3 heτ hs).resolve_left fun hF => heB
          (hFD e (F.down_closed hF heτ (D.nonempty_of_mem_faces he)) he)).resolve_right
            fun hn => hn t h ht3 hts
      have h2 := r.symm.sep_other hT dD dF hDF x
      rw [union_comm D.space F.space] at h2
      exact ⟨h2 h1, h1⟩
  exact hτ.elim (fun h => hall.1 τ h h3) fun h => hall.2 τ h h3

/-- Two points on the same side of the sphere are in the same component. -/
theorem IsRegion.comp_eq {x y : Sp 3} (hx : x ∈ (F.space ∪ D.space)ᶜ)
    (hy : y ∈ (F.space ∪ D.space)ᶜ) (h : x ∈ K.space ↔ y ∈ K.space) :
    connectedComponentIn (F.space ∪ D.space)ᶜ x = connectedComponentIn (F.space ∪ D.space)ᶜ y := by
  obtain ⟨e, he, h2⟩ := dF.exists_edge (hT.subset dF.sub)
  obtain ⟨t, ht, ht3, -⟩ := dF.exists_unique_tri he h2
  obtain ⟨u, -, u', -, -, -, -, -, a5, a6, hsep⟩ := r.two_sides hT ht3 (Or.inl ht)
  have key : ∀ z ∈ (F.space ∪ D.space)ᶜ,
      (z ∈ K.space → bar u ∈ connectedComponentIn (F.space ∪ D.space)ᶜ z) ∧
        (z ∉ K.space → bar u' ∈ connectedComponentIn (F.space ∪ D.space)ᶜ z) := by
    intro z hz
    have h1 := (hsep _).1 (r.comp_sep hT dF dD hFD hz ht3 (Or.inl ht))
    simp only [mem_ofPred_eq] at h1
    have hzC := mem_connectedComponentIn hz
    rcases r.comp_cases hT z with h3 | h3
    · exact ⟨fun _ => h1.2 fun h4 => a6 (h3 h4), fun h4 => absurd (h3 hzC) h4⟩
    · refine ⟨fun h4 => absurd h4 (h3 hzC), fun _ => ?_⟩
      by_contra h4
      exact h3 (h1.2 h4) a5
  by_cases hxK : x ∈ K.space
  · rw [connectedComponentIn_eq ((key x hx).1 hxK),
      connectedComponentIn_eq ((key y hy).1 (h.1 hxK))]
  · rw [connectedComponentIn_eq ((key x hx).2 hxK),
      connectedComponentIn_eq ((key y hy).2 fun h' => hxK (h.2 h'))]

/-- **The inner side of the sphere is connected.** -/
theorem IsRegion.inner_connected : IsPreconnected (K.space \ (F.space ∪ D.space)) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  refine ⟨connectedComponentIn (F.space ∪ D.space)ᶜ x, fun z hz => ?_,
    mem_connectedComponentIn hx.2, ?_, isPreconnected_connectedComponentIn⟩
  · refine ⟨((r.comp_cases hT x).resolve_right fun h => ?_) hz,
      connectedComponentIn_subset _ _ hz⟩
    exact h (mem_connectedComponentIn hx.2) hx.1
  · rw [r.comp_eq hT dF dD hFD hx.2 hy.2 (iff_of_true hx.1 hy.1)]
    exact mem_connectedComponentIn hy.2

/-- **The outer side of the sphere is connected.** -/
theorem IsRegion.outer_connected : IsPreconnected K.spaceᶜ := by
  have hS : K.spaceᶜ ⊆ (F.space ∪ D.space)ᶜ := compl_subset_compl.2
    (union_subset (space_mono (r.disc_sub hT dF)) (space_mono (r.symm.disc_sub hT dD)))
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  refine ⟨connectedComponentIn (F.space ∪ D.space)ᶜ x, (r.comp_cases hT x).resolve_left
    fun h => hx (h (mem_connectedComponentIn (hS hx))), mem_connectedComponentIn (hS hx), ?_,
    isPreconnected_connectedComponentIn⟩
  rw [r.comp_eq hT dF dD hFD (hS hx) (hS hy) (iff_of_false hx hy)]
  exact mem_connectedComponentIn (hS hy)

/-- **A region is `B(S)`**: it is the union of its boundary sphere `S` and of the bounded component
of the complement of `S`. -/
theorem IsRegion.space_eq_inside : K.space = inside (F.space ∪ D.space) := by
  have hK := isCompact_space (hT.subset r.sub)
  have hSK : F.space ∪ D.space ⊆ K.space :=
    union_subset (space_mono (r.disc_sub hT dF)) (space_mono (r.symm.disc_sub hT dD))
  ext x
  constructor
  · intro hx
    by_cases hS : x ∈ F.space ∪ D.space
    · exact Or.inl hS
    · exact Or.inr ⟨hS, hK.isBounded.subset ((r.comp_cases hT x).resolve_right fun h =>
        h (mem_connectedComponentIn hS) hx)⟩
  · rintro (hS | ⟨hS, hb⟩)
    · exact hSK hS
    · by_contra hx
      refine NormedSpace.unbounded_univ ℝ (Sp 3) ((hK.isBounded.union hb).subset fun y _ => ?_)
      by_cases hy : y ∈ K.space
      · exact Or.inl hy
      · have hyS : y ∈ (F.space ∪ D.space)ᶜ := fun h => hy (hSK h)
        refine Or.inr ?_
        rw [r.comp_eq hT dF dD hFD hS hyS (iff_of_false hx hy)]
        exact mem_connectedComponentIn hyS

end

/-- **Proposition 2.6 of [Alex]**, for the balls `B(S)`. The existence of the two regions `K₁` and
`K₂` is a hypothesis. -/
theorem theta_fill_inside {N R : ℝ} (hT : T.faces.Finite) (θ : IsTheta T D D₁ D₂ B)
    (r₁ : IsRegion T K₁ D₁ D) (r₂ : IsRegion T K₂ D₂ D) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) {L₁ L₂ : ℝ}
    (h₁ : Filled (Dbl ℝ) (bdConst N) L₁ (inside (D₁.space ∪ D.space)) (D₁.space ∪ D.space))
    (h₂ : Filled (Dbl ℝ) (bdConst N) L₂ (inside (D₂.space ∪ D.space)) (D₂.space ∪ D.space)) :
    Filled (Dbl ℝ) (bdConst N) (thetaConst N * (L₁ * L₂)) (inside (D₁.space ∪ D₂.space))
      (D₁.space ∪ D₂.space) := by
  rw [← r₁.space_eq_inside hT θ.d₁ θ.d θ.h₁] at h₁
  rw [← r₂.space_eq_inside hT θ.d₂ θ.d θ.h₂] at h₂
  obtain ⟨r, h⟩ := theta_fill hT θ r₁ r₂ hN1 hN hR hRN hc h₁ h₂
  rwa [r.space_eq_inside hT θ.d₁ θ.d₂ θ.h₁₂] at h

end DetCofPos.Alexander
