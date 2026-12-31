import DetCofPos.Alexander.Cross

/-!
# Regions bounded by two discs, modulo two

`T` is a finite simplicial complex in `ℝ³`.

* `IsDiscCx T D B`: `D` is a subcomplex of `T` whose space is a disc, with boundary complex `B`.
* `IsRegion T K F D`: `K` is a union of tetrahedra of `T`, in the interior of `T.space`, and the
  boundary triangles of `K` are the triangles of `F` and of `D`. If `F` and `D` are two discs with
  the same boundary, `K` plays the role of `B(F ∪ D)` in [Alex].
* `theta_cases`: let `D`, `D₁`, `D₂` be three discs that meet two by two in their common boundary,
  let `K₁` be bounded by `D₁ ∪ D` and `K₂` by `D₂ ∪ D`. Then `K₁` and `K₂` have no common
  tetrahedron, or one contains the other.
* `region_symmDiff`: the tetrahedra that are in only one of `K₁` and `K₂` form a region bounded by
  `D₁ ∪ D₂`.

In [Alex] the three cases come from the components of the complement of `D ∪ D₁ ∪ D₂`. Here they
come from a count modulo two of the triangles at an edge, and no separation theorem is used.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T K K₁ K₂ F D D₁ D₂ B : SimplicialComplex ℝ (Sp 3)}

/-- The tetrahedra of `Q`. -/
noncomputable def tet (hT : T.faces.Finite) (Q : Set (Finset (Sp 3))) :
    Finset (Finset (Sp 3)) := by
  classical exact hT.toFinset.filter fun s => s.card = 4 ∧ s ∈ Q

theorem mem_tet (hT : T.faces.Finite) {Q : Set (Finset (Sp 3))} {s : Finset (Sp 3)} :
    s ∈ tet hT Q ↔ s ∈ T.faces ∧ s.card = 4 ∧ s ∈ Q := by simp [tet]

/-- `τ` is in an odd number of tetrahedra of `Q`. -/
def Sep (hT : T.faces.Finite) (Q : Set (Finset (Sp 3))) (τ : Finset (Sp 3)) : Prop :=
  Odd {s ∈ tet hT Q | τ ⊆ s}.card

theorem Sep.exists_tetra {hT : T.faces.Finite} {Q : Set (Finset (Sp 3))} {τ : Finset (Sp 3)}
    (h : Sep hT Q τ) : ∃ s ∈ T.faces, s.card = 4 ∧ s ∈ Q ∧ τ ⊆ s := by
  obtain ⟨s, hs⟩ := Finset.card_pos.1 h.pos
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  obtain ⟨h3, h4, h5⟩ := (mem_tet hT).1 h1
  exact ⟨s, h3, h4, h5, h2⟩

/-- In the interior, `τ` separates two tetrahedra. -/
theorem sep_iff (hT : T.faces.Finite) {τ : Finset (Sp 3)} (hτ : τ ∈ T.faces) (h3 : τ.card = 3)
    (hc : bar τ ∈ interior T.space) :
    ∃ u u', u ≠ u' ∧ (∀ s, s ∈ T.faces ∧ s.card = 4 ∧ τ ⊆ s ↔ s = u ∨ s = u') ∧
      ∀ Q, Sep hT Q τ ↔ (u ∈ Q ↔ u' ∉ Q) := by
  classical
  obtain ⟨u, u', hne, h⟩ := tetra_two hT hτ h3 hc
  refine ⟨u, u', hne, h, fun Q => ?_⟩
  have e : {s ∈ tet hT Q | τ ⊆ s} = ({u, u'} : Finset (Finset (Sp 3))).filter (· ∈ Q) := by
    ext s
    rw [Finset.mem_filter, mem_tet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      ← h]
    tauto
  rw [Sep, e, Finset.filter_insert, Finset.filter_singleton]
  by_cases h1 : u ∈ Q <;> by_cases h2 : u' ∈ Q
  · simp [h1, h2, hne]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- **The boundary of the boundary is zero**, at an edge. -/
theorem even_sep (hT : T.faces.Finite) (Q : Set (Finset (Sp 3))) {e : Finset (Sp 3)}
    (h2 : e.card = 2) [DecidablePred fun τ => e ⊆ τ ∧ Sep hT Q τ] :
    Even {τ ∈ triSet hT | e ⊆ τ ∧ Sep hT Q τ}.card := by
  classical
  have h1 : ∑ τ ∈ (triSet hT).filter (e ⊆ ·), {s ∈ tet hT Q | τ ⊆ s}.card =
      ∑ s ∈ tet hT Q, {τ ∈ (triSet hT).filter (e ⊆ ·) | τ ⊆ s}.card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : Even (∑ s ∈ tet hT Q, {τ ∈ (triSet hT).filter (e ⊆ ·) | τ ⊆ s}.card) := by
    refine Finset.even_sum _ fun s hs => ?_
    obtain ⟨hsT, h4, -⟩ := (mem_tet hT).1 hs
    by_cases hes : e ⊆ s
    · have h5 : {τ ∈ (triSet hT).filter (e ⊆ ·) | τ ⊆ s} = (s \ e).image fun x => insert x e := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff, mem_triSet]
        constructor
        · rintro ⟨⟨⟨-, h6⟩, h7⟩, h8⟩
          have h9 : (τ \ e).card = 1 := by rw [Finset.card_sdiff_of_subset h7, h6, h2]
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h9
          have hxm := Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x : x ∈ τ \ e)
          refine ⟨x, ⟨h8 hxm.1, hxm.2⟩, Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hxm.1 h7) ?_⟩
          rw [Finset.card_insert_of_notMem hxm.2, h6, h2]
        · rintro ⟨x, ⟨hx, hxe⟩, rfl⟩
          have h6 := Finset.insert_subset hx hes
          exact ⟨⟨⟨T.down_closed hsT h6 (Finset.insert_nonempty _ _), by
            rw [Finset.card_insert_of_notMem hxe, h2]⟩, Finset.subset_insert _ _⟩, h6⟩
      rw [h5, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hes, h4, h2]
      · exact even_two
      · intro x hx y hy hxy
        have hxy : insert x e = insert y e := hxy
        have h6 : x ∈ insert y e := hxy ▸ Finset.mem_insert_self x e
        exact (Finset.mem_insert.1 h6).resolve_right
          (Finset.mem_sdiff.1 (Finset.mem_coe.1 hx)).2
    · rw [Finset.filter_eq_empty_iff.2 fun τ hτ h => hes ((Finset.mem_filter.1 hτ).2.trans h)]
      simp
  rw [← h1, Finset.even_sum_iff_even_card_odd, Finset.filter_filter] at h3
  have h4 : {τ ∈ triSet hT | e ⊆ τ ∧ Sep hT Q τ} =
      {τ ∈ triSet hT | e ⊆ τ ∧ Odd {s ∈ tet hT Q | τ ⊆ s}.card} := by
    ext τ
    rw [Finset.mem_filter, Finset.mem_filter, Sep]
  rw [h4]
  exact h3

/-! ### Discs -/

/-- `D` is a triangulated disc in `T`, and `B` is its boundary complex. -/
structure IsDiscCx (T D B : SimplicialComplex ℝ (Sp 3)) : Prop where
  sub : D.faces ⊆ T.faces
  chart : Nonempty (SqChart D.space)
  bdSub : B.faces ⊆ D.faces
  bd : ∀ e ∈ D.faces, e.card = 2 →
    (e ∈ B.faces ↔ {t ∈ D.faces | t.card = 3 ∧ e ⊆ t}.ncard = 1)
  bdPure : ∀ s ∈ B.faces, ∃ e ∈ B.faces, e.card = 2 ∧ s ⊆ e

namespace IsDiscCx

variable (d : IsDiscCx T D B)

include d

theorem card_le {s : Finset (Sp 3)} (hs : s ∈ B.faces) : s.card ≤ 2 := by
  obtain ⟨e, -, h2, h⟩ := d.bdPure s hs
  exact h2 ▸ Finset.card_le_card h

omit d in
theorem ncard_eq (hD : D.faces.Finite) (e : Finset (Sp 3)) :
    {t ∈ D.faces | t.card = 3 ∧ e ⊆ t}.ncard = (trisOf hD e).card := by
  rw [← ncard_coe_finset]
  congr 1
  ext t
  rw [Finset.mem_coe, mem_trisOf, mem_triSet]
  exact and_assoc.symm

/-- The boundary complex contains an edge. -/
theorem exists_edge (hD : D.faces.Finite) : ∃ e ∈ B.faces, e.card = 2 := by
  obtain ⟨C⟩ := d.chart
  obtain ⟨e, he⟩ := (C.polySphere hD).edges_nonempty none
  have h1 : (trisOf hD e.1).card = 1 := (mem_polyEdges_none hD).1 he
  obtain ⟨h2, h3⟩ := (mem_edgeSet hD).1 e.2
  exact ⟨e.1, (d.bd _ h2 h3).2 (by rw [ncard_eq hD, h1]), h3⟩

/-- An edge of the boundary is in one triangle of the disc. -/
theorem exists_unique_tri {e : Finset (Sp 3)} (he : e ∈ B.faces) (h2 : e.card = 2) :
    ∃ t ∈ D.faces, t.card = 3 ∧ e ⊆ t ∧ ∀ t' ∈ D.faces, t'.card = 3 → e ⊆ t' → t' = t := by
  obtain ⟨t, ht⟩ := ncard_eq_one.1 ((d.bd e (d.bdSub he) h2).1 he)
  have h1 : t ∈ {t ∈ D.faces | t.card = 3 ∧ e ⊆ t} := ht ▸ rfl
  refine ⟨t, h1.1, h1.2.1, h1.2.2, fun t' h3 h4 h5 => ?_⟩
  have h6 : t' ∈ ({t} : Set (Finset (Sp 3))) := ht ▸ ⟨h3, h4, h5⟩
  exact h6

/-- If the boundary of a set of tetrahedra follows the disc at each interior edge, it contains all
the triangles of the disc or none. -/
theorem dichotomy (hT : T.faces.Finite) (Q : Set (Finset (Sp 3)))
    (h : ∀ e ∈ D.faces, e.card = 2 → e ∉ B.faces → ∀ τ ∈ T.faces, τ.card = 3 → e ⊆ τ →
      Sep hT Q τ → τ ∈ D.faces) :
    (∀ t ∈ D.faces, t.card = 3 → Sep hT Q t) ∨ ∀ t ∈ D.faces, t.card = 3 → ¬ Sep hT Q t := by
  classical
  have hD : D.faces.Finite := hT.subset d.sub
  obtain ⟨C⟩ := d.chart
  set P := C.polySphere hD with hP
  set A : Finset (Option (triSet hD)) :=
    Finset.univ.filter fun φ => ∃ t, φ = some t ∧ Sep hT Q t.1 with hA
  have mA : ∀ t : triSet hD, some t ∈ A ↔ Sep hT Q t.1 := fun t => by simp [hA]
  have hnone : none ∉ A := by simp [hA]
  have hsub : P.bd A ⊆ P.edges none := by
    intro e he
    refine (mem_polyEdges_none hD).2 ?_
    obtain ⟨φ, hφ, ψ, hψ, h1, h2⟩ := P.mem_bd.1 he
    by_contra hne
    obtain ⟨heD, he2⟩ := (mem_edgeSet hD).1 e.2
    have heB : e.1 ∉ B.faces := fun hB => hne (by rw [← ncard_eq hD]; exact (d.bd _ heD he2).1 hB)
    rcases φ with _ | t
    · exact hnone hφ
    rcases ψ with _ | t'
    · exact hne ((mem_polyEdges_none hD).1 h2)
    have ht := (mA t).1 hφ
    have ht' := fun h => hψ ((mA t').2 h)
    have h3 : e.1 ⊆ t.1 := (mem_polyEdges_some hD).1 h1
    have h4 : e.1 ⊆ t'.1 := (mem_polyEdges_some hD).1 h2
    have m : ∀ s : triSet hD, e.1 ⊆ s.1 → s.1 ∈ trisOf hD e.1 := fun s hs =>
      (mem_trisOf hD).2 ⟨s.2, hs⟩
    have htt : t.1 ≠ t'.1 := fun h => ht' (h ▸ ht)
    have hc2 : (trisOf hD e.1).card = 2 := (C.card_trisOf hD e.2).resolve_left hne
    have h5 : ({t.1, t'.1} : Finset (Finset (Sp 3))) = trisOf hD e.1 := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [hc2, Finset.card_pair htt])
      intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact m t h3
      · rw [Finset.mem_singleton.1 hs]; exact m t' h4
    have h6 : {τ ∈ triSet hT | e.1 ⊆ τ ∧ Sep hT Q τ} = {t.1} := by
      ext τ
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h7, h8, h9⟩
        obtain ⟨h10, h11⟩ := (mem_triSet hT).1 h7
        have h12 : τ ∈ trisOf hD e.1 := (mem_trisOf hD).2
          ⟨(mem_triSet hD).2 ⟨h _ heD he2 heB τ h10 h11 h8 h9, h11⟩, h8⟩
        rw [← h5, Finset.mem_insert, Finset.mem_singleton] at h12
        exact h12.resolve_right fun h13 => ht' (h13 ▸ h9)
      · rintro rfl
        obtain ⟨h7, h8⟩ := (mem_triSet hD).1 t.2
        exact ⟨(mem_triSet hT).2 ⟨d.sub h7, h8⟩, h3, ht⟩
    have h7 := even_sep hT Q he2
    rw [h6, Finset.card_singleton] at h7
    exact absurd h7 (by decide)
  rcases P.polygon none (P.bd A) hsub (P.evenSet_bd A) with h1 | h1
  · right
    have h2 : A = ∅ := (P.bd_eq_empty h1).resolve_right fun h => hnone (h ▸ Finset.mem_univ _)
    intro t ht h3 h4
    have h5 := (mA ⟨t, (mem_triSet hD).2 ⟨ht, h3⟩⟩).2 h4
    rw [h2] at h5
    exact absurd h5 (Finset.notMem_empty _)
  · left
    have h2 : A = {none}ᶜ := P.eq_of_bd_eq (by rw [h1, P.bd_compl, P.bd_singleton]) hnone
      (by simp)
    intro t ht h3
    exact (mA ⟨t, (mem_triSet hD).2 ⟨ht, h3⟩⟩).1 (by rw [h2]; simp)

end IsDiscCx

/-! ### Regions -/

/-- `K` is a union of tetrahedra in the interior of `T.space`, with boundary `F ∪ D`. -/
structure IsRegion (T K F D : SimplicialComplex ℝ (Sp 3)) : Prop where
  sub : K.faces ⊆ T.faces
  int : K.space ⊆ interior T.space
  pure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t
  bd : ∀ τ : Finset (Sp 3), τ.card = 3 → (τ ∈ bdryTri K ↔ τ ∈ F.faces ∨ τ ∈ D.faces)

theorem IsRegion.symm (r : IsRegion T K F D) : IsRegion T K D F :=
  ⟨r.sub, r.int, r.pure, fun τ h => (r.bd τ h).trans or_comm⟩

theorem bar_int (hint : K.space ⊆ interior T.space) {s : Finset (Sp 3)} (hs : s ∈ K.faces) :
    bar s ∈ interior T.space :=
  hint (SimplicialComplex.mem_space_iff.2 ⟨s, hs, bar_mem (K.nonempty_of_mem_faces hs)⟩)

theorem bdryTri_iff_sep (hT : T.faces.Finite) (hK : K.faces ⊆ T.faces)
    (hint : K.space ⊆ interior T.space) {τ : Finset (Sp 3)} (h3 : τ.card = 3) :
    τ ∈ bdryTri K ↔ Sep hT K.faces τ := by
  classical
  have e : {t ∈ K.faces | t.card = 4 ∧ τ ⊆ t}.ncard = {s ∈ tet hT K.faces | τ ⊆ s}.card := by
    rw [← ncard_coe_finset]
    congr 1
    ext t
    rw [Finset.mem_coe, Finset.mem_filter, mem_tet]
    exact ⟨fun ⟨h1, h2, h4⟩ => ⟨⟨hK h1, h2, h1⟩, h4⟩, fun ⟨⟨_, h2, h1⟩, h4⟩ => ⟨h1, h2, h4⟩⟩
  constructor
  · rintro ⟨-, -, h⟩
    rw [Sep, ← e, h]; exact odd_one
  · intro h
    obtain ⟨s, -, h4, hsK, hτs⟩ := h.exists_tetra
    have hτ : τ ∈ K.faces := K.down_closed hsK hτs (Finset.card_pos.1 (by omega))
    refine ⟨hτ, h3, ?_⟩
    obtain ⟨u, u', -, hu⟩ := tetra_two hT (hK hτ) h3 (bar_int hint hτ)
    have h5 : {s ∈ tet hT K.faces | τ ⊆ s}.card ≤ 2 := by
      refine (Finset.card_le_card (t := {u, u'}) fun s hs => ?_).trans Finset.card_le_two
      obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hs
      obtain ⟨h8, h9, -⟩ := (mem_tet hT).1 h6
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact (hu s).1 ⟨h8, h9, h7⟩
    obtain ⟨k, hk⟩ := h
    rw [e]; omega

theorem IsRegion.disc_sub (r : IsRegion T K F D) (hT : T.faces.Finite) (d : IsDiscCx T F B) :
    F.faces ⊆ K.faces := by
  intro s hs
  obtain ⟨C⟩ := d.chart
  have hF := hT.subset d.sub
  obtain ⟨t, ht, hst⟩ := C.exists_triangle_of_mem hF hs
  obtain ⟨h1, h2⟩ := (mem_triSet hF).1 ht
  exact K.down_closed ((r.bd t h2).2 (Or.inl h1)).1 hst (F.nonempty_of_mem_faces hs)

/-- A common face of two regions without a common tetrahedron is in the boundary. -/
theorem IsRegion.mem_bdry (r : IsRegion T K F D) (hT : T.faces.Finite) {ρ s : Finset (Sp 3)}
    (hρ : ρ ∈ K.faces) (hs : s ∈ T.faces) (h4 : s.card = 4) (hρs : ρ ⊆ s) (hsK : s ∉ K.faces) :
    ρ ∈ F.faces ∨ ρ ∈ D.faces := by
  obtain ⟨t, ht, ht4, hρt⟩ := r.pure ρ hρ
  obtain ⟨τ, hτ, h3, hρτ, ⟨u, hu, hu4, h5, h6⟩, u', hu', hu4', h7, h8⟩ :=
    exists_crossing (Q := K.faces) hT (r.sub hρ) (bar_int r.int hρ) (r.sub ht) ht4 hρt ht hs h4
      hρs hsK
  have hτK : τ ∈ K.faces := K.down_closed h6 h5 (T.nonempty_of_mem_faces hτ)
  obtain ⟨v, v', hne, hv, hsep⟩ := sep_iff hT hτ h3 (bar_int r.int hτK)
  have h9 : Sep hT K.faces τ := by
    rw [hsep]
    rcases (hv u).1 ⟨hu, hu4, h5⟩ with rfl | rfl <;>
      rcases (hv u').1 ⟨hu', hu4', h7⟩ with rfl | rfl <;> tauto
  have hρn := K.nonempty_of_mem_faces hρ
  exact ((r.bd τ h3).1 ((bdryTri_iff_sep hT r.sub r.int h3).2 h9)).imp
    (fun h => F.down_closed h hρτ hρn) fun h => D.down_closed h hρτ hρn

/-! ### The three discs -/

/-- Three discs with the same boundary, that meet nowhere else. -/
structure IsTheta (T D D₁ D₂ B : SimplicialComplex ℝ (Sp 3)) : Prop where
  d : IsDiscCx T D B
  d₁ : IsDiscCx T D₁ B
  d₂ : IsDiscCx T D₂ B
  h₁ : ∀ s ∈ D₁.faces, s ∈ D.faces → s ∈ B.faces
  h₂ : ∀ s ∈ D₂.faces, s ∈ D.faces → s ∈ B.faces
  h₁₂ : ∀ s ∈ D₁.faces, s ∈ D₂.faces → s ∈ B.faces

theorem IsTheta.swap (θ : IsTheta T D D₁ D₂ B) : IsTheta T D D₂ D₁ B :=
  ⟨θ.d, θ.d₂, θ.d₁, θ.h₂, θ.h₁, fun s h h' => θ.h₁₂ s h' h⟩

/-- The position of a triangle with respect to the two regions. -/
theorem theta_class (hT : T.faces.Finite) (θ : IsTheta T D D₁ D₂ B) (r₁ : IsRegion T K₁ D₁ D)
    (r₂ : IsRegion T K₂ D₂ D) {τ : Finset (Sp 3)} (hτ : τ ∈ T.faces) (h3 : τ.card = 3)
    (hc : bar τ ∈ interior T.space) :
    ∃ u u', (∀ s, s ∈ T.faces ∧ s.card = 4 ∧ τ ⊆ s ↔ s = u ∨ s = u') ∧
      (∀ Q, Sep hT Q τ ↔ (u ∈ Q ↔ u' ∉ Q)) ∧
      ((u ∈ K₁.faces ↔ u' ∉ K₁.faces) ↔ τ ∈ D₁.faces ∨ τ ∈ D.faces) ∧
      ((u ∈ K₂.faces ↔ u' ∉ K₂.faces) ↔ τ ∈ D₂.faces ∨ τ ∈ D.faces) ∧
      ¬ (τ ∈ D₁.faces ∧ τ ∈ D.faces) ∧ ¬ (τ ∈ D₂.faces ∧ τ ∈ D.faces) ∧
      ¬ (τ ∈ D₁.faces ∧ τ ∈ D₂.faces) := by
  obtain ⟨u, u', -, hu, hsep⟩ := sep_iff hT hτ h3 hc
  have hB : τ ∉ B.faces := fun h => by have := θ.d.card_le h; omega
  refine ⟨u, u', hu, hsep, ?_, ?_, fun h => hB (θ.h₁ τ h.1 h.2), fun h => hB (θ.h₂ τ h.1 h.2),
    fun h => hB (θ.h₁₂ τ h.1 h.2)⟩
  · rw [← hsep, ← bdryTri_iff_sep hT r₁.sub r₁.int h3, r₁.bd τ h3]
  · rw [← hsep, ← bdryTri_iff_sep hT r₂.sub r₂.int h3, r₂.bd τ h3]

/-- A set of tetrahedra of the two regions without boundary is empty. -/
theorem theta_empty (hT : T.faces.Finite) (r₁ : IsRegion T K₁ D₁ D) (r₂ : IsRegion T K₂ D₂ D)
    {Q : Set (Finset (Sp 3))} (hQ : ∀ s ∈ Q, s ∈ K₁.faces ∨ s ∈ K₂.faces)
    (h : ∀ τ ∈ T.faces, τ.card = 3 → bar τ ∈ interior T.space → ¬ Sep hT Q τ) :
    ∀ s ∈ T.faces, s.card = 4 → s ∉ Q := by
  have hint : tetraSp T Q ⊆ interior T.space := by
    rintro x ⟨s, -, -, hs, hx⟩
    rcases hQ s hs with h1 | h1
    · exact r₁.int (SimplicialComplex.mem_space_iff.2 ⟨s, h1, hx⟩)
    · exact r₂.int (SimplicialComplex.mem_space_iff.2 ⟨s, h1, hx⟩)
  refine closed_empty hT hint fun τ hτ h3 u hu hu4 hτu huQ u' hu' hu4' hτu' => ?_
  have hτn := T.nonempty_of_mem_faces hτ
  have hc : bar τ ∈ interior T.space := hint ⟨u, hu, hu4, huQ, hull_mono hτu (bar_mem hτn)⟩
  by_contra huQ'
  refine h τ hτ h3 hc ?_
  obtain ⟨v, v', hne, hv, hsep⟩ := sep_iff hT hτ h3 hc
  rw [hsep]
  rcases (hv u).1 ⟨hu, hu4, hτu⟩ with rfl | rfl <;>
    rcases (hv u').1 ⟨hu', hu4', hτu'⟩ with rfl | rfl <;> tauto

/-- **The three positions of the two regions.** -/
theorem theta_cases (hT : T.faces.Finite) (θ : IsTheta T D D₁ D₂ B) (r₁ : IsRegion T K₁ D₁ D)
    (r₂ : IsRegion T K₂ D₂ D) :
    (∀ s ∈ T.faces, s.card = 4 → s ∈ K₁.faces → s ∉ K₂.faces) ∨
    (∀ s ∈ T.faces, s.card = 4 → s ∈ K₁.faces → s ∈ K₂.faces) ∨
    (∀ s ∈ T.faces, s.card = 4 → s ∈ K₂.faces → s ∈ K₁.faces) := by
  classical
  set c : Set (Finset (Sp 3)) := {s | s ∈ K₁.faces ∧ s ∈ K₂.faces} with hcdef
  -- the triangles of the boundary of `c` are in the three discs
  have hin : ∀ τ ∈ T.faces, τ.card = 3 → Sep hT c τ →
      τ ∈ D.faces ∨ τ ∈ D₁.faces ∨ τ ∈ D₂.faces := by
    intro τ hτ h3 hs
    obtain ⟨s, -, -, hsc, hτs⟩ := hs.exists_tetra
    have hc := bar_int r₁.int (K₁.down_closed hsc.1 hτs (T.nonempty_of_mem_faces hτ))
    obtain ⟨u, u', -, hsep, h1, h2, -⟩ := theta_class hT θ r₁ r₂ hτ h3 hc
    rw [hsep] at hs
    simp only [hcdef, mem_ofPred_eq] at hs
    tauto
  have hedge : ∀ {X Y : SimplicialComplex ℝ (Sp 3)} {e τ : Finset (Sp 3)},
      (∀ s ∈ X.faces, s ∈ Y.faces → s ∈ B.faces) → e ∈ Y.faces → e ∉ B.faces → e ⊆ τ →
      τ ∉ X.faces := fun {X Y _ _} hXY he heB heτ hτ =>
    heB (hXY _ (X.down_closed hτ heτ (Y.nonempty_of_mem_faces he)) he)
  have j := θ.d.dichotomy hT c fun e he _ heB τ hτ h3 heτ hs =>
    (hin τ hτ h3 hs).resolve_right fun h => h.elim (hedge θ.h₁ he heB heτ) (hedge θ.h₂ he heB heτ)
  have j₁ := θ.d₁.dichotomy hT c fun e he _ heB τ hτ h3 heτ hs => by
    rcases hin τ hτ h3 hs with h | h | h
    · exact absurd h (hedge (fun s a b => θ.h₁ s b a) he heB heτ)
    · exact h
    · exact absurd h (hedge (fun s a b => θ.h₁₂ s b a) he heB heτ)
  have j₂ := θ.d₂.dichotomy hT c fun e he _ heB τ hτ h3 heτ hs => by
    rcases hin τ hτ h3 hs with h | h | h
    · exact absurd h (hedge (fun s a b => θ.h₂ s b a) he heB heτ)
    · exact absurd h (hedge θ.h₁₂ he heB heτ)
    · exact h
  -- the count at an edge of the common boundary
  have hBT : ∀ t ∈ B.faces, t.card ≠ 3 := fun t ht h => by have := θ.d.card_le ht; omega
  obtain ⟨e, heB, he2⟩ := θ.d.exists_edge (hT.subset θ.d.sub)
  obtain ⟨t, ht, ht3, het, hut⟩ := θ.d.exists_unique_tri heB he2
  obtain ⟨t₁, ht₁, ht3₁, het₁, hut₁⟩ := θ.d₁.exists_unique_tri heB he2
  obtain ⟨t₂, ht₂, ht3₂, het₂, hut₂⟩ := θ.d₂.exists_unique_tri heB he2
  have n1 : t ≠ t₁ := fun h => hBT t₁ (θ.h₁ _ ht₁ (h ▸ ht)) ht3₁
  have n2 : t ≠ t₂ := fun h => hBT t₂ (θ.h₂ _ ht₂ (h ▸ ht)) ht3₂
  have n3 : t₁ ≠ t₂ := fun h => hBT t₁ (θ.h₁₂ _ ht₁ (h ▸ ht₂)) ht3₁
  have hcount := even_sep hT c he2
  have e1 : {τ ∈ triSet hT | e ⊆ τ ∧ Sep hT c τ} =
      ({t, t₁, t₂} : Finset (Finset (Sp 3))).filter fun τ => Sep hT c τ := by
    ext τ
    simp only [Finset.mem_filter, mem_triSet, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨?_, h4⟩
      rcases hin τ h1 h2 h4 with h | h | h
      exacts [Or.inl (hut τ h h2 h3), Or.inr (Or.inl (hut₁ τ h h2 h3)),
        Or.inr (Or.inr (hut₂ τ h h2 h3))]
    · rintro ⟨rfl | rfl | rfl, h4⟩
      exacts [⟨⟨θ.d.sub ht, ht3⟩, het, h4⟩, ⟨⟨θ.d₁.sub ht₁, ht3₁⟩, het₁, h4⟩,
        ⟨⟨θ.d₂.sub ht₂, ht3₂⟩, het₂, h4⟩]
  rw [e1, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton] at hcount
  -- a set is empty if its boundary is empty
  have key : ∀ Q : Set (Finset (Sp 3)), (∀ s ∈ Q, s ∈ K₁.faces ∨ s ∈ K₂.faces) →
      (∀ τ u u', (u ∈ c ↔ u' ∉ c) = Sep hT c τ → τ.card = 3 →
        ((u ∈ K₁.faces ↔ u' ∉ K₁.faces) ↔ τ ∈ D₁.faces ∨ τ ∈ D.faces) →
        ((u ∈ K₂.faces ↔ u' ∉ K₂.faces) ↔ τ ∈ D₂.faces ∨ τ ∈ D.faces) →
        ¬ (τ ∈ D₁.faces ∧ τ ∈ D.faces) → ¬ (τ ∈ D₂.faces ∧ τ ∈ D.faces) →
        ¬ (τ ∈ D₁.faces ∧ τ ∈ D₂.faces) → ¬ (u ∈ Q ↔ u' ∉ Q)) →
      ∀ s ∈ T.faces, s.card = 4 → s ∉ Q := by
    intro Q hQ h
    refine theta_empty hT r₁ r₂ hQ fun τ hτ h3 hc hs => ?_
    obtain ⟨u, u', -, hsep, a1, a2, a3, a4, a5⟩ := theta_class hT θ r₁ r₂ hτ h3 hc
    exact h τ u u' (propext (hsep c).symm) h3 a1 a2 a3 a4 a5 ((hsep Q).1 hs)
  rcases j with j | j <;> rcases j₁ with j₁ | j₁ <;> rcases j₂ with j₂ | j₂ <;>
    have k := j t ht ht3 <;> have k₁ := j₁ t₁ ht₁ ht3₁ <;> have k₂ := j₂ t₂ ht₂ ht3₂ <;>
    simp only [k, k₁, k₂, if_true, if_false] at hcount
  · rw [Finset.card_insert_of_notMem (by simp [n1, n2]), Finset.card_pair n3] at hcount
    exact absurd hcount (by decide)
  · -- `K₁ \ K₂` is empty
    right; left
    have := key {s | s ∈ K₁.faces ∧ s ∉ K₂.faces} (fun s hs => Or.inl hs.1)
      fun τ u u' hs h3 a1 a2 a3 a4 a5 => by
        have b := fun h => j τ h h3
        have b₁ := fun h => j₁ τ h h3
        have b₂ := fun h => j₂ τ h h3
        rw [← hs] at b b₁ b₂
        simp only [hcdef, mem_ofPred_eq] at b b₁ b₂ ⊢
        clear hs j j₁ j₂ hcount k k₁ k₂
        grind
    intro s hs h4 h1
    by_contra h2
    exact this s hs h4 ⟨h1, h2⟩
  · right; right
    have := key {s | s ∈ K₂.faces ∧ s ∉ K₁.faces} (fun s hs => Or.inr hs.1)
      fun τ u u' hs h3 a1 a2 a3 a4 a5 => by
        have b := fun h => j τ h h3
        have b₁ := fun h => j₁ τ h h3
        have b₂ := fun h => j₂ τ h h3
        rw [← hs] at b b₁ b₂
        simp only [hcdef, mem_ofPred_eq] at b b₁ b₂ ⊢
        clear hs j j₁ j₂ hcount k k₁ k₂
        grind
    intro s hs h4 h1
    by_contra h2
    exact this s hs h4 ⟨h1, h2⟩
  · simp at hcount
  · left
    have := key {s | s ∈ K₁.faces ∨ s ∈ K₂.faces} (fun s hs => hs)
      fun τ u u' hs h3 a1 a2 a3 a4 a5 => by
        have b := fun h => j τ h h3
        have b₁ := fun h => j₁ τ h h3
        have b₂ := fun h => j₂ τ h h3
        rw [← hs] at b b₁ b₂
        simp only [hcdef, mem_ofPred_eq] at b b₁ b₂ ⊢
        clear hs j j₁ j₂ hcount k k₁ k₂
        grind
    exact fun s hs h4 h1 _ => this s hs h4 (Or.inl h1)
  · simp at hcount
  · simp at hcount
  · left
    have := key c (fun s hs => Or.inl hs.1) fun τ u u' hs h3 a1 a2 a3 a4 a5 => by
        have b := fun h => j τ h h3
        have b₁ := fun h => j₁ τ h h3
        have b₂ := fun h => j₂ τ h h3
        rw [← hs] at b b₁ b₂
        simp only [hcdef, mem_ofPred_eq] at b b₁ b₂ ⊢
        clear hs j j₁ j₂ hcount k k₁ k₂
        grind
    exact fun s hs h4 h1 h2 => this s hs h4 ⟨h1, h2⟩

/-! ### The region bounded by the two other discs -/

/-- The complex of the faces of the tetrahedra of `Q`. -/
def genCx (T : SimplicialComplex ℝ (Sp 3)) (Q : Set (Finset (Sp 3))) :
    SimplicialComplex ℝ (Sp 3) where
  faces := {t | t.Nonempty ∧ ∃ s ∈ T.faces, s.card = 4 ∧ s ∈ Q ∧ t ⊆ s}
  isRelLowerSet_faces := fun _ ⟨hn, s, h1, h2, h3, h4⟩ => ⟨hn, fun _ hts ht =>
    ⟨ht, s, h1, h2, h3, hts.trans h4⟩⟩
  indep := fun ⟨hn, _, h1, _, _, h4⟩ => T.indep (T.down_closed h1 h4 hn)
  inter_subset_convexHull := fun ⟨hn, _, h1, _, _, h4⟩ ⟨hn', _, h1', _, _, h4'⟩ =>
    T.inter_subset_convexHull (T.down_closed h1 h4 hn) (T.down_closed h1' h4' hn')

theorem genCx_sub {Q : Set (Finset (Sp 3))} : (genCx T Q).faces ⊆ T.faces :=
  fun _ ⟨hn, _, h1, _, _, h4⟩ => T.down_closed h1 h4 hn

theorem mem_genCx {Q : Set (Finset (Sp 3))} {s : Finset (Sp 3)} (hs : s ∈ T.faces)
    (h4 : s.card = 4) : s ∈ (genCx T Q).faces ↔ s ∈ Q := by
  constructor
  · rintro ⟨-, t, ht, ht4, htQ, hst⟩
    rwa [Finset.eq_of_subset_of_card_le hst (by omega)]
  · exact fun h => ⟨T.nonempty_of_mem_faces hs, s, hs, h4, h, subset_rfl⟩

/-- The tetrahedra that are in only one of the two regions. -/
def diffCx (T K₁ K₂ : SimplicialComplex ℝ (Sp 3)) : SimplicialComplex ℝ (Sp 3) :=
  genCx T {s | ¬ (s ∈ K₁.faces ↔ s ∈ K₂.faces)}

theorem diffCx_comm : diffCx T K₁ K₂ = diffCx T K₂ K₁ := by
  unfold diffCx; congr 1; ext s; exact not_congr iff_comm

/-- **The region bounded by `D₁ ∪ D₂`.** Its existence is not a hypothesis. -/
theorem region_symmDiff (hT : T.faces.Finite) (θ : IsTheta T D D₁ D₂ B)
    (r₁ : IsRegion T K₁ D₁ D) (r₂ : IsRegion T K₂ D₂ D) :
    IsRegion T (diffCx T K₁ K₂) D₁ D₂ := by
  have hint : (diffCx T K₁ K₂).space ⊆ interior T.space := by
    intro x hx
    obtain ⟨t, ⟨-, s, -, -, hs, hts⟩, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
    have hx := hull_mono hts hx
    by_cases h1 : s ∈ K₁.faces
    · exact r₁.int (SimplicialComplex.mem_space_iff.2 ⟨s, h1, hx⟩)
    · have h2 : s ∈ K₂.faces := by
        by_contra h2; exact hs (iff_of_false h1 h2)
      exact r₂.int (SimplicialComplex.mem_space_iff.2 ⟨s, h2, hx⟩)
  refine ⟨genCx_sub, hint, ?_, fun τ h3 => ?_⟩
  · rintro t ⟨-, s, h1, h2, h3, h4⟩
    exact ⟨s, (mem_genCx h1 h2).2 h3, h2, h4⟩
  rw [bdryTri_iff_sep (K := diffCx T K₁ K₂) hT genCx_sub hint h3]
  have h5 : bar τ ∈ interior T.space → τ ∈ T.faces →
      (Sep hT (diffCx T K₁ K₂).faces τ ↔ τ ∈ D₁.faces ∨ τ ∈ D₂.faces) := by
    intro hc hτ
    obtain ⟨u, u', hu, hsep, a1, a2, a3, a4, a5⟩ := theta_class hT θ r₁ r₂ hτ h3 hc
    obtain ⟨b1, b2, -⟩ := (hu u).2 (Or.inl rfl)
    obtain ⟨b1', b2', -⟩ := (hu u').2 (Or.inr rfl)
    rw [hsep, diffCx, mem_genCx b1 b2, mem_genCx b1' b2', mem_ofPred_eq, mem_ofPred_eq]
    clear hsep hu b1 b2 b1' b2'
    grind
  constructor
  · intro h
    obtain ⟨s, -, -, hs, hτs⟩ := h.exists_tetra
    have hτ := (diffCx T K₁ K₂).down_closed hs hτs (Finset.card_pos.1 (by omega))
    exact (h5 (bar_int hint hτ) (genCx_sub hτ)).1 h
  · rintro (h | h)
    · exact (h5 (bar_int r₁.int (r₁.disc_sub hT θ.d₁ h)) (θ.d₁.sub h)).2 (Or.inl h)
    · exact (h5 (bar_int r₂.int (r₂.disc_sub hT θ.d₂ h)) (θ.d₂.sub h)).2 (Or.inr h)

end DetCofPos.Alexander
