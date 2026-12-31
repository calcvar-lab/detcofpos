import DetCofPos.Sel.NoCross

/-!
# The components of a compact subset of the square

* `exists_isClopen_avoid`: in a compact set, a component has a neighbourhood, open and closed in the
  set, that avoids a given compact set disjoint from the component.
* `eq_of_comps`: if no component of a compact subset `F` of the square separates two points of the
  square, then `F` does not separate them. The separation is tested with compact connected sets.
* `exists_comp_fun`: a function given on finitely many components of `F` extends to a locally
  constant function on `F`.

This is a part of steps (4e) and (4f) of the proof of Theorem 2.1 of [v2] without the theorem of
Bing.
-/

open Set Topology

namespace DetCofPos

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A component of a compact set and a disjoint compact set. -/
theorem exists_isClopen_avoid {F P : Set X} (hF : IsCompact F) (hP : IsCompact P) {x : X}
    (hx : x ∈ F) (hd : Disjoint (connectedComponentIn F x) P) :
    ∃ V : Set X, IsClosed V ∧ IsClosed (F \ V) ∧ V ⊆ F ∧ connectedComponentIn F x ⊆ V ∧
      Disjoint V P := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  let P' : Set F := (↑) ⁻¹' P
  have hP' : IsCompact P' := (hP.isClosed.preimage continuous_subtype_val).isCompact
  have e : connectedComponentIn F x = (↑) '' connectedComponent (⟨x, hx⟩ : F) :=
    connectedComponentIn_eq_image hx
  obtain ⟨s, hs⟩ : ∃ s : { s : Set F // IsClopen s ∧ (⟨x, hx⟩ : F) ∈ s }, P' ∩ s.1 = ∅ := by
    have : Nonempty { s : Set F // IsClopen s ∧ (⟨x, hx⟩ : F) ∈ s } :=
      ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
    refine hP'.elim_directed_family_closed
      (fun s : { s : Set F // IsClopen s ∧ (⟨x, hx⟩ : F) ∈ s } => s.1) (fun s => s.2.1.1) ?_ ?_
    · rw [← connectedComponent_eq_iInter_isClopen]
      refine Set.eq_empty_of_forall_notMem fun y hy => ?_
      exact disjoint_left.1 hd (by rw [e]; exact ⟨y, hy.2, rfl⟩) hy.1
    · intro s t
      exact ⟨⟨s.1 ∩ t.1, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩
  have cl : ∀ t : Set F, IsClosed t → IsClosed ((↑) '' t : Set X) := fun t ht =>
    (ht.isCompact.image continuous_subtype_val).isClosed
  refine ⟨(↑) '' s.1, cl _ s.2.1.1, ?_, ?_, ?_, ?_⟩
  · have : F \ (↑) '' s.1 = ((↑) '' s.1ᶜ : Set X) := by
      ext y
      constructor
      · rintro ⟨hy, h⟩; exact ⟨⟨y, hy⟩, fun h' => h ⟨_, h', rfl⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, fun ⟨w, hw, h⟩ => hz (Subtype.ext h ▸ hw)⟩
    rw [this]; exact cl _ s.2.1.compl.1
  · rintro _ ⟨z, -, rfl⟩; exact z.2
  · rw [e]; exact image_mono (s.2.1.connectedComponent_subset s.2.2)
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzP
    have : z ∈ P' ∩ s.1 := ⟨hzP, hz⟩
    rw [hs] at this; exact this

/-- **A compact set of which no component separates two points.** -/
theorem eq_of_comps {F : Set (ℝ × ℝ)} (hF : IsCompact F) {χ : ℝ × ℝ → ZMod 2}
    (hχ : ContinuousOn χ (rect 0 1 0 1 \ F)) {x y : ℝ × ℝ}
    (hx : x ∈ rect 0 1 0 1 \ F) (hy : y ∈ rect 0 1 0 1 \ F)
    (h : ∀ z ∈ F, ∃ P, IsCompact P ∧ IsPreconnected P ∧ P ⊆ rect 0 1 0 1 ∧
      Disjoint (connectedComponentIn F z) P ∧ x ∈ P ∧ y ∈ P) : χ x = χ y := by
  classical
  have h1 : ∀ z : F, ∃ V P : Set (ℝ × ℝ), IsClosed V ∧ IsClosed (F \ V) ∧ V ⊆ F ∧
      z.1 ∈ V ∧ Disjoint V P ∧ IsPreconnected P ∧ P ⊆ rect 0 1 0 1 ∧ x ∈ P ∧ y ∈ P := by
    intro z
    obtain ⟨P, p1, p2, p3, p4, p5, p6⟩ := h z.1 z.2
    obtain ⟨V, v1, v2, v3, v4, v5⟩ := exists_isClopen_avoid hF p1 z.2 p4
    exact ⟨V, P, v1, v2, v3, v4 (mem_connectedComponentIn z.2), v5, p2, p3, p5, p6⟩
  choose V P v1 v2 v3 v4 v5 p2 p3 p5 p6 using h1
  -- finitely many neighbourhoods cover `F`
  obtain ⟨t, ht⟩ : ∃ t : Finset F, F ⊆ ⋃ z ∈ t, V z := by
    obtain ⟨t, ht⟩ := hF.elim_finite_subcover (fun z : F => (F \ V z)ᶜ)
      (fun z => (v2 z).isOpen_compl) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, fun h => h.2 (v4 ⟨z, hz⟩)⟩
    refine ⟨t, fun z hz => ?_⟩
    obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨w, hw, by_contra fun h' => h ⟨hz, h'⟩⟩
  have key : ∀ (t : Finset F) (χ : ℝ × ℝ → ZMod 2),
      ContinuousOn χ (rect 0 1 0 1 \ ⋃ z ∈ t, V z) → χ x = χ y := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro χ hχ
      have hc : IsPreconnected (rect 0 1 0 1) := isPreconnected_Icc.prod isPreconnected_Icc
      exact hc.constant (hχ.mono fun z hz => ⟨hz, by simp⟩) hx.1 hy.1
    | insert w t hw ih =>
      intro χ hχ
      have hR : IsClosed ((⋃ z ∈ t, V z) \ V w) := by
        have : (⋃ z ∈ t, V z) \ V w = (⋃ z ∈ t, V z) ∩ (F \ V w) := by
          ext u
          refine ⟨fun hu => ⟨hu.1, ?_, hu.2⟩, fun hu => ⟨hu.1, hu.2.2⟩⟩
          obtain ⟨z, -, hz⟩ := mem_iUnion₂.1 hu.1
          exact v3 z hz
        rw [this]
        exact (t.finite_toSet.isClosed_biUnion fun z _ => v1 z).inter (v2 w)
      obtain ⟨s, s', h1, h2, h3⟩ := exists_split (v1 w) hR disjoint_sdiff_right (χ := χ)
        (hχ.mono fun u hu => ⟨hu.1, fun h => hu.2 (by
          rw [Finset.set_biUnion_insert] at h
          by_cases hu' : u ∈ V w
          · exact Or.inl hu'
          · exact Or.inr ⟨h.resolve_left hu', hu'⟩)⟩)
      have off : ∀ u, u ∉ F → u ∉ V w ∧ u ∉ (⋃ z ∈ t, V z) \ V w := fun u hu =>
        ⟨fun h => hu (v3 w h), fun h => by
          obtain ⟨z, -, hz⟩ := mem_iUnion₂.1 h.1; exact hu (v3 z hz)⟩
      rw [← h3 x hx.1 (off x hx.2).1 (off x hx.2).2, ← h3 y hy.1 (off y hy.2).1 (off y hy.2).2,
        ih s' (h2.mono fun u hu => ⟨hu.1, fun h => hu.2 h.1⟩)]
      congr 1
      exact (p2 w).constant (h1.mono fun u hu => ⟨p3 w hu, fun h => disjoint_left.1 (v5 w) h hu⟩)
        (p5 w) (p6 w)
  refine key t χ (hχ.mono fun u hu => ⟨hu.1, fun h => hu.2 (ht h)⟩)

/-- **A function on finitely many components.** -/
theorem exists_comp_fun {F : Set X} (hF : IsCompact F) {E : Set X} (hE : E.Finite) (hEF : E ⊆ F)
    {v : X → ZMod 2}
    (hv : ∀ x ∈ E, ∀ y ∈ E, connectedComponentIn F x = connectedComponentIn F y → v x = v y) :
    ∃ g : X → ZMod 2, ContinuousOn g F ∧ ∀ x ∈ E, ∀ y ∈ connectedComponentIn F x, g y = v x := by
  classical
  -- a clopen set for each point of `E`, which avoids the other components
  have h1 : ∀ x : E, ∃ V : Set X, IsClosed V ∧ IsClosed (F \ V) ∧ V ⊆ F ∧
      connectedComponentIn F x.1 ⊆ V ∧ ∀ y ∈ E, connectedComponentIn F y ≠
        connectedComponentIn F x.1 → y ∉ V := by
    intro x
    obtain ⟨V, a1, a2, a3, a4, a5⟩ := exists_isClopen_avoid hF
      (P := {y ∈ E | connectedComponentIn F y ≠ connectedComponentIn F x.1})
      (hE.subset fun _ h => h.1).isCompact (hEF x.2)
      (disjoint_left.2 fun y hy hy' => hy'.2 (connectedComponentIn_eq hy).symm)
    exact ⟨V, a1, a2, a3, a4, fun y hy hne h => disjoint_left.1 a5 h ⟨hy, hne⟩⟩
  choose V a1 a2 a3 a4 a5 using h1
  let W : Set X := ⋃ x : {x : E // v x.1 = 1}, V x.1
  have : Finite E := hE
  have w1 : IsClosed W := isClosed_iUnion_of_finite fun x => a1 _
  have w2 : IsClosed (F \ W) := by
    have : F \ W = F ∩ ⋂ x : {x : E // v x.1 = 1}, F \ V x.1 := by
      ext u; simp only [W, mem_sdiff, mem_iUnion, not_exists, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩, fun h => ⟨h.1, fun i => (h.2 i).2⟩⟩
    rw [this]; exact hF.isClosed.inter (isClosed_iInter fun x => a2 _)
  -- a set open and closed in `F` contains the components that it meets
  have full : ∀ x ∈ E, v x = 0 → Disjoint (connectedComponentIn F x) W := by
    intro x hx hvx
    have h2 : x ∈ F \ W := ⟨hEF hx, fun h => by
      obtain ⟨y, hy⟩ := mem_iUnion.1 h
      by_cases e : connectedComponentIn F x = connectedComponentIn F y.1.1
      · have := hv x hx y.1.1 y.1.2 e
        rw [hvx, y.2] at this; exact absurd this (by decide)
      · exact a5 y.1 x hx e hy⟩
    have h3 := isPreconnected_connectedComponentIn (F := F) (x := x)
    have h4 : connectedComponentIn F x ⊆ F := connectedComponentIn_subset F x
    refine disjoint_left.2 fun y hy hyW => ?_
    obtain ⟨u, -, hu, hu'⟩ := isPreconnected_closed_iff.1 h3 _ _ w2 w1
      (fun u hu => (em (u ∈ W)).symm.imp (fun h => ⟨h4 hu, h⟩) id)
      ⟨x, mem_connectedComponentIn (hEF hx), h2⟩ ⟨y, hy, hyW⟩
    exact hu.2 hu'
  refine ⟨fun x => if x ∈ W then 1 else 0, ?_, fun x hx y hy => ?_⟩
  · have e : F = (F ∩ W) ∪ (F \ W) := (inter_union_sdiff F W).symm
    rw [e]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hF.isClosed.inter w1) w2
    · exact (continuousOn_const (c := (1 : ZMod 2))).congr fun u hu => if_pos hu.2
    · exact (continuousOn_const (c := (0 : ZMod 2))).congr fun u hu => if_neg hu.2
  · rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (v x) with h | h
    · rw [h]; exact if_neg fun h' => disjoint_left.1 (full x hx h) hy h'
    · rw [h]; exact if_pos (mem_iUnion.2 ⟨⟨⟨x, hx⟩, h⟩, a4 ⟨x, hx⟩ hy⟩)

end DetCofPos
