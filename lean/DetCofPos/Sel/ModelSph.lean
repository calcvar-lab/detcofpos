import DetCofPos.Sel.PolyDisc

/-!
# A complex with the triangles of a combinatorial sphere

`isSphCx_of_model`: let `P` be a `PolySphere` whose polygons are triangles, and `j` an injection of
its vertices into the space. If the triangles and the edges of a pure finite complex `S` are the
images by `j` of those of `P`, then `S` is the union of two discs with the same boundary.

This is a part of step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set Metric Geometry

namespace DetCofPos

/-- A `PolySphere` with its vertices sent into another type. -/
def PolySphere.mapV {F E V V' : Type*} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    [DecidableEq V] [DecidableEq V'] (P : PolySphere F E V) (j : V ↪ V') : PolySphere F E V' where
  edges := P.edges
  ends e := (P.ends e).map j
  ends_card e := by rw [Finset.card_map, P.ends_card]
  two_faces := P.two_faces
  two_edges δ x := by
    rintro ⟨e, he, hx⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
    simp only [Finset.mem_map']
    exact P.two_edges δ v ⟨e, he, hv⟩
  edges_nonempty := P.edges_nonempty
  polygon δ z hz h := P.polygon δ z hz fun v => by
    have := h (j v); simp only [Finset.mem_map'] at this; exact this
  connected := P.connected
  link x A h0 h := by
    by_cases hx : ∃ v, j v = x
    · obtain ⟨v, rfl⟩ := hx
      simp only [Finset.mem_map'] at h0 h ⊢
      exact P.link v A h0 h
    · refine Or.inl (Finset.eq_empty_of_forall_notMem fun φ hφ => ?_)
      obtain ⟨e, -, he⟩ := h0 φ hφ
      obtain ⟨v, -, hv⟩ := Finset.mem_map.1 he
      exact hx ⟨v, hv⟩
  bounds z h := P.bounds z fun v => by
    have := h (j v); simp only [Finset.mem_map'] at this; exact this

namespace Alexander

variable {F E V : Type*} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E] [DecidableEq V]
  {T S : SimplicialComplex ℝ (Sp 3)}

theorem isSphCx_of_model (hST : S.faces ⊆ T.faces) (hS : S.faces.Finite)
    (P : PolySphere F E V) (j : V ↪ Sp 3) (tri : F → Finset V)
    (hinc : ∀ f e, e ∈ P.edges f ↔ P.ends e ⊆ tri f)
    (tri_inj : Function.Injective tri) (ends_inj : Function.Injective P.ends)
    (h3 : ∀ t, t ∈ S.faces ∧ t.card = 3 ↔ ∃ f, t = (tri f).map j)
    (h2 : ∀ t, t ∈ S.faces ∧ t.card = 2 ↔ ∃ e, t = (P.ends e).map j)
    (hpure : ∀ s ∈ S.faces, ∃ f, s ⊆ (tri f).map j) (hne : S.faces.Nonempty) : IsSphCx T S := by
  have m3 : ∀ t, t ∈ triSet hS ↔ ∃ f, t = (tri f).map j := fun t => by
    rw [← h3]; simp [triSet]
  have m2 : ∀ t, t ∈ edgeSet hS ↔ ∃ e, t = (P.ends e).map j := fun t => by
    rw [← h2]; simp [edgeSet]
  let a : F ≃ triSet hS := Equiv.ofBijective (fun f => ⟨(tri f).map j, (m3 _).2 ⟨f, rfl⟩⟩)
    ⟨fun f f' h => tri_inj (Finset.map_injective j (congrArg Subtype.val h)), fun t => by
      obtain ⟨f, hf⟩ := (m3 _).1 t.2; exact ⟨f, Subtype.ext hf.symm⟩⟩
  let b : E ≃ edgeSet hS := Equiv.ofBijective (fun f => ⟨(P.ends f).map j, (m2 _).2 ⟨f, rfl⟩⟩)
    ⟨fun f f' h => ends_inj (Finset.map_injective j (congrArg Subtype.val h)), fun t => by
      obtain ⟨f, hf⟩ := (m2 _).1 t.2; exact ⟨f, Subtype.ext hf.symm⟩⟩
  have ha : ∀ t, t.1 = (tri (a.symm t)).map j := fun t =>
    congrArg Subtype.val (a.apply_symm_apply t).symm
  have hb : ∀ t, t.1 = (P.ends (b.symm t)).map j := fun t =>
    congrArg Subtype.val (b.apply_symm_apply t).symm
  refine isSphCx_of_polySphere hST hS (fun s hs => ?_) ((P.mapV j).relabel a.symm b.symm)
    (fun t e => ?_) (funext fun e => (hb e).symm) hne
  · obtain ⟨f, hf⟩ := hpure s hs
    exact ⟨_, (m3 _).2 ⟨f, rfl⟩, hf⟩
  · rw [ha t, hb e, Finset.map_subset_map, ← hinc]
    simp [PolySphere.relabel, PolySphere.mapV]

end Alexander

end DetCofPos
