import DetCofPos.Alexander.PLSphere

/-!
# A complex whose triangles form a `PolySphere` is a triangulated sphere

`S` is a finite complex such that every simplex is in a triangle. If its triangles, its edges and
its vertices form a `PolySphere`, then `S` is the union of two discs with the same boundary:
`isSphCx_of_polySphere`. One disc is a triangle. The other triangles are added one by one, in the
order given by `PolySphere.exists_erase_circuit`.

This is a part of step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set Metric Geometry

namespace DetCofPos

/-- A `PolySphere` with other names for the polygons and the edges. -/
def PolySphere.relabel {F E V F' E' : Type*} [Fintype F] [Fintype E] [DecidableEq F]
    [DecidableEq E] [DecidableEq V] [Fintype F'] [Fintype E'] [DecidableEq F'] [DecidableEq E']
    (P : PolySphere F E V) (a : F' ≃ F) (b : E' ≃ E) : PolySphere F' E' V where
  edges f := (P.edges (a f)).map b.symm.toEmbedding
  ends e := P.ends (b e)
  ends_card e := P.ends_card (b e)
  two_faces e := by
    obtain ⟨φ, ψ, hne, h⟩ := P.two_faces (b e)
    refine ⟨a.symm φ, a.symm ψ, fun h' => hne (a.symm.injective h'), fun δ => ?_⟩
    rw [Finset.mem_map_equiv, Equiv.symm_symm, h, Equiv.eq_symm_apply, Equiv.eq_symm_apply]
  two_edges f x := by
    rintro ⟨e, he, hx⟩
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at he
    rw [Finset.filter_map, Finset.card_map, ← P.two_edges (a f) x ⟨_, he, hx⟩]
    congr 1
    ext e; simp
  edges_nonempty f := (P.edges_nonempty (a f)).map
  polygon f z hz hev := by
    have h1 : ∀ z : Finset E', (z.map b.toEmbedding).map b.symm.toEmbedding = z := fun z => by
      ext e; simp
    rcases P.polygon (a f) (z.map b.toEmbedding) (fun e he => by
      rw [Finset.mem_map_equiv] at he
      have := hz he
      rwa [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply] at this) (fun x => by
      have := hev x
      rw [Finset.filter_map, Finset.card_map]
      exact this) with h | h
    · exact Or.inl (by rwa [Finset.map_eq_empty] at h)
    · exact Or.inr (by rw [← h, h1])
  connected A h := by
    rcases P.connected (A.map a.toEmbedding) (fun e φ hφ ψ h1 h2 => by
      rw [Finset.mem_map_equiv] at hφ ⊢
      refine h (b.symm e) _ hφ _ ?_ ?_ <;>
        rw [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] <;> assumption) with h | h
    · exact Or.inl (by rwa [Finset.map_eq_empty] at h)
    · refine Or.inr (Finset.eq_univ_of_forall fun f => ?_)
      have := Finset.mem_univ (a f)
      rwa [← h, Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
  link x A h0 h := by
    rcases P.link x (A.map a.toEmbedding) (fun φ hφ => by
      rw [Finset.mem_map_equiv] at hφ
      obtain ⟨e, he, hx⟩ := h0 _ hφ
      rw [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply] at he
      exact ⟨_, he, hx⟩) (fun e hx φ hφ ψ h1 h2 => by
      rw [Finset.mem_map_equiv] at hφ ⊢
      refine h (b.symm e) (by rwa [Equiv.apply_symm_apply]) _ hφ _ ?_ ?_ <;>
        rw [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] <;> assumption) with h | h
    · exact Or.inl (by rwa [Finset.map_eq_empty] at h)
    · refine Or.inr fun f ⟨e, he, hx⟩ => ?_
      rw [Finset.mem_map_equiv, Equiv.symm_symm] at he
      have := h (a f) ⟨_, he, hx⟩
      rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this
  bounds z hz := by
    obtain ⟨A, hA⟩ := P.bounds (z.map b.toEmbedding) fun x => by
      have := hz x
      rw [Finset.filter_map, Finset.card_map]
      exact this
    refine ⟨A.map a.symm.toEmbedding, fun e => ?_⟩
    have h1 := hA (b e)
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at h1
    rw [h1]
    constructor
    · rintro ⟨φ, hφ, ψ, hψ, h2, h3⟩
      refine ⟨a.symm φ, ?_, a.symm ψ, ?_, ?_, ?_⟩ <;>
        simpa only [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    · rintro ⟨φ, hφ, ψ, hψ, h2, h3⟩
      simp only [Finset.mem_map_equiv, Equiv.symm_symm] at hφ hψ h2 h3
      exact ⟨_, hφ, _, hψ, h2, h3⟩

namespace Alexander

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {hK : K.faces.Finite}

/-- **The triangles, without the outer polygon, form a disc.** -/
theorem _root_.DetCofPos.PolyCx.nonempty_sqChart (C : PolyCx hK) : Nonempty (SqChart K.space) := by
  classical
  obtain ⟨R, hR, hc⟩ := exists_ctrl hK
  set P := C.polySphere with hP
  have hmem : ∀ t : triSet hK, some t ∈ ({none}ᶜ : Finset (Option (triSet hK))) := fun t => by simp
  have hb : P.Circuit (P.bd {none}ᶜ) := by
    rw [P.bd_compl, P.bd_singleton]
    exact ⟨P.edges_nonempty none, P.evenSet_edges none, P.polygon none⟩
  obtain ⟨n, hn⟩ : ∃ n, ({none}ᶜ : Finset (Option (triSet hK))).card = n + 1 := by
    obtain ⟨e, he⟩ := hb.1
    obtain ⟨φ, hφ, -⟩ := P.mem_bd.1 he
    exact Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨φ, hφ⟩).ne'
  obtain ⟨p, -, hF⟩ := C.filled_curve hR (fun t ht => hc t ((mem_triSet hK).1 ht).1) n _ hn
    (by simp) hb le_rfl
  have e : triSp hK {none}ᶜ = K.space := by
    ext w
    rw [SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨t, -, hw⟩; exact ⟨t.1, ((mem_triSet hK).1 t.2).1, hw⟩
    · rintro ⟨s, hs, hw⟩
      obtain ⟨t, ht, hst⟩ := C.pure s hs
      exact ⟨⟨t, ht⟩, hmem _, hull_mono hst hw⟩
  rw [← e]
  exact hF.nonempty_sqChart (isCompact_triSp hK _)

variable {T S : SimplicialComplex ℝ (Sp 3)}

/-- The faces of `S` contained in `t₀`. -/
def simplexCx (S : SimplicialComplex ℝ E) (t₀ : Finset E) : SimplicialComplex ℝ E where
  faces := {s ∈ S.faces | s ⊆ t₀}
  isRelLowerSet_faces := fun _ hs => ⟨S.nonempty_of_mem_faces hs.1, fun _ hts ht =>
    ⟨S.down_closed hs.1 hts ht, hts.trans hs.2⟩⟩
  indep := fun hs => S.indep hs.1
  inter_subset_convexHull := fun hs ht => S.inter_subset_convexHull hs.1 ht.1

/-- **A complex whose triangles form a `PolySphere` is a triangulated sphere.** -/
theorem isSphCx_of_polySphere (hST : S.faces ⊆ T.faces) (hS : S.faces.Finite)
    (hpure : ∀ s ∈ S.faces, ∃ t ∈ triSet hS, s ⊆ t)
    (P : PolySphere (triSet hS) (edgeSet hS) (Sp 3))
    (hPe : ∀ t e, e ∈ P.edges t ↔ e.1 ⊆ t.1) (hPv : P.ends = fun e => e.1)
    (hne : S.faces.Nonempty) :
    IsSphCx T S := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨t₀, ht₀, -⟩ := hpure s₀ hs₀
  obtain ⟨h₀, c₀⟩ := (mem_triSet hS).1 ht₀
  have card_le : ∀ s ∈ S.faces, s.card ≤ 3 := fun s hs => by
    obtain ⟨t, ht, h⟩ := hpure s hs
    have h1 := Finset.card_le_card h
    rwa [((mem_triSet hS).1 ht).2] at h1
  have hmax : ∀ t ∈ S.faces, t₀ ⊆ t → t = t₀ := fun t ht h =>
    (Finset.eq_of_subset_of_card_le h (by rw [c₀]; exact card_le t ht)).symm
  -- the two triangles of an edge
  have two : ∀ e ∈ S.faces, e.card = 2 → ∃ a ∈ S.faces, ∃ b ∈ S.faces, a ≠ b ∧ a.card = 3 ∧
      b.card = 3 ∧ ∀ t ∈ S.faces, t.card = 3 → (e ⊆ t ↔ t = a ∨ t = b) := by
    intro e he h2
    obtain ⟨φ, ψ, hne, h⟩ := P.two_faces ⟨e, (mem_edgeSet hS).2 ⟨he, h2⟩⟩
    obtain ⟨a1, a2⟩ := (mem_triSet hS).1 φ.2
    obtain ⟨b1, b2⟩ := (mem_triSet hS).1 ψ.2
    refine ⟨φ.1, a1, ψ.1, b1, fun h' => hne (Subtype.ext h'), a2, b2, fun t ht h3 => ?_⟩
    have := h ⟨t, (mem_triSet hS).2 ⟨ht, h3⟩⟩
    rw [hPe] at this
    simpa only [Subtype.ext_iff] using this
  -- the disc of the other triangles
  set D := eraseCx S t₀ hmax with hDdef
  have hD : D.faces.Finite := eraseCx_finite hS
  have mD : ∀ s, s ∈ D.faces ↔ s ∈ S.faces ∧ s ≠ t₀ := fun s => Iff.rfl
  have pureD : ∀ s ∈ D.faces, ∃ t ∈ triSet hD, s ⊆ t := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := (mD s).1 hs
    obtain ⟨t, ht, hst⟩ := hpure s hs1
    obtain ⟨t1, t2⟩ := (mem_triSet hS).1 ht
    by_cases h : t = t₀
    swap
    · exact ⟨t, (mem_triSet hD).2 ⟨⟨t1, h⟩, t2⟩, hst⟩
    subst h
    obtain ⟨x, hx, hxs⟩ : ∃ x ∈ t, x ∉ s := by
      by_contra! hcon
      exact hs2 (Finset.Subset.antisymm hst hcon)
    have h2 : (t.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, t2]
    have hse : s ⊆ t.erase x := fun y hy => Finset.mem_erase.2 ⟨fun e => hxs (e ▸ hy), hst hy⟩
    have he : t.erase x ∈ S.faces :=
      S.down_closed t1 (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega))
    obtain ⟨a, ha, b, hb, hab, a3, b3, h⟩ := two _ he h2
    by_cases hat : a = t
    · exact ⟨b, (mem_triSet hD).2 ⟨⟨hb, fun h' => hab (hat.trans h'.symm)⟩, b3⟩,
        hse.trans ((h b hb b3).2 (Or.inr rfl))⟩
    · exact ⟨a, (mem_triSet hD).2 ⟨⟨ha, hat⟩, a3⟩, hse.trans ((h a ha a3).2 (Or.inl rfl))⟩
  have edgeEq : ∀ e, e ∈ edgeSet hD ↔ e ∈ edgeSet hS := fun e => by
    rw [mem_edgeSet, mem_edgeSet, mD]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun e => by rw [e, c₀] at h; omega⟩, h.2⟩⟩
  have triEq : ∀ t, t ∈ triSet hD ↔ t ∈ triSet hS ∧ t ≠ t₀ := fun t => by
    rw [mem_triSet, mem_triSet, mD]; tauto
  let b : edgeSet hD ≃ edgeSet hS := Equiv.subtypeEquivRight edgeEq
  let a : Option (triSet hD) ≃ triSet hS :=
    { toFun := fun o => o.elim ⟨t₀, ht₀⟩ fun t => ⟨t.1, ((triEq _).1 t.2).1⟩
      invFun := fun t => if h : t.1 = t₀ then none else some ⟨t.1, (triEq _).2 ⟨t.2, h⟩⟩
      left_inv := fun o => by
        rcases o with _ | t
        · simp
        · have := ((triEq _).1 t.2).2
          simp [this]
      right_inv := fun t => by
        by_cases h : t.1 = t₀
        · simp only [dif_pos h, Option.elim]; exact Subtype.ext h.symm
        · simp only [dif_neg h, Option.elim] }
  have me : ∀ (o : Option (triSet hD)) (e : edgeSet hD),
      e ∈ (P.relabel a b).edges o ↔ e.1 ⊆ (a o).1 := fun o e => by
    change e ∈ (P.edges (a o)).map b.symm.toEmbedding ↔ _
    rw [Finset.mem_map_equiv, Equiv.symm_symm, hPe]; rfl
  let C : PolyCx hD :=
    { edges := (P.relabel a b).edges
      mem_some' := fun t e => me (some t) e
      pure := pureD
      P := P.relabel a b
      P_edges := rfl
      P_ends := by
        change (fun e => P.ends (b e)) = _
        rw [hPv]; rfl }
  have dD : IsDiscCx T D (bdryCx D) :=
    isDiscCx_bdryCx (fun s hs => hST ((mD s).1 hs).1) C.nonempty_sqChart
  -- the first triangle
  set F := simplexCx S t₀ with hFdef
  have mF : ∀ s, s ∈ F.faces ↔ s ∈ S.faces ∧ s ⊆ t₀ := fun s => Iff.rfl
  have chartF : Nonempty (SqChart F.space) := by
    have e : F.space = convexHull ℝ (t₀ : Set (Sp 3)) := by
      ext w
      rw [SimplicialComplex.mem_space_iff]
      exact ⟨fun ⟨s, hs, hw⟩ => hull_mono ((mF s).1 hs).2 hw,
        fun hw => ⟨t₀, (mF _).2 ⟨h₀, subset_rfl⟩, hw⟩⟩
    obtain ⟨R, hR, hc⟩ := exists_ctrl hS
    obtain ⟨x, y, z, hxy, hxz, hyz, ht⟩ := Finset.card_eq_three.1 c₀
    rw [e, ht]
    exact (filled_triangle hR hxy hxz hyz (ht ▸ h₀) (ht ▸ hc _ h₀)).nonempty_sqChart
      ((Finset.finite_toSet _).isCompact_convexHull ℝ)
  have dF : IsDiscCx T F (bdryCx F) := isDiscCx_bdryCx (fun s hs => hST ((mF s).1 hs).1) chartF
  -- an edge is in the boundary of each disc if and only if it is an edge of the first triangle
  have oneF : ∀ e ∈ S.faces, e.card = 2 → e ⊆ t₀ →
      {t ∈ F.faces | t.card = 3 ∧ e ⊆ t}.ncard = 1 := by
    intro e he h2 h
    rw [ncard_eq_one]
    refine ⟨t₀, Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2
      ⟨(mF _).2 ⟨h₀, subset_rfl⟩, c₀, h⟩)⟩
    exact Finset.eq_of_subset_of_card_le ((mF t).1 ht.1).2 (by rw [c₀, ht.2.1])
  have oneD : ∀ e ∈ S.faces, e.card = 2 →
      ({t ∈ D.faces | t.card = 3 ∧ e ⊆ t}.ncard = 1 ↔ e ⊆ t₀) := by
    intro e he h2
    obtain ⟨a, ha, b, hb, hab, a3, b3, h⟩ := two e he h2
    constructor
    · intro h1
      by_contra hcon
      have ha0 : a ≠ t₀ := fun h' => hcon (h' ▸ (h a ha a3).2 (Or.inl rfl))
      have hb0 : b ≠ t₀ := fun h' => hcon (h' ▸ (h b hb b3).2 (Or.inr rfl))
      obtain ⟨u, hu⟩ := ncard_eq_one.1 h1
      have ma : a ∈ ({u} : Set _) := hu ▸ ⟨⟨ha, ha0⟩, a3, (h a ha a3).2 (Or.inl rfl)⟩
      have mb : b ∈ ({u} : Set _) := hu ▸ ⟨⟨hb, hb0⟩, b3, (h b hb b3).2 (Or.inr rfl)⟩
      exact hab ((mem_singleton_iff.1 ma).trans (mem_singleton_iff.1 mb).symm)
    · intro h1
      rw [ncard_eq_one]
      rcases (h t₀ h₀ c₀).1 h1 with h0 | h0
      · refine ⟨b, Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2
          ⟨⟨hb, fun h' => hab (h0.symm.trans h'.symm)⟩, b3, (h b hb b3).2 (Or.inr rfl)⟩)⟩
        exact ((h t ht.1.1 ht.2.1).1 ht.2.2).resolve_left fun h' => ht.1.2 (h'.trans h0.symm)
      · refine ⟨a, Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2
          ⟨⟨ha, fun h' => hab (h'.trans h0)⟩, a3, (h a ha a3).2 (Or.inl rfl)⟩)⟩
        exact ((h t ht.1.1 ht.2.1).1 ht.2.2).resolve_right fun h' => ht.1.2 (h'.trans h0.symm)
  have same : bdryCx F = bdryCx D := SimplicialComplex.ext (by
    ext s
    constructor
    · rintro ⟨hs, e, he, h2, hse, -⟩
      obtain ⟨he1, he2⟩ := (mF e).1 he
      have hsD : s ≠ t₀ := fun h => by
        have := Finset.card_le_card hse
        rw [h, c₀, h2] at this; omega
      exact ⟨⟨((mF s).1 hs).1, hsD⟩, e, ((mem_edgeSet hD).1 ((edgeEq e).2
        ((mem_edgeSet hS).2 ⟨he1, h2⟩))).1, h2, hse, (oneD e he1 h2).2 he2⟩
    · rintro ⟨hs, e, he, h2, hse, h1⟩
      have he1 := ((mD e).1 he).1
      have he2 := (oneD e he1 h2).1 h1
      exact ⟨⟨hs.1, hse.trans he2⟩, e, ⟨he1, he2⟩, h2, hse, oneF e he1 h2 he2⟩)
  rw [← same] at dD
  refine ⟨hST, F, D, bdryCx F, dF, dD, fun s hs hs' => ?_, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (mF s).1 hs
    obtain ⟨x, hx, hxs⟩ : ∃ x ∈ t₀, x ∉ s := by
      by_contra! hcon
      exact hs'.2 (Finset.Subset.antisymm h2 hcon)
    have k2 : (t₀.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, c₀]
    have k1 : t₀.erase x ∈ S.faces :=
      S.down_closed h₀ (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega))
    exact ⟨hs, _, ⟨k1, Finset.erase_subset _ _⟩, k2,
      fun y hy => Finset.mem_erase.2 ⟨fun e => hxs (e ▸ hy), h2 hy⟩,
      oneF _ k1 k2 (Finset.erase_subset _ _)⟩
  · by_cases h : s = t₀
    · exact Or.inl ⟨hs, h ▸ subset_rfl⟩
    · exact Or.inr ⟨hs, h⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

end Alexander

end DetCofPos
