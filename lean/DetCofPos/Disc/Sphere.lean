import DetCofPos.Disc.Shell

/-!
# Triangulated discs are constructible

`K` is a finite simplicial complex whose space is a disc. Its triangles and an outer polygon, whose
edges are the edges that belong to one triangle only, form a `PolySphere`. The order of
`PolySphere.exists_ordered_of_circuit`, applied to all the polygons except the outer one, adds the
triangles one after the other along a chain of edges.

* `SqChart.polySphere`: the sphere.
* `constructible_edges`: a connected set of edges is constructible.
* `SqChart.constructible`: the complex `K` is constructible.
* `discStatement`: every triangulated disc is constructible. This proves `DiscStatement`, which the
  notes quote from Benedetti. The proof here does not follow a published text.

No cited result is used.
-/

open Geometry

namespace DetCofPos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)

/-- The edges of a polygon: the three edges of a triangle, or, for the outer polygon `none`, the
edges that belong to one triangle only. -/
noncomputable def polyEdges : Option (triSet hK) → Finset (edgeSet hK)
  | none => Finset.univ.filter fun e => (trisOf hK e.1).card = 1
  | some t => Finset.univ.filter fun e => e.1 ⊆ t.1

theorem mem_polyEdges_none {e : edgeSet hK} :
    e ∈ polyEdges hK none ↔ (trisOf hK e.1).card = 1 := by simp [polyEdges]

theorem mem_polyEdges_some {t : triSet hK} {e : edgeSet hK} :
    e ∈ polyEdges hK (some t) ↔ e.1 ⊆ t.1 := by simp [polyEdges]

namespace SqChart

variable (C : SqChart K.space)

include C

theorem two_polygons (e : edgeSet hK) :
    ∃ φ ψ, φ ≠ ψ ∧ ∀ δ, e ∈ polyEdges hK δ ↔ δ = φ ∨ δ = ψ := by
  rcases C.card_trisOf hK e.2 with h | h
  · obtain ⟨t, ht⟩ := Finset.card_eq_one.1 h
    have h2 := (mem_trisOf hK).1 (ht ▸ Finset.mem_singleton_self t : t ∈ trisOf hK e.1)
    refine ⟨none, some ⟨t, h2.1⟩, by simp, ?_⟩
    rintro (_ | δ)
    · simp [mem_polyEdges_none, h]
    · rw [mem_polyEdges_some]
      constructor
      · intro h3
        have h4 : δ.1 ∈ trisOf hK e.1 := (mem_trisOf hK).2 ⟨δ.2, h3⟩
        rw [ht, Finset.mem_singleton] at h4
        exact Or.inr (congrArg some (Subtype.ext h4))
      · rintro (h3 | h3)
        · exact absurd h3 (by simp)
        · rw [Option.some.inj h3]; exact h2.2
  · obtain ⟨t, t', hne, ht⟩ := Finset.card_eq_two.1 h
    have h1 := (mem_trisOf hK).1 (ht ▸ Finset.mem_insert_self t {t'} : t ∈ trisOf hK e.1)
    have h2 := (mem_trisOf hK).1
      (ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t') : t' ∈ trisOf hK e.1)
    refine ⟨some ⟨t, h1.1⟩, some ⟨t', h2.1⟩,
      fun h3 => hne (congrArg Subtype.val (Option.some.inj h3)), ?_⟩
    rintro (_ | δ)
    · simp [mem_polyEdges_none, h]
    · rw [mem_polyEdges_some]
      constructor
      · intro h3
        have h4 : δ.1 ∈ trisOf hK e.1 := (mem_trisOf hK).2 ⟨δ.2, h3⟩
        rw [ht, Finset.mem_insert, Finset.mem_singleton] at h4
        exact h4.imp (fun h => congrArg some (Subtype.ext h))
          fun h => congrArg some (Subtype.ext h)
      · rintro (h3 | h3)
        · rw [Option.some.inj h3]; exact h1.2
        · rw [Option.some.inj h3]; exact h2.2

theorem two_edges_at (δ : Option (triSet hK)) (x : E) (hx : ∃ e ∈ polyEdges hK δ, x ∈ e.1) :
    {e ∈ polyEdges hK δ | x ∈ e.1}.card = 2 := by
  rcases δ with _ | t
  · have h1 := C.card_boundary_at hK (x := x) (by
      obtain ⟨e, he, hxe⟩ := hx
      exact ⟨e.1, e.2, hxe, (mem_polyEdges_none hK).1 he⟩)
    rw [← card_filter_coe] at h1
    rw [← h1]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_polyEdges_none, Finset.mem_univ, true_and]
    exact and_comm
  · obtain ⟨e, he, hxe⟩ := hx
    have h1 := card_edges_at hK t.2 ((mem_polyEdges_some hK).1 he hxe)
    rw [← card_filter_coe] at h1
    rw [← h1]
    congr 1
    ext e
    simp only [Finset.mem_filter, mem_polyEdges_some, Finset.mem_univ, true_and]
    exact and_comm

theorem polyEdges_nonempty (δ : Option (triSet hK)) : (polyEdges hK δ).Nonempty := by
  rcases δ with _ | t
  · obtain ⟨a, b, hab, h, h1⟩ := C.exists_boundary hK
    have he : ({a, b} : Finset E) ∈ edgeSet hK := (mem_edgeSet hK).2 ⟨h, Finset.card_pair hab⟩
    refine ⟨⟨{a, b}, he⟩, (mem_polyEdges_none hK).2 ?_⟩
    rcases C.card_trisOf hK he with h2 | h2
    · exact h2
    · exfalso
      obtain ⟨t, t', hne, ht⟩ := Finset.card_eq_two.1 h2
      have m1 := (mem_trisOf hK).1 (ht ▸ Finset.mem_insert_self t {t'} : t ∈ trisOf hK {a, b})
      have m2 := (mem_trisOf hK).1
        (ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t') : t' ∈ trisOf hK {a, b})
      obtain ⟨f1, k1⟩ := (mem_triSet hK).1 m1.1
      obtain ⟨f2, k2⟩ := (mem_triSet hK).1 m2.1
      obtain ⟨c, hac, hbc, rfl⟩ := exists_third hab k1 m1.2
      obtain ⟨c', hac', hbc', rfl⟩ := exists_third hab k2 m2.2
      exact hne (by rw [h1 c c' hac hbc hac' hbc' f1 f2])
  · obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces ((mem_triSet hK).1 t.2).1
    have h1 := card_edges_at hK t.2 hx
    obtain ⟨e, he⟩ := Finset.card_pos.1
      (by omega : 0 < {e ∈ edgeSet hK | x ∈ e ∧ e ⊆ t.1}.card)
    rw [Finset.mem_filter] at he
    exact ⟨⟨e, he.1⟩, (mem_polyEdges_some hK).2 he.2.2⟩

theorem poly_connected (A : Finset (Option (triSet hK)))
    (hA : ∀ e, ∀ φ ∈ A, ∀ ψ, e ∈ polyEdges hK φ → e ∈ polyEdges hK ψ → ψ ∈ A) :
    A = ∅ ∨ A = Finset.univ := by
  rcases A.eq_empty_or_nonempty with h | ⟨φ, hφ⟩
  · exact Or.inl h
  refine Or.inr (Finset.eq_univ_iff_forall.2 ?_)
  -- a boundary edge and its triangle
  obtain ⟨e₀, he₀⟩ := C.polyEdges_nonempty hK none
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 ((mem_polyEdges_none hK).1 he₀)
  have h1 := (mem_trisOf hK).1 (ht ▸ Finset.mem_singleton_self t : t ∈ trisOf hK e₀.1)
  have he₁ : e₀ ∈ polyEdges hK (some ⟨t, h1.1⟩) := (mem_polyEdges_some hK).2 h1.2
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : triSet hK, some t₀ ∈ A := by
    rcases φ with _ | φ
    · exact ⟨_, hA e₀ none hφ _ he₀ he₁⟩
    · exact ⟨φ, hφ⟩
  have h2 : ∀ t₁ : triSet hK, some t₁ ∈ A := by
    intro t₁
    obtain ⟨h, h3⟩ := C.tri_connected hK (A := {t | ∃ h : t ∈ triSet hK, some ⟨t, h⟩ ∈ A}) (by
      rintro e he t ht t' ht' h3 h4 ⟨_, h5⟩
      exact ⟨ht', hA ⟨e, he⟩ _ h5 _ ((mem_polyEdges_some hK).2 h3)
        ((mem_polyEdges_some hK).2 h4)⟩) t₀.2 ⟨t₀.2, ht₀⟩ t₁.2
    exact h3
  rintro (_ | t₁)
  · exact hA e₀ _ (h2 ⟨t, h1.1⟩) none he₁ he₀
  · exact h2 t₁

theorem poly_link (x : E) (A : Finset (Option (triSet hK)))
    (h0 : ∀ φ ∈ A, ∃ e ∈ polyEdges hK φ, x ∈ e.1)
    (hA : ∀ e : edgeSet hK, x ∈ e.1 → ∀ φ ∈ A, ∀ ψ, e ∈ polyEdges hK φ → e ∈ polyEdges hK ψ →
      ψ ∈ A) : A = ∅ ∨ ∀ φ, (∃ e ∈ polyEdges hK φ, x ∈ e.1) → φ ∈ A := by
  rcases A.eq_empty_or_nonempty with h | ⟨φ, hφ⟩
  · exact Or.inl h
  refine Or.inr ?_
  -- the triangle of a boundary edge at `x`
  have hb : ∀ e ∈ polyEdges hK none, x ∈ e.1 →
      ∃ t : triSet hK, x ∈ t.1 ∧ e ∈ polyEdges hK (some t) := by
    intro e he hxe
    obtain ⟨t, ht⟩ := Finset.card_eq_one.1 ((mem_polyEdges_none hK).1 he)
    have h1 := (mem_trisOf hK).1 (ht ▸ Finset.mem_singleton_self t : t ∈ trisOf hK e.1)
    exact ⟨⟨t, h1.1⟩, h1.2 hxe, (mem_polyEdges_some hK).2 h1.2⟩
  obtain ⟨t₀, hxt₀, ht₀⟩ : ∃ t₀ : triSet hK, x ∈ t₀.1 ∧ some t₀ ∈ A := by
    obtain ⟨e, he, hxe⟩ := h0 φ hφ
    rcases φ with _ | φ
    · obtain ⟨t, hxt, h1⟩ := hb e he hxe
      exact ⟨t, hxt, hA e hxe _ hφ _ he h1⟩
    · exact ⟨φ, (mem_polyEdges_some hK).1 he hxe, hφ⟩
  have h2 : ∀ t₁ : triSet hK, x ∈ t₁.1 → some t₁ ∈ A := by
    intro t₁ hx₁
    obtain ⟨h, h3⟩ := C.tri_link hK (x := x)
      (A := {t | ∃ h : t ∈ triSet hK, some ⟨t, h⟩ ∈ A}) (by
        rintro e he hxe t ht t' ht' h3 h4 ⟨_, h5⟩
        exact ⟨ht', hA ⟨e, he⟩ hxe _ h5 _ ((mem_polyEdges_some hK).2 h3)
          ((mem_polyEdges_some hK).2 h4)⟩) t₀.2 hxt₀ ⟨t₀.2, ht₀⟩ t₁.2 hx₁
    exact h3
  rintro (_ | t₁) ⟨e, he, hxe⟩
  · obtain ⟨t, hxt, h1⟩ := hb e he hxe
    exact hA e hxe _ (h2 t hxt) none h1 he
  · exact h2 t₁ ((mem_polyEdges_some hK).1 he hxe)

theorem bounds_tri (z : Finset (edgeSet hK)) (hz : ∀ x : E, Even {e ∈ z | x ∈ e.1}.card) :
    ∃ A : Finset (Finset E), A ⊆ triSet hK ∧
      ∀ e : edgeSet hK, e ∈ z ↔ Odd {t ∈ A | e.1 ⊆ t}.card := by
  set z' : Finset (Finset E) := z.map (Function.Embedding.subtype _) with hz'
  have mz' : ∀ e (h : e ∈ edgeSet hK), e ∈ z' ↔ ⟨e, h⟩ ∈ z := by
    intro e h; simp [hz', h]
  obtain ⟨A, hA, h1⟩ := C.exists_bounding hK (z := z') (by
      intro e he
      obtain ⟨e', -, rfl⟩ := Finset.mem_map.1 he
      exact (mem_edgeSet hK).1 e'.2) (by
      intro x
      have h2 : {e ∈ z' | x ∈ e} =
          ({e ∈ z | x ∈ e.1}).map (Function.Embedding.subtype _) := by
        rw [hz', Finset.filter_map]; rfl
      rw [h2, Finset.card_map]; exact hz x)
  exact ⟨A, fun t ht => (mem_triSet hK).2 (hA t ht), fun e => by
    have := (mem_edgeSet hK).1 e.2
    rw [← h1 e.1 this.1 this.2, mz' e.1 e.2]⟩

theorem poly_bounds (z : Finset (edgeSet hK)) (hz : ∀ x : E, Even {e ∈ z | x ∈ e.1}.card) :
    ∃ A : Finset (Option (triSet hK)), ∀ e, e ∈ z ↔
      ∃ φ ∈ A, ∃ ψ ∉ A, e ∈ polyEdges hK φ ∧ e ∈ polyEdges hK ψ := by
  classical
  obtain ⟨A, hA, h1⟩ := C.bounds_tri hK z hz
  set A' : Finset (Option (triSet hK)) :=
    Finset.univ.filter fun φ => ∃ t, φ = some t ∧ t.1 ∈ A with hA'
  have mA : ∀ t, some t ∈ A' ↔ t.1 ∈ A := fun t => by
    simp only [hA', Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq,
      exists_eq_left']
  have m0 : none ∉ A' := by simp [hA']
  refine ⟨A', fun e => ?_⟩
  rw [h1 e]
  constructor
  · intro hodd
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hodd.pos
    rw [Finset.mem_filter] at ht
    refine ⟨some ⟨t, hA ht.1⟩, (mA _).2 ht.1, ?_⟩
    rcases C.card_trisOf hK e.2 with h | h
    · exact ⟨none, m0, (mem_polyEdges_some hK).2 ht.2, (mem_polyEdges_none hK).2 h⟩
    · obtain ⟨t', ht', hne⟩ := Finset.exists_mem_ne (by omega : 1 < (trisOf hK e.1).card) t
      have h2 := (mem_trisOf hK).1 ht'
      refine ⟨some ⟨t', h2.1⟩, fun h3 => ?_, (mem_polyEdges_some hK).2 ht.2,
        (mem_polyEdges_some hK).2 h2.2⟩
      have h4 := (mA _).1 h3
      have h5 : {t ∈ A | e.1 ⊆ t} = trisOf hK e.1 := by
        refine Finset.eq_of_subset_of_card_le (fun s hs => ?_) ?_
        · rw [Finset.mem_filter] at hs; exact (mem_trisOf hK).2 ⟨hA hs.1, hs.2⟩
        · rw [h]
          exact Finset.one_lt_card.2 ⟨t, Finset.mem_filter.2 ht, t',
            Finset.mem_filter.2 ⟨h4, h2.2⟩, hne.symm⟩
      rw [h5, h] at hodd
      exact absurd hodd (by decide)
  · rintro ⟨φ, hφ, ψ, hψ, h2, h3⟩
    rcases φ with _ | t
    · exact absurd hφ m0
    have h4 := (mA _).1 hφ
    have h5 : {t ∈ A | e.1 ⊆ t} = {t.1} := by
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨h4, (mem_polyEdges_some hK).1 h2⟩, fun s hs => ?_⟩
      rw [Finset.mem_filter] at hs
      by_contra hne
      have h6 : e ∈ polyEdges hK (some ⟨s, hA hs.1⟩) := (mem_polyEdges_some hK).2 hs.2
      have n1 : ψ ≠ some t := fun h => hψ (h ▸ hφ)
      have n2 : ψ ≠ some ⟨s, hA hs.1⟩ := fun h => hψ (h ▸ (mA _).2 hs.1)
      have n3 : (some ⟨s, hA hs.1⟩ : Option (triSet hK)) ≠ some t := fun h =>
        hne (congrArg Subtype.val (Option.some.inj h))
      obtain ⟨φ₀, ψ₀, -, h7⟩ := C.two_polygons hK e
      rcases (h7 _).1 h2 with a1 | a1 <;> rcases (h7 _).1 h3 with a2 | a2 <;>
        rcases (h7 _).1 h6 with a3 | a3
      · exact n1 (a2.trans a1.symm)
      · exact n1 (a2.trans a1.symm)
      · exact n3 (a3.trans a1.symm)
      · exact n2 (a2.trans a3.symm)
      · exact n2 (a2.trans a3.symm)
      · exact n3 (a3.trans a1.symm)
      · exact n1 (a2.trans a1.symm)
      · exact n1 (a2.trans a1.symm)
    rw [h5, Finset.card_singleton]
    exact odd_one

theorem poly_polygon (δ : Option (triSet hK)) (z : Finset (edgeSet hK)) (hz : z ⊆ polyEdges hK δ)
    (heven : ∀ x : E, Even {e ∈ z | x ∈ e.1}.card) : z = ∅ ∨ z = polyEdges hK δ := by
  rcases δ with _ | t
  · obtain ⟨A, hA, h1⟩ := C.bounds_tri hK z heven
    have hcl : ∀ e ∈ edgeSet hK, ∀ t ∈ triSet hK, ∀ t' ∈ triSet hK, e ⊆ t → e ⊆ t' →
        t ∈ (A : Set (Finset E)) → t' ∈ (A : Set (Finset E)) := by
      intro e he t ht t' ht' h2 h3 htA
      by_contra ht'A
      have hne : t ≠ t' := fun h => ht'A (h ▸ htA)
      have m1 := (mem_trisOf hK).2 ⟨ht, h2⟩
      have m2 := (mem_trisOf hK).2 ⟨ht', h3⟩
      have h4 : 1 < (trisOf hK e).card := Finset.one_lt_card.2 ⟨t, m1, t', m2, hne⟩
      have h5 : (⟨e, he⟩ : edgeSet hK) ∉ z := fun h => by
        have h6 : (trisOf hK e).card = 1 := (mem_polyEdges_none hK).1 (hz h)
        omega
      refine h5 ((h1 _).2 ?_)
      have h7 : {t, t'} = trisOf hK e := Finset.eq_of_subset_of_card_le (pair_subset m1 m2) (by
        rw [Finset.card_pair hne]; rcases C.card_trisOf hK he with h | h <;> omega)
      have h6 : {s ∈ A | e ⊆ s} = {t} := by
        refine Finset.eq_singleton_iff_unique_mem.2
          ⟨Finset.mem_filter.2 ⟨htA, h2⟩, fun s hs => ?_⟩
        rw [Finset.mem_filter] at hs
        have h8 : s ∈ ({t, t'} : Finset (Finset E)) := by
          rw [h7]; exact (mem_trisOf hK).2 ⟨hA hs.1, hs.2⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at h8
        exact h8.resolve_right fun h => ht'A (h ▸ hs.1)
      change Odd {s ∈ A | e ⊆ s}.card
      rw [h6, Finset.card_singleton]
      exact odd_one
    rcases A.eq_empty_or_nonempty with h2 | ⟨t₀, ht₀⟩
    · refine Or.inl (Finset.eq_empty_of_forall_notMem fun e he => ?_)
      have h3 := (h1 e).1 he
      rw [h2, Finset.filter_empty, Finset.card_empty] at h3
      exact absurd h3 (by decide)
    · refine Or.inr ?_
      have h3 : A = triSet hK := subset_antisymm hA fun t₁ ht₁ =>
        C.tri_connected hK hcl (hA ht₀) ht₀ ht₁
      ext e
      rw [h1 e, h3, mem_polyEdges_none]
      change Odd (trisOf hK e.1).card ↔ _
      rcases C.card_trisOf hK e.2 with h | h <;> rw [h] <;> decide
  · rcases z.eq_empty_or_nonempty with h | ⟨e, he⟩
    · exact Or.inl h
    refine Or.inr (subset_antisymm hz fun g hg => ?_)
    obtain ⟨x, hxe, hxg⟩ := exists_common ((mem_polyEdges_some hK).1 (hz he))
      ((mem_polyEdges_some hK).1 hg) ((mem_triSet hK).1 t.2).2 ((mem_edgeSet hK).1 e.2).2
      ((mem_edgeSet hK).1 g.2).2
    have h1 := C.two_edges_at hK (some t) x ⟨g, hg, hxg⟩
    have h2 : {e ∈ z | x ∈ e.1} ⊆ {e ∈ polyEdges hK (some t) | x ∈ e.1} :=
      Finset.filter_subset_filter _ hz
    have h3 : 0 < {e ∈ z | x ∈ e.1}.card := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hxe⟩⟩
    have h4 : 2 ≤ {e ∈ z | x ∈ e.1}.card := by
      obtain ⟨k, hk⟩ := heven x; omega
    have h5 := Finset.eq_of_subset_of_card_le h2 (by omega)
    have h6 : g ∈ {e ∈ z | x ∈ e.1} := by
      rw [h5]; exact Finset.mem_filter.2 ⟨hg, hxg⟩
    exact (Finset.mem_filter.1 h6).1

/-- **The sphere made of a triangulated disc and an outer polygon.** -/
noncomputable def polySphere : PolySphere (Option (triSet hK)) (edgeSet hK) E where
  edges := polyEdges hK
  ends e := e.1
  ends_card e := ((mem_edgeSet hK).1 e.2).2
  two_faces := C.two_polygons hK
  two_edges := C.two_edges_at hK
  edges_nonempty := C.polyEdges_nonempty hK
  polygon := C.poly_polygon hK
  connected := C.poly_connected hK
  link := C.poly_link hK
  bounds := C.poly_bounds hK

end SqChart

/-! ### Constructibility -/

/-- A nonempty connected set of edges is constructible. -/
theorem constructible_edges {V ι : Type*} {p : Finset ι}
    {ends : ι → Finset V} (hinj : Function.Injective ends) (h2 : ∀ e, (ends e).card = 2)
    (hne : p.Nonempty)
    (hconn : ∀ q ⊆ p, q.Nonempty → q ≠ p →
      ∃ e ∈ q, ∃ g ∈ p, g ∉ q ∧ ∃ x, x ∈ ends e ∧ x ∈ ends g) :
    Constructible 2 {s : Finset V | s.Nonempty ∧ ∃ e ∈ p, s ⊆ ends e} := by
  classical
  have single : ∀ g, Constructible 2 {s : Finset V | s.Nonempty ∧ ∃ e ∈ ({g} : Finset ι),
      s ⊆ ends e} := by
    intro g
    have h := Constructible.simplex (ends g)
    rw [h2 g] at h
    convert h using 1
    ext s
    simp only [Finset.mem_singleton, exists_eq_left, Set.mem_ofPred_eq]
    exact and_comm
  have key : ∀ n, ∀ q ⊆ p, q.Nonempty → (p \ q).card = n →
      Constructible 2 {s : Finset V | s.Nonempty ∧ ∃ e ∈ q, s ⊆ ends e} →
      Constructible 2 {s : Finset V | s.Nonempty ∧ ∃ e ∈ p, s ⊆ ends e} := by
    intro n
    induction n with
    | zero =>
      intro q hq _ hn h
      rwa [subset_antisymm hq (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))]
        at h
    | succ n ih =>
      intro q hq hqne hn h
      obtain ⟨e, he, g, hg, hgq, x, hxe, hxg⟩ := hconn q hq hqne (by
        rintro rfl; rw [Finset.sdiff_self, Finset.card_empty] at hn; omega)
      refine ih (insert g q) (Finset.insert_subset hg hq) (Finset.insert_nonempty _ _) ?_ ?_
      · rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hg, hgq⟩), hn]
        rfl
      · have h3 : {s : Finset V | s.Nonempty ∧ ∃ e ∈ insert g q, s ⊆ ends e} =
            {s : Finset V | s.Nonempty ∧ ∃ e ∈ ({g} : Finset ι), s ⊆ ends e} ∪
              {s : Finset V | s.Nonempty ∧ ∃ e ∈ q, s ⊆ ends e} := by
          ext s
          simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h4, e', rfl | h5, h6⟩
            · exact Or.inl ⟨h4, e', rfl, h6⟩
            · exact Or.inr ⟨h4, e', h5, h6⟩
          · rintro (⟨h4, e', h5, h6⟩ | ⟨h4, e', h5, h6⟩)
            · exact ⟨h4, e', Or.inl h5, h6⟩
            · exact ⟨h4, e', Or.inr h5, h6⟩
        rw [h3]
        refine Constructible.union (single g) h (Tri.constructible_one ?_ ?_ ?_)
        · refine ((ends g).powerset.finite_toSet).subset ?_
          rintro s ⟨⟨-, e', h5, h6⟩, -⟩
          rw [Finset.mem_singleton] at h5
          rw [Finset.mem_coe, Finset.mem_powerset, ← h5]; exact h6
        · exact ⟨{x}, ⟨Finset.singleton_nonempty x, g, Finset.mem_singleton_self g,
            Finset.singleton_subset_iff.2 hxg⟩, Finset.singleton_nonempty x, e, he,
            Finset.singleton_subset_iff.2 hxe⟩
        · rintro s ⟨⟨h4, e', h5, h6⟩, -, e'', h7, h8⟩
          rw [Finset.mem_singleton] at h5
          subst h5
          have h9 : s.card ≠ 2 := fun h9 => by
            have a1 := Finset.eq_of_subset_of_card_le h6 (by rw [h2, h9])
            have a2 := Finset.eq_of_subset_of_card_le h8 (by rw [h2, h9])
            exact hgq (hinj (a1.symm.trans a2) ▸ h7)
          have h10 := Finset.card_le_card h6
          rw [h2] at h10
          have h11 := h4.card_pos
          omega
  obtain ⟨e₀, he₀⟩ := hne
  exact key _ {e₀} (Finset.singleton_subset_iff.2 he₀) (Finset.singleton_nonempty _) rfl
    (single e₀)

namespace SqChart

variable (C : SqChart K.space)

include C

/-- The triangles of an ordered list form a constructible complex. -/
theorem constructible_list (l : List (Option (triSet hK))) (hl : (C.polySphere hK).Ordered l)
    (h0 : none ∉ l) (hne : l ≠ []) :
    Constructible 3 {s : Finset E | s.Nonempty ∧ ∃ t : triSet hK, some t ∈ l ∧ s ⊆ t.1} := by
  induction l with
  | nil => exact absurd rfl hne
  | cons δ l ih =>
    rcases δ with _ | t
    · exact absurd List.mem_cons_self h0
    have h0' : none ∉ l := fun h => h0 (List.mem_cons_of_mem _ h)
    obtain ⟨hl', htl, hatt⟩ := hl
    have hT := Constructible.simplex t.1
    rw [((mem_triSet hK).1 t.2).2] at hT
    have hsplit : {s : Finset E | s.Nonempty ∧ ∃ t' : triSet hK, some t' ∈ some t :: l ∧
        s ⊆ t'.1} = {s | s ⊆ t.1 ∧ s.Nonempty} ∪
          {s : Finset E | s.Nonempty ∧ ∃ t : triSet hK, some t ∈ l ∧ s ⊆ t.1} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_union, List.mem_cons, Option.some.injEq]
      constructor
      · rintro ⟨h1, t', rfl | h2, h3⟩
        · exact Or.inl ⟨h3, h1⟩
        · exact Or.inr ⟨h1, t', h2, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, t', h2, h3⟩)
        · exact ⟨h2, t, Or.inl rfl, h1⟩
        · exact ⟨h1, t', Or.inr h2, h3⟩
    rw [hsplit]
    rcases eq_or_ne l [] with rfl | hl0
    · convert hT using 1
      ext s; simp
    obtain ⟨⟨⟨e₀, he₀, φ₀, hφ₀, he₀'⟩, hvert⟩, hconn⟩ := hatt hl0
    refine Constructible.union hT (ih hl' h0' hl0) ?_
    have hI : {s : Finset E | s ⊆ t.1 ∧ s.Nonempty} ∩
        {s : Finset E | s.Nonempty ∧ ∃ t : triSet hK, some t ∈ l ∧ s ⊆ t.1} =
        {s : Finset E | s.Nonempty ∧ ∃ e ∈ (C.polySphere hK).contact l.toFinset (some t),
          s ⊆ e.1} := by
      ext s
      constructor
      · rintro ⟨⟨h1, h2⟩, -, t', h3, h4⟩
        refine ⟨h2, ?_⟩
        have hne' : t.1 ≠ t'.1 := fun h => htl (Subtype.ext h ▸ h3)
        have k1 := ((mem_triSet hK).1 t.2)
        have k2 := ((mem_triSet hK).1 t'.2)
        have h5 : s.card ≠ 3 := fun h5 => hne'
          ((Finset.eq_of_subset_of_card_le h1 (by rw [k1.2, h5])).symm.trans
            (Finset.eq_of_subset_of_card_le h4 (by rw [k2.2, h5])))
        have h6 := Finset.card_le_card h1
        rw [k1.2] at h6
        have h7 := h2.card_pos
        by_cases h8 : s.card = 2
        · have h9 : s ∈ edgeSet hK := (mem_edgeSet hK).2 ⟨K.down_closed k1.1 h1 h2, h8⟩
          exact ⟨⟨s, h9⟩, (PolySphere.mem_contact _).2 ⟨(mem_polyEdges_some hK).2 h1, some t',
            List.mem_toFinset.2 h3, (mem_polyEdges_some hK).2 h4⟩, subset_rfl⟩
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (by omega : s.card = 1)
          have hxt : x ∈ t.1 := Finset.singleton_subset_iff.1 h1
          have hxt' : x ∈ t'.1 := Finset.singleton_subset_iff.1 h4
          have edge_at : ∀ t : triSet hK, x ∈ t.1 → ∃ e ∈ polyEdges hK (some t), x ∈ e.1 := by
            intro t hxt
            have h1 := card_edges_at hK t.2 hxt
            obtain ⟨e, he⟩ := Finset.card_pos.1
              (by omega : 0 < {e ∈ edgeSet hK | x ∈ e ∧ e ⊆ t.1}.card)
            rw [Finset.mem_filter] at he
            exact ⟨⟨e, he.1⟩, (mem_polyEdges_some hK).2 he.2.2, he.2.1⟩
          obtain ⟨e, he, hxe, φ, hφ, heφ⟩ := hvert x (edge_at t hxt)
            ⟨some t', List.mem_toFinset.2 h3, edge_at t' hxt'⟩
          exact ⟨e, (PolySphere.mem_contact _).2 ⟨he, φ, hφ, heφ⟩,
            Finset.singleton_subset_iff.2 hxe⟩
      · rintro ⟨h1, e, he, h2⟩
        obtain ⟨h3, φ, hφ, h4⟩ := (PolySphere.mem_contact _).1 he
        refine ⟨⟨h2.trans ((mem_polyEdges_some hK).1 h3), h1⟩, h1, ?_⟩
        rcases φ with _ | t'
        · exact absurd (List.mem_toFinset.1 hφ) h0'
        · exact ⟨t', List.mem_toFinset.1 hφ, h2.trans ((mem_polyEdges_some hK).1 h4)⟩
    rw [hI]
    exact constructible_edges Subtype.val_injective (fun e => ((mem_edgeSet hK).1 e.2).2)
      ⟨e₀, (PolySphere.mem_contact _).2 ⟨he₀, φ₀, hφ₀, he₀'⟩⟩ hconn

omit [DecidableEq E] in
/-- Every simplex of a triangulated disc is contained in a triangle. -/
theorem exists_triangle_of_mem {s : Finset E} (hs : s ∈ K.faces) : ∃ t ∈ triSet hK, s ⊆ t := by
  classical
  have h1 := C.card_le_three hs
  have h2 := (K.nonempty_of_mem_faces hs).card_pos
  have hE : ∀ a b : E, a ≠ b → {a, b} ∈ K.faces → ∃ t ∈ triSet hK, {a, b} ⊆ t := by
    intro a b hab h
    obtain ⟨c, hca, hcb, hc⟩ := C.exists_triangle hK hab h
    exact ⟨{a, b, c}, (mem_triSet hK).2 ⟨hc, card_triple hab hca.symm hcb.symm⟩,
      pair_subset (by simp) (by simp)⟩
  obtain h3 | h3 | h3 : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h3
    obtain ⟨u, huv, h⟩ := C.exists_edge hK hs
    obtain ⟨t, ht, h4⟩ := hE v u huv.symm h
    exact ⟨t, ht, (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)).trans h4⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h3
    exact hE a b hab hs
  · exact ⟨s, (mem_triSet hK).2 ⟨hs, h3⟩, subset_rfl⟩

omit [DecidableEq E] in
include hK in
/-- **A triangulated disc is constructible.** -/
theorem constructible : Constructible 3 K.faces := by
  classical
  set P := C.polySphere hK with hP
  -- the outer polygon has an edge, hence there is a triangle
  have hne : ({none}ᶜ : Finset (Option (triSet hK))).Nonempty := by
    obtain ⟨e, he⟩ := P.edges_nonempty none
    obtain ⟨φ, ψ, hne, hf⟩ := P.two_faces e
    rcases (hf none).1 he with h | h
    · exact ⟨ψ, by simpa [h] using hne.symm⟩
    · exact ⟨φ, by simpa [h] using hne⟩
  have hc : P.Circuit (P.bd {none}ᶜ) := by
    rw [P.bd_compl, P.bd_singleton]
    exact ⟨P.edges_nonempty none, P.evenSet_edges none, P.polygon none⟩
  obtain ⟨l, hl, hlA⟩ := P.exists_ordered_of_circuit
    (({none}ᶜ : Finset (Option (triSet hK))).card - 1) _
    (by have := Finset.card_pos.2 hne; omega) hc
  have hmem : ∀ φ, φ ∈ l ↔ φ ≠ none := fun φ => by
    rw [← List.mem_toFinset, hlA, Finset.mem_compl, Finset.mem_singleton]
  have h1 := C.constructible_list hK l hl (fun h => (hmem none).1 h rfl) (by
    rintro rfl
    rw [List.toFinset_nil] at hlA
    exact hne.ne_empty hlA.symm)
  convert h1 using 1
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, hst⟩ := C.exists_triangle_of_mem hK hs
    exact ⟨K.nonempty_of_mem_faces hs, ⟨t, ht⟩, (hmem _).2 (by simp), hst⟩
  · rintro ⟨h2, t, -, h3⟩
    exact K.down_closed ((mem_triSet hK).1 t.2).1 h3 h2

end SqChart

/-- **Triangulated discs are constructible**: `DiscStatement` is true. The notes quote this result
from Benedetti. -/
theorem discStatement : DiscStatement := by
  intro d L hL hD
  obtain ⟨C⟩ := hD.nonempty_sqChart
  exact C.constructible hL

/-- **A union of simplices that is a disc is constructible.** -/
theorem Tri.con_disc {W : Type*} [TopologicalSpace W] [T2Space W] {𝒯 : Tri W} {D : Set W}
    (hD : 𝒯.Sub D) (h : IsDisc D) : 𝒯.Con 3 D := by
  refine ⟨hD, ?_⟩
  obtain ⟨⟨e⟩, hf⟩ := hD.nonempty_homeomorph
  obtain ⟨g⟩ := h
  rw [← hf]
  exact discStatement _ _ (𝒯.finite.subset fun _ h => h.1) ⟨g.trans e.symm⟩

end DetCofPos
