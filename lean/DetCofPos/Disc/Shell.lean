import DetCofPos.Disc.Homology
import DetCofPos.PolygonOrder

/-!
# The triangles and the edges of a triangulated disc

`K` is a finite simplicial complex whose space is a disc. Its triangles and one more polygon, whose
edges are the edges that belong to one triangle only, form a sphere cut into polygons in the sense
of `PolySphere`. The sphere itself is `SqChart.polySphere`, in `DetCofPos/Disc/Sphere.lean`. This file
prepares its axioms, from the properties of `DetCofPos/Disc/Local.lean`.

* `SqChart.tri_link`, `SqChart.tri_connected`: connectedness of the triangles through the edges.
* `SqChart.card_boundary_at`: a vertex of the boundary belongs to exactly two boundary edges.

No cited result is used.
-/

open Geometry

namespace DetCofPos

/-! ### Finite sets -/

section Finsets

variable {V : Type*} [DecidableEq V]

theorem exists_third {a b : V} (hab : a ≠ b) {t : Finset V} (ht : t.card = 3)
    (h : {a, b} ⊆ t) : ∃ c, a ≠ c ∧ b ≠ c ∧ t = {a, b, c} := by
  have h1 : (t \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset h, ht, Finset.card_pair hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h1
  have h2 : c ∈ t \ {a, b} := hc ▸ Finset.mem_singleton_self c
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  refine ⟨c, Ne.symm h2.2.1, Ne.symm h2.2.2, ?_⟩
  rw [← Finset.union_sdiff_of_subset h, hc]
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

theorem pair_subset {a b : V} {t : Finset V} (ha : a ∈ t) (hb : b ∈ t) : {a, b} ⊆ t :=
  Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)

theorem card_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩

omit [DecidableEq V] in
theorem card_filter_coe (S : Finset V) (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter fun e : S => p e.1).card = (S.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext a
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

omit [DecidableEq V] in
/-- Two edges of a triangle have a common vertex. -/
theorem exists_common {e g t : Finset V} (he : e ⊆ t) (hg : g ⊆ t) (ht : t.card = 3)
    (he2 : e.card = 2) (hg2 : g.card = 2) : ∃ x, x ∈ e ∧ x ∈ g := by
  classical
  by_contra! h
  have h1 : Disjoint e g := Finset.disjoint_left.2 h
  have h2 := Finset.card_le_card (Finset.union_subset he hg)
  rw [Finset.card_union_of_disjoint h1] at h2
  omega

end Finsets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

/-- The triangles of `K`. -/
noncomputable def triSet (hK : K.faces.Finite) : Finset (Finset E) :=
  hK.toFinset.filter fun t => t.card = 3

/-- The edges of `K`. -/
noncomputable def edgeSet (hK : K.faces.Finite) : Finset (Finset E) :=
  hK.toFinset.filter fun t => t.card = 2

/-- The triangles that contain `e`. -/
noncomputable def trisOf (hK : K.faces.Finite) (e : Finset E) : Finset (Finset E) :=
  (triSet hK).filter fun t => e ⊆ t

variable (hK : K.faces.Finite)

omit [DecidableEq E] in
theorem mem_triSet {t : Finset E} : t ∈ triSet hK ↔ t ∈ K.faces ∧ t.card = 3 := by
  simp [triSet]

omit [DecidableEq E] in
theorem mem_edgeSet {t : Finset E} : t ∈ edgeSet hK ↔ t ∈ K.faces ∧ t.card = 2 := by
  simp [edgeSet]

theorem mem_trisOf {e t : Finset E} : t ∈ trisOf hK e ↔ t ∈ triSet hK ∧ e ⊆ t := by
  simp [trisOf]

theorem edge_of_triangle {t : Finset E} (ht : t ∈ triSet hK) {x u : E} (hx : x ∈ t) (hu : u ∈ t)
    (hux : u ≠ x) : {x, u} ∈ edgeSet hK :=
  (mem_edgeSet hK).2 ⟨K.down_closed ((mem_triSet hK).1 ht).1 (pair_subset hx hu) (by simp),
    Finset.card_pair hux.symm⟩

/-- A triangle has exactly two edges at each of its vertices. -/
theorem card_edges_at {t : Finset E} (ht : t ∈ triSet hK) {x : E} (hx : x ∈ t) :
    {e ∈ edgeSet hK | x ∈ e ∧ e ⊆ t}.card = 2 := by
  have h3 := ((mem_triSet hK).1 ht).2
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) x
  obtain ⟨w, hxw, hyw, rfl⟩ := exists_third hyx.symm h3 (pair_subset hx hy)
  have h1 : {e ∈ edgeSet hK | x ∈ e ∧ e ⊆ {x, y, w}} = {{x, y}, {x, w}} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h4, h5, h6⟩
      rcases pair_cases h6 ((mem_edgeSet hK).1 h4).2 with rfl | rfl | rfl
      · exact Or.inl rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h5
        exact absurd h5 (not_or.2 ⟨hyx.symm, hxw⟩)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨edge_of_triangle hK ht hx hy hyx, by simp, pair_subset hx hy⟩
      · exact ⟨edge_of_triangle hK ht hx (by simp) hxw.symm, by simp, pair_subset hx (by simp)⟩
  rw [h1, Finset.card_pair]
  intro h
  have h2 : y ∈ ({x, w} : Finset E) := h ▸ (by simp : y ∈ ({x, y} : Finset E))
  simp only [Finset.mem_insert, Finset.mem_singleton] at h2
  exact h2.elim hyx hyw

namespace SqChart

variable (C : SqChart K.space)

include C

/-- An edge belongs to one or two triangles. -/
theorem card_trisOf {e : Finset E} (he : e ∈ edgeSet hK) :
    (trisOf hK e).card = 1 ∨ (trisOf hK e).card = 2 := by
  obtain ⟨h1, h2⟩ := (mem_edgeSet hK).1 he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨c, hca, hcb, hc⟩ := C.exists_triangle hK hab h1
  have h3 : 0 < (trisOf hK {a, b}).card := Finset.card_pos.2 ⟨{a, b, c}, (mem_trisOf hK).2
    ⟨(mem_triSet hK).2 ⟨hc, card_triple hab hca.symm hcb.symm⟩, pair_subset (by simp) (by simp)⟩⟩
  have h4 : ¬ 2 < (trisOf hK {a, b}).card := by
    intro h
    obtain ⟨t₁, m1, t₂, m2, t₃, m3, d12, d13, d23⟩ := Finset.two_lt_card.1 h
    obtain ⟨m1, s1⟩ := (mem_trisOf hK).1 m1
    obtain ⟨m2, s2⟩ := (mem_trisOf hK).1 m2
    obtain ⟨m3, s3⟩ := (mem_trisOf hK).1 m3
    obtain ⟨m1, k1⟩ := (mem_triSet hK).1 m1
    obtain ⟨m2, k2⟩ := (mem_triSet hK).1 m2
    obtain ⟨m3, k3⟩ := (mem_triSet hK).1 m3
    obtain ⟨c₁, ha1, hb1, rfl⟩ := exists_third hab k1 s1
    obtain ⟨c₂, ha2, hb2, rfl⟩ := exists_third hab k2 s2
    obtain ⟨c₃, ha3, hb3, rfl⟩ := exists_third hab k3 s3
    exact C.at_most_two hab m1 m2 m3 ha1 hb1 ha2 hb2 ha3 hb3 (fun h => d12 (by rw [h]))
      (fun h => d13 (by rw [h])) (fun h => d23 (by rw [h]))
  omega

omit [DecidableEq E] in
/-- A set of triangles closed under adjacency through the edges at `x` contains all the triangles
at `x` as soon as it contains one of them. -/
theorem tri_link {A : Set (Finset E)} {x : E}
    (hA : ∀ e ∈ edgeSet hK, x ∈ e → ∀ t ∈ triSet hK, ∀ t' ∈ triSet hK, e ⊆ t → e ⊆ t' →
      t ∈ A → t' ∈ A) {t₀ t₁ : Finset E} (h0 : t₀ ∈ triSet hK) (hx0 : x ∈ t₀) (h0A : t₀ ∈ A)
    (h1 : t₁ ∈ triSet hK) (hx1 : x ∈ t₁) : t₁ ∈ A := by
  classical
  have k0 := ((mem_triSet hK).1 h0).2
  have k1 := ((mem_triSet hK).1 h1).2
  obtain ⟨u₀, hu0, hne0⟩ := Finset.exists_mem_ne (by omega : 1 < t₀.card) x
  obtain ⟨u₁, hu1, hne1⟩ := Finset.exists_mem_ne (by omega : 1 < t₁.card) x
  have hB := C.link hK (v := x) (A := {u | ∃ t ∈ triSet hK, x ∈ t ∧ u ∈ t ∧ t ∈ A}) ?_
    ((mem_edgeSet hK).1 (edge_of_triangle hK h0 hx0 hu0 hne0)).1 hne0 ⟨t₀, h0, hx0, hu0, h0A⟩
    ((mem_edgeSet hK).1 (edge_of_triangle hK h1 hx1 hu1 hne1)).1 hne1
  · obtain ⟨t, ht, hxt, hut, htA⟩ := hB
    exact hA {x, u₁} (edge_of_triangle hK h1 hx1 hu1 hne1) (by simp) t ht t₁ h1
      (pair_subset hxt hut) (pair_subset hx1 hu1) htA
  · rintro t ht hxt u hu w hw hux hwx ⟨t', ht', hxt', hut', htA'⟩
    by_cases huw : u = w
    · subst huw; exact ⟨t', ht', hxt', hut', htA'⟩
    · have h3 : ({x, u, w} : Finset E) ∈ triSet hK := (mem_triSet hK).2
        ⟨K.down_closed ht (Finset.insert_subset hxt (pair_subset hu hw)) (by simp),
          card_triple hux.symm hwx.symm huw⟩
      exact ⟨{x, u, w}, h3, by simp, by simp, hA {x, u} (edge_of_triangle hK ht' hxt' hut' hux)
        (by simp) t' ht' _ h3 (pair_subset hxt' hut') (pair_subset (by simp) (by simp)) htA'⟩

omit [DecidableEq E] in
/-- A nonempty set of triangles closed under adjacency contains all the triangles. -/
theorem tri_connected {A : Set (Finset E)}
    (hA : ∀ e ∈ edgeSet hK, ∀ t ∈ triSet hK, ∀ t' ∈ triSet hK, e ⊆ t → e ⊆ t' → t ∈ A → t' ∈ A)
    {t₀ t₁ : Finset E} (h0 : t₀ ∈ triSet hK) (h0A : t₀ ∈ A) (h1 : t₁ ∈ triSet hK) : t₁ ∈ A := by
  classical
  have loc : ∀ x t t', t ∈ triSet hK → t' ∈ triSet hK → x ∈ t → x ∈ t' → t ∈ A → t' ∈ A :=
    fun x t t' ht ht' hx hx' h => C.tri_link hK (fun e he _ => hA e he) ht hx h ht' hx'
  have f0 := ((mem_triSet hK).1 h0).1
  have f1 := ((mem_triSet hK).1 h1).1
  obtain ⟨v₀, hv0⟩ := K.nonempty_of_mem_faces f0
  obtain ⟨v₁, hv1⟩ := K.nonempty_of_mem_faces f1
  have hB := C.connected_vertices hK (A := {u | ∃ t ∈ triSet hK, u ∈ t ∧ t ∈ A}) ?_
    (singleton_mem_faces f0 hv0) ⟨t₀, h0, hv0, h0A⟩ (singleton_mem_faces f1 hv1)
  · obtain ⟨t, ht, hvt, htA⟩ := hB
    exact loc v₁ t t₁ ht h1 hvt hv1 htA
  · rintro s hs u hu w hw ⟨t, ht, hut, htA⟩
    by_cases huw : u = w
    · subst huw; exact ⟨t, ht, hut, htA⟩
    · obtain ⟨c, hcu, hcw, hc⟩ := C.exists_triangle hK huw
        (K.down_closed hs (pair_subset hu hw) (by simp))
      have h3 : ({u, w, c} : Finset E) ∈ triSet hK :=
        (mem_triSet hK).2 ⟨hc, card_triple huw hcu.symm hcw.symm⟩
      exact ⟨{u, w, c}, h3, by simp, loc u t _ ht h3 hut (by simp) htA⟩

/-- **A vertex of the boundary belongs to exactly two boundary edges.** The link of the vertex is a
connected graph whose vertices have degree one or two. -/
theorem card_boundary_at {x : E}
    (hx : ∃ e ∈ edgeSet hK, x ∈ e ∧ (trisOf hK e).card = 1) :
    {e ∈ edgeSet hK | x ∈ e ∧ (trisOf hK e).card = 1}.card = 2 := by
  classical
  set Nx : Finset (Finset E) := {e ∈ edgeSet hK | x ∈ e} with hNx
  set Tx : Finset (Finset E) := {t ∈ triSet hK | x ∈ t} with hTx
  have memN : ∀ e, e ∈ Nx ↔ e ∈ edgeSet hK ∧ x ∈ e := fun e => by simp [hNx]
  have memT : ∀ t, t ∈ Tx ↔ t ∈ triSet hK ∧ x ∈ t := fun t => by simp [hTx]
  have two : ∀ t ∈ Tx, {e ∈ Nx | e ⊆ t}.card = 2 := fun t ht => by
    obtain ⟨h1, h2⟩ := (memT t).1 ht
    rw [hNx, Finset.filter_filter]; exact card_edges_at hK h1 h2
  -- double counting of the pairs (edge at `x`, triangle)
  have dc : ∑ e ∈ Nx, (trisOf hK e).card = Tx.card * 2 := by
    have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Nx) (t := Tx)
      fun e t : Finset E => e ⊆ t
    have h2 : ∑ e ∈ Nx, (Finset.bipartiteAbove (fun e t : Finset E => e ⊆ t) Tx e).card =
        ∑ e ∈ Nx, (trisOf hK e).card := by
      refine Finset.sum_congr rfl fun e he => ?_
      congr 1
      ext t
      rw [Finset.mem_bipartiteAbove, mem_trisOf, memT]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ((memN e).1 he).2⟩, h.2⟩⟩
    rw [← h2, h1]
    exact Finset.sum_const_nat two
  have sp : ∑ e ∈ Nx, (trisOf hK e).card + {e ∈ Nx | (trisOf hK e).card = 1}.card =
      Nx.card * 2 := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_const_nat fun e he => ?_
    rcases C.card_trisOf hK ((memN e).1 he).1 with h | h <;> rw [h] <;> rfl
  -- the graph of the edges at `x`
  let G : SimpleGraph Nx :=
    { Adj := fun e e' => e ≠ e' ∧ ∃ t ∈ Tx, e.1 ⊆ t ∧ e'.1 ⊆ t
      symm := ⟨fun e e' h => ⟨h.1.symm, h.2.imp fun t ht => ⟨ht.1, ht.2.2, ht.2.1⟩⟩⟩
      loopless := ⟨fun e h => h.1 rfl⟩ }
  have hform : ∀ e ∈ Nx, ∃ u, u ≠ x ∧ e = {x, u} := fun e he => by
    obtain ⟨h1, h2⟩ := (memN e).1 he
    have h3 := ((mem_edgeSet hK).1 h1).2
    obtain ⟨u, hu, hux⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) x
    exact ⟨u, hux, (Finset.eq_of_subset_of_card_le (pair_subset h2 hu)
      (by rw [h3, Finset.card_pair hux.symm])).symm⟩
  have hconn : G.Connected := by
    obtain ⟨e₀, he₀, hxe₀, -⟩ := hx
    have : Nonempty Nx := ⟨⟨e₀, (memN e₀).2 ⟨he₀, hxe₀⟩⟩⟩
    refine ⟨fun e₁ e₂ => ?_⟩
    obtain ⟨u₁, hu1, h1⟩ := hform e₁.1 e₁.2
    obtain ⟨u₂, hu2, h2⟩ := hform e₂.1 e₂.2
    have f1 := ((mem_edgeSet hK).1 ((memN _).1 e₁.2).1).1
    have f2 := ((mem_edgeSet hK).1 ((memN _).1 e₂.2).1).1
    rw [h1] at f1
    rw [h2] at f2
    have hB := C.link hK (v := x) (A := {u | ∃ h : {x, u} ∈ Nx, G.Reachable e₁ ⟨{x, u}, h⟩}) ?_
      f1 hu1 ⟨h1 ▸ e₁.2, by
        have h3 : (⟨{x, u₁}, h1 ▸ e₁.2⟩ : Nx) = e₁ := Subtype.ext h1.symm
        rw [h3]⟩ f2 hu2
    · obtain ⟨h, h3⟩ := hB
      have h4 : (⟨{x, u₂}, h⟩ : Nx) = e₂ := Subtype.ext h2.symm
      rwa [h4] at h3
    · rintro t ht hxt u hu w hw hux hwx ⟨h, h3⟩
      by_cases huw : u = w
      · subst huw; exact ⟨h, h3⟩
      · have h4 : ({x, u, w} : Finset E) ∈ triSet hK := (mem_triSet hK).2
          ⟨K.down_closed ht (Finset.insert_subset hxt (pair_subset hu hw)) (by simp),
            card_triple hux.symm hwx.symm huw⟩
        have h5 : {x, w} ∈ Nx :=
          (memN _).2 ⟨edge_of_triangle hK h4 (by simp) (by simp) hwx, by simp⟩
        refine ⟨h5, h3.trans (SimpleGraph.Adj.reachable ⟨fun h6 => ?_, {x, u, w},
          (memT _).2 ⟨h4, by simp⟩, pair_subset (by simp) (by simp),
          pair_subset (by simp) (by simp)⟩)⟩
        have h7 : ({x, u} : Finset E) = {x, w} := congrArg Subtype.val h6
        have h8 : u ∈ ({x, w} : Finset E) := h7 ▸ (by simp : u ∈ ({x, u} : Finset E))
        simp only [Finset.mem_insert, Finset.mem_singleton] at h8
        exact h8.elim hux huw
  have hedges : Nat.card G.edgeSet ≤ Tx.card := by
    have hpq : ∀ t : Tx, ∃ s : Sym2 Nx, ∀ e e' : Nx, e ≠ e' → e.1 ⊆ t.1 → e'.1 ⊆ t.1 →
        s(e, e') = s := by
      intro t
      obtain ⟨p, q, hpq, h1⟩ := Finset.card_eq_two.1 (two t.1 t.2)
      have mp : p ∈ {e ∈ Nx | e ⊆ t.1} := h1 ▸ (by simp)
      have mq : q ∈ {e ∈ Nx | e ⊆ t.1} := h1 ▸ (by simp)
      refine ⟨s(⟨p, (Finset.mem_filter.1 mp).1⟩, ⟨q, (Finset.mem_filter.1 mq).1⟩),
        fun e e' hne he he' => ?_⟩
      have me : e.1 ∈ {e ∈ Nx | e ⊆ t.1} := Finset.mem_filter.2 ⟨e.2, he⟩
      have me' : e'.1 ∈ {e ∈ Nx | e ⊆ t.1} := Finset.mem_filter.2 ⟨e'.2, he'⟩
      rw [h1, Finset.mem_insert, Finset.mem_singleton] at me me'
      rw [Sym2.eq_iff]
      rcases me with h2 | h2 <;> rcases me' with h3 | h3
      · exact absurd (Subtype.ext (h2.trans h3.symm)) hne
      · exact Or.inl ⟨Subtype.ext h2, Subtype.ext h3⟩
      · exact Or.inr ⟨Subtype.ext h2, Subtype.ext h3⟩
      · exact absurd (Subtype.ext (h2.trans h3.symm)) hne
    choose f hf using hpq
    have hsub : G.edgeSet ⊆ Set.range f := by
      intro s hs
      induction s using Sym2.ind with
      | _ e e' =>
        obtain ⟨hne, t, ht, h1, h2⟩ := (SimpleGraph.mem_edgeSet G).1 hs
        exact ⟨⟨t, ht⟩, (hf ⟨t, ht⟩ e e' hne h1 h2).symm⟩
    calc Nat.card G.edgeSet = G.edgeSet.ncard := rfl
      _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.finite_range f)
      _ = (f '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set Tx).ncard := Set.ncard_image_le Set.finite_univ
      _ = Tx.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  have hB : {e ∈ edgeSet hK | x ∈ e ∧ (trisOf hK e).card = 1} =
      {e ∈ Nx | (trisOf hK e).card = 1} := by rw [hNx, Finset.filter_filter]
  have hpos : 0 < {e ∈ Nx | (trisOf hK e).card = 1}.card := by
    obtain ⟨e, he, hxe, h1⟩ := hx
    exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨(memN e).2 ⟨he, hxe⟩, h1⟩⟩
  rw [hB]
  omega

end SqChart

end DetCofPos
