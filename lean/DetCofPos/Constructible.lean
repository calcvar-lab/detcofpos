import DetCofPos.PL

/-!
# Constructible unions of cells in a fixed triangulation

A gluing step of [v2, 4.5 and 4.6] replaces a constructible ball `A` by `A ∪ K`, where `K` is a new
chamber and `A ∩ K` is a disc. All these sets are unions of simplices of one fixed triangulation.
This file contains the corresponding rules.

* `Tri W`: a finite triangulation of a compact subset of the space `W`.
* `Tri.Sub A`: `A` is a union of closed simplices of the triangulation.
* `Tri.Con n A`: moreover, the simplices contained in `A` form a constructible complex whose facets
  have `n` vertices.
* `Tri.Con.union`: the gluing rule.
* `Tri.con_two`: a connected graph with more than one point is constructible.
* `Tri.con_coned`: the cone over a constructible complex is constructible.

Everything here is proved, without any cited result.
-/

open Set Geometry

namespace DetCofPos

/-! ## Barycentres -/

section Bary

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The barycentre of a finite set of points. -/
noncomputable def bary (s : Finset E) : E := ∑ x ∈ s, (s.card : ℝ)⁻¹ • x

theorem bary_mem {s : Finset E} (hs : s.Nonempty) : bary s ∈ convexHull ℝ (s : Set E) := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  exact Finset.mem_convexHull'.2 ⟨fun _ => (s.card : ℝ)⁻¹, fun _ _ => by positivity,
    by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc], rfl⟩

theorem subset_of_bary_mem {K : SimplicialComplex ℝ E} {s t : Finset E} (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) (h : bary s ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  classical
  have hne := K.nonempty_of_mem_faces hs
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have h1 : bary s ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]; exact ⟨bary_mem hne, h⟩
  obtain ⟨w, -, hw1, hw⟩ := Finset.mem_convexHull'.1 h1
  intro x hx
  by_contra hxt
  set W : E → ℝ := fun y => (if y ∈ s ∩ t then w y else 0) - (s.card : ℝ)⁻¹ with hW
  have hsub : s ∩ t ⊆ s := Finset.inter_subset_left
  have e1 : ∑ y ∈ s, W y = 0 := by
    simp only [hW, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, hw1,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc, sub_self]
  have e2 : ∑ y ∈ s, W y • y = 0 := by
    simp only [hW, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hsub, hw]
    exact sub_self _
  have h2 := (K.indep hs).eq_zero_of_sum_eq_zero_subtype e1 e2 x hx
  rw [hW] at h2
  simp only [Finset.mem_inter, hxt, and_false, if_false, zero_sub, neg_eq_zero, inv_eq_zero] at h2
  exact hc h2

end Bary

/-! ## Triangulated sets -/

/-- A finite triangulation, by `θ`, of the compact set `θ(K.space)` of `W`. -/
structure Tri (W : Type*) [TopologicalSpace W] where
  d : ℕ
  K : SimplicialComplex ℝ (Fin d → ℝ)
  θ : (Fin d → ℝ) → W
  finite : K.faces.Finite
  cont : ContinuousOn θ K.space
  inj : InjOn θ K.space

namespace Tri

variable {W : Type*} [TopologicalSpace W] (𝒯 : Tri W)

/-- The triangulated set. -/
def carrier : Set W := 𝒯.θ '' 𝒯.K.space

/-- The closed simplex of `W` with vertices `θ(s)`. -/
def cell (s : Finset (Fin 𝒯.d → ℝ)) : Set W := 𝒯.θ '' convexHull ℝ (s : Set (Fin 𝒯.d → ℝ))

/-- The simplices contained in `A`. -/
def faces (A : Set W) : Set (Finset (Fin 𝒯.d → ℝ)) := {s ∈ 𝒯.K.faces | 𝒯.cell s ⊆ A}

/-- `A` is a union of closed simplices. -/
def Sub (A : Set W) : Prop := ∀ x ∈ A, ∃ s ∈ 𝒯.K.faces, x ∈ 𝒯.cell s ∧ 𝒯.cell s ⊆ A

/-- `A` is a union of closed simplices, and they form a constructible complex whose facets have `n`
vertices. -/
def Con (n : ℕ) (A : Set W) : Prop := 𝒯.Sub A ∧ Constructible n (𝒯.faces A)

variable {𝒯}

theorem mem_cell_iff {s t : Finset (Fin 𝒯.d → ℝ)} (hs : s ∈ 𝒯.K.faces) (ht : t ∈ 𝒯.K.faces)
    {z : Fin 𝒯.d → ℝ} (hz : z ∈ convexHull ℝ (s : Set (Fin 𝒯.d → ℝ))) :
    𝒯.θ z ∈ 𝒯.cell t ↔ z ∈ convexHull ℝ (t : Set (Fin 𝒯.d → ℝ)) := by
  constructor
  · rintro ⟨y, hy, hyz⟩
    rwa [← 𝒯.inj (𝒯.K.convexHull_subset_space ht hy) (𝒯.K.convexHull_subset_space hs hz) hyz]
  · exact fun h => ⟨z, h, rfl⟩

theorem cell_nonempty {s : Finset (Fin 𝒯.d → ℝ)} (hs : s ∈ 𝒯.K.faces) : (𝒯.cell s).Nonempty :=
  ⟨_, _, bary_mem (𝒯.K.nonempty_of_mem_faces hs), rfl⟩

theorem cell_subset_cell {s t : Finset (Fin 𝒯.d → ℝ)} (hs : s ∈ 𝒯.K.faces) (ht : t ∈ 𝒯.K.faces) :
    𝒯.cell s ⊆ 𝒯.cell t ↔ s ⊆ t := by
  constructor
  · intro h
    have h1 := bary_mem (𝒯.K.nonempty_of_mem_faces hs)
    exact subset_of_bary_mem hs ht ((mem_cell_iff hs ht h1).1 (h ⟨_, h1, rfl⟩))
  · exact fun h => image_mono (convexHull_mono (Finset.coe_subset.2 h))

/-- A simplex is contained in `A` as soon as its barycentre is. -/
theorem Sub.cell_subset {A : Set W} (hA : 𝒯.Sub A) {s : Finset (Fin 𝒯.d → ℝ)}
    (hs : s ∈ 𝒯.K.faces) (h : 𝒯.θ (bary s) ∈ A) : 𝒯.cell s ⊆ A := by
  obtain ⟨t, ht, h1, h2⟩ := hA _ h
  have h3 := bary_mem (𝒯.K.nonempty_of_mem_faces hs)
  exact ((cell_subset_cell hs ht).2 (subset_of_bary_mem hs ht ((mem_cell_iff hs ht h3).1 h1))).trans
    h2

theorem Sub.mem_faces {A : Set W} (hA : 𝒯.Sub A) {s : Finset (Fin 𝒯.d → ℝ)} :
    s ∈ 𝒯.faces A ↔ s ∈ 𝒯.K.faces ∧ 𝒯.θ (bary s) ∈ A :=
  ⟨fun h => ⟨h.1, h.2 ⟨_, bary_mem (𝒯.K.nonempty_of_mem_faces h.1), rfl⟩⟩,
    fun h => ⟨h.1, hA.cell_subset h.1 h.2⟩⟩

theorem Sub.subset_carrier {A : Set W} (hA : 𝒯.Sub A) : A ⊆ 𝒯.carrier := by
  intro x hx
  obtain ⟨s, hs, h, -⟩ := hA x hx
  exact image_mono (𝒯.K.convexHull_subset_space hs) h

theorem sub_empty : 𝒯.Sub ∅ := fun _ h => h.elim

theorem sub_carrier : 𝒯.Sub 𝒯.carrier := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, hs, h⟩ := SimplicialComplex.mem_space_iff.1 hz
  exact ⟨s, hs, ⟨z, h, rfl⟩, image_mono (𝒯.K.convexHull_subset_space hs)⟩

theorem sub_cell {s : Finset (Fin 𝒯.d → ℝ)} (hs : s ∈ 𝒯.K.faces) : 𝒯.Sub (𝒯.cell s) :=
  fun _ hx => ⟨s, hs, hx, subset_rfl⟩

theorem Sub.union {A A' : Set W} (hA : 𝒯.Sub A) (hA' : 𝒯.Sub A') : 𝒯.Sub (A ∪ A') := by
  rintro x (hx | hx)
  · obtain ⟨s, hs, h1, h2⟩ := hA x hx; exact ⟨s, hs, h1, h2.trans subset_union_left⟩
  · obtain ⟨s, hs, h1, h2⟩ := hA' x hx; exact ⟨s, hs, h1, h2.trans subset_union_right⟩

theorem sub_iUnion {ι : Sort*} {A : ι → Set W} (hA : ∀ i, 𝒯.Sub (A i)) : 𝒯.Sub (⋃ i, A i) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨s, hs, h1, h2⟩ := hA i x hi
  exact ⟨s, hs, h1, h2.trans (subset_iUnion A i)⟩

theorem Sub.inter {A A' : Set W} (hA : 𝒯.Sub A) (hA' : 𝒯.Sub A') : 𝒯.Sub (A ∩ A') := by
  classical
  rintro x ⟨hx, hx'⟩
  obtain ⟨s, hs, ⟨z, hz, rfl⟩, h2⟩ := hA x hx
  obtain ⟨t, ht, h3, h4⟩ := hA' _ hx'
  have h5 : z ∈ convexHull ℝ ((s ∩ t : Finset _) : Set (Fin 𝒯.d → ℝ)) := by
    rw [Finset.coe_inter, ← 𝒯.K.convexHull_inter_convexHull hs ht]
    exact ⟨hz, (mem_cell_iff hs ht hz).1 h3⟩
  have hne : (s ∩ t).Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨z, h5⟩
  have h6 := 𝒯.K.down_closed hs Finset.inter_subset_left hne
  exact ⟨s ∩ t, h6, ⟨z, h5, rfl⟩, subset_inter
    (((cell_subset_cell h6 hs).2 Finset.inter_subset_left).trans h2)
    (((cell_subset_cell h6 ht).2 Finset.inter_subset_right).trans h4)⟩

theorem faces_inter (A A' : Set W) : 𝒯.faces (A ∩ A') = 𝒯.faces A ∩ 𝒯.faces A' := by
  ext s
  simp only [faces, mem_ofPred_eq, mem_inter_iff, subset_inter_iff]
  tauto

theorem faces_union {A A' : Set W} (hA : 𝒯.Sub A) (hA' : 𝒯.Sub A') :
    𝒯.faces (A ∪ A') = 𝒯.faces A ∪ 𝒯.faces A' := by
  ext s
  rw [mem_union, (hA.union hA').mem_faces, hA.mem_faces, hA'.mem_faces, mem_union]
  tauto

/-- **The gluing rule.** -/
theorem Con.union {n : ℕ} {A A' : Set W} (hA : 𝒯.Con (n + 1) A) (hA' : 𝒯.Con (n + 1) A')
    (h : 𝒯.Con n (A ∩ A')) : 𝒯.Con (n + 1) (A ∪ A') :=
  ⟨hA.1.union hA'.1, by
    rw [faces_union hA.1 hA'.1]
    exact Constructible.union hA.2 hA'.2 (by rw [← faces_inter]; exact h.2)⟩

theorem isClosed_cell [T2Space W] {s : Finset (Fin 𝒯.d → ℝ)} (hs : s ∈ 𝒯.K.faces) :
    IsClosed (𝒯.cell s) :=
  ((s.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
    (𝒯.cont.mono (𝒯.K.convexHull_subset_space hs))).isClosed

theorem Sub.eq_biUnion {A : Set W} (hA : 𝒯.Sub A) : A = ⋃ s ∈ 𝒯.faces A, 𝒯.cell s := by
  refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun s hs => hs.2)
  obtain ⟨s, hs, h1, h2⟩ := hA x hx
  exact mem_iUnion₂.2 ⟨s, ⟨hs, h2⟩, h1⟩

theorem Sub.isClosed [T2Space W] {A : Set W} (hA : 𝒯.Sub A) : IsClosed A := by
  rw [hA.eq_biUnion]
  exact (𝒯.finite.subset fun _ h => h.1).isClosed_biUnion fun s hs => isClosed_cell hs.1

/-! ## Dimensions zero and one -/

theorem con_cell {s : Finset (Fin 𝒯.d → ℝ)} (hs : s ∈ 𝒯.K.faces) : 𝒯.Con s.card (𝒯.cell s) := by
  refine ⟨sub_cell hs, ?_⟩
  convert Constructible.simplex s using 1
  ext t
  constructor
  · exact fun h => ⟨(cell_subset_cell h.1 hs).1 h.2, 𝒯.K.nonempty_of_mem_faces h.1⟩
  · rintro ⟨h1, h2⟩
    have h3 := 𝒯.K.down_closed hs h1 h2
    exact ⟨h3, (cell_subset_cell h3 hs).2 h1⟩

theorem constructible_zero {V : Type*} : Constructible 0 (∅ : Set (Finset V)) := by
  have h : Constructible 0 {t : Finset V | t ⊆ ∅ ∧ t.Nonempty} := Constructible.simplex ∅
  convert h using 1
  ext t
  simp only [mem_empty_iff_false, mem_ofPred_eq, Finset.subset_empty, false_iff, not_and]
  rintro rfl; exact Finset.not_nonempty_empty

/-- A nonempty finite set of points is constructible. -/
theorem constructible_one {V : Type*} {𝓛 : Set (Finset V)} (hf : 𝓛.Finite) (hne : 𝓛.Nonempty)
    (h1 : ∀ s ∈ 𝓛, s.card = 1) : Constructible 1 𝓛 := by
  induction 𝓛, hf using Set.Finite.induction_on with
  | empty => exact absurd hne not_nonempty_empty
  | @insert s 𝓛 hs _ ih =>
    have h2 : Constructible 1 ({s} : Set (Finset V)) := by
      have h := Constructible.simplex s
      rw [h1 s (mem_insert _ _)] at h
      convert h using 1
      ext t
      rw [mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro rfl
        exact ⟨subset_rfl, Finset.card_pos.1 (by rw [h1 t (mem_insert _ _)]; exact one_pos)⟩
      · rintro ⟨h3, h4⟩
        exact Finset.eq_of_subset_of_card_le h3
          (by rw [h1 s (mem_insert _ _)]; exact h4.card_pos)
    rcases 𝓛.eq_empty_or_nonempty with rfl | hne'
    · rwa [insert_empty_eq]
    · rw [insert_eq]
      refine Constructible.union h2 (ih hne' fun t ht => h1 t (mem_insert_of_mem _ ht)) ?_
      rw [singleton_inter_eq_empty.2 hs]; exact constructible_zero

theorem Constructible.nonempty' {V : Type*} {n : ℕ} {𝓛 : Set (Finset V)}
    (h : Constructible n 𝓛) (hn : n ≠ 0) : 𝓛.Nonempty := by
  induction h with
  | simplex s => exact ⟨s, subset_rfl, Finset.card_pos.1 (Nat.pos_of_ne_zero hn)⟩
  | union _ _ _ ih _ _ => exact (ih (Nat.succ_ne_zero _)).mono subset_union_left

theorem con_one {A : Set W} (hA : 𝒯.Sub A) (hne : A.Nonempty)
    (h1 : ∀ s ∈ 𝒯.faces A, s.card = 1) : 𝒯.Con 1 A := by
  refine ⟨hA, constructible_one (𝒯.finite.subset fun _ h => h.1) ?_ h1⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, -, h2⟩ := hA x hx
  exact ⟨s, hs, h2⟩

/-- A graph: a union of vertices and edges. -/
def IsGraph (𝒯 : Tri W) (A : Set W) : Prop := 𝒯.Sub A ∧ ∀ s ∈ 𝒯.faces A, s.card ≤ 2

theorem IsGraph.union {A A' : Set W} (hA : 𝒯.IsGraph A) (hA' : 𝒯.IsGraph A') :
    𝒯.IsGraph (A ∪ A') := by
  refine ⟨hA.1.union hA'.1, fun s hs => ?_⟩
  rw [faces_union hA.1 hA'.1] at hs
  exact hs.elim (hA.2 s) (hA'.2 s)

theorem IsGraph.subset {A A' : Set W} (hA : 𝒯.IsGraph A) (hA' : 𝒯.Sub A') (h : A' ⊆ A) :
    𝒯.IsGraph A' := ⟨hA', fun s hs => hA.2 s ⟨hs.1, hs.2.trans h⟩⟩

theorem isGraph_iUnion {ι : Sort*} {A : ι → Set W} (hA : ∀ i, 𝒯.IsGraph (A i)) :
    𝒯.IsGraph (⋃ i, A i) := by
  refine ⟨sub_iUnion fun i => (hA i).1, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 ((sub_iUnion fun i => (hA i).1).mem_faces.1 hs).2
  exact (hA i).2 s ((hA i).1.mem_faces.2 ⟨hs.1, hi⟩)

/-- **A connected graph with more than one point is constructible.** -/
theorem con_two [T2Space W] {A : Set W} (hA : 𝒯.IsGraph A) (hc : IsPreconnected A)
    (hnt : A.Nontrivial) : 𝒯.Con 2 A := by
  classical
  have hfin : ∀ C : Set W, (𝒯.faces C).Finite := fun C => 𝒯.finite.subset fun _ h => h.1
  -- if `C` is a proper nonempty part of `A`, some simplex of `A` that is not in `C` meets `C`
  have step : ∀ C ⊆ A, 𝒯.Sub C → C.Nonempty → C ≠ A →
      ∃ s ∈ 𝒯.faces A, ¬ 𝒯.cell s ⊆ C ∧ (𝒯.cell s ∩ C).Nonempty := by
    intro C hCA hC hCne hne
    set D : Set W := ⋃ s ∈ {s ∈ 𝒯.faces A | ¬ 𝒯.cell s ⊆ C}, 𝒯.cell s with hD
    have hDc : IsClosed D :=
      ((hfin A).subset fun _ h => h.1).isClosed_biUnion fun s hs => isClosed_cell hs.1.1
    have hcov : A ⊆ C ∪ D := by
      intro x hx
      obtain ⟨s, hs, h1, h2⟩ := hA.1 x hx
      by_cases h3 : 𝒯.cell s ⊆ C
      · exact Or.inl (h3 h1)
      · exact Or.inr (mem_iUnion₂.2 ⟨s, ⟨⟨hs, h2⟩, h3⟩, h1⟩)
    have hAD : (A ∩ D).Nonempty := by
      obtain ⟨x, hx, hxC⟩ := exists_of_ssubset (hCA.ssubset_of_ne hne)
      exact ⟨x, hx, (hcov hx).resolve_left hxC⟩
    obtain ⟨x, -, hxC, hxD⟩ := isPreconnected_closed_iff.1 hc C D hC.isClosed hDc hcov
      (hCne.mono fun x hx => ⟨hCA hx, hx⟩) hAD
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hxD
    exact ⟨s, hs.1, hs.2, x, hxs, hxC⟩
  -- a simplex that meets `C` without being contained in `C` is an edge
  have hedge : ∀ C, 𝒯.Sub C → ∀ s ∈ 𝒯.faces A, ¬ 𝒯.cell s ⊆ C → (𝒯.cell s ∩ C).Nonempty →
      s.card = 2 ∧ 𝒯.Con 1 (𝒯.cell s ∩ C) := by
    intro C hC s hs h1 h2
    have hprop : ∀ t ∈ 𝒯.faces (𝒯.cell s ∩ C), t.card < s.card := by
      intro t ht
      have h3 := (cell_subset_cell ht.1 hs.1).1 (ht.2.trans inter_subset_left)
      refine Finset.card_lt_card (h3.ssubset_of_ne fun h => h1 ?_)
      rw [← h]; exact ht.2.trans inter_subset_right
    have h3 := hA.2 s hs
    have hS := (sub_cell hs.1).inter hC
    obtain ⟨x, hx⟩ := h2
    obtain ⟨t, ht, -, h5⟩ := hS x hx
    have h6 := hprop t ⟨ht, h5⟩
    have h7 := (𝒯.K.nonempty_of_mem_faces ht).card_pos
    refine ⟨by omega, con_one hS ⟨x, hx⟩ fun u hu => ?_⟩
    have h8 := hprop u hu
    have h9 := (𝒯.K.nonempty_of_mem_faces hu.1).card_pos
    omega
  -- a constructible part with the largest number of simplices
  obtain ⟨C₀, hC₀A, hC₀⟩ : ∃ C ⊆ A, 𝒯.Con 2 C := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    obtain ⟨s, hs, hxs, hsA⟩ := hA.1 x hx
    by_cases h : 𝒯.cell s = A
    · have h1 := hA.2 s ⟨hs, hsA⟩
      have h2 : s.card ≠ 1 := by
        intro h2
        obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h2
        rw [← h] at hy
        simp only [cell, Finset.coe_singleton, convexHull_singleton, image_singleton,
          mem_singleton_iff] at hxs hy
        exact hxy (hxs.trans hy.symm)
      have h3 := (𝒯.K.nonempty_of_mem_faces hs).card_pos
      have h4 : s.card = 2 := by omega
      exact ⟨_, hsA, h4 ▸ con_cell hs⟩
    · obtain ⟨t, ht, h1, h2⟩ := step _ hsA (sub_cell hs) (cell_nonempty hs) h
      exact ⟨_, ht.2, (hedge _ (sub_cell hs) t ht h1 h2).1 ▸ con_cell ht.1⟩
  have hbd : ∀ C, (C ⊆ A ∧ 𝒯.Con 2 C) → (𝒯.faces C).ncard ≤ (𝒯.faces A).ncard := fun C hC =>
    ncard_le_ncard (fun s hs => ⟨hs.1, hs.2.trans hC.1⟩) (hfin A)
  obtain ⟨C, ⟨hCA, hC⟩, hmax⟩ : ∃ C, (C ⊆ A ∧ 𝒯.Con 2 C) ∧
      ∀ C', (C' ⊆ A ∧ 𝒯.Con 2 C') → (𝒯.faces C').ncard ≤ (𝒯.faces C).ncard := by
    let S : Set ℕ := {n | ∃ C, (C ⊆ A ∧ 𝒯.Con 2 C) ∧ (𝒯.faces C).ncard = n}
    have hS : BddAbove S := ⟨(𝒯.faces A).ncard, by rintro _ ⟨C, hC, rfl⟩; exact hbd C hC⟩
    obtain ⟨C, hC, h1⟩ := Nat.sSup_mem (s := S) ⟨_, C₀, ⟨hC₀A, hC₀⟩, rfl⟩ hS
    exact ⟨C, hC, fun C' hC' => h1 ▸ le_csSup hS ⟨C', hC', rfl⟩⟩
  by_cases h : C = A
  · exact h ▸ hC
  exfalso
  have hCne : C.Nonempty := by
    by_contra h1
    rw [not_nonempty_iff_eq_empty] at h1
    subst h1
    have h2 := hmax C₀ ⟨hC₀A, hC₀⟩
    have h3 : 𝒯.faces (∅ : Set W) = ∅ := by
      ext s
      simp only [mem_empty_iff_false, iff_false]
      exact fun hs => (cell_nonempty hs.1).ne_empty (subset_empty_iff.1 hs.2)
    rw [h3, ncard_empty, Nat.le_zero, ncard_eq_zero (hfin _)] at h2
    have h4 := hC₀.2
    rw [h2] at h4
    exact not_nonempty_empty (Constructible.nonempty' h4 two_ne_zero)
  obtain ⟨s, hs, h1, h2⟩ := step C hCA hC.1 hCne h
  obtain ⟨h3, h4⟩ := hedge C hC.1 s hs h1 h2
  have h3' : 𝒯.Con 2 (𝒯.cell s) := h3 ▸ con_cell hs.1
  have h5 : 𝒯.Con 2 (𝒯.cell s ∪ C) := Con.union h3' hC h4
  have h6 := hmax _ ⟨union_subset hs.2 hCA, h5⟩
  refine absurd h6 (not_le.2 (ncard_lt_ncard ⟨fun t ht => ⟨ht.1, ht.2.trans subset_union_right⟩,
    fun h7 => h1 (h7 ⟨hs.1, subset_union_left⟩).2⟩ (hfin _)))

/-! ## Cones -/

/-- The simplices of the cone with apex `q` over the complex `𝓛`. -/
def coneFaces {V : Type*} [DecidableEq V] (q : V) (𝓛 : Set (Finset V)) : Set (Finset V) :=
  {t | t.Nonempty ∧ (t.erase q = ∅ ∨ t.erase q ∈ 𝓛)}

/-- The cone over a constructible complex is constructible. -/
theorem constructible_cone {V : Type*} [DecidableEq V] {q : V} {n : ℕ} {𝓛 : Set (Finset V)}
    (h : Constructible n 𝓛) : (∀ t ∈ 𝓛, q ∉ t) → Constructible (n + 1) (coneFaces q 𝓛) := by
  induction h with
  | simplex s =>
    intro hq
    have hqs : q ∉ s := by
      intro h1
      exact hq s ⟨subset_rfl, ⟨q, h1⟩⟩ h1
    have h1 := Constructible.simplex (insert q s)
    rw [Finset.card_insert_of_notMem hqs] at h1
    convert h1 using 1
    ext t
    simp only [coneFaces, mem_ofPred_eq, Finset.subset_insert_iff]
    constructor
    · rintro ⟨h2, h3 | h3⟩
      · exact ⟨h3 ▸ Finset.empty_subset _, h2⟩
      · exact ⟨h3.1, h2⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h3, (t.erase q).eq_empty_or_nonempty.imp_right fun h4 => ⟨h2, h4⟩⟩
  | @union n K L _ _ _ ihK ihL ihKL =>
    intro hq
    have h1 : coneFaces q (K ∪ L) = coneFaces q K ∪ coneFaces q L := by
      ext t; simp only [coneFaces, mem_ofPred_eq, mem_union]; tauto
    have h2 : coneFaces q (K ∩ L) = coneFaces q K ∩ coneFaces q L := by
      ext t; simp only [coneFaces, mem_ofPred_eq, mem_inter_iff]; tauto
    rw [h1]
    refine Constructible.union (ihK fun t ht => hq t (Or.inl ht)) (ihL fun t ht => hq t (Or.inr ht))
      ?_
    rw [← h2]
    exact ihKL fun t ht => hq t (Or.inl ht.1)

open Classical in
/-- `K` is triangulated as the cone over `Σ`, with an apex outside `Σ`. -/
def Coned (𝒯 : Tri W) (K S : Set W) : Prop :=
  𝒯.Sub K ∧ ∃ q, 𝒯.θ q ∉ S ∧ 𝒯.faces K = coneFaces q (𝒯.faces S)

/-- **A coned chamber is constructible.** -/
theorem con_coned {n : ℕ} {K S : Set W} (h : 𝒯.Coned K S) (hS : 𝒯.Con n S) :
    𝒯.Con (n + 1) K := by
  classical
  obtain ⟨hK, q, hq, hf⟩ := h
  refine ⟨hK, ?_⟩
  have h1 := constructible_cone (q := q) hS.2 fun t ht hqt =>
    hq (ht.2 ⟨q, subset_convexHull ℝ _ hqt, rfl⟩)
  rw [hf]
  convert h1

end Tri

/-! ## Arcs and discs -/

section Discs

variable {W : Type*} [TopologicalSpace W]

/-- `A` is an arc: it is homeomorphic to a segment. -/
def IsArc (A : Set W) : Prop := Nonempty (Icc (0 : ℝ) 1 ≃ₜ A)

/-- `D` is a disc: it is homeomorphic to the closed unit disc. -/
def IsDisc (D : Set W) : Prop :=
  Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D)

/-- **Triangulated discs are constructible**: the statement. The notes quote it from Benedetti
([v2, 3.3]). It is proved in `DetCofPos/Disc/Sphere.lean`, theorem `discStatement`. -/
def DiscStatement : Prop :=
  ∀ (d : ℕ) (L : SimplicialComplex ℝ (Fin d → ℝ)), L.faces.Finite → IsDisc L.space →
    Constructible 3 L.faces

theorem IsArc.isPreconnected {A : Set W} (h : IsArc A) : IsPreconnected A := by
  obtain ⟨h⟩ := h
  have h1 : IsPreconnected (univ : Set A) := by
    rw [← h.surjective.range_eq, ← image_univ]
    exact (isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc).isPreconnected_univ.image _
      h.continuous.continuousOn
  have h2 := h1.image _ continuous_subtype_val.continuousOn
  rwa [image_univ, Subtype.range_coe] at h2

theorem IsArc.nontrivial {A : Set W} (h : IsArc A) : A.Nontrivial := by
  obtain ⟨h⟩ := h
  refine ⟨h ⟨0, by simp⟩, (h _).2, h ⟨1, by simp⟩, (h _).2, fun h1 => ?_⟩
  have h2 := congrArg Subtype.val (h.injective (Subtype.ext h1))
  exact zero_ne_one h2

end Discs

namespace Tri

variable {W : Type*} [TopologicalSpace W] {𝒯 : Tri W}

/-- The part of the space of `K` over a union `A` of simplices is homeomorphic to `A`. -/
theorem Sub.nonempty_homeomorph [T2Space W] {A : Set W} (hA : 𝒯.Sub A) :
    Nonempty ((restrict 𝒯.K (𝒯.K.space ∩ 𝒯.θ ⁻¹' A)).space ≃ₜ A) ∧
      (restrict 𝒯.K (𝒯.K.space ∩ 𝒯.θ ⁻¹' A)).faces = 𝒯.faces A := by
  have hfaces : (restrict 𝒯.K (𝒯.K.space ∩ 𝒯.θ ⁻¹' A)).faces = 𝒯.faces A := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, image_subset_iff.2 (h2.trans inter_subset_right)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, subset_inter (𝒯.K.convexHull_subset_space h1) (image_subset_iff.1 h2)⟩
  refine ⟨?_, hfaces⟩
  set L := restrict 𝒯.K (𝒯.K.space ∩ 𝒯.θ ⁻¹' A) with hL
  have hsub : L.space ⊆ 𝒯.K.space := iUnion₂_mono' fun s hs => ⟨s, hs.1, subset_rfl⟩
  have hmaps : MapsTo 𝒯.θ L.space A := by
    intro z hz
    obtain ⟨s, hs, hz⟩ := SimplicialComplex.mem_space_iff.1 hz
    exact (hs.2 hz).2
  have hcomp : IsCompact L.space := by
    have h1 : L.faces.Finite := 𝒯.finite.subset fun _ h => h.1
    exact h1.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have hbij : BijOn 𝒯.θ L.space A := by
    refine ⟨hmaps, 𝒯.inj.mono hsub, fun x hx => ?_⟩
    obtain ⟨s, hs, ⟨z, hz, rfl⟩, h2⟩ := hA x hx
    exact ⟨z, L.convexHull_subset_space (hfaces ▸ ⟨hs, h2⟩ : s ∈ L.faces) hz, rfl⟩
  let _ := isCompact_iff_compactSpace.1 hcomp
  have hcont : Continuous (hbij.equiv 𝒯.θ) :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 (𝒯.cont.mono hsub)) _
  exact ⟨hcont.homeoOfEquivCompactToT2⟩

/-- A triangle does not embed in an arc. -/
theorem not_injOn_triangle {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (h3 : 3 ≤ s.card) (g : E → ℝ) (hg : ContinuousOn g (convexHull ℝ (s : Set E))) :
    ¬ InjOn g (convexHull ℝ (s : Set E)) := by
  classical
  intro hinj
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h3
  -- three vertices, the middle one for the values of `g`
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht
  have key : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → c ≠ b → g a ≤ g b → g b ≤ g c → False := by
    intro a ha b hb c hc hab hcb h1 h2
    have hsub : segment ℝ a c ⊆ convexHull ℝ (s : Set E) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hc)
    have hconn : IsPreconnected (segment ℝ a c) := (convex_segment a c).isPreconnected
    obtain ⟨z, hz, hzb⟩ := hconn.intermediate_value (left_mem_segment ℝ a c)
      (right_mem_segment ℝ a c) (hg.mono hsub) ⟨h1, h2⟩
    have h3 : z = b := hinj (hsub hz) (subset_convexHull ℝ _ hb) hzb
    subst h3
    have h4 := (hs.convexHull_inter (t₁ := {a, c}) (t₂ := {z}) (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (by simpa using hb))
    have h5 : z ∈ convexHull ℝ (({a, c} : Finset E) : Set E) ∩ convexHull ℝ (({z} : Finset E) :
        Set E) := by
      refine ⟨?_, by simp⟩
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]; exact hz
    rw [← h4] at h5
    have h6 : (({a, c} : Finset E) : Set E) ∩ (({z} : Finset E) : Set E) = ∅ := by
      ext x
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
        mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl)
      · exact hab
      · exact hcb
    rw [h6, convexHull_empty] at h5
    exact h5
  have ha := hts (show a ∈ ({a, b, c} : Finset E) by simp)
  have hb := hts (show b ∈ ({a, b, c} : Finset E) by simp)
  have hc := hts (show c ∈ ({a, b, c} : Finset E) by simp)
  rcases le_total (g a) (g b) with h1 | h1 <;> rcases le_total (g b) (g c) with h2 | h2 <;>
    rcases le_total (g a) (g c) with h4 | h4
  · exact key a ha b hb c hc hab hbc.symm h1 h2
  · exact key a ha b hb c hc hab hbc.symm h1 h2
  · exact key a ha c hc b hb hac hbc h4 h2
  · exact key c hc a ha b hb hac.symm hab.symm h4 h1
  · exact key b hb a ha c hc hab.symm hac.symm h1 h4
  · exact key b hb c hc a ha hbc hac h2 h4
  · exact key c hc b hb a ha hbc.symm hab h2 h1
  · exact key c hc b hb a ha hbc.symm hab h2 h1

/-- A triangulated arc is a graph. -/
theorem isGraph_arc {A : Set W} (hA : 𝒯.Sub A) (h : IsArc A) : 𝒯.IsGraph A := by
  refine ⟨hA, fun s hs => ?_⟩
  by_contra! h3
  obtain ⟨h⟩ := h
  classical
  set g : (Fin 𝒯.d → ℝ) → ℝ := fun z => if hz : 𝒯.θ z ∈ A then (h.symm ⟨𝒯.θ z, hz⟩ : ℝ) else 0
    with hg
  have hsub : ∀ z ∈ convexHull ℝ (s : Set (Fin 𝒯.d → ℝ)), 𝒯.θ z ∈ A := fun z hz =>
    hs.2 ⟨z, hz, rfl⟩
  have hθ := 𝒯.cont.mono (𝒯.K.convexHull_subset_space hs.1)
  refine not_injOn_triangle (𝒯.K.indep hs.1) h3 g ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : convexHull ℝ (s : Set (Fin 𝒯.d → ℝ)) =>
        (h.symm ⟨𝒯.θ z, hsub z z.2⟩ : ℝ) :=
      continuous_subtype_val.comp (h.symm.continuous.comp
        (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hθ) _))
    refine h1.congr fun z => ?_
    simp only [hg, Set.domRestrict_apply, dif_pos (hsub z z.2)]
  · intro z hz y hy hzy
    simp only [hg, dif_pos (hsub z hz), dif_pos (hsub y hy)] at hzy
    have h1 := congrArg Subtype.val (h.symm.injective (Subtype.ext hzy))
    exact 𝒯.inj (𝒯.K.convexHull_subset_space hs.1 hz) (𝒯.K.convexHull_subset_space hs.1 hy) h1

end Tri

end DetCofPos
