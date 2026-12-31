import DetCofPos.PL

/-!
# Barycentric coordinates on a simplicial complex

A point `x` of the space of a simplicial complex `K` has barycentric coordinates `coord K x v`,
where `v` runs over the vertices. They do not depend on the simplex of `K` that contains `x`.

* `coord_eq`: this independence.
* `exists_carrier`: the vertices with a positive coordinate form a simplex of `K`, the carrier of
  `x`.
* `coord_combo`: the coordinates are affine on each simplex.
* `continuousOn_coord`: they are continuous on the space of a finite complex.

No cited result is used.
-/

open Set Geometry Filter Topology

namespace DetCofPos

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E} {s t : Finset E}
  {w w' : E → ℝ} {x y : E}

/-- Two families of weights on affinely independent points with the same sum and the same
barycentre are equal. -/
theorem weights_unique (hs : AffineIndependent ℝ ((↑) : s → E))
    (h1 : ∑ v ∈ s, w v = ∑ v ∈ s, w' v) (h2 : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) :
    ∀ v ∈ s, w v = w' v := by
  have e1 : ∑ v ∈ s, (w v - w' v) = 0 := by rw [Finset.sum_sub_distrib, h1, sub_self]
  have e2 : ∑ v ∈ s, (w v - w' v) • v = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_self]
  exact fun v hv => sub_eq_zero.1 (hs.eq_zero_of_sum_eq_zero_subtype e1 e2 v hv)

/-- `w` is a family of weights with support in `s` and barycentre `x`. -/
structure IsWeight (s : Finset E) (w : E → ℝ) (x : E) : Prop where
  nonneg : ∀ v, 0 ≤ w v
  zero : ∀ v ∉ s, w v = 0
  sum : ∑ v ∈ s, w v = 1
  bary : ∑ v ∈ s, w v • v = x

theorem IsWeight.mem (h : IsWeight s w x) : x ∈ convexHull ℝ (s : Set E) :=
  Finset.mem_convexHull'.2 ⟨w, fun v _ => h.nonneg v, h.sum, h.bary⟩

theorem exists_isWeight (hx : x ∈ convexHull ℝ (s : Set E)) : ∃ w, IsWeight s w x := by
  classical
  obtain ⟨w, h0, h1, h2⟩ := Finset.mem_convexHull'.1 hx
  refine ⟨fun v => if v ∈ s then w v else 0, fun v => ?_, fun v hv => if_neg hv, ?_, ?_⟩
  · split_ifs with h
    · exact h0 v h
    · exact le_rfl
  · rw [← h1]; exact Finset.sum_congr rfl fun v hv => if_pos hv
  · rw [← h2]; exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]

theorem IsWeight.mono (h : IsWeight s w x) (hst : s ⊆ t) : IsWeight t w x := by
  refine ⟨h.nonneg, fun v hv => h.zero v fun h' => hv (hst h'), ?_, ?_⟩
  · rw [← h.sum]; exact (Finset.sum_subset hst fun v _ hv => h.zero v hv).symm
  · rw [← h.bary]
    exact (Finset.sum_subset hst fun v _ hv => by rw [h.zero v hv, zero_smul]).symm

theorem IsWeight.unique (hs : s ∈ K.faces) (ht : t ∈ K.faces) (h : IsWeight s w x)
    (h' : IsWeight t w' x) : w = w' := by
  classical
  have hst : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]; exact ⟨h.mem, h'.mem⟩
  obtain ⟨u, hu⟩ := exists_isWeight hst
  have key : ∀ {r : Finset E} {z : E → ℝ}, r ∈ K.faces → s ∩ t ⊆ r → IsWeight r z x → z = u := by
    intro r z hr hsub hz
    have hu' := hu.mono hsub
    funext v
    by_cases hv : v ∈ r
    · exact weights_unique (K.indep hr) (hz.sum.trans hu'.sum.symm) (hz.bary.trans hu'.bary.symm)
        v hv
    · rw [hz.zero v hv, hu'.zero v hv]
  rw [key hs Finset.inter_subset_left h, key ht Finset.inter_subset_right h']

open Classical in
/-- The barycentric coordinates of the points of the space of `K`. -/
noncomputable def coord (K : SimplicialComplex ℝ E) (x : E) : E → ℝ :=
  if h : ∃ s ∈ K.faces, ∃ w, IsWeight s w x then h.choose_spec.2.choose else 0

theorem coord_eq (hs : s ∈ K.faces) (h : IsWeight s w x) : coord K x = w := by
  have h' : ∃ s ∈ K.faces, ∃ w, IsWeight s w x := ⟨s, hs, w, h⟩
  rw [coord, dif_pos h']
  exact IsWeight.unique h'.choose_spec.1 hs h'.choose_spec.2.choose_spec h

theorem coord_weight (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E)) :
    IsWeight s (coord K x) x := by
  obtain ⟨w, hw⟩ := exists_isWeight hx
  rwa [coord_eq hs hw]

theorem coord_nonneg (K : SimplicialComplex ℝ E) (x v : E) : 0 ≤ coord K x v := by
  classical
  rw [coord]
  split_ifs with h
  · exact h.choose_spec.2.choose_spec.nonneg v
  · exact le_rfl

theorem coord_eq_zero (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E)) {v : E}
    (hv : v ∉ s) : coord K x v = 0 := (coord_weight hs hx).zero v hv

/-- The vertices with a positive coordinate form a simplex: the carrier of `x`. -/
theorem exists_carrier (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, IsWeight s (coord K x) x ∧ ∀ v, 0 < coord K x v ↔ v ∈ s := by
  classical
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
  have h := coord_weight ht hxt
  have h1 : ∀ v, 0 < coord K x v ↔ v ∈ t.filter fun v => 0 < coord K x v := by
    intro v
    rw [Finset.mem_filter]
    refine ⟨fun h2 => ⟨?_, h2⟩, fun h2 => h2.2⟩
    by_contra h3
    exact h2.ne' (h.zero v h3)
  have h0 : ∀ v ∉ t.filter fun v => 0 < coord K x v, coord K x v = 0 := fun v hv =>
    le_antisymm (not_lt.1 fun h2 => hv ((h1 v).1 h2)) (coord_nonneg K x v)
  have h2 : IsWeight (t.filter fun v => 0 < coord K x v) (coord K x) x := by
    refine ⟨coord_nonneg K x, h0, ?_, ?_⟩
    · rw [← h.sum]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => h0 v hv
    · refine Eq.trans ?_ h.bary
      exact Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => by rw [h0 v hv, zero_smul]
  refine ⟨_, K.down_closed ht (Finset.filter_subset _ _) ?_, h2, h1⟩
  by_contra h3
  rw [Finset.not_nonempty_iff_eq_empty] at h3
  have h4 := h2.sum
  rw [h3, Finset.sum_empty] at h4
  exact zero_ne_one h4

/-- The coordinates are affine on each simplex. -/
theorem coord_combo (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E))
    (hy : y ∈ convexHull ℝ (s : Set E)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (v : E) : coord K (a • x + b • y) v = a * coord K x v + b * coord K y v := by
  have h1 := coord_weight hs hx
  have h2 := coord_weight hs hy
  have h : IsWeight s (fun v => a * coord K x v + b * coord K y v) (a • x + b • y) := by
    refine ⟨fun v => add_nonneg (mul_nonneg ha (h1.nonneg v)) (mul_nonneg hb (h2.nonneg v)),
      fun v hv => by rw [h1.zero v hv, h2.zero v hv, mul_zero, mul_zero, add_zero], ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1.sum, h2.sum, mul_one,
        mul_one, hab]
    · simp only [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h1.bary, h2.bary]
  rw [coord_eq hs h]

theorem isWeight_vertex [DecidableEq E] (v : E) :
    IsWeight {v} (fun u => if u = v then 1 else 0) v := by
  refine ⟨fun u => ?_, fun u hu => if_neg fun h => hu (Finset.mem_singleton.2 h), ?_, ?_⟩
  · split_ifs <;> norm_num
  · rw [Finset.sum_singleton, if_pos rfl]
  · rw [Finset.sum_singleton, if_pos rfl, one_smul]

theorem coord_self {v : E} (hv : {v} ∈ K.faces) : coord K v v = 1 := by
  classical
  rw [coord_eq hv (isWeight_vertex v)]; exact if_pos rfl

theorem coord_ne {u v : E} (hv : {v} ∈ K.faces) (h : u ≠ v) : coord K v u = 0 := by
  classical
  rw [coord_eq hv (isWeight_vertex v)]; exact if_neg h

theorem singleton_mem_faces {v : E} (hs : s ∈ K.faces) (hv : v ∈ s) : {v} ∈ K.faces :=
  K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

/-- Two points of the space with the same coordinates are equal. -/
theorem eq_of_coord_eq (hx : x ∈ K.space) (hy : y ∈ K.space) (h : coord K x = coord K y) :
    x = y := by
  obtain ⟨s, hs, h1, h2⟩ := exists_carrier hx
  obtain ⟨t, ht, h3, h4⟩ := exists_carrier hy
  have h5 : s = t := by ext v; rw [← h2, ← h4, h]
  rw [← h1.bary, ← h3.bary, h5, h]

end Algebra

section Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {s : Finset E}

theorem continuousOn_coord_hull (hs : s ∈ K.faces) (v : E) :
    ContinuousOn (fun x => coord K x v) (convexHull ℝ (s : Set E)) := by
  classical
  by_cases hv : v ∈ s
  swap
  · exact continuousOn_const.congr fun x hx => coord_eq_zero hs hx hv
  set Θ : (s → ℝ) → E := fun w => ∑ i, w i • (i : E) with hΘ
  have hΘc : Continuous Θ := by fun_prop
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  refine ⟨Θ '' (stdSimplex ℝ s ∩ {w | w ⟨v, hv⟩ ∈ C}), ?_, ?_⟩
  · exact (((isCompact_stdSimplex ℝ s).inter_right (hC.preimage (continuous_apply _))).image
      hΘc).isClosed
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := coord_weight hs h2
      refine ⟨⟨fun i => coord K x i, ⟨⟨fun i => h3.nonneg i, ?_⟩, h1⟩, ?_⟩, h2⟩
      · rw [← h3.sum]; exact Finset.sum_coe_sort s (coord K x)
      · rw [hΘ]
        exact (Finset.sum_coe_sort s fun u => coord K x u • u).trans h3.bary
    · rintro ⟨⟨w, ⟨⟨h0, h1⟩, hC'⟩, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      set W : E → ℝ := fun u => if h : u ∈ s then w ⟨u, h⟩ else 0 with hW
      have hWi : ∀ i : s, W i = w i := fun i => by simp [hW]
      have h3 : IsWeight s W (Θ w) := by
        refine ⟨fun u => ?_, fun u hu => dif_neg hu, ?_, ?_⟩
        · simp only [hW]; split_ifs with h
          · exact h0 _
          · exact le_rfl
        · rw [← h1, ← Finset.sum_coe_sort s W]
          exact Finset.sum_congr rfl fun i _ => hWi i
        · rw [hΘ, ← Finset.sum_coe_sort s fun u => W u • u]
          exact Finset.sum_congr rfl fun i _ => by rw [hWi i]
      rw [mem_preimage, coord_eq hs h3, hWi ⟨v, hv⟩]
      exact hC'

/-- The coordinates are continuous on the space of a finite complex. -/
theorem continuousOn_coord (hK : K.faces.Finite) (v : E) :
    ContinuousOn (fun x => coord K x v) K.space := by
  have := hK.to_subtype
  have h : K.space = ⋃ s : K.faces, convexHull ℝ (s.1 : Set E) := by
    ext x; rw [SimplicialComplex.mem_space_iff]; simp
  rw [h]
  exact (locallyFinite_of_finite _).continuousOn_iUnion
    (fun s => (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
    fun s => continuousOn_coord_hull s.2 v

end Topology

end DetCofPos
