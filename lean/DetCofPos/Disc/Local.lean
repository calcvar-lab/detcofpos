import DetCofPos.Disc.Coord
import DetCofPos.Disc.Square

/-!
# The combinatorial properties of a triangulated disc

`K` is a finite simplicial complex whose space is a disc, given by a chart `C` on the unit square.

* `SqChart.card_le_three`: the simplices are vertices, edges and triangles.
* `SqChart.exists_edge`, `SqChart.exists_triangle`: every vertex belongs to an edge, and every edge
  to a triangle.
* `SqChart.at_most_two`: an edge belongs to at most two triangles.
* `SqChart.exists_boundary`: some edge belongs to one triangle only.
* `SqChart.link`: the link of a vertex is connected.
* `SqChart.connected_vertices`: the graph of the edges is connected.

The first, fourth and fifth properties follow from invariance of domain, the others from
connectedness. No cited result is used.
-/

open Set Geometry Filter Topology

namespace DetCofPos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points of a segment near its end `x`. -/
theorem frequently_segment {X : Set E} {x y : E} (hxy : x ≠ y) {P : E → Prop}
    (hX : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • x + t • y ∈ X)
    (hP : ∀ t ∈ Ioo (0 : ℝ) 1, P ((1 - t) • x + t • y)) : ∃ᶠ z in 𝓝[X \ {x}] x, P z := by
  have h : Tendsto (fun t : ℝ => (1 - t) • x + t • y) (𝓝[Ioo 0 1] 0) (𝓝[X \ {x}] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun t : ℝ => (1 - t) • x + t • y := by fun_prop
      have h2 := h1.tendsto 0
      rw [sub_zero, one_smul, zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ⟨hX t ht, fun h => ?_⟩
      rw [mem_singleton_iff] at h
      have h1 : t • (y - x) = 0 := by
        have h2 : (1 - t) • x + t • y = x + t • (y - x) := by module
        rw [h2] at h
        exact add_eq_left.1 h
      rcases smul_eq_zero.1 h1 with h2 | h2
      · exact ht.1.ne' h2
      · exact hxy (sub_eq_zero.1 h2).symm
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
  refine h.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht using hP t ht

variable {K : SimplicialComplex ℝ E}

theorem IsWeight.exists_ne {s : Finset E} {w : E → ℝ} {y v : E} (h : IsWeight s w y) (hv : v ∈ s)
    (hyv : y ≠ v) : ∃ u ∈ s, u ≠ v := by
  by_contra! h5
  have h6 : s = {v} := Finset.eq_singleton_iff_unique_mem.2 ⟨hv, h5⟩
  subst h6
  have h7 := h.sum
  have h8 := h.bary
  rw [Finset.sum_singleton] at h7 h8
  exact hyv (by rw [← h8, h7, one_smul])

/-- The points of a segment that joins two points of a simplex. -/
theorem segment_mem_hull {s : Finset E} {x y : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (hy : y ∈ convexHull ℝ (s : Set E)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (1 - t) • x + t • y ∈ convexHull ℝ (s : Set E) :=
  convex_convexHull ℝ _ hx hy (by linarith [ht.2]) ht.1.le (by ring)

theorem coord_segment {s : Finset E} (hs : s ∈ K.faces) {x y : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hy : y ∈ convexHull ℝ (s : Set E)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (v : E) :
    coord K ((1 - t) • x + t • y) v = (1 - t) * coord K x v + t * coord K y v :=
  coord_combo hs hx hy (by linarith [ht.2]) ht.1.le (by ring) v

/-! ### Sums of coordinates -/

open Classical in
/-- The vertices of a finite complex. -/
noncomputable def verts (hK : K.faces.Finite) : Finset E := hK.toFinset.biUnion id

theorem mem_verts (hK : K.faces.Finite) {v : E} : v ∈ verts hK ↔ {v} ∈ K.faces := by
  classical
  simp only [verts, Finset.mem_biUnion, Finite.mem_toFinset, id]
  exact ⟨fun ⟨s, hs, hv⟩ => singleton_mem_faces hs hv, fun h => ⟨_, h, Finset.mem_singleton_self v⟩⟩

theorem sum_coord_pos (hK : K.faces.Finite) (P : E → Prop) [DecidablePred P] {x : E}
    (hx : x ∈ K.space) :
    0 < ∑ u ∈ (verts hK).filter P, coord K x u ↔ ∃ u, P u ∧ 0 < coord K x u := by
  rw [Finset.sum_pos_iff_of_nonneg fun u _ => coord_nonneg K x u]
  constructor
  · rintro ⟨u, hu, h⟩; exact ⟨u, (Finset.mem_filter.1 hu).2, h⟩
  · rintro ⟨u, hu, h⟩
    obtain ⟨s, hs, -, h1⟩ := exists_carrier hx
    exact ⟨u, Finset.mem_filter.2
      ⟨(mem_verts hK).2 (singleton_mem_faces hs ((h1 u).1 h)), hu⟩, h⟩

theorem continuousOn_sum_coord (hK : K.faces.Finite) (P : E → Prop) [DecidablePred P] :
    ContinuousOn (fun x => ∑ u ∈ (verts hK).filter P, coord K x u) K.space :=
  continuousOn_finsetSum _ fun u _ => continuousOn_coord hK u

theorem coord_pos_mem_nhds (hK : K.faces.Finite) {x v : E} (hx : x ∈ K.space)
    (h : 0 < coord K x v) : {y | 0 < coord K y v} ∈ 𝓝[K.space] x :=
  (continuousOn_coord hK v x hx).eventually (lt_mem_nhds h)

/-! ### Connectedness -/

namespace SqChart

variable (C : SqChart K.space) (hK : K.faces.Finite)

include C hK

/-- **The link of a vertex is connected.** -/
theorem link [DecidableEq E] {v : E} {A : Set E}
    (hA : ∀ t ∈ K.faces, v ∈ t → ∀ u ∈ t, ∀ w ∈ t, u ≠ v → w ≠ v → u ∈ A → w ∈ A) {u₁ u₂ : E}
    (h1 : {v, u₁} ∈ K.faces) (hu1 : u₁ ≠ v) (hA1 : u₁ ∈ A) (h2 : {v, u₂} ∈ K.faces)
    (hu2 : u₂ ≠ v) : u₂ ∈ A := by
  classical
  by_contra hA2
  have hv : v ∈ K.space := K.subset_space h1 (by simp)
  have hvf : {v} ∈ K.faces := singleton_mem_faces h1 (by simp)
  set S : (E → Prop) → E → ℝ := fun P y =>
    min (coord K y v) (∑ u ∈ (verts hK).filter P, coord K y u) with hS
  have hSc : ∀ P, ContinuousOn (S P) K.space := fun P =>
    ContinuousOn.inf (continuousOn_coord hK v) (continuousOn_sum_coord hK P)
  have hSpos : ∀ P, ∀ y ∈ K.space, 0 < S P y ↔ 0 < coord K y v ∧ ∃ u, P u ∧ 0 < coord K y u :=
    fun P y hy => by rw [hS]; simp only [lt_min_iff, sum_coord_pos hK P hy]
  have hfreq : ∀ (P : E → Prop) (u : E), {v, u} ∈ K.faces → u ≠ v → P u →
      ∃ᶠ y in 𝓝[K.space \ {v}] v, 0 < S P y := by
    intro P u hu huv hPu
    have m1 : v ∈ convexHull ℝ (({v, u} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
    have m2 : u ∈ convexHull ℝ (({v, u} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
    have huf : {u} ∈ K.faces := singleton_mem_faces hu (by simp)
    have hX : ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • v + t • u ∈ K.space := fun t ht =>
      K.convexHull_subset_space hu (segment_mem_hull m1 m2 ht)
    refine frequently_segment huv.symm hX fun t ht => (hSpos P _ (hX t ht)).2 ⟨?_, u, hPu, ?_⟩
    · rw [coord_segment hu m1 m2 ht, coord_self hvf, coord_ne huf huv.symm]; linarith [ht.2]
    · rw [coord_segment hu m1 m2 ht, coord_self huf, coord_ne hvf huv]; linarith [ht.1]
  refine C.not_separated hv (hSc fun u => u ∈ A ∧ u ≠ v) (hSc fun u => u ∉ A ∧ u ≠ v)
    (coord_pos_mem_nhds hK hv (by rw [coord_self hvf]; exact one_pos)) ?_ ?_
    (hfreq _ u₁ h1 hu1 ⟨hA1, hu1⟩) (hfreq _ u₂ h2 hu2 ⟨hA2, hu2⟩)
  · intro y hy hyX hyv
    obtain ⟨s, hs, h3, h4⟩ := exists_carrier hyX
    obtain ⟨u, hu, huv⟩ := h3.exists_ne ((h4 v).1 hy) hyv
    by_cases huA : u ∈ A
    · exact Or.inl ((hSpos _ y hyX).2 ⟨hy, u, ⟨huA, huv⟩, (h4 u).2 hu⟩)
    · exact Or.inr ((hSpos _ y hyX).2 ⟨hy, u, ⟨huA, huv⟩, (h4 u).2 hu⟩)
  · intro y hy hyX h3 h4
    obtain ⟨-, u, ⟨huA, huv⟩, hu⟩ := (hSpos _ y hyX).1 h3
    obtain ⟨-, w, ⟨hwA, hwv⟩, hw⟩ := (hSpos _ y hyX).1 h4
    obtain ⟨s, hs, -, h5⟩ := exists_carrier hyX
    exact hwA (hA s hs ((h5 v).1 hy) u ((h5 u).1 hu) w ((h5 w).1 hw) huv hwv huA)

/-- **Every edge belongs to a triangle.** -/
theorem exists_triangle [DecidableEq E] {a b : E} (hab : a ≠ b) (h : {a, b} ∈ K.faces) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ {a, b, c} ∈ K.faces := by
  by_contra! hno
  have haf : {a} ∈ K.faces := singleton_mem_faces h (by simp)
  have hbf : {b} ∈ K.faces := singleton_mem_faces h (by simp)
  have m1 : a ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  have m2 : b ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  -- a point with positive coordinates at `a` and `b` is on the edge
  have hcar : ∀ y ∈ K.space, 0 < coord K y a → 0 < coord K y b →
      IsWeight {a, b} (coord K y) y := by
    intro y hy h1 h2
    obtain ⟨s, hs, h3, h4⟩ := exists_carrier hy
    have h5 : s = {a, b} := by
      refine Finset.Subset.antisymm (fun c hc => ?_) fun z hz => ?_
      · by_contra h6
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h6
        refine hno c h6.1 h6.2 (K.down_closed hs (fun z hz => ?_) (by simp))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [(h4 _).1 h1, (h4 _).1 h2, hc]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [(h4 _).1 h1, (h4 _).1 h2]
    rwa [h5] at h3
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  set m : E := (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b with hm
  have mm : m ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := segment_mem_hull m1 m2 h2
  have hmX : m ∈ K.space := K.convexHull_subset_space h mm
  have ca : coord K m a = 1 / 2 := by
    rw [hm, coord_segment h m1 m2 h2, coord_self haf, coord_ne hbf hab]; norm_num
  have cb : coord K m b = 1 / 2 := by
    rw [hm, coord_segment h m1 m2 h2, coord_self hbf, coord_ne haf hab.symm]; norm_num
  have hma : m ≠ a := fun h3 => by rw [h3, coord_self haf] at ca; norm_num at ca
  have hmb : m ≠ b := fun h3 => by rw [h3, coord_self hbf] at cb; norm_num at cb
  have c1 := (continuousOn_coord hK a).sub (continuousOn_coord hK b)
  have c2 := (continuousOn_coord hK b).sub (continuousOn_coord hK a)
  refine C.not_separated hmX c1 c2 (inter_mem
    (coord_pos_mem_nhds hK hmX (by rw [ca]; norm_num : 0 < coord K m a))
    (coord_pos_mem_nhds hK hmX (by rw [cb]; norm_num : 0 < coord K m b))) ?_ ?_ ?_ ?_
  · rintro y ⟨h3, h4⟩ hyX hym
    rcases lt_trichotomy (coord K y a) (coord K y b) with h5 | h5 | h5
    · exact Or.inr (sub_pos.2 h5)
    · exfalso
      have h6 := hcar y hyX h3 h4
      have h7 := h6.sum
      have h8 := h6.bary
      rw [Finset.sum_pair hab] at h7 h8
      have e1 : coord K y a = 1 - 1 / 2 := by linarith
      have e2 : coord K y b = 1 / 2 := by linarith
      rw [e1, e2] at h8
      exact hym h8.symm
    · exact Or.inl (sub_pos.2 h5)
  · intro y _ _ h3 h4
    simp only [Pi.sub_apply] at h3 h4
    linarith
  · refine frequently_segment hma (fun t ht => K.convexHull_subset_space h
      (segment_mem_hull mm m1 ht)) fun t ht => ?_
    simp only [Pi.sub_apply]
    rw [coord_segment h mm m1 ht, coord_segment h mm m1 ht, ca, cb, coord_self haf,
      coord_ne haf hab.symm]
    linarith [ht.1]
  · refine frequently_segment hmb (fun t ht => K.convexHull_subset_space h
      (segment_mem_hull mm m2 ht)) fun t ht => ?_
    simp only [Pi.sub_apply]
    rw [coord_segment h mm m2 ht, coord_segment h mm m2 ht, ca, cb, coord_self hbf,
      coord_ne hbf hab]
    linarith [ht.1]

/-- **Every vertex belongs to an edge.** -/
theorem exists_edge [DecidableEq E] {v : E} (hv : {v} ∈ K.faces) :
    ∃ u, u ≠ v ∧ {v, u} ∈ K.faces := by
  by_contra! hno
  have hvX : v ∈ K.space := K.subset_space hv (by simp)
  have hne := C.neBot hvX
  have hN := nhdsWithin_mono v (sdiff_subset (s := K.space) (t := {v}))
    (coord_pos_mem_nhds hK hvX (by rw [coord_self hv]; exact one_pos : 0 < coord K v v))
  obtain ⟨y, hy, hyX⟩ := Filter.nonempty_of_mem (inter_mem hN self_mem_nhdsWithin)
  obtain ⟨s, hs, h3, h4⟩ := exists_carrier hyX.1
  obtain ⟨u, hu, huv⟩ := h3.exists_ne ((h4 v).1 hy) hyX.2
  refine hno u huv (K.down_closed hs (fun z hz => ?_) (by simp))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  exacts [(h4 _).1 hy, hu]

/-- **The graph of the edges is connected.** -/
theorem connected_vertices {A : Set E}
    (hA : ∀ s ∈ K.faces, ∀ u ∈ s, ∀ w ∈ s, u ∈ A → w ∈ A) {v₁ v₂ : E} (h1 : {v₁} ∈ K.faces)
    (hA1 : v₁ ∈ A) (h2 : {v₂} ∈ K.faces) : v₂ ∈ A := by
  classical
  by_contra hA2
  obtain ⟨u₁, hu₁, e1⟩ := continuousOn_iff'.1 (continuousOn_sum_coord hK (· ∈ A)) (Ioi 0) isOpen_Ioi
  obtain ⟨u₂, hu₂, e2⟩ := continuousOn_iff'.1 (continuousOn_sum_coord hK (· ∉ A)) (Ioi 0) isOpen_Ioi
  have m1 : ∀ y ∈ K.space, y ∈ u₁ ↔ ∃ u, u ∈ A ∧ 0 < coord K y u := fun y hy => by
    rw [← sum_coord_pos hK (· ∈ A) hy]
    exact ⟨fun h => (e1.symm.subset ⟨h, hy⟩).1, fun h => (e1.subset ⟨h, hy⟩).1⟩
  have m2 : ∀ y ∈ K.space, y ∈ u₂ ↔ ∃ u, u ∉ A ∧ 0 < coord K y u := fun y hy => by
    rw [← sum_coord_pos hK (· ∉ A) hy]
    exact ⟨fun h => (e2.symm.subset ⟨h, hy⟩).1, fun h => (e2.subset ⟨h, hy⟩).1⟩
  have hv1 : v₁ ∈ K.space := K.subset_space h1 (by simp)
  have hv2 : v₂ ∈ K.space := K.subset_space h2 (by simp)
  obtain ⟨y, hy, hy1, hy2⟩ := C.isPreconnected u₁ u₂ hu₁ hu₂ (fun y hy => by
      obtain ⟨s, hs, -, h4⟩ := exists_carrier hy
      obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces hs
      by_cases huA : u ∈ A
      · exact Or.inl ((m1 y hy).2 ⟨u, huA, (h4 u).2 hu⟩)
      · exact Or.inr ((m2 y hy).2 ⟨u, huA, (h4 u).2 hu⟩))
    ⟨v₁, hv1, (m1 v₁ hv1).2 ⟨v₁, hA1, by rw [coord_self h1]; exact one_pos⟩⟩
    ⟨v₂, hv2, (m2 v₂ hv2).2 ⟨v₂, hA2, by rw [coord_self h2]; exact one_pos⟩⟩
  obtain ⟨u, huA, hu⟩ := (m1 y hy).1 hy1
  obtain ⟨w, hwA, hw⟩ := (m2 y hy).1 hy2
  obtain ⟨s, hs, -, h4⟩ := exists_carrier hy
  exact hwA (hA s hs u ((h4 u).1 hu) w ((h4 w).1 hw) huA)

end SqChart

/-! ### Invariance of domain -/

section Domain

variable [DecidableEq E] {a b c c₁ c₂ c₃ : E}

theorem isWeight_triple (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ = 1) :
    IsWeight {a, b, c} (fun v => if v = a then α else if v = b then β else if v = c then γ else 0)
      (α • a + β • b + γ • c) := by
  have ha : a ∉ ({b, c} : Finset E) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset E) := by simp [hbc]
  refine ⟨fun v => ?_, fun v hv => ?_, ?_, ?_⟩
  · split_ifs
    exacts [hα, hβ, hγ, le_rfl]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [if_neg hv.1, if_neg hv.2.1, if_neg hv.2.2]
  · rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton, if_pos rfl,
      if_neg hab.symm, if_pos rfl, if_neg hac.symm, if_neg hbc.symm, if_pos rfl]
    linarith
  · rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton, if_pos rfl,
      if_neg hab.symm, if_pos rfl, if_neg hac.symm, if_neg hbc.symm, if_pos rfl]
    abel

/-- The coordinates of a point of a triangle of `K`. -/
theorem coord_triple (h : {a, b, c} ∈ K.faces) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h1 : α + β + γ = 1) :
    α • a + β • b + γ • c ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) ∧
      coord K (α • a + β • b + γ • c) a = α ∧ coord K (α • a + β • b + γ • c) b = β ∧
      coord K (α • a + β • b + γ • c) c = γ ∧
      ∀ v, v ≠ a → v ≠ b → v ≠ c → coord K (α • a + β • b + γ • c) v = 0 := by
  have h2 := isWeight_triple hab hac hbc hα hβ hγ h1
  refine ⟨h2.mem, ?_, ?_, ?_, fun v h3 h4 h5 => ?_⟩
  · rw [coord_eq h h2]; exact if_pos rfl
  · rw [coord_eq h h2]; exact (if_neg hab.symm).trans (if_pos rfl)
  · rw [coord_eq h h2]
    exact (if_neg hac.symm).trans ((if_neg hbc.symm).trans (if_pos rfl))
  · rw [coord_eq h h2]; exact (if_neg h3).trans ((if_neg h4).trans (if_neg h5))

/-- Two triangles with a common edge `[a, b]`, parametrized by a square. -/
noncomputable def kite (a b c₁ c₂ : E) (p : ℝ × ℝ) : E :=
  ((1 - |p.2| - p.1) / 2) • a + ((1 - |p.2| + p.1) / 2) • b +
    (max p.2 0 • c₁ + max (-p.2) 0 • c₂)

/-- The domain of `kite`. -/
def kiteDom : Set (ℝ × ℝ) := {p | |p.1| + |p.2| < 1}

theorem isOpen_kiteDom : IsOpen kiteDom := isOpen_lt (by fun_prop) continuous_const

omit [DecidableEq E] in
theorem continuous_kite : Continuous (kite a b c₁ c₂) := by unfold kite; fun_prop

theorem kite_coord (h₁ : {a, b, c₁} ∈ K.faces) (h₂ : {a, b, c₂} ∈ K.faces) (hab : a ≠ b)
    (ha1 : a ≠ c₁) (hb1 : b ≠ c₁) (ha2 : a ≠ c₂) (hb2 : b ≠ c₂) (h12 : c₁ ≠ c₂) {p : ℝ × ℝ}
    (hp : p ∈ kiteDom) : kite a b c₁ c₂ p ∈ K.space ∧
      coord K (kite a b c₁ c₂ p) a = (1 - |p.2| - p.1) / 2 ∧
      coord K (kite a b c₁ c₂ p) c₁ = max p.2 0 ∧ coord K (kite a b c₁ c₂ p) c₂ = max (-p.2) 0 ∧
      ∀ v, v ≠ a → v ≠ b → v ≠ c₁ → v ≠ c₂ → coord K (kite a b c₁ c₂ p) v = 0 := by
  have hp' : |p.1| + |p.2| < 1 := hp
  have h3 := abs_le.1 (le_refl |p.1|)
  have hα : 0 ≤ (1 - |p.2| - p.1) / 2 := by linarith
  have hβ : 0 ≤ (1 - |p.2| + p.1) / 2 := by linarith
  rcases le_total 0 p.2 with h | h
  · have e1 : max p.2 0 = p.2 := max_eq_left h
    have e2 : max (-p.2) 0 = 0 := max_eq_right (by linarith)
    have e3 : |p.2| = p.2 := abs_of_nonneg h
    have e4 : kite a b c₁ c₂ p = ((1 - |p.2| - p.1) / 2) • a + ((1 - |p.2| + p.1) / 2) • b +
        p.2 • c₁ := by rw [kite, e1, e2, zero_smul, add_zero]
    obtain ⟨m, k1, -, k3, k4⟩ := coord_triple h₁ hab ha1 hb1 hα hβ h (by rw [e3]; ring)
    rw [e4, e1, e2]
    exact ⟨K.convexHull_subset_space h₁ m, k1, k3, k4 c₂ ha2.symm hb2.symm h12.symm,
      fun v v1 v2 v3 _ => k4 v v1 v2 v3⟩
  · have e1 : max p.2 0 = 0 := max_eq_right h
    have e2 : max (-p.2) 0 = -p.2 := max_eq_left (by linarith)
    have e3 : |p.2| = -p.2 := abs_of_nonpos h
    have e4 : kite a b c₁ c₂ p = ((1 - |p.2| - p.1) / 2) • a + ((1 - |p.2| + p.1) / 2) • b +
        (-p.2) • c₂ := by rw [kite, e1, e2, zero_smul, zero_add]
    obtain ⟨m, k1, -, k3, k4⟩ := coord_triple h₂ hab ha2 hb2 hα hβ (by linarith : 0 ≤ -p.2)
      (by rw [e3]; ring)
    rw [e4, e1, e2]
    exact ⟨K.convexHull_subset_space h₂ m, k1, k4 c₁ ha1.symm hb1.symm h12, k3,
      fun v v1 v2 _ v3 => k4 v v1 v2 v3⟩

theorem injOn_kite (h₁ : {a, b, c₁} ∈ K.faces) (h₂ : {a, b, c₂} ∈ K.faces) (hab : a ≠ b)
    (ha1 : a ≠ c₁) (hb1 : b ≠ c₁) (ha2 : a ≠ c₂) (hb2 : b ≠ c₂) (h12 : c₁ ≠ c₂) :
    InjOn (kite a b c₁ c₂) kiteDom := by
  intro p hp q hq h
  obtain ⟨-, p1, p2, p3, -⟩ := kite_coord h₁ h₂ hab ha1 hb1 ha2 hb2 h12 hp
  obtain ⟨-, q1, q2, q3, -⟩ := kite_coord h₁ h₂ hab ha1 hb1 ha2 hb2 h12 hq
  rw [h] at p1 p2 p3
  have e : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have h4 : p.2 = q.2 := by rw [← e p.2, ← e q.2, ← p2, ← p3, q2, q3]
  have h5 := p1.symm.trans q1
  rw [h4] at h5
  exact Prod.ext (by linarith) h4

/-- A triangle, parametrized by a triangle of the plane. -/
noncomputable def triMap (a b c : E) (p : ℝ × ℝ) : E := (1 - p.1 - p.2) • a + p.1 • b + p.2 • c

/-- The domain of `triMap`. -/
def triDom : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

theorem isOpen_triDom : IsOpen triDom := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.1 + p.2 < 1} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

omit [DecidableEq E] in
theorem continuous_triMap : Continuous (triMap a b c) := by unfold triMap; fun_prop

theorem triMap_coord (h : {a, b, c} ∈ K.faces) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p : ℝ × ℝ} (hp : p ∈ triDom) : triMap a b c p ∈ K.space ∧ coord K (triMap a b c p) b = p.1 ∧
      coord K (triMap a b c p) c = p.2 ∧
      ∀ v, v ≠ a → v ≠ b → v ≠ c → coord K (triMap a b c p) v = 0 := by
  obtain ⟨m, -, k2, k3, k4⟩ := coord_triple h hab hac hbc (α := 1 - p.1 - p.2)
    (by linarith [hp.2.2]) hp.1.le hp.2.1.le (by ring)
  exact ⟨K.convexHull_subset_space h m, k2, k3, k4⟩

theorem injOn_triMap (h : {a, b, c} ∈ K.faces) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    InjOn (triMap a b c) triDom := by
  intro p hp q hq h1
  obtain ⟨-, p1, p2, -⟩ := triMap_coord h hab hac hbc hp
  obtain ⟨-, q1, q2, -⟩ := triMap_coord h hab hac hbc hq
  rw [h1] at p1 p2
  exact Prod.ext (p1.symm.trans q1) (p2.symm.trans q2)

namespace SqChart

variable (C : SqChart K.space)

include C

/-- **An edge belongs to at most two triangles.** -/
theorem at_most_two (hab : a ≠ b) (h₁ : {a, b, c₁} ∈ K.faces) (h₂ : {a, b, c₂} ∈ K.faces)
    (h₃ : {a, b, c₃} ∈ K.faces) (ha1 : a ≠ c₁) (hb1 : b ≠ c₁) (ha2 : a ≠ c₂) (hb2 : b ≠ c₂)
    (ha3 : a ≠ c₃) (hb3 : b ≠ c₃) (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) : False := by
  have h0 : ((0, 0) : ℝ × ℝ) ∈ kiteDom := by simp [kiteDom]
  have hN := (C.mem_nhds_image isOpen_kiteDom continuous_kite.continuousOn
    (injOn_kite h₁ h₂ hab ha1 hb1 ha2 hb2 h12)
    (fun p hp => (kite_coord h₁ h₂ hab ha1 hb1 ha2 hb2 h12 hp).1) h0).1
  set m := kite a b c₁ c₂ (0, 0) with hm
  have em : m = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b + (0 : ℝ) • c₃ := by simp [hm, kite]
  obtain ⟨mm, -, -, m3, -⟩ := coord_triple h₃ hab ha3 hb3 (α := 1 / 2) (β := 1 / 2) (γ := 0)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
  rw [← em] at mm m3
  have mc : c₃ ∈ convexHull ℝ (({a, b, c₃} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  have hcf : {c₃} ∈ K.faces := singleton_mem_faces h₃ (by simp)
  have hmc : m ≠ c₃ := fun h => by rw [h, coord_self hcf] at m3; exact one_ne_zero m3
  have hf : ∃ᶠ y in 𝓝[K.space \ {m}] m, 0 < coord K y c₃ := by
    refine frequently_segment hmc (fun t ht => K.convexHull_subset_space h₃
      (segment_mem_hull mm mc ht)) fun t ht => ?_
    rw [coord_segment h₃ mm mc ht, m3, coord_self hcf]
    linarith [ht.1]
  obtain ⟨y, hy, p, hp, rfl⟩ := (hf.and_eventually (nhdsWithin_mono _ sdiff_subset hN)).exists
  rw [(kite_coord h₁ h₂ hab ha1 hb1 ha2 hb2 h12 hp).2.2.2.2 c₃ ha3.symm hb3.symm h13.symm
    h23.symm] at hy
  exact lt_irrefl _ hy

omit [DecidableEq E] in
/-- **The simplices of a triangulated disc have at most three vertices.** -/
theorem card_le_three {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ 3 := by
  classical
  by_contra h
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card by omega)
  obtain ⟨e, r, her, rfl, hr⟩ := Finset.card_eq_succ.1 ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hr
  have h4 : insert e {a, b, c} ∈ K.faces := K.down_closed hs hts (by simp)
  have h₁ : {a, b, c} ∈ K.faces := K.down_closed h4 (Finset.subset_insert _ _) (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at her
  have h0 : ((1 / 3, 1 / 3) : ℝ × ℝ) ∈ triDom := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have hN := (C.mem_nhds_image isOpen_triDom continuous_triMap.continuousOn
    (injOn_triMap h₁ hab hac hbc) (fun p hp => (triMap_coord h₁ hab hac hbc hp).1) h0).1
  set m := triMap a b c (1 / 3, 1 / 3) with hm
  have mm : m ∈ convexHull ℝ ((insert e {a, b, c} : Finset E) : Set E) := by
    refine convexHull_mono (Finset.coe_subset.2 (Finset.subset_insert e {a, b, c})) ?_
    exact (coord_triple h₁ hab hac hbc (α := 1 - 1 / 3 - 1 / 3) (β := 1 / 3) (γ := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have m0 : coord K m e = 0 := (triMap_coord h₁ hab hac hbc h0).2.2.2 e her.1 her.2.1 her.2.2
  have me : e ∈ convexHull ℝ ((insert e {a, b, c} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have hef : {e} ∈ K.faces := singleton_mem_faces h4 (by simp)
  have hme : m ≠ e := fun h => by rw [h, coord_self hef] at m0; exact one_ne_zero m0
  have hf : ∃ᶠ y in 𝓝[K.space \ {m}] m, 0 < coord K y e := by
    refine frequently_segment hme (fun t ht => K.convexHull_subset_space h4
      (segment_mem_hull mm me ht)) fun t ht => ?_
    rw [coord_segment h4 mm me ht, m0, coord_self hef]
    linarith [ht.1]
  obtain ⟨y, hy, p, hp, rfl⟩ := (hf.and_eventually (nhdsWithin_mono _ sdiff_subset hN)).exists
  rw [(triMap_coord h₁ hab hac hbc hp).2.2.2 e her.1 her.2.1 her.2.2] at hy
  exact lt_irrefl _ hy

/-- **Some edge belongs to at most one triangle.** -/
theorem exists_boundary (hK : K.faces.Finite) : ∃ a b, a ≠ b ∧ {a, b} ∈ K.faces ∧
    ∀ c₁ c₂, a ≠ c₁ → b ≠ c₁ → a ≠ c₂ → b ≠ c₂ → {a, b, c₁} ∈ K.faces → {a, b, c₂} ∈ K.faces →
      c₁ = c₂ := by
  classical
  -- a point of the lower side of the square that is not a vertex
  obtain ⟨τ, hτ, hτV⟩ := (Icc_infinite (zero_lt_one (α := ℝ))).exists_notMem_finite
    (((verts hK).image fun v => (C.h v).1).finite_toSet)
  have hz : ((τ, 0) : ℝ × ℝ) ∈ sq := ⟨hτ, le_rfl, zero_le_one⟩
  have hzi : ((τ, 0) : ℝ × ℝ) ∉ interior sq := by
    rw [interior_sq]; exact fun h => lt_irrefl _ h.2.1
  set x := C.g (τ, 0) with hx
  have hxX : x ∈ K.space := C.g_maps hz
  have hxh : C.h x = (τ, 0) := C.hg _ hz
  obtain ⟨s, hs, h1, h2⟩ := exists_carrier hxX
  have h3 := C.card_le_three hs
  have h4 := (K.nonempty_of_mem_faces hs).card_pos
  obtain h5 | h5 | h5 : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h5
    exfalso
    have h7 := h1.sum
    have h8 := h1.bary
    rw [Finset.sum_singleton] at h7 h8
    rw [h7, one_smul] at h8
    refine hτV ?_
    rw [Finset.coe_image]
    exact ⟨v, (mem_verts hK).2 hs, by rw [h8]; exact congrArg Prod.fst hxh⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h5
    refine ⟨a, b, hab, hs, fun c₁ c₂ ha1 hb1 ha2 hb2 k1 k2 => ?_⟩
    by_contra h12
    have h7 := h1.sum
    have h8 := h1.bary
    rw [Finset.sum_pair hab] at h7 h8
    have pa : 0 < coord K x a := (h2 a).2 (by simp)
    have pb : 0 < coord K x b := (h2 b).2 (by simp)
    have hu : ((coord K x b - coord K x a, 0) : ℝ × ℝ) ∈ kiteDom := by
      change |coord K x b - coord K x a| + |(0 : ℝ)| < 1
      rw [abs_zero, add_zero, abs_lt]
      constructor <;> linarith
    have hkx : kite a b c₁ c₂ (coord K x b - coord K x a, 0) = x := by
      refine Eq.trans ?_ h8
      simp only [kite, abs_zero, neg_zero, max_self, zero_smul, add_zero]
      congr 2 <;> linarith
    have h9 := (C.mem_nhds_image isOpen_kiteDom continuous_kite.continuousOn
      (injOn_kite k1 k2 hab ha1 hb1 ha2 hb2 h12)
      (fun p hp => (kite_coord k1 k2 hab ha1 hb1 ha2 hb2 h12 hp).1) hu).2
    rw [hkx, hxh] at h9
    exact hzi h9
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h5
    exfalso
    have ha' : a ∉ ({b, c} : Finset E) := by simp [hab, hac]
    have hb' : b ∉ ({c} : Finset E) := by simp [hbc]
    have h7 := h1.sum
    have h8 := h1.bary
    rw [Finset.sum_insert ha', Finset.sum_insert hb', Finset.sum_singleton] at h7 h8
    have pa : 0 < coord K x a := (h2 a).2 (by simp)
    have pb : 0 < coord K x b := (h2 b).2 (by simp)
    have pc : 0 < coord K x c := (h2 c).2 (by simp)
    have hu : ((coord K x b, coord K x c) : ℝ × ℝ) ∈ triDom := ⟨pb, pc, by
      change coord K x b + coord K x c < 1; linarith⟩
    have hkx : triMap a b c (coord K x b, coord K x c) = x := by
      refine Eq.trans ?_ h8
      simp only [triMap]
      rw [add_assoc]
      congr 2; linarith
    have h9 := (C.mem_nhds_image isOpen_triDom continuous_triMap.continuousOn
      (injOn_triMap hs hab hac hbc) (fun p hp => (triMap_coord hs hab hac hbc hp).1) hu).2
    rw [hkx, hxh] at h9
    exact hzi h9

end SqChart

end Domain

end DetCofPos
