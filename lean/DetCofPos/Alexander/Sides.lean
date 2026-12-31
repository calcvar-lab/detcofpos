import DetCofPos.Alexander.Band

/-!
# The two sides of a triangulated sphere

* `IsSides R V`: the topological properties of a sphere `R` of `ℝ³` and of the ball `V = B(R)` that
  are used in step 2 of the proof of Proposition 3.2 of [Alex].
* `IsSphCx.sides`: a triangulated sphere has these properties. Jordan–Brouwer is not cited.
* `IsSides.eq_of_frontier`: a compact set whose frontier is contained in `R` is `V`.
* `IsPlaneDisc.sub_interior`, `IsPlaneDisc.disjoint`: two discs with disjoint boundaries.
* `shell_fill`: a sphere that contains the boundary of a cylinder is this boundary, and it is
  filled. It is not assumed that the cylinder is a subcomplex.
* `cup_plane`, `no_flat`, `no_two_cups`: the position of a sphere that is contained in a horizontal
  plane, except for one or two cylinders with a lid.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

variable {T R : SimplicialComplex ℝ (Sp 3)}

/-! ### Discs of the plane -/

/-- Two disjoint curves: if the first one meets the disc of the second one, it is inside. -/
theorem IsPlaneDisc.sub_interior {P Q : Set (Sp 2)} (hP : IsPlaneDisc P) (hQ : IsPlaneDisc Q)
    (hd : Disjoint (frontier Q) (frontier P)) {x : Sp 2} (hx : x ∈ frontier Q) (hxP : x ∈ P) :
    Q ⊆ interior P := by
  have cP := hP.isCompact.isClosed
  have cQ := hQ.isCompact.isClosed
  have split : ∀ {A : Set (Sp 2)}, IsClosed A → ∀ y, y ∉ frontier A → y ∈ interior A ∪ Aᶜ := by
    intro A hA y hy
    by_cases h : y ∈ A
    · refine Or.inl ?_
      by_contra h'
      exact hy ⟨subset_closure h, h'⟩
    · exact Or.inr h
  have hdis : ∀ {A : Set (Sp 2)}, Disjoint (interior A) Aᶜ := fun {A} =>
    disjoint_left.2 fun y h h' => h' (interior_subset h)
  have h1 : frontier Q ⊆ interior P :=
    hQ.curve.subset_left_of_subset_union isOpen_interior cP.isOpen_compl hdis
      (fun y hy => split cP y (disjoint_left.1 hd hy))
      ⟨x, hx, (split cP x (disjoint_left.1 hd hx)).resolve_right fun h => h hxP⟩
  have h2 : Q ⊆ P := by
    by_contra hcon
    obtain ⟨y, hy, hyP⟩ := not_subset.1 hcon
    have hs : Pᶜ ⊆ interior Q ∪ Qᶜ := fun w hw =>
      split cQ w fun h => hw (interior_subset (h1 h))
    have h3 : Pᶜ ⊆ interior Q := hP.outer.subset_left_of_subset_union isOpen_interior
      cQ.isOpen_compl hdis hs ⟨y, hyP, (hs hyP).resolve_right fun h => h hy⟩
    refine noncompact_univ (Sp 2) ((hP.isCompact.union hQ.isCompact).of_isClosed_subset
      isClosed_univ fun w _ => ?_)
    by_cases hw : w ∈ P
    exacts [Or.inl hw, Or.inr (interior_subset (h3 hw))]
  intro y hy
  by_cases h : y ∈ frontier Q
  · exact h1 h
  · exact interior_mono h2 ((split cQ y h).resolve_right fun h' => h' hy)

/-- Two discs with disjoint boundaries, neither inside the other, are disjoint. -/
theorem IsPlaneDisc.disjoint {P Q : Set (Sp 2)} (hP : IsPlaneDisc P) (hQ : IsPlaneDisc Q)
    (hd : Disjoint (frontier Q) (frontier P)) (h1 : ¬ Q ⊆ interior P) (h2 : ¬ P ⊆ interior Q) :
    Disjoint P Q := by
  rw [disjoint_left]
  intro x hx hx'
  have cQ := hQ.isCompact.isClosed
  have a1 : ∀ y ∈ frontier P, y ∉ Q := fun y hy hyQ => h2 (hQ.sub_interior hP hd.symm hy hyQ)
  have a2 : ∀ y ∈ frontier Q, y ∉ P := fun y hy hyP => h1 (hP.sub_interior hQ hd hy hyP)
  refine h2 (hP.isPreconnected.subset_left_of_subset_union isOpen_interior cQ.isOpen_compl
    (disjoint_left.2 fun y h h' => h' (interior_subset h)) (fun y hy => ?_) ⟨x, hx, ?_⟩)
  · by_cases h : y ∈ Q
    · refine Or.inl ?_
      by_contra h'
      exact a2 y ⟨subset_closure h, h'⟩ hy
    · exact Or.inr h
  · by_contra h'
    exact a2 x ⟨subset_closure hx', h'⟩ hx

/-- The region of an event: a compact set, closure of its interior, which is connected. -/
structure IsPlate (Q : Set (Sp 2)) : Prop where
  isCompact : IsCompact Q
  nonempty : Q.Nonempty
  regular : Q ⊆ closure (interior Q)
  inner : IsPreconnected (interior Q)

theorem IsPlaneDisc.isPlate {P : Set (Sp 2)} (hP : IsPlaneDisc P) : IsPlate P :=
  ⟨hP.isCompact, hP.nonempty, hP.regular, hP.inner⟩

namespace IsPlate

variable {Q : Set (Sp 2)} (h : IsPlate Q)
include h

theorem isPreconnected : IsPreconnected Q :=
  h.inner.subset_closure interior_subset h.regular

theorem frontier_sub : frontier Q ⊆ Q := h.isCompact.isClosed.frontier_subset

end IsPlate

theorem IsPlaneDisc.not_sub_self {P : Set (Sp 2)} (hP : IsPlaneDisc P) : ¬ P ⊆ interior P :=
  fun h => by
    obtain ⟨x, hx⟩ := hP.frontier_nonempty
    exact hx.2 (h (hP.frontier_sub hx))

theorem sqChart_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
    (C : SqChart A) : C.g '' sq = A := by
  ext x
  exact ⟨fun ⟨z, hz, e⟩ => e ▸ C.g_maps hz, fun hx => ⟨C.h x, C.h_maps hx, C.gh x hx⟩⟩

theorem IsDiscCx.isPreconnected {F B : SimplicialComplex ℝ (Sp 3)} (d : IsDiscCx T F B) :
    IsPreconnected F.space := by
  obtain ⟨C⟩ := d.chart
  rw [← sqChart_space C]
  exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected.image _ C.g_cont

theorem IsSphCx.isPreconnected (h : IsSphCx T R) (hT : T.faces.Finite) :
    IsPreconnected R.space := by
  obtain ⟨F, D, B, dF, dD, -, hS⟩ := h.discs
  obtain ⟨e, he, -⟩ := dF.exists_edge (hT.subset dF.sub)
  rw [space_of_iff hS]
  exact dF.isPreconnected.union (bar e) (bar_mem_space (dF.bdSub he))
    (bar_mem_space (dD.bdSub he)) dD.isPreconnected

theorem IsSphCx.nonempty (h : IsSphCx T R) (hT : T.faces.Finite) : R.space.Nonempty := by
  obtain ⟨F, D, B, dF, dD, -, hS⟩ := h.discs
  obtain ⟨e, he, -⟩ := dF.exists_edge (hT.subset dF.sub)
  exact ⟨bar e, bar_mem_space ((hS e).2 (Or.inl (dF.bdSub he)))⟩

/-! ### The two sides -/

/-- The sphere `S` and the ball `V` that it bounds. -/
structure IsSides (S V : Set (Sp 3)) : Prop where
  compact : IsCompact V
  sub : S ⊆ V
  int : V \ S ⊆ interior V
  near_in : S ⊆ closure (V \ S)
  near_out : S ⊆ closure Vᶜ
  inner : IsPreconnected (V \ S)
  outer : IsPreconnected Vᶜ

theorem IsSphCx.exists_region (hT : T.faces.Finite) (hTc : IsPreconnected T.spaceᶜ)
    (σ : IsSphCx T R) (hR : R.space ⊆ interior T.space) :
    ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = inside R.space ∧
      IsSides R.space K.space := by
  obtain ⟨F, D, B, dF, dD, hFD, h⟩ := σ.discs
  have e := space_of_iff h
  obtain ⟨K, r⟩ := Alexander.exists_region hT hTc dF dD hFD (e ▸ hR)
  have hK := isCompact_space (hT.subset r.sub)
  have sub : R.space ⊆ K.space := by
    rw [r.space_eq_inside hT dF dD hFD, ← e]; exact subset_union_left
  refine ⟨K, r.sub, by rw [e]; exact r.space_eq_inside hT dF dD hFD, hK, sub, ?_, ?_, ?_, ?_,
    r.outer_connected hT dF dD hFD⟩
  · rw [e]; exact r.sub_interior hT
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (sub hx)
    obtain ⟨t, ht, h4, hst⟩ := r.pure s hs
    have hxt := hull_mono hst hxs
    have htT := r.sub ht
    have htn := T.nonempty_of_mem_faces htT
    have h2 : Tendsto (fun d : ℝ => (1 - d) • x + d • bar t) (𝓝[>] 0) (𝓝 x) := by
      have h3 : Continuous fun d : ℝ => (1 - d) • x + d • bar t := by fun_prop
      have h4 := h3.tendsto 0
      rw [sub_zero, one_smul, zero_smul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with d hd
    refine ⟨SimplicialComplex.mem_space_iff.2 ⟨t, ht, convex_convexHull ℝ _ hxt (bar_mem htn)
      (by linarith [hd.2]) hd.1.le (by ring)⟩, fun hR' => ?_⟩
    have h5 : t ∈ R.faces := mem_of_pos σ.sub htn hR' fun w hw => by
      rw [coord_combo htT hxt (bar_mem htn) (by linarith [hd.2]) hd.1.le (by ring),
        coord_bar htT hw]
      have h5 : (0 : ℝ) < (t.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast htn.card_pos)
      have := mul_nonneg (by linarith [hd.2] : 0 ≤ 1 - d) (coord_nonneg T x w)
      have := mul_pos hd.1 h5
      linarith
    have := σ.card_le h5
    omega
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, h3, hst⟩ := σ.exists_tri hT hs
    have h1 := (r.bd t h3).2 ((h t).1 ht)
    have h2 := sep_frontier hT r.sub (σ.sub ht) h3 (hR (bar_mem_space ht))
      ((bdryTri_iff_sep hT r.sub r.int h3).1 h1) (hull_mono hst hxs)
    rw [frontier_eq_closure_inter_closure] at h2
    exact h2.2
  · rw [e]; exact r.inner_connected hT dF dD hFD

namespace IsSides

variable {S V : Set (Sp 3)} (h : IsSides S V)
include h

theorem out {A : Set (Sp 3)} (hA : IsPreconnected A) (hAS : Disjoint A S) {y : Sp 3} (hy : y ∈ A)
    (hyV : y ∉ V) : A ⊆ Vᶜ :=
  hA.subset_left_of_subset_union h.compact.isClosed.isOpen_compl isOpen_interior
    (disjoint_left.2 fun _ a b => a (interior_subset b)) (fun z hz => by
      by_cases k : z ∈ V
      · exact Or.inr (h.int ⟨k, disjoint_left.1 hAS hz⟩)
      · exact Or.inl k) ⟨y, hy, hyV⟩

theorem inn {A : Set (Sp 3)} (hA : IsPreconnected A) (hAS : Disjoint A S) {y : Sp 3} (hy : y ∈ A)
    (hyV : y ∈ V) : A ⊆ V := fun z hz => by
  by_contra k
  exact h.out hA hAS hz k hy hyV

theorem compl_unbounded : ¬ Bornology.IsBounded Vᶜ := fun hb =>
  noncompact_univ (Sp 3) (Metric.isCompact_of_isClosed_isBounded isClosed_univ
    ((h.compact.isBounded.union hb).subset (by rw [union_compl_self])))

/-- A compact set with an interior point, whose frontier is contained in the sphere, is the ball. -/
theorem eq_of_frontier {Z : Set (Sp 3)} (hZ : IsCompact Z) (hf : frontier Z ⊆ S)
    (hne : (interior Z).Nonempty) : V = Z ∧ S = frontier Z := by
  have split : ∀ {A : Set (Sp 3)}, Disjoint A S → A ⊆ interior Z ∪ Zᶜ := by
    intro A hA y hy
    by_cases k : y ∈ Z
    · refine Or.inl ?_
      by_contra k'
      exact disjoint_left.1 hA hy (hf ⟨subset_closure k, k'⟩)
    · exact Or.inr k
  have dis : Disjoint (interior Z) Zᶜ := disjoint_left.2 fun y a b => b (interior_subset a)
  have hZV : Z ⊆ V := by
    refine compl_subset_compl.1 (h.outer.subset_right_of_subset_union isOpen_interior
      hZ.isClosed.isOpen_compl dis (split (disjoint_left.2 fun y a b => a (h.sub b))) ?_)
    by_contra k
    refine h.compl_unbounded (hZ.isBounded.subset fun y hy => ?_)
    by_contra k'
    exact k ⟨y, hy, k'⟩
  -- a point of the interior of `Z` outside the sphere
  obtain ⟨z, hz, hzS⟩ : ∃ z ∈ interior Z, z ∉ S := by
    by_contra! k
    obtain ⟨z, hz⟩ := hne
    obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 (h.near_out (k z hz)) _ isOpen_interior hz
    exact hyV (hZV (interior_subset hy))
  have h1 : V \ S ⊆ interior Z := h.inner.subset_left_of_subset_union isOpen_interior
    hZ.isClosed.isOpen_compl dis (split disjoint_sdiff_left)
      ⟨z, ⟨hZV (interior_subset hz), hzS⟩, hz⟩
  have h2 : S ⊆ Z := h.near_in.trans (closure_minimal (h1.trans interior_subset) hZ.isClosed)
  have h3 : V = Z := Subset.antisymm (fun y hy => by
    by_cases k : y ∈ S
    exacts [h2 k, interior_subset (h1 ⟨hy, k⟩)]) hZV
  refine ⟨h3, Subset.antisymm (fun y hy => ?_) hf⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure (h2 hy), h3 ▸ h.near_out hy⟩

/-- An open half-space that does not meet the sphere is outside the ball. -/
theorem half {c e : ℝ} (hc : c ≠ 0) (hH : ∀ x : Sp 3, 0 < c * (x 2 - e) → x ∉ S) {x : Sp 3}
    (hx : 0 < c * (x 2 - e)) : x ∉ V := by
  set H : Set (Sp 3) := {x | 0 < c * (x 2 - e)} with hHd
  have hconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    have hx : 0 < c * (x 2 - e) := hx
    have hy : 0 < c * (y 2 - e) := hy
    change 0 < c * (a * x 2 + b * y 2 - e)
    have e1 : c * (a * x 2 + b * y 2 - e) = a * (c * (x 2 - e)) + b * (c * (y 2 - e)) := by
      linear_combination (c * e) * hab
    rw [e1]
    rcases ha.eq_or_lt with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · nlinarith [mul_pos h hx, mul_nonneg hb hy.le]
  intro hxV
  have h1 : H ⊆ V := h.inn hconv.isPreconnected (disjoint_left.2 fun y hy => hH y hy) hx hxV
  obtain ⟨r, hr⟩ := h.compact.isBounded.subset_closedBall 0
  set w : Sp 3 := fun i => if i = 2 then e + c * ((|r| + |e| + 1) / c ^ 2) else 0 with hw
  have hw2 : w 2 = e + c * ((|r| + |e| + 1) / c ^ 2) := by simp [hw]
  have hc2 : 0 < c ^ 2 := by positivity
  have hs : c * (c * ((|r| + |e| + 1) / c ^ 2)) = |r| + |e| + 1 := by field_simp
  -- a point of the half-space far from the origin
  set v : Sp 3 := fun i => if i = 2 then x 2 else |r| + 1 with hv
  have hvH : v ∈ H := by
    have : v 2 = x 2 := by simp [hv]
    change 0 < c * (v 2 - e); rw [this]; exact hx
  have h2 := hr (h1 hvH)
  rw [mem_closedBall_zero_iff] at h2
  have h3 := norm_le_pi_norm v 0
  have h4 : v 0 = |r| + 1 := by simp [hv]
  rw [h4, Real.norm_eq_abs, abs_of_pos (by positivity)] at h3
  linarith [le_abs_self r]

/-- A sphere is not contained in a horizontal plane. -/
theorem no_flat {s : ℝ} (hs : ∀ x ∈ S, x 2 = s) (hne : S.Nonempty) : False := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, h.near_in hx⟩
  have key : ∀ z ∈ V, z 2 = s := by
    intro z hz
    by_contra k
    rcases lt_or_gt_of_ne k with k | k
    · exact h.half (c := -1) (e := s) (by norm_num) (fun w hw hwS => by
        rw [hs w hwS] at hw; linarith) (by linarith) hz
    · exact h.half (c := 1) (e := s) one_ne_zero (fun w hw hwS => by
        rw [hs w hwS] at hw; linarith) (by linarith) hz
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior y (h.int hy)
  have h1 : y + (fun _ => ε / 2) ∈ ball y ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    refine (pi_norm_const_le (ε / 2)).trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have h2 : y 2 + ε / 2 = s := key _ (interior_subset (hb h1))
  linarith [key y hy.1]

end IsSides

/-! ### Cylinders with a lid -/

/-- The lateral part between the heights `s` and `t`, and the lid at the height `t`. -/
def cup (s : ℝ) (P : Set (Sp 2)) (t : ℝ) : Set (Sp 3) :=
  {x | hor x ∈ frontier P ∧ min s t ≤ x 2 ∧ x 2 ≤ max s t} ∪ {x | hor x ∈ P ∧ x 2 = t}

/-- The vertical wall over `Γ`. -/
def wall (Γ : Set (Sp 2)) (α β : ℝ) : Set (Sp 3) := {x | hor x ∈ Γ ∧ α ≤ x 2 ∧ x 2 ≤ β}

/-- The horizontal disc at the height `s`. -/
def flat (P : Set (Sp 2)) (s : ℝ) : Set (Sp 3) := {x | hor x ∈ P ∧ x 2 = s}

/-- The cylinder between `s` and `t`. -/
noncomputable def cupBand (s : ℝ) (P : Set (Sp 2)) (t : ℝ) : Band := ⟨P, min s t, max s t⟩

theorem shell_cupBand {s t : ℝ} {P : Set (Sp 2)} :
    (cupBand s P t).shell = cup s P t ∪ flat P s := by
  ext x
  have e : (x 2 = min s t ∨ x 2 = max s t) ↔ (x 2 = t ∨ x 2 = s) := by
    rcases le_total s t with h | h
    · rw [min_eq_left h, max_eq_right h, or_comm]
    · rw [min_eq_right h, max_eq_left h]
  change (_ ∨ (hor x ∈ P ∧ (x 2 = min s t ∨ x 2 = max s t))) ↔ _
  rw [e, and_or_left, ← or_assoc]
  rfl

/-- The open part of the cylinder between `s` and `t`. -/
def core (s : ℝ) (P : Set (Sp 2)) (t : ℝ) : Set (Sp 3) :=
  {x | hor x ∈ interior P ∧ min s t < x 2 ∧ x 2 < max s t}

theorem mem_core {s t : ℝ} {P : Set (Sp 2)} {x : Sp 3} (hx : hor x ∈ interior P)
    (h1 : 0 < (t - s) * (x 2 - s)) (h2 : 0 < (t - s) * (t - x 2)) : x ∈ core s P t := by
  refine ⟨hx, ?_⟩
  rcases lt_trichotomy s t with h | h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor <;> nlinarith
  · rw [h, sub_self, zero_mul] at h1; exact absurd h1 (lt_irrefl _)
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor <;> nlinarith

theorem core_sign {s t : ℝ} {P : Set (Sp 2)} {x : Sp 3} (hx : x ∈ core s P t) :
    0 < (t - s) * (x 2 - s) ∧ 0 < (t - s) * (t - x 2) := by
  obtain ⟨-, h1, h2⟩ := hx
  rcases le_total s t with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    constructor <;> nlinarith
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    constructor <;> nlinarith

/-- The points of the disc at the height `s` are limits of points of the open cylinder. -/
theorem flat_near {s t : ℝ} (hst : s ≠ t) {P : Set (Sp 2)} {x : Sp 3} (hx : hor x ∈ interior P)
    (hs : x 2 = s) : x ∈ closure (core s P t) := by
  have hne : min s t < max s t := min_lt_max.2 hst
  refine mem_closure_product (X := core s P t) (A := interior P)
    (I := Ioo (min s t) (max s t)) (fun y a b => ⟨a, b⟩) (subset_closure hx) ?_
  rw [closure_Ioo hne.ne, hs]
  exact ⟨min_le_left _ _, le_max_left _ _⟩

namespace IsSides

variable {S V : Set (Sp 3)} (h : IsSides S V)
include h

/-- The open cylinder under a lid is inside the ball. -/
theorem core_sub {s t : ℝ} (hst : s ≠ t) {P : Set (Sp 2)} (hP : IsPlaneDisc P)
    (hlid : flat P t ⊆ S) (hcore : Disjoint (core s P t) S)
    (hbey : ∀ x : Sp 3, 0 < (t - s) * (x 2 - t) → x ∉ S) : core s P t ⊆ V := by
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.symm
  obtain ⟨p, hp⟩ : (interior P).Nonempty := by
    obtain ⟨p, hp⟩ := hP.nonempty
    exact closure_nonempty_iff.1 ⟨p, hP.regular hp⟩
  have hx : emb (pt p t) ∈ S := hlid ⟨by rw [hor_emb]; exact interior_subset hp, rfl⟩
  have h2 : Continuous fun x : Sp 3 => x 2 := continuous_apply 2
  have ho : IsOpen {x : Sp 3 | hor x ∈ interior P ∧ 0 < (t - s) * (x 2 - s)} :=
    (isOpen_interior.preimage hor.continuous).inter (isOpen_lt continuous_const
      (continuous_const.mul (h2.sub continuous_const)))
  obtain ⟨y, ⟨hy1, hy2⟩, hyV, hyS⟩ := mem_closure_iff.1 (h.near_in hx) _ ho
    ⟨by rw [hor_emb]; exact hp, mul_self_pos.2 hts⟩
  have hy3 : y ∈ core s P t := by
    refine mem_core hy1 hy2 ?_
    by_contra k
    rcases (not_lt.1 k).lt_or_eq with k | k
    · exact h.half hts hbey (by linarith : 0 < (t - s) * (y 2 - t)) hyV
    · have := (mul_eq_zero.1 k).resolve_left hts
      exact hyS (hlid ⟨interior_subset hy1, by linarith⟩)
  exact h.inn (isPreconnected_product hP.inner isPreconnected_Ioo) hcore hy3 hyV

/-- A sphere that is contained in a cylinder with a lid and in the plane of height `s`, and that
contains this cylinder with its lid, contains the other basis. -/
theorem cup_plane {s t : ℝ} (hst : s ≠ t) {P : Set (Sp 2)} (hP : IsPlaneDisc P)
    (hS : IsClosed S) (hcup : cup s P t ⊆ S) (hsub : ∀ x ∈ S, x 2 ≠ s → x ∈ cup s P t) :
    flat P s ⊆ S := by
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.symm
  have height : ∀ x ∈ S, min s t ≤ x 2 ∧ x 2 ≤ max s t := by
    intro x hx
    by_cases k : x 2 = s
    · rw [k]; exact ⟨min_le_left _ _, le_max_left _ _⟩
    · rcases hsub x hx k with k | k
      · exact k.2
      · rw [k.2]; exact ⟨min_le_right _ _, le_max_right _ _⟩
  have sign : ∀ x ∈ S, 0 ≤ (t - s) * (x 2 - s) ∧ 0 ≤ (t - s) * (t - x 2) := by
    intro x hx
    obtain ⟨h1, h2⟩ := height x hx
    rcases le_total s t with k | k
    · rw [min_eq_left k] at h1; rw [max_eq_right k] at h2
      constructor <;> nlinarith
    · rw [min_eq_right k] at h1; rw [max_eq_left k] at h2
      constructor <;> nlinarith
  have hcore : core s P t ⊆ V := by
    refine h.core_sub hst hP (fun x hx => hcup (Or.inr hx)) (disjoint_left.2 fun x hx hxS => ?_)
      fun x hx hxS => ?_
    · obtain ⟨h1, h2⟩ := core_sign hx
      rcases hsub x hxS (fun k => by rw [k, sub_self, mul_zero] at h1; exact lt_irrefl _ h1)
        with k | k
      · exact k.1.2 hx.1
      · rw [k.2, sub_self, mul_zero] at h2; exact lt_irrefl _ h2
    · have := (sign x hxS).2; linarith
  have hint : ∀ x : Sp 3, hor x ∈ interior P → x 2 = s → x ∈ S := by
    intro x hx hxs
    by_contra k
    by_cases hxV : x ∈ V
    · -- the points on the other side are outside
      have h2 : Tendsto (fun d : ℝ => x - (d * (t - s)) • (Pi.single 2 1 : Sp 3)) (𝓝[>] 0)
          (𝓝 x) := by
        have h3 : Continuous fun d : ℝ => x - (d * (t - s)) • (Pi.single 2 1 : Sp 3) := by
          fun_prop
        have h4 := h3.tendsto 0
        rw [zero_mul, zero_smul, sub_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      obtain ⟨d, hd, hd0⟩ := ((h2.eventually (isOpen_interior.mem_nhds (h.int ⟨hxV, k⟩))).and
        self_mem_nhdsWithin).exists
      have hd0 : 0 < d := hd0
      refine h.half (c := -(t - s)) (e := s) (neg_ne_zero.2 hts) (fun y hy hyS => ?_) ?_
        (interior_subset hd)
      · have := (sign y hyS).1; linarith
      · have e : (x - (d * (t - s)) • (Pi.single 2 1 : Sp 3)) 2 = s - d * (t - s) := by
          simp [hxs]
        rw [e]
        have := mul_pos hd0 (mul_self_pos.2 hts)
        linarith
    · obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (flat_near hst hx hxs) _
        h.compact.isClosed.isOpen_compl hxV
      exact hy (hcore hy')
  rintro x ⟨hx, hxs⟩
  have := mem_closure_product (A := interior P) (I := {s}) (X := S)
    (fun y a b => hint y a b) (hP.regular hx) (subset_closure hxs)
  rwa [hS.closure_eq] at this

/-- Two lids on the two sides of a common part of the plane of height `s`: impossible. -/
theorem no_two_cups {s t t' : ℝ} (ht : t < s) (ht' : s < t') {P P' : Set (Sp 2)}
    (hP : IsPlaneDisc P) (hP' : IsPlaneDisc P') (hcup : cup s P t ⊆ S) (hcup' : cup s P' t' ⊆ S)
    (hsub : ∀ x ∈ S, x 2 ≠ s → x ∈ cup s P t ∨ x ∈ cup s P' t') {q : Sp 3} (hq : q ∈ S)
    (hqs : q 2 = s) (hqP : hor q ∈ interior P) (hqP' : hor q ∈ interior P') : False := by
  have low : ∀ x ∈ cup s P t, t ≤ x 2 ∧ x 2 ≤ s := by
    rintro x (⟨-, h1, h2⟩ | ⟨-, h1⟩)
    · rw [min_eq_right ht.le] at h1; rw [max_eq_left ht.le] at h2; exact ⟨h1, h2⟩
    · exact ⟨h1.ge, h1.trans_le ht.le⟩
  have upp : ∀ x ∈ cup s P' t', s ≤ x 2 ∧ x 2 ≤ t' := by
    rintro x (⟨-, h1, h2⟩ | ⟨-, h1⟩)
    · rw [min_eq_left ht'.le] at h1; rw [max_eq_right ht'.le] at h2; exact ⟨h1, h2⟩
    · exact ⟨ht'.le.trans h1.ge, h1.le⟩
  have height : ∀ x ∈ S, t ≤ x 2 ∧ x 2 ≤ t' := by
    intro x hx
    by_cases k : x 2 = s
    · constructor <;> linarith
    · rcases hsub x hx k with k | k
      · have := low x k; constructor <;> linarith
      · have := upp x k; constructor <;> linarith
  have c1 : core s P t ⊆ V := by
    refine h.core_sub ht.ne' hP (fun x hx => hcup (Or.inr hx))
      (disjoint_left.2 fun x hx hxS => ?_) fun x hx hxS => ?_
    · obtain ⟨h1, h2, h3⟩ := hx
      rw [min_eq_right ht.le] at h2; rw [max_eq_left ht.le] at h3
      rcases hsub x hxS h3.ne with (k | k) | k
      · exact k.1.2 h1
      · exact h2.ne' k.2
      · linarith [upp x k]
    · have := (height x hxS).1; nlinarith
  have c2 : core s P' t' ⊆ V := by
    refine h.core_sub ht'.ne hP' (fun x hx => hcup' (Or.inr hx))
      (disjoint_left.2 fun x hx hxS => ?_) fun x hx hxS => ?_
    · obtain ⟨h1, h2, h3⟩ := hx
      rw [min_eq_left ht'.le] at h2; rw [max_eq_right ht'.le] at h3
      rcases hsub x hxS h2.ne' with k | (k | k)
      · linarith [low x k]
      · exact k.1.2 h1
      · exact h3.ne k.2
    · have := (height x hxS).2; nlinarith
  have h2 : Continuous fun x : Sp 3 => x 2 := continuous_apply 2
  have ho : IsOpen {x : Sp 3 | hor x ∈ interior P ∧ hor x ∈ interior P' ∧ t < x 2 ∧ x 2 < t'} :=
    (isOpen_interior.preimage hor.continuous).inter ((isOpen_interior.preimage
      hor.continuous).inter ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))
  obtain ⟨y, ⟨hy1, hy2, hy3, hy4⟩, hyV⟩ := mem_closure_iff.1 (h.near_out hq) _ ho
    ⟨hqP, hqP', by linarith, by linarith⟩
  rcases lt_trichotomy (y 2) s with k | k | k
  · exact hyV (c1 ⟨hy1, by rw [min_eq_right ht.le]; exact hy3, by rw [max_eq_left ht.le]; exact k⟩)
  · obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (flat_near ht.ne' hy1 k) _
      h.compact.isClosed.isOpen_compl hyV
    exact hz (c1 hz')
  · refine hyV (c2 ⟨hy2, ?_, ?_⟩)
    · rw [min_eq_left ht'.le]; exact k
    · rw [max_eq_right ht'.le]; exact hy4

end IsSides

/-! ### The boundary of a cylinder is filled -/

/-- The disc `P × {s}` is a subcomplex of `T`, and so is its boundary. -/
def HasDisc (T : SimplicialComplex ℝ (Sp 3)) (P : Set (Sp 2)) (s : ℝ) : Prop :=
  ∃ U c, IsDiscCx T U c ∧ U.space = {x | hor x ∈ P ∧ x 2 = s} ∧
    c.space = {x | hor x ∈ frontier P ∧ x 2 = s}

/-- **A sphere that contains the boundary of a cylinder is this boundary, and it is filled.** Only
the two bases are assumed to be subcomplexes. -/
theorem shell_fill {N R₀ : ℝ} (hT : T.faces.Finite) (hTc : IsPreconnected T.spaceᶜ) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R₀) (hRN : R₀ ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R₀ s) (σ : IsSphCx T R) (hRi : R.space ⊆ interior T.space)
    {b : Band} (hP : IsPlaneDisc b.P) (hb : b.lo < b.hi) (h₀ : HasDisc T b.P b.lo)
    (h₁ : HasDisc T b.P b.hi) (hs : b.shell ⊆ R.space) :
    Filled (Dbl ℝ) (bdConst N) (Real.exp (600 * N ^ 2)) (inside R.space) R.space ∧
      R.space = b.shell := by
  obtain ⟨K, hK, hKs, hV⟩ := σ.exists_region hT hTc hRi
  have cP := hP.isCompact.isClosed
  have hcyl : IsCompact b.cyl := by
    have e : b.cyl = (fun p : Sp 2 × ℝ => emb (pt p.1 p.2)) '' b.P ×ˢ Icc b.lo b.hi := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hor x, x 2), ⟨h1, h2⟩, emb_hor x⟩
      · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨by rw [hor_emb]; exact h1, h2⟩
    rw [e]; exact (hP.isCompact.prod isCompact_Icc).image continuous_embpt
  obtain ⟨e1, e2⟩ := hV.eq_of_frontier hcyl ((b.frontier_cyl cP).trans hs) (by
    obtain ⟨p, hp⟩ := hP.nonempty
    refine closure_nonempty_iff.1 ⟨emb (pt p b.lo), b.cyl_sub_closure hP.regular hb ?_⟩
    exact ⟨by rw [hor_emb]; exact hp, le_rfl, hb.le⟩)
  have e3 : R.space = b.shell := Subset.antisymm (e2 ▸ b.frontier_cyl cP) hs
  refine ⟨?_, e3⟩
  obtain ⟨W, cW, dW, hW, hcW⟩ := h₀
  obtain ⟨U, cU, dU, hU, -⟩ := h₁
  obtain ⟨F', dF, hF, hS⟩ := σ.compl_disc hT dW fun s hs' => mem_of_bar σ.sub (dW.sub hs') (by
    have := bar_mem_space hs'
    rw [hW] at this; exact hs (Or.inr ⟨this.1, Or.inl this.2⟩))
  have eS := space_of_iff hS
  have fill := cyl_fill hT dW dF hF hN1 hN hR hRN hc hP.frontier_sub hb (γ := b.lo)
    ⟨le_rfl, hb.le⟩ hK dW.sub dU.sub (e1.trans b.cyl_eq) (hW.trans (level_eq _ _))
    (hU.trans (level_eq _ _)) (hW.trans (level_eq _ _)) (hcW.trans (level_eq _ _))
    (eS.symm.trans (e3.trans (b.shell_eq cP hb.le)))
  rwa [← eS, hKs] at fill

end DetCofPos.Alexander
