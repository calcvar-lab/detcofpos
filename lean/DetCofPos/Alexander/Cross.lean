import DetCofPos.Alexander.LinkDisc

/-!
# Crossing a triangle

`T` is a finite simplicial complex in `ℝ³` and `Q` a set of tetrahedra of `T`.

* `exists_crossing`: if two tetrahedra contain a simplex `ρ` whose barycentre is in the interior of
  `T.space`, and if only the first one is in `Q`, then a triangle that contains `ρ` is in a
  tetrahedron of `Q` and in a tetrahedron outside `Q`.
* `closed_empty`: if the tetrahedra of `Q` are in the interior of `T.space` and if no triangle has
  this property, then `Q` is empty.
* `tetra_two`: a triangle with barycentre in the interior is in exactly two tetrahedra.

The proof follows a segment that does not meet the edges of `T`. The last point of the segment in
the union of `Q` is in the relative interior of a triangle.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

variable {T : SimplicialComplex ℝ (Sp 3)} {Q : Set (Finset (Sp 3))}

/-- The union of the tetrahedra of `Q`. -/
def tetraSp (T : SimplicialComplex ℝ (Sp 3)) (Q : Set (Finset (Sp 3))) : Set (Sp 3) :=
  {x | ∃ s ∈ T.faces, s.card = 4 ∧ s ∈ Q ∧ x ∈ convexHull ℝ (s : Set (Sp 3))}

theorem isCompact_tetraSp (hT : T.faces.Finite) : IsCompact (tetraSp T Q) := by
  have e : tetraSp T Q = ⋃ s ∈ {s | s ∈ T.faces ∧ s.card = 4 ∧ s ∈ Q},
      convexHull ℝ (s : Set (Sp 3)) := by
    ext x
    simp only [tetraSp, mem_ofPred_eq, mem_iUnion, exists_prop, and_assoc]
  rw [e]
  exact (hT.subset fun _ h => h.1).isCompact_biUnion fun s _ =>
    (Finset.finite_toSet s).isCompact_convexHull ℝ

/-- Near a point of the interior, the points are in simplices that contain its carrier. -/
theorem near_carrier (hT : T.faces.Finite) {p : Sp 3} (hp : p ∈ interior T.space)
    {σ : Finset (Sp 3)} (hσ : ∀ v ∈ σ, 0 < coord T p v) :
    ∀ᶠ z in 𝓝 p, z ∈ T.space ∧ ∀ v ∈ σ, 0 < coord T z v := by
  have h1 : T.space ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
  have h2 : ∀ v ∈ σ, ∀ᶠ z in 𝓝 p, 0 < coord T z v := fun v hv => by
    have h3 := coord_pos_mem_nhds hT (interior_subset hp) (hσ v hv)
    rwa [nhdsWithin_eq_nhds.2 h1] at h3
  filter_upwards [h1, (Filter.eventually_all_finset σ).2 h2] with z h3 h4 using ⟨h3, h4⟩

theorem subset_of_pos {s σ : Finset (Sp 3)} {z : Sp 3} (hs : s ∈ T.faces)
    (hz : z ∈ convexHull ℝ (s : Set (Sp 3))) (h : ∀ v ∈ σ, 0 < coord T z v) : σ ⊆ s :=
    fun v hv => by
  by_contra hn
  exact (h v hv).ne' (coord_eq_zero hs hz hn)

/-- The directions from `x` that avoid the edges of `T`. -/
theorem dense_generic (hT : T.faces.Finite) (x : Sp 3) :
    Dense {y : Sp 3 | ∀ f ∈ T.faces, f.card ≤ 2 →
      y - x ∉ Submodule.span ℝ ((fun v => v - x) '' (f : Set (Sp 3)))} := by
  have e : {y : Sp 3 | ∀ f ∈ T.faces, f.card ≤ 2 →
      y - x ∉ Submodule.span ℝ ((fun v => v - x) '' (f : Set (Sp 3)))} =
      ⋂ f ∈ {f ∈ T.faces | f.card ≤ 2},
        {y | y - x ∉ Submodule.span ℝ ((fun v => v - x) '' (f : Set (Sp 3)))} := by
    ext y; simp
  rw [e]
  have hcont : Continuous fun y : Sp 3 => y - x := continuous_id.sub continuous_const
  refine dense_biInter_of_isOpen (fun f _ => ?_) (hT.subset fun _ h => h.1).countable
    fun f hf => ?_
  · exact (Submodule.closed_of_finiteDimensional _).isOpen_compl.preimage hcont
  · have h1 : Submodule.span ℝ ((fun v => v - x) '' (f : Set (Sp 3))) ≠ ⊤ := by
      intro h
      classical
      have h2 := finrank_span_finset_le_card (R := ℝ) (f.image fun v => v - x)
      rw [Set.finrank, Finset.coe_image, h, finrank_top] at h2
      have h3 := h2.trans Finset.card_image_le
      have h4 := hf.2
      simp at h3
      omega
    have h2 : Dense ((Submodule.span ℝ ((fun v => v - x) '' (f : Set (Sp 3))) :
        Set (Sp 3))ᶜ) := by
      rw [← interior_eq_empty_iff_dense_compl]
      by_contra h
      exact h1 (Submodule.eq_top_of_nonempty_interior' _ (nonempty_iff_ne_empty.2 h))
    exact h2.preimage (Homeomorph.subRight x).isOpenMap

/-- A segment that starts in a tetrahedron of `Q` and leaves the union crosses a triangle. -/
theorem crossing_aux (hT : T.faces.Finite) {s : Finset (Sp 3)} (hs : s ∈ T.faces) (h4 : s.card = 4)
    (hsQ : s ∈ Q) {x : Sp 3} (hx : x ∈ convexHull ℝ (s : Set (Sp 3)))
    (hpos : ∀ v ∈ s, 0 < coord T x v) {U : Set (Sp 3)} (hU : (interior U).Nonempty)
    (hUQ : ∀ y ∈ U, y ∉ tetraSp T Q)
    (hint : ∀ y ∈ U, ∀ p ∈ segment ℝ x y, p ∈ tetraSp T Q → p ∈ interior T.space) :
    ∃ y ∈ U, ∃ p ∈ segment ℝ x y, ∃ τ ∈ T.faces, τ.card = 3 ∧ (∀ v, 0 < coord T p v → v ∈ τ) ∧
      (∃ u ∈ T.faces, u.card = 4 ∧ τ ⊆ u ∧ u ∈ Q) ∧ ∃ u ∈ T.faces, u.card = 4 ∧ τ ⊆ u ∧ u ∉ Q := by
  classical
  obtain ⟨y, hyU, hy⟩ := (dense_generic hT x).inter_open_nonempty _ isOpen_interior hU
  have hyU := interior_subset hyU
  have hcont : Continuous fun r : ℝ => x + r • (y - x) := by fun_prop
  have hYc := (isCompact_tetraSp (Q := Q) hT)
  have hRc : IsCompact (Icc (0 : ℝ) 1 ∩ (fun r : ℝ => x + r • (y - x)) ⁻¹' tetraSp T Q) :=
    isCompact_Icc.inter_right (hYc.isClosed.preimage hcont)
  obtain ⟨r, ⟨hr, hrQ⟩, hmax⟩ := hRc.exists_isGreatest
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using ⟨s, hs, h4, hsQ, hx⟩⟩
  have hrQ : x + r • (y - x) ∈ tetraSp T Q := hrQ
  have hr1 : r < 1 := hr.2.lt_of_ne fun h => hUQ y hyU (by
    rw [h, one_smul, add_sub_cancel] at hrQ; exact hrQ)
  set p := x + r • (y - x) with hp
  have hpseg : p ∈ segment ℝ x y := by
    rw [segment_eq_image']; exact ⟨r, hr, rfl⟩
  have hpint := hint y hyU p hpseg hrQ
  obtain ⟨u, hu, hu4, huQ, hpu⟩ := hrQ
  obtain ⟨τ, hτ, hw, hτp⟩ := exists_carrier (interior_subset hpint)
  have hτu : τ ⊆ u := subset_of_pos hu hpu fun v hv => (hτp v).2 hv
  -- the carrier is not an edge
  have hcard : 3 ≤ τ.card := by
    by_contra hcon
    have hmem : r • (y - x) ∈ Submodule.span ℝ ((fun v => v - x) '' (τ : Set (Sp 3))) := by
      have h1 : r • (y - x) = ∑ v ∈ τ, coord T p v • (v - x) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, hw.sum, one_smul, hw.bary, hp, ← smul_sub]
        abel
      rw [h1]
      exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨v, hv, rfl⟩)
    rcases eq_or_ne r 0 with h0 | h0
    · have h1 : p = x := by rw [hp, h0, zero_smul, add_zero]
      have h2 : s ⊆ τ := fun v hv => (hτp v).1 (by rw [h1]; exact hpos v hv)
      have := Finset.card_le_card h2
      omega
    · exact hy τ hτ (by omega) ((Submodule.smul_mem_iff _ h0).1 hmem)
  -- one of the tetrahedra at the carrier is not in `Q`
  obtain ⟨u', hu', hu4', hτu', huQ'⟩ : ∃ u' ∈ T.faces, u'.card = 4 ∧ τ ⊆ u' ∧ u' ∉ Q := by
    by_contra! hcon
    have h1 := near_carrier hT hpint fun v (hv : v ∈ τ) => (hτp v).2 hv
    have h2 : ∀ᶠ z in 𝓝 p, z ∈ tetraSp T Q := by
      filter_upwards [h1] with z ⟨hz, hzτ⟩
      obtain ⟨w, hw, hzw⟩ := SimplicialComplex.mem_space_iff.1 hz
      have h3 := subset_of_pos hw hzw hzτ
      have h4 := card_le_four hw
      have h5 := Finset.card_le_card h3
      by_cases h6 : w.card = 4
      · exact ⟨w, hw, h6, hcon w hw h6 h3, hzw⟩
      · rw [← Finset.eq_of_subset_of_card_le h3 (by omega)] at hzw
        exact ⟨u, hu, hu4, huQ, hull_mono hτu hzw⟩
    have h3 : ∀ᶠ q in 𝓝[>] r, x + q • (y - x) ∈ tetraSp T Q :=
      nhdsWithin_le_nhds (hcont.continuousAt.eventually h2)
    obtain ⟨q, hq, hq1⟩ := (h3.and (Ioo_mem_nhdsGT hr1)).exists
    have := hmax ⟨⟨hr.1.trans hq1.1.le, hq1.2.le⟩, hq⟩
    linarith [hq1.1]
  have hcard' : τ.card = 3 := by
    have h1 := card_le_four hτ
    by_contra h2
    have h3 := Finset.eq_of_subset_of_card_le hτu (by omega)
    have h4 := Finset.eq_of_subset_of_card_le hτu' (by omega)
    exact huQ' (h4 ▸ h3 ▸ huQ)
  exact ⟨y, hyU, p, hpseg, τ, hτ, hcard', fun v hv => (hτp v).1 hv, ⟨u, hu, hu4, hτu, huQ⟩,
    u', hu', hu4', hτu', huQ'⟩

/-- The crossing lemma at a point `c` of the relative interior of `ρ`. -/
theorem exists_crossing_at (hT : T.faces.Finite) {ρ s s' : Finset (Sp 3)} {c : Sp 3}
    (hc : c ∈ interior T.space) (hcρ : c ∈ convexHull ℝ (ρ : Set (Sp 3)))
    (hcpos : ∀ v ∈ ρ, 0 < coord T c v)
    (hs : s ∈ T.faces) (h4 : s.card = 4) (hρs : ρ ⊆ s) (hsQ : s ∈ Q)
    (hs' : s' ∈ T.faces) (h4' : s'.card = 4) (hρs' : ρ ⊆ s') (hsQ' : s' ∉ Q) :
    ∃ τ ∈ T.faces, τ.card = 3 ∧ ρ ⊆ τ ∧ (∃ u ∈ T.faces, u.card = 4 ∧ τ ⊆ u ∧ u ∈ Q) ∧
      ∃ u ∈ T.faces, u.card = 4 ∧ τ ⊆ u ∧ u ∉ Q := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (near_carrier hT hc hcpos)
  have hballint : ball (c) δ ⊆ interior T.space :=
    interior_maximal (fun z hz => (hball z hz).1) isOpen_ball
  -- a point of the interior of a tetrahedron, in the ball
  have hnear : ∀ t ∈ T.faces, ρ ⊆ t → ∃ x ∈ ball (c) δ,
      x ∈ convexHull ℝ (t : Set (Sp 3)) ∧ ∀ v ∈ t, 0 < coord T x v := by
    intro t ht hρt
    have htn := T.nonempty_of_mem_faces ht
    have hb := hull_mono hρt hcρ
    have h1 : Tendsto (fun d : ℝ => (1 - d) • c + d • bar t) (𝓝[>] 0) (𝓝 (c)) := by
      have h2 : Continuous fun d : ℝ => (1 - d) • c + d • bar t := by fun_prop
      have h3 := h2.tendsto 0
      rw [sub_zero, one_smul, zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨d, hd, hd0, hd1⟩ := ((h1.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    refine ⟨_, hd, convex_convexHull ℝ _ hb (bar_mem htn) (by linarith) hd0.le (by ring),
      fun u hu => ?_⟩
    rw [coord_combo ht hb (bar_mem htn) (by linarith) hd0.le (by ring), coord_bar ht hu]
    have h4 : (0 : ℝ) < (t.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast htn.card_pos)
    have := mul_nonneg (by linarith : 0 ≤ 1 - d) (coord_nonneg T (c) u)
    have := mul_pos hd0 h4
    linarith
  obtain ⟨x, hxb, hx, hxpos⟩ := hnear s hs hρs
  obtain ⟨y, hyb, hy, hypos⟩ := hnear s' hs' hρs'
  have hU : ∀ᶠ z in 𝓝 y, z ∈ ball (c) δ ∩ {z | ∀ v ∈ s', 0 < coord T z v} := by
    filter_upwards [isOpen_ball.mem_nhds hyb, near_carrier hT (hballint hyb) hypos] with z h1 h2
      using ⟨h1, h2.2⟩
  obtain ⟨z, hz, p, hp, τ, hτ, h3, hτp, h5, h6⟩ := crossing_aux hT hs h4 hsQ hx hxpos
    ⟨y, mem_interior_iff_mem_nhds.2 hU⟩ (by
      rintro z ⟨-, hz⟩ ⟨u, hu, hu4, huQ, hzu⟩
      have := Finset.eq_of_subset_of_card_le (subset_of_pos hu hzu hz) (by omega)
      exact hsQ' (this ▸ huQ))
    fun z hz p hp _ => hballint ((convex_ball _ _).segment_subset hxb hz.1 hp)
  exact ⟨τ, hτ, h3, fun v hv =>
    hτp v ((hball p ((convex_ball _ _).segment_subset hxb hz.1 hp)).2 v hv), h5, h6⟩

theorem exists_crossing (hT : T.faces.Finite) {ρ s s' : Finset (Sp 3)} (hρ : ρ ∈ T.faces)
    (hc : bar ρ ∈ interior T.space) (hs : s ∈ T.faces) (h4 : s.card = 4) (hρs : ρ ⊆ s) (hsQ : s ∈ Q)
    (hs' : s' ∈ T.faces) (h4' : s'.card = 4) (hρs' : ρ ⊆ s') (hsQ' : s' ∉ Q) :
    ∃ τ ∈ T.faces, τ.card = 3 ∧ ρ ⊆ τ ∧ (∃ u ∈ T.faces, u.card = 4 ∧ τ ⊆ u ∧ u ∈ Q) ∧
      ∃ u ∈ T.faces, u.card = 4 ∧ τ ⊆ u ∧ u ∉ Q := by
  have hρn := T.nonempty_of_mem_faces hρ
  exact exists_crossing_at hT hc (bar_mem hρn) (fun v hv => by
    rw [coord_bar hρ hv]; exact inv_pos.2 (by exact_mod_cast hρn.card_pos)) hs h4 hρs hsQ hs' h4'
      hρs' hsQ'

theorem closed_empty (hT : T.faces.Finite) (hint : tetraSp T Q ⊆ interior T.space)
    (hQ : ∀ τ ∈ T.faces, τ.card = 3 → ∀ u ∈ T.faces, u.card = 4 → τ ⊆ u → u ∈ Q →
      ∀ u' ∈ T.faces, u'.card = 4 → τ ⊆ u' → u' ∈ Q) :
    ∀ s ∈ T.faces, s.card = 4 → s ∉ Q := by
  intro s hs h4 hsQ
  have hsn := T.nonempty_of_mem_faces hs
  have hcl := (isCompact_tetraSp (Q := Q) hT)
  have hne : ((tetraSp T Q)ᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact noncompact_univ (Sp 3) (h ▸ hcl)
  obtain ⟨y, hy, p, hp, τ, hτ, h3, -, ⟨u, hu, hu4, h5, h6⟩, u', hu', hu4', h7, h8⟩ :=
    crossing_aux hT hs h4 hsQ (bar_mem hsn) (fun v hv => by
      rw [coord_bar hs hv]; exact inv_pos.2 (by exact_mod_cast hsn.card_pos))
      (U := (tetraSp T Q)ᶜ) (by rwa [hcl.isClosed.isOpen_compl.interior_eq]) (fun _ h => h)
      fun _ _ _ _ h => hint h
  exact h8 (hQ τ hτ h3 u hu hu4 h5 h6 u' hu' hu4' h7)

/-- A triangle with a face `σ` whose barycentre is in the interior is in exactly two tetrahedra. -/
theorem tetra_two_of (hT : T.faces.Finite) {σ τ : Finset (Sp 3)} (hσ : σ ∈ T.faces)
    (hc : bar σ ∈ interior T.space) (hτ : τ ∈ T.faces) (h3 : τ.card = 3) (hστ : σ ⊆ τ) :
    ∃ u u', u ≠ u' ∧ ∀ s, s ∈ T.faces ∧ s.card = 4 ∧ τ ⊆ s ↔ s = u ∨ s = u' := by
  obtain ⟨u, hu, u', hu', hne, h4, h4', h5, h5'⟩ := exists_two_tetra hT hσ hc hτ h3 hστ
  refine ⟨u, u', hne, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · by_contra! hcon
    obtain ⟨x, hxσ⟩ := T.nonempty_of_mem_faces hσ
    have hx := hστ hxσ
    have hf : ∀ i : Fin 3, (![u, u', s] i) ∈ T.faces ∧ (![u, u', s] i).card = 4 ∧
        τ ⊆ ![u, u', s] i := by
      intro i
      fin_cases i
      exacts [⟨hu, h4, h5⟩, ⟨hu', h4', h5'⟩, hs]
    refine link_at_most hT hσ hc (e := τ.erase x) (by rw [Finset.card_erase_of_mem hx, h3])
      (t := fun i => (![u, u', s] i).erase x) (fun i => ?_) fun i j hij => ?_
    · obtain ⟨a1, a2, a3⟩ := hf i
      obtain ⟨b1, b2⟩ := link_tri a1 a2 (hστ.trans a3) hxσ
      exact ⟨b1, b2, Finset.erase_subset_erase _ a3⟩
    · have hij : (![u, u', s] i).erase x = (![u, u', s] j).erase x := hij
      have h6 : ![u, u', s] i = ![u, u', s] j := by
        rw [← Finset.insert_erase ((hf i).2.2 hx), hij, Finset.insert_erase ((hf j).2.2 hx)]
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h6 hne
        | exact absurd h6.symm hne
        | exact absurd h6 hcon.1
        | exact absurd h6.symm hcon.1
        | exact absurd h6 hcon.2
        | exact absurd h6.symm hcon.2
  · rintro (rfl | rfl)
    exacts [⟨hu, h4, h5⟩, ⟨hu', h4', h5'⟩]

/-- A triangle whose barycentre is in the interior is in exactly two tetrahedra. -/
theorem tetra_two (hT : T.faces.Finite) {τ : Finset (Sp 3)} (hτ : τ ∈ T.faces) (h3 : τ.card = 3)
    (hc : bar τ ∈ interior T.space) :
    ∃ u u', u ≠ u' ∧ ∀ s, s ∈ T.faces ∧ s.card = 4 ∧ τ ⊆ s ↔ s = u ∨ s = u' :=
  tetra_two_of hT hτ hc hτ h3 subset_rfl

end DetCofPos.Alexander
