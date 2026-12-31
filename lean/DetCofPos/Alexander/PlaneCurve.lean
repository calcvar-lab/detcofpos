import DetCofPos.Alexander.Sides
import DetCofPos.Alexander.ConeFill
import DetCofPos.Alexander.Exists

/-!
# A simple closed curve in a horizontal plane bounds a polygonal disc

This is the theorem of Schoenflies for a polygon of the plane. The polygon `B` is in the relative
interior of the horizontal face `flat C s` of a triangulated sphere `S`, for instance the boundary
of a box. By `curve_split`, `B` cuts `S` into two discs. The part of `S` outside the open face is
connected and does not meet `B`, so one of the discs is in the face.

* `IsDiscCx.exists_isDiscChart`, `IsDiscCx.isPreconnected_inner`, `IsDiscCx.sub_closure`,
  `IsDiscCx.isPreconnected_bdry`: the interior and the boundary of a triangulated disc.
* `pullPlane`: the complex of the plane given by a complex in a horizontal plane.
* `IsFace S C s`: the assumptions on the face.
* `isFace_boxShell`: they hold for the upper face of a convex prism.
* `exists_planeDisc`: the polygon is `frontier P`, for a polygonal disc `P` in the interior of `C`.

The number of simplices of `P` is not stated here. It is at most the number of simplices of `S`.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

variable {T S D D₁ D₂ B : SimplicialComplex ℝ (Sp 3)} {C P : Set (Sp 2)} {s : ℝ}

/-! ### The interior and the boundary of a triangulated disc -/

theorem IsDiscCx.exists_isDiscChart (d : IsDiscCx T D B) (hT : T.faces.Finite) :
    ∃ (R : ℝ) (δ : Sp 3 → Dbl ℝ), IsDiscChart R B.space D.space δ := by
  obtain ⟨R, hR, hc⟩ := exists_ctrl hT
  obtain ⟨δ, h, -⟩ := d.exists_chart (N := (T.faces.ncard : ℝ) + R) hT
    (by linarith [Nat.cast_nonneg (α := ℝ) T.faces.ncard]) (by linarith) hR
    (by linarith [Real.add_one_le_exp ((T.faces.ncard : ℝ) + R),
      Nat.cast_nonneg (α := ℝ) T.faces.ncard]) hc
  exact ⟨_, δ, h⟩

theorem IsDiscCx.isPreconnected_inner (d : IsDiscCx T D B) (hT : T.faces.Finite) :
    IsPreconnected (D.space \ B.space) := by
  obtain ⟨R, δ, h⟩ := d.exists_isDiscChart hT
  exact h.isPreconnected

theorem IsDiscCx.sub_closure (d : IsDiscCx T D B) (hT : T.faces.Finite) :
    D.space ⊆ closure (D.space \ B.space) := by
  obtain ⟨R, δ, h⟩ := d.exists_isDiscChart hT
  obtain ⟨k, k1, k2, k3⟩ := h.dist.symm
  intro x hx
  have h1 : δ x ∈ closure (ball (0 : Dbl ℝ) 1) := by
    rw [closure_ball _ one_ne_zero]; exact h.dist.mapsTo hx
  have h2 : ContinuousWithinAt k (ball 0 1) (δ x) :=
    (k1.contOn _ (h.dist.mapsTo hx)).mono ball_subset_closedBall
  have h3 := h2.mem_closure h1 (t := D.space \ B.space) fun w hw => by
    have hw' := ball_subset_closedBall hw
    refine ⟨k1.mapsTo hw', fun k' => ?_⟩
    have := h.norm_eq k'
    rw [k3 hw'] at this
    exact (mem_ball_zero_iff.1 hw).ne this
  rwa [k2 hx] at h3

theorem IsDiscCx.isPreconnected_bdry (d : IsDiscCx T D B) (hT : T.faces.Finite) :
    IsPreconnected B.space := by
  obtain ⟨R, δ, h⟩ := d.exists_isDiscChart hT
  obtain ⟨k, k1, k2, k3⟩ := h.dist.symm
  have e : B.space = k '' sphere 0 1 := by
    rw [← h.bdry, image_image]
    ext x
    constructor
    · exact fun hx => ⟨x, hx, k2 (h.sub hx)⟩
    · rintro ⟨y, hy, rfl⟩
      change k (δ y) ∈ B.space
      rwa [k2 (h.sub hy)]
  rw [e]
  refine (isPreconnected_sphere ?_ _ _).image _ (k1.contOn.mono sphere_subset_closedBall)
  have : Module.rank ℝ (Dbl ℝ) = 2 := by
    rw [(WithLp.linearEquiv 1 ℝ (ℝ × ℝ)).rank_eq, rank_prod', Module.rank_self]; norm_num
  rw [this]; norm_num

/-! ### The complex of the plane -/

/-- The horizontal plane at the height `s`. -/
def lifted (s : ℝ) : Sp 2 →ᵃ[ℝ] Sp 3 where
  toFun p := emb (pt p s)
  linear := LinearMap.pi ![LinearMap.proj 0, LinearMap.proj 1, 0]
  map_vadd' p v := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact (zero_add s).symm

theorem hor_lifted (p : Sp 2) : hor (lifted s p) = p := hor_emb _

theorem lifted_two (p : Sp 2) : lifted s p 2 = s := rfl

theorem lifted_hor {x : Sp 3} (hx : x 2 = s) : lifted s (hor x) = x := by
  rw [← hx]; exact emb_hor x

theorem lifted_inj : Function.Injective (lifted s) := fun p q h => by
  rw [← hor_lifted (s := s) p, h, hor_lifted]

theorem continuous_lifted : Continuous (lifted s) :=
  continuous_embpt.comp (continuous_id.prodMk continuous_const)

open Classical in
/-- The simplices of the plane whose copy at the height `s` is in `D`. -/
noncomputable def pullPlane (D : SimplicialComplex ℝ (Sp 3)) (s : ℝ) :
    SimplicialComplex ℝ (Sp 2) where
  faces := {t | t.image (lifted s) ∈ D.faces}
  isRelLowerSet_faces := fun _ ht => ⟨Finset.image_nonempty.1 (D.nonempty_of_mem_faces ht),
    fun _ h h' => D.down_closed ht (Finset.image_subset_image h) (h'.image _)⟩
  indep := fun {t} ht => by
    have h1 := D.indep ht
    let j : t ↪ (t.image (lifted s) : Finset (Sp 3)) :=
      ⟨fun x => ⟨lifted s x.1, Finset.mem_image_of_mem _ x.2⟩,
        fun x y h => Subtype.ext (lifted_inj (congrArg Subtype.val h))⟩
    have h2 : AffineIndependent ℝ (lifted s ∘ ((↑) : t → Sp 2)) := h1.comp_embedding j
    exact h2.of_comp _
  inter_subset_convexHull := fun {t t'} ht ht' x hx => by
    have hh : ∀ u : Finset (Sp 2), convexHull ℝ ((u.image (lifted s) : Finset (Sp 3)) : Set (Sp 3))
        = lifted s '' convexHull ℝ (u : Set (Sp 2)) := fun u => by
      rw [Finset.coe_image, AffineMap.image_convexHull]
    have h1 := D.inter_subset_convexHull ht ht'
      ⟨hh t ▸ mem_image_of_mem _ hx.1, hh t' ▸ mem_image_of_mem _ hx.2⟩
    rw [Finset.coe_image, Finset.coe_image, ← image_inter lifted_inj, ← AffineMap.image_convexHull]
      at h1
    exact (lifted_inj.mem_set_image).1 h1

theorem pullPlane_finite (hD : D.faces.Finite) : (pullPlane D s).faces.Finite := by
  classical
  exact hD.preimage (f := fun t : Finset (Sp 2) => t.image (lifted s))
    (Finset.image_injective lifted_inj).injOn

theorem pullPlane_space (h : ∀ x ∈ D.space, x 2 = s) :
    (pullPlane D s).space = lifted s ⁻¹' D.space := by
  classical
  ext p
  rw [mem_preimage, SimplicialComplex.mem_space_iff, SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨t, ht, hp⟩
    refine ⟨_, ht, ?_⟩
    rw [Finset.coe_image, ← AffineMap.image_convexHull]
    exact mem_image_of_mem _ hp
  · rintro ⟨t, ht, hp⟩
    have e : (t.image hor).image (lifted s) = t := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := t)]
      exact Finset.image_congr fun x hx => lifted_hor (h x (D.subset_space ht hx))
    refine ⟨t.image hor, by change _ ∈ D.faces; rwa [e], ?_⟩
    rw [← e, Finset.coe_image (s := t.image hor), ← AffineMap.image_convexHull] at hp
    exact lifted_inj.mem_set_image.1 hp

/-! ### The disc -/

/-- `flat C s` is a face of the surface `S`, and the rest of the surface is connected. -/
structure IsFace (S : Set (Sp 3)) (C : Set (Sp 2)) (s : ℝ) : Prop where
  sub : flat C s ⊆ S
  closed : IsClosed C
  rest_closed : IsClosed (S \ flat (interior C) s)
  rest : IsPreconnected (S \ flat (interior C) s)
  nonempty : (S \ flat (interior C) s).Nonempty
  outer : IsPreconnected (interior C)ᶜ

theorem isClosed_flat (hC : IsClosed C) : IsClosed (flat C s) :=
  (hC.preimage hor.continuous).inter (isClosed_singleton.preimage (continuous_apply 2))

/-- One of the two discs is in the face. -/
theorem IsFace.disc_sub (h : IsFace S.space C s) (hT : T.faces.Finite) (d₁ : IsDiscCx T D₁ B)
    (d₂ : IsDiscCx T D₂ B) (hu : S.space = D₁.space ∪ D₂.space)
    (hi : D₁.space ∩ D₂.space = B.space) (hB : B.space ⊆ flat (interior C) s) :
    D₁.space ⊆ flat (interior C) s ∨ D₂.space ⊆ flat (interior C) s := by
  have c₁ := (isCompact_space (hT.subset d₁.sub)).isClosed
  have c₂ := (isCompact_space (hT.subset d₂.sub)).isClosed
  have key := isPreconnected_closed_iff.1 h.rest _ _ c₁ c₂ (hu ▸ sdiff_subset)
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hcon
  obtain ⟨z, hz, hz'⟩ := key ⟨x, ⟨hu ▸ Or.inl hx, hx'⟩, hx⟩ ⟨y, ⟨hu ▸ Or.inr hy, hy'⟩, hy⟩
  exact hz.2 (hB (hi ▸ hz'))

/-- The disc in the face is a polygonal disc of the plane. -/
theorem IsFace.isPlaneDisc (h : IsFace S.space C s) (hT : T.faces.Finite) (d₁ : IsDiscCx T D₁ B)
    (d₂ : IsDiscCx T D₂ B) (hu : S.space = D₁.space ∪ D₂.space)
    (hi : D₁.space ∩ D₂.space = B.space) (hD : D₂.space ⊆ flat (interior C) s) :
    IsPlaneDisc (lifted s ⁻¹' D₂.space) ∧
      lifted s ⁻¹' B.space = frontier (lifted s ⁻¹' D₂.space) := by
  have c₁ := (isCompact_space (hT.subset d₁.sub)).isClosed
  have c₂ := (isCompact_space (hT.subset d₂.sub)).isClosed
  have hB : B.space ⊆ D₂.space := hi ▸ inter_subset_right
  have hB₁ : B.space ⊆ D₁.space := hi ▸ inter_subset_left
  have hl : ∀ x ∈ D₂.space, lifted s (hor x) = x := fun x hx => lifted_hor (hD hx).2
  have hC : ∀ p, lifted s p ∈ D₂.space → p ∈ interior C := fun p hp => by
    have := (hD hp).1; rwa [hor_lifted] at this
  have im : ∀ A ⊆ D₂.space, lifted s ⁻¹' A = hor '' A := fun A hA => by
    ext p
    constructor
    · exact fun hp => ⟨_, hp, hor_lifted p⟩
    · rintro ⟨x, hx, rfl⟩; rw [mem_preimage, hl x (hA hx)]; exact hx
  set P := lifted s ⁻¹' D₂.space with hP
  have cP : IsClosed P := c₂.preimage continuous_lifted
  -- the interior of `P`
  have int : interior P = lifted s ⁻¹' (D₂.space \ B.space) := by
    refine Subset.antisymm (fun p hp => ⟨(interior_subset hp : p ∈ P), fun hb => ?_⟩) ?_
    · -- a point of `B` is a limit of points of the other disc
      have h1 := d₁.sub_closure hT (hB₁ hb)
      have hA : lifted s p ∉ S.space \ flat (interior C) s := fun k => k.2 (hD (hB hb))
      have ho : IsOpen (hor ⁻¹' interior P ∩ (S.space \ flat (interior C) s)ᶜ) :=
        (isOpen_interior.preimage hor.continuous).inter h.rest_closed.isOpen_compl
      obtain ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩ := mem_closure_iff.1 h1 _ ho
        ⟨by rw [mem_preimage, hor_lifted]; exact hp, hA⟩
      have hyS : y ∈ S.space := hu ▸ Or.inl hy3
      have hyf : y ∈ flat (interior C) s := by
        by_contra k; exact hy2 ⟨hyS, k⟩
      have h2 : lifted s (hor y) ∈ D₂.space :=
        (interior_subset (show hor y ∈ interior P from hy1) : hor y ∈ P)
      rw [lifted_hor hyf.2] at h2
      exact hy4 (hi ▸ ⟨hy3, h2⟩)
    · intro p hp
      have hn : lifted s p ∉ D₁.space := fun k => hp.2 (hi ▸ ⟨k, hp.1⟩)
      refine mem_interior.2 ⟨interior C ∩ lifted s ⁻¹' D₁.spaceᶜ, fun q hq => ?_,
        isOpen_interior.inter (c₁.isOpen_compl.preimage continuous_lifted), hC p hp.1, hn⟩
      have h1 : lifted s q ∈ S.space :=
        h.sub ⟨by rw [hor_lifted]; exact interior_subset hq.1, rfl⟩
      rw [hu] at h1
      exact h1.resolve_left hq.2
  have fr : lifted s ⁻¹' B.space = frontier P := by
    rw [cP.frontier_eq, int, ← preimage_sdiff, sdiff_sdiff_cancel_left hB]
  refine ⟨⟨⟨pullPlane D₂ s, pullPlane_finite (hT.subset d₂.sub),
    pullPlane_space fun x hx => (hD hx).2⟩, ?_, ?_, ?_, ?_, ?_⟩, fr⟩
  · obtain ⟨G⟩ := d₂.chart
    exact ⟨⟨fun p => G.h (lifted s p), fun z => hor (G.g z),
      G.h_cont.comp continuous_lifted.continuousOn fun p hp => hp,
      hor.continuous.comp_continuousOn G.g_cont, fun p hp => G.h_maps hp,
      fun z hz => by rw [hP, mem_preimage, hl _ (G.g_maps hz)]; exact G.g_maps hz,
      fun p hp => by rw [G.gh _ hp, hor_lifted],
      fun z hz => by rw [hl _ (G.g_maps hz), G.hg z hz]⟩⟩
  · intro p hp
    rw [int, im _ sdiff_subset]
    have h1 := image_closure_subset_closure_image hor.continuous
      (mem_image_of_mem hor (d₂.sub_closure hT hp))
    rwa [hor_lifted] at h1
  · rw [← fr, im _ hB]
    exact (d₂.isPreconnected_bdry hT).image _ hor.continuous.continuousOn
  · -- the exterior
    have hout : (interior C)ᶜ ⊆ Pᶜ := compl_subset_compl.2 fun p hp => hC p hp
    have hrest : S.space \ flat (interior C) s ⊆ D₁.space \ B.space := fun x hx =>
      ⟨(hu ▸ hx.1 : x ∈ D₁.space ∪ D₂.space).resolve_right fun k => hx.2 (hD k),
        fun k => hx.2 (hD (hB k))⟩
    have half : ∀ U V : Set (Sp 2), IsOpen U → IsOpen V → Pᶜ ⊆ U ∪ V → (interior C)ᶜ ⊆ U →
        (Pᶜ ∩ V).Nonempty → (Pᶜ ∩ (U ∩ V)).Nonempty := by
      rintro U V hU hV hUV hCU ⟨q, hq, hqV⟩
      by_cases hqC : q ∈ interior C
      swap
      · exact ⟨q, hq, hCU hqC, hqV⟩
      obtain ⟨a, ha⟩ := h.nonempty
      have hq1 : lifted s q ∈ D₁.space \ B.space := by
        have h1 : lifted s q ∈ S.space :=
          h.sub ⟨by rw [hor_lifted]; exact interior_subset hqC, rfl⟩
        rw [hu] at h1
        exact ⟨h1.resolve_right hq, fun k => hq (hB k)⟩
      have hnP : ∀ x ∈ D₁.space \ B.space, x 2 = s → hor x ∈ Pᶜ := fun x hx hs k => by
        rw [hP, mem_preimage, lifted_hor hs] at k
        exact hx.2 (hi ▸ ⟨hx.1, k⟩)
      obtain ⟨z, hz, hz1, hz2⟩ := d₁.isPreconnected_inner hT
        (hor ⁻¹' U ∪ (flat C s)ᶜ) (hor ⁻¹' V ∩ (S.space \ flat (interior C) s)ᶜ)
        ((hU.preimage hor.continuous).union (isClosed_flat h.closed).isOpen_compl)
        ((hV.preimage hor.continuous).inter h.rest_closed.isOpen_compl)
        (fun x hx => by
          by_cases k : x ∈ flat (interior C) s
          · rcases hUV (hnP x hx k.2) with k' | k'
            · exact Or.inl (Or.inl k')
            · exact Or.inr ⟨k', fun k'' => k''.2 k⟩
          · by_cases k' : x ∈ flat C s
            · exact Or.inl (Or.inl (hCU fun k'' => k ⟨k'', k'.2⟩))
            · exact Or.inl (Or.inr k'))
        ⟨a, hrest ha, by
          by_cases k' : a ∈ flat C s
          · exact Or.inl (hCU fun k'' => ha.2 ⟨k'', k'.2⟩)
          · exact Or.inr k'⟩
        ⟨_, hq1, by rw [mem_preimage, hor_lifted]; exact hqV,
          fun k => k.2 ⟨by rw [hor_lifted]; exact hqC, rfl⟩⟩
      have hzf : z ∈ flat (interior C) s := by
        by_contra k; exact hz2.2 ⟨hu ▸ Or.inl hz.1, k⟩
      exact ⟨hor z, hnP z hz hzf.2,
        hz1.resolve_right fun k => k ⟨interior_subset hzf.1, hzf.2⟩, hz2.1⟩
    intro U V hU hV hUV hPU hPV
    have h1 := isPreconnected_iff_subset_of_disjoint.1 h.outer U V hU hV (hout.trans hUV)
    by_cases h2 : ((interior C)ᶜ ∩ (U ∩ V)).Nonempty
    · exact h2.mono (inter_subset_inter_left _ hout)
    rcases h1 (not_nonempty_iff_eq_empty.1 h2) with h3 | h3
    · exact half U V hU hV hUV h3 hPV
    · rw [inter_comm U V]; exact half V U hV hU (by rwa [union_comm]) h3 hPU
  · rw [int, im _ sdiff_subset]
    exact (d₂.isPreconnected_inner hT).image _ hor.continuous.continuousOn

/-- The boundary of the product of `C` with `[lo, s]`. -/
def boxShell (C : Set (Sp 2)) (lo s : ℝ) : Set (Sp 3) :=
  wall (frontier C) lo s ∪ flat C lo ∪ flat C s

/-- **The upper face of a convex prism.** -/
theorem isFace_boxShell {lo : ℝ} (hC : IsCompact C) (hc : Convex ℝ C)
    (hne : (interior C).Nonempty) (hlo : lo < s) : IsFace (boxShell C lo s) C s := by
  have hcl := hC.isClosed
  have fsub : frontier C ⊆ C := hcl.frontier_subset
  have e : boxShell C lo s \ flat (interior C) s = wall (frontier C) lo s ∪ flat C lo := by
    ext x
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact Or.inl ⟨hcl.frontier_eq ▸ ⟨h.1, fun k => h' ⟨k, h.2⟩⟩, h.2 ▸ hlo.le, h.2.le⟩
    · intro h
      refine ⟨Or.inl h, fun k => ?_⟩
      rcases h with h | h
      · exact h.1.2 k.1
      · exact hlo.ne (h.2.symm.trans k.2)
  obtain ⟨q, hq⟩ := hne
  have hq' : lifted lo q ∈ flat C lo := ⟨by rw [hor_lifted]; exact interior_subset hq, rfl⟩
  have fl : IsPreconnected (flat C lo) := by
    have : flat C lo = lifted lo '' C := by
      ext x
      exact ⟨fun h => ⟨hor x, h.1, lifted_hor h.2⟩, fun ⟨p, hp, k⟩ => k ▸
        ⟨by rw [hor_lifted]; exact hp, rfl⟩⟩
    rw [this]; exact hc.isPreconnected.image _ continuous_lifted.continuousOn
  refine ⟨subset_union_right, hcl, ?_, ?_, ?_, ?_⟩
  · rw [e]
    refine IsClosed.union ?_ (isClosed_flat hcl)
    exact (isClosed_frontier.preimage hor.continuous).inter
      ((isClosed_le continuous_const (continuous_apply 2)).inter
        (isClosed_le (continuous_apply 2) continuous_const))
  · rw [e]
    refine isPreconnected_of_forall (lifted lo q) fun x hx => ?_
    rcases hx with hx | hx
    swap
    · exact ⟨_, subset_union_right, hq', hx, fl⟩
    refine ⟨flat C lo ∪ (fun t => emb (pt (hor x) t)) '' Icc lo s, ?_, Or.inl hq',
      Or.inr ⟨x 2, hx.2, emb_hor x⟩, ?_⟩
    · rintro y (hy | ⟨t, ht, rfl⟩)
      · exact Or.inr hy
      · exact Or.inl ⟨by rw [hor_emb]; exact hx.1, ht⟩
    · refine fl.union (lifted lo (hor x)) ⟨by rw [hor_lifted]; exact fsub hx.1, rfl⟩
        ⟨lo, ⟨le_rfl, hlo.le⟩, rfl⟩ ?_
      exact isPreconnected_Icc.image _
        (continuous_embpt.comp (continuous_const.prodMk continuous_id)).continuousOn
  · rw [e]; exact ⟨_, Or.inr hq'⟩
  · have h1 := (isPreconnected_compl_of_convex_of_lt one_lt_two hC hc).closure
    rwa [closure_compl] at h1

/-- **The theorem of Schoenflies for a polygon.** -/
theorem exists_planeDisc (hT : T.faces.Finite) (σ : IsSphCx T S) (h : IsFace S.space C s)
    (b : IsCircCx B) (hBS : B.faces ⊆ S.faces) (hB : B.space ⊆ flat (interior C) s) :
    ∃ P, IsPlaneDisc P ∧ P ⊆ interior C ∧ B.space = flat (frontier P) s ∧
      ∃ D, IsDiscCx T D B ∧ D.faces ⊆ S.faces ∧ D.space = flat P s := by
  obtain ⟨D₁, D₂, d₁, d₂, s₁, s₂, h1, h2⟩ := curve_split hT σ b hBS
  have hu : S.space = D₁.space ∪ D₂.space := space_of_iff h2
  have hi : D₁.space ∩ D₂.space = B.space := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨v, hv, hxv⟩ := SimplicialComplex.mem_space_iff.1 hx'
      classical
      have h3 := T.inter_subset_convexHull (d₁.sub hu) (d₂.sub hv) ⟨hxu, hxv⟩
      rw [← Finset.coe_inter] at h3
      have hn : (u ∩ v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro e; rw [e] at h3; simp at h3
      exact SimplicialComplex.mem_space_iff.2 ⟨_, h1 _
        (D₁.down_closed hu Finset.inter_subset_left hn)
        (D₂.down_closed hv Finset.inter_subset_right hn), h3⟩
    · intro hx
      obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact ⟨SimplicialComplex.mem_space_iff.2 ⟨u, d₁.bdSub hu, hxu⟩,
        SimplicialComplex.mem_space_iff.2 ⟨u, d₂.bdSub hu, hxu⟩⟩
  have key : ∀ {X Y : SimplicialComplex ℝ (Sp 3)}, IsDiscCx T X B → IsDiscCx T Y B →
      Y.faces ⊆ S.faces → S.space = X.space ∪ Y.space → X.space ∩ Y.space = B.space →
      Y.space ⊆ flat (interior C) s → ∃ P, IsPlaneDisc P ∧ P ⊆ interior C ∧
        B.space = flat (frontier P) s ∧
        ∃ D, IsDiscCx T D B ∧ D.faces ⊆ S.faces ∧ D.space = flat P s := by
    intro X Y dX dY hY hu hi hs
    obtain ⟨p1, p2⟩ := h.isPlaneDisc hT dX dY hu hi hs
    have fl : ∀ A ⊆ flat (interior C) s, A = flat (lifted s ⁻¹' A) s := fun A hA => by
      ext x
      constructor
      · exact fun hx => ⟨by rw [mem_preimage, lifted_hor (hA hx).2]; exact hx, (hA hx).2⟩
      · rintro ⟨hx, e⟩; rwa [mem_preimage, lifted_hor e] at hx
    refine ⟨_, p1, fun p hp => ?_, p2 ▸ fl _ hB, Y, dY, hY, fl _ hs⟩
    have := (hs hp).1; rwa [hor_lifted] at this
  rcases h.disc_sub hT d₁ d₂ hu hi hB with k | k
  · exact key d₂ d₁ s₁ (hu.trans (union_comm _ _)) ((inter_comm _ _).trans hi) k
  · exact key d₁ d₂ s₂ hu hi k

end DetCofPos.Alexander
