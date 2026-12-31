import DetCofPos.Alexander.AffCell
import DetCofPos.Alexander.PlaneCurve
import DetCofPos.Alexander.SlabInv

/-!
# The image of a triangulated sphere is a triangulated sphere

Let `H` be a piecewise affine homeomorphism from `A` onto `A'`, where `A` is a compact set defined
by finitely many affine inequalities. Let `S` be a triangulated sphere in `A`.

* `imgCx`: the image of a complex by a map that is injective, and affine on each simplex.
* `bdryCx D`: the edges of `D` that are in exactly one triangle, with their vertices.
* `IsDiscCx.not_bdry_image`: a homeomorphism between two triangulated discs preserves the
  boundaries. This is the invariance of domain in the plane.
* `exists_image_sphere`: there is a triangulation of `A'` in which `H '' S` is a triangulated
  sphere.

The number of simplices and their constants are not bounded here.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

/-! ### The image of a complex -/

section Map

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {s : Finset E}

open Classical in
/-- The image of a simplex. -/
theorem AffOn.hull_image (h : AffOn f (convexHull ℝ (s : Set E))) :
    convexHull ℝ ((s.image f : Finset F) : Set F) = f '' convexHull ℝ (s : Set E) := by
  obtain ⟨M, b, hM⟩ := h.exists_linear (convex_convexHull ℝ _)
  let g : E →ᵃ[ℝ] F := M.toAffineMap + AffineMap.const ℝ E b
  have hg : ∀ x ∈ convexHull ℝ (s : Set E), f x = g x := fun x hx => hM x hx
  rw [image_congr hg, AffineMap.image_convexHull, Finset.coe_image,
    image_congr fun x hx => hg x (subset_convexHull ℝ _ hx)]

/-- An affine map that is injective on a simplex preserves the affine independence. -/
theorem AffOn.weights (h : AffOn f (convexHull ℝ (s : Set E)))
    (hi : InjOn f (convexHull ℝ (s : Set E))) (hs : AffineIndependent ℝ ((↑) : s → E))
    {w : E → ℝ} (w0 : ∑ v ∈ s, w v = 0) (w1 : ∑ v ∈ s, w v • f v = 0) : ∀ v ∈ s, w v = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact fun v hv => absurd hv (Finset.notMem_empty v)
  obtain ⟨M, b, hM⟩ := h.exists_linear (convex_convexHull ℝ _)
  have hV : ∀ v ∈ s, v ∈ convexHull ℝ (s : Set E) := fun v hv => subset_convexHull ℝ _ hv
  -- the linear part vanishes on `∑ w v • v`
  have h1 : M (∑ v ∈ s, w v • v) = 0 := by
    rw [← w1, map_sum]
    have : ∑ v ∈ s, w v • f v = ∑ v ∈ s, (M (w v • v) + w v • b) :=
      Finset.sum_congr rfl fun v hv => by rw [hM v (hV v hv), map_smul, smul_add]
    rw [this, Finset.sum_add_distrib, ← Finset.sum_smul, w0, zero_smul, add_zero]
  -- a small multiple stays in the simplex
  set W := 1 + ∑ v ∈ s, |w v| with hW
  have W0 : 0 < W := by have := Finset.sum_nonneg fun v (_ : v ∈ s) => abs_nonneg (w v); linarith
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  set ε := ((s.card : ℝ) * W)⁻¹ with hε
  have ε0 : 0 < ε := inv_pos.2 (mul_pos hn W0)
  have m1 : bar s + ε • ∑ v ∈ s, w v • v ∈ convexHull ℝ (s : Set E) := by
    have e : bar s + ε • ∑ v ∈ s, w v • v = ∑ v ∈ s, ((s.card : ℝ)⁻¹ + ε * w v) • v := by
      simp only [bar, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    rw [e]
    refine (convex_convexHull ℝ (s : Set E)).sum_mem (fun v hv => ?_) ?_ hV
    · have k1 : |w v| ≤ W := by
        have := Finset.single_le_sum (fun v (_ : v ∈ s) => abs_nonneg (w v)) hv
        linarith
      have k2 : ε * |w v| ≤ (s.card : ℝ)⁻¹ := by
        calc ε * |w v| ≤ ε * W := mul_le_mul_of_nonneg_left k1 ε0.le
          _ = (s.card : ℝ)⁻¹ := by rw [hε]; field_simp
      have k3 : -(ε * |w v|) ≤ ε * w v := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) ε0.le
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, w0, mul_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have m2 := bar_mem hne
  have h2 : bar s + ε • ∑ v ∈ s, w v • v = bar s := hi m1 m2 (by
    rw [hM _ m1, hM _ m2, map_add, map_smul, h1, smul_zero, add_zero])
  have h3 : ∑ v ∈ s, w v • v = 0 := by
    rw [add_eq_left] at h2
    exact (smul_eq_zero.1 h2).resolve_left ε0.ne'
  intro v hv
  have h4 := affineIndependent_iff.1 hs Finset.univ (fun v => w v)
    (by rw [Finset.sum_coe_sort s w]; exact w0)
    (by rw [Finset.sum_coe_sort s fun v => w v • v]; exact h3)
  exact h4 ⟨v, hv⟩ (Finset.mem_univ _)

open Classical in
/-- **The image of a complex.** -/
noncomputable def imgCx (T : SimplicialComplex ℝ E) (f : E → F) (hi : InjOn f T.space)
    (ha : ∀ s ∈ T.faces, AffOn f (convexHull ℝ (s : Set E))) : SimplicialComplex ℝ F where
  faces := {t | ∃ s ∈ T.faces, s.image f = t}
  isRelLowerSet_faces := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(T.nonempty_of_mem_faces hs).image f, fun t ht hne => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.subset_image_iff.1 ht
    exact ⟨u, T.down_closed hs hu (Finset.image_nonempty.1 hne), rfl⟩
  indep := by
    rintro _ ⟨s, hs, rfl⟩
    have hsub : convexHull ℝ (s : Set E) ⊆ T.space := T.convexHull_subset_space hs
    have inj := hi.mono hsub
    have injs : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y := fun x hx y hy e =>
      inj (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy) e
    rw [affineIndependent_iff]
    intro u w w0 w1 v hv
    set W : F → ℝ := fun x => if hx : x ∈ s.image f then
      (if (⟨x, hx⟩ : (s.image f : Finset F)) ∈ u then w ⟨x, hx⟩ else 0) else 0 with hW
    have eW : ∀ x : (s.image f : Finset F), W x = if x ∈ u then w x else 0 := fun x => by
      simp only [hW, x.2, dif_pos, Subtype.coe_eta]
    have e1 : ∑ x ∈ s.image f, W x = 0 := by
      rw [← Finset.sum_coe_sort, ← w0]
      simp only [eW]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have e2 : ∑ x ∈ s.image f, W x • x = 0 := by
      rw [← Finset.sum_coe_sort (f := fun x => W x • x), ← w1]
      simp only [eW, ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_image injs] at e1 e2
    have h := (ha s hs).weights inj (T.indep hs) (w := fun x => W (f x)) e1 e2
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 v.2
    have h1 : W (f x) = 0 := h x hx
    rwa [e, eW, if_pos hv] at h1
  inter_subset_convexHull := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ x ⟨hx, hy⟩
    rw [(ha s hs).hull_image] at hx
    rw [(ha t ht).hull_image] at hy
    obtain ⟨y, hy1, rfl⟩ := hx
    obtain ⟨z, hz1, e⟩ := hy
    obtain rfl := hi (T.convexHull_subset_space ht hz1) (T.convexHull_subset_space hs hy1) e
    have h1 := T.inter_subset_convexHull hs ht ⟨hy1, hz1⟩
    rw [← Finset.coe_inter] at h1
    have h2 : AffOn f (convexHull ℝ ((s ∩ t : Finset E) : Set E)) :=
      (ha s hs).mono (hull_mono Finset.inter_subset_left)
    have h3 := h2.hull_image.symm.subset (mem_image_of_mem f h1)
    rw [← Finset.coe_inter]
    exact hull_mono (Finset.image_inter_subset f s t) h3

variable {T : SimplicialComplex ℝ E} {hi : InjOn f T.space}
  {ha : ∀ s ∈ T.faces, AffOn f (convexHull ℝ (s : Set E))}

theorem imgCx_finite (hT : T.faces.Finite) : (imgCx T f hi ha).faces.Finite := by
  classical
  exact hT.image _

theorem imgCx_ncard (hT : T.faces.Finite) :
    (imgCx T f hi ha).faces.ncard ≤ T.faces.ncard := by
  classical
  have e : (imgCx T f hi ha).faces = (fun s : Finset E => s.image f) '' T.faces := rfl
  rw [e]
  exact ncard_image_le hT

theorem imgCx_space : (imgCx T f hi ha).space = f '' T.space := by
  classical
  ext y
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hy⟩
    rw [(ha s hs).hull_image] at hy
    exact image_mono (T.convexHull_subset_space hs) hy
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
    refine ⟨_, ⟨s, hs, rfl⟩, ?_⟩
    rw [(ha s hs).hull_image]
    exact mem_image_of_mem f hx

end Map

/-! ### The boundary of a disc -/

variable {T T' S D D' B B' : SimplicialComplex ℝ (Sp 3)}

/-- The edges of `D` that are in exactly one triangle, with their vertices. -/
def bdryCx (D : SimplicialComplex ℝ (Sp 3)) : SimplicialComplex ℝ (Sp 3) where
  faces := {s ∈ D.faces | ∃ e ∈ D.faces, e.card = 2 ∧ s ⊆ e ∧
    {t ∈ D.faces | t.card = 3 ∧ e ⊆ t}.ncard = 1}
  isRelLowerSet_faces := fun _ hs => ⟨D.nonempty_of_mem_faces hs.1, fun _ hts ht =>
    ⟨D.down_closed hs.1 hts ht, hs.2.imp fun _ h => ⟨h.1, h.2.1, hts.trans h.2.2.1, h.2.2.2⟩⟩⟩
  indep := fun hs => D.indep hs.1
  inter_subset_convexHull := fun hs ht => D.inter_subset_convexHull hs.1 ht.1

/-- A subcomplex whose space is a disc is a triangulated disc. -/
theorem isDiscCx_bdryCx (h : D.faces ⊆ T.faces) (C : Nonempty (SqChart D.space)) :
    IsDiscCx T D (bdryCx D) := by
  refine ⟨h, C, fun s hs => hs.1, fun e he h2 => ⟨?_, fun k => ⟨he, e, he, h2, subset_rfl, k⟩⟩,
    fun s hs => ?_⟩
  · rintro ⟨-, e', -, h2', hs, k⟩
    rwa [Finset.eq_of_subset_of_card_le hs (by omega)]
  · obtain ⟨-, e, he, h2, hs, k⟩ := hs
    exact ⟨e, ⟨he, e, he, h2, subset_rfl, k⟩, h2, hs⟩

/-- The invariance of domain in the plane `Dbl ℝ`. -/
theorem isOpen_image_dbl {f : Dbl ℝ → Dbl ℝ} {U : Set (Dbl ℝ)} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  let e : Dbl ℝ ≃L[ℝ] ℝ × ℝ := WithLp.prodContinuousLinearEquiv 1 ℝ ℝ ℝ
  have h1 : IsOpen ((fun x => e (f (e.symm x))) '' (e.symm ⁻¹' U)) := by
    refine isOpen_image_two (hU.preimage e.symm.continuous) ?_ ?_
    · exact e.continuous.comp_continuousOn
        (hc.comp e.symm.continuous.continuousOn (mapsTo_preimage _ _))
    · exact fun x hx y hy h => e.symm.injective (hi hx hy (e.injective h))
  have h2 : f '' U = e ⁻¹' ((fun x => e (f (e.symm x))) '' (e.symm ⁻¹' U)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, by rwa [mem_preimage, e.symm_apply_apply], by simp⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨e.symm x, hx, e.injective h⟩
  rw [h2]
  exact h1.preimage e.continuous

/-- **A homeomorphism between two triangulated discs preserves the interiors.** -/
theorem IsDiscCx.not_bdry_image (d : IsDiscCx T D B) (hT : T.faces.Finite) (d' : IsDiscCx T' D' B')
    (hT' : T'.faces.Finite) {H : Sp 3 → Sp 3} (hc : ContinuousOn H D.space)
    (hi : InjOn H D.space) (hm : MapsTo H D.space D'.space) {x : Sp 3} (hx : x ∈ D.space)
    (hxB : x ∉ B.space) : H x ∉ B'.space := by
  obtain ⟨R, δ, h⟩ := d.exists_isDiscChart hT
  obtain ⟨R', δ', h'⟩ := d'.exists_isDiscChart hT'
  obtain ⟨k, k1, k2, -⟩ := h.dist.symm
  have kD : ∀ w ∈ ball (0 : Dbl ℝ) 1, k w ∈ D.space := fun w hw =>
    k1.mapsTo (ball_subset_closedBall hw)
  have o : IsOpen ((fun w => δ' (H (k w))) '' ball 0 1) := by
    refine isOpen_image_dbl isOpen_ball ?_ ?_
    · exact h'.dist.contOn.comp (hc.comp (k1.contOn.mono ball_subset_closedBall) kD)
        fun w hw => hm (kD w hw)
    · intro w hw w' hw' e
      exact k1.inj (ball_subset_closedBall hw) (ball_subset_closedBall hw')
        (hi (kD w hw) (kD w' hw') (h'.dist.inj (hm (kD w hw)) (hm (kD w' hw')) e))
  have sub : (fun w => δ' (H (k w))) '' ball 0 1 ⊆ ball 0 1 := by
    have k4 : (fun w => δ' (H (k w))) '' ball 0 1 ⊆ closedBall 0 1 := by
      rintro _ ⟨w, hw, rfl⟩
      exact h'.dist.mapsTo (hm (kD w hw))
    have k3 := interior_maximal k4 o
    rwa [interior_closedBall (0 : Dbl ℝ) one_ne_zero] at k3
  have hw : δ x ∈ ball (0 : Dbl ℝ) 1 := by
    have h1 := mem_closedBall_zero_iff.1 (h.dist.mapsTo hx)
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne h1 fun e => hxB ?_)
    have h2 : δ x ∈ δ '' B.space := by rw [h.bdry]; exact mem_sphere_zero_iff_norm.2 e
    obtain ⟨y, hy, e⟩ := h2
    rwa [← h.dist.inj (h.sub hy) hx e]
  intro hB
  have h1 := sub (mem_image_of_mem _ hw)
  simp only [k2 hx] at h1
  exact (mem_ball_zero_iff.1 h1).ne (h'.norm_eq hB)

/-! ### The sphere -/

/-- **The image of a triangulated sphere**, if the images of its subcomplexes are subcomplexes
of `T'`. The map `G` is the inverse of `H`. -/
theorem IsSphCx.image (σ : IsSphCx T S) (hT : T.faces.Finite) (hT' : T'.faces.Finite)
    {H G : Sp 3 → Sp 3} (hc : ContinuousOn H S.space) (hG : ContinuousOn G (H '' S.space))
    (hGH : ∀ x ∈ S.space, G (H x) = x)
    (h : ∀ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ S.faces →
      ∃ K' : SimplicialComplex ℝ (Sp 3), K'.faces ⊆ T'.faces ∧ K'.space = H '' K.space) :
    ∃ S', IsSphCx T' S' ∧ S'.space = H '' S.space := by
  have hinj : InjOn H S.space := fun x hx y hy e => by rw [← hGH x hx, ← hGH y hy, e]
  obtain ⟨F, D, B, dF, dD, hFD, hS⟩ := σ.discs
  have sF : F.faces ⊆ S.faces := fun s hs => (hS s).2 (Or.inl hs)
  have sD : D.faces ⊆ S.faces := fun s hs => (hS s).2 (Or.inr hs)
  -- the image of a disc
  have disc : ∀ {X : SimplicialComplex ℝ (Sp 3)}, IsDiscCx T X B → X.faces ⊆ S.faces →
      ∃ X' : SimplicialComplex ℝ (Sp 3), IsDiscCx T' X' (bdryCx X') ∧ X'.space = H '' X.space ∧
        (bdryCx X').space = H '' B.space := by
    intro X dX hX
    obtain ⟨X', h1, h2⟩ := h X hX
    have XS : X.space ⊆ S.space := space_mono hX
    obtain ⟨C⟩ := dX.chart
    have C' : SqChart X'.space :=
      { h := fun x => C.h (G x)
        g := fun z => H (C.g z)
        h_cont := by
          rw [h2]
          refine C.h_cont.comp (hG.mono (image_mono XS)) ?_
          rintro _ ⟨x, hx, rfl⟩; rwa [hGH x (XS hx)]
        g_cont := (hc.mono XS).comp C.g_cont C.g_maps
        h_maps := by
          rw [h2]; rintro _ ⟨x, hx, rfl⟩; simp only [hGH x (XS hx)]; exact C.h_maps hx
        g_maps := fun z hz => by rw [h2]; exact mem_image_of_mem H (C.g_maps hz)
        gh := by
          rw [h2]; rintro _ ⟨x, hx, rfl⟩; simp only [hGH x (XS hx), C.gh x hx]
        hg := fun z hz => by simp only [hGH _ (XS (C.g_maps hz)), C.hg z hz] }
    have d' := isDiscCx_bdryCx h1 ⟨C'⟩
    refine ⟨X', d', h2, Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := h2.subset (space_mono d'.bdSub hy)
      by_contra k
      exact dX.not_bdry_image hT d' hT' (hc.mono XS) (hinj.mono XS)
        (fun z hz => h2 ▸ mem_image_of_mem H hz) hx (fun k' => k (mem_image_of_mem H k')) hy
    · rintro _ ⟨x, hx, rfl⟩
      have hxX := space_mono dX.bdSub hx
      by_contra k
      refine d'.not_bdry_image hT' dX hT (hG.mono (h2 ▸ image_mono XS)) ?_ ?_
        (h2 ▸ mem_image_of_mem H hxX) k (by rwa [hGH x (XS hxX)])
      · rw [h2]; rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ e
        rw [hGH y (XS hy), hGH z (XS hz)] at e; rw [e]
      · rw [h2]; rintro _ ⟨y, hy, rfl⟩; rwa [hGH y (XS hy)]
  obtain ⟨F', dF', f1, f2⟩ := disc dF sF
  obtain ⟨D', dD', e1, e2⟩ := disc dD sD
  -- the two boundaries are the same complex
  have same : bdryCx F' = bdryCx D' := by
    have sub : ∀ {X Y : SimplicialComplex ℝ (Sp 3)}, X.faces ⊆ T'.faces → Y.faces ⊆ T'.faces →
        X.space ⊆ Y.space → X.faces ⊆ Y.faces := fun hX hY k s hs =>
      mem_of_bar hY (hX hs) (k (bar_mem_space hs))
    have a1 := dF'.bdSub.trans dF'.sub
    have a2 := dD'.bdSub.trans dD'.sub
    exact SimplicialComplex.ext (Subset.antisymm (sub a1 a2 (f2.trans e2.symm).subset)
      (sub a2 a1 (e2.trans f2.symm).subset))
  rw [← same] at dD'
  refine ⟨joinCx T' F' D', isSphCx_join dF' dD' fun s hs hs' => ?_, ?_⟩
  · refine mem_of_bar (dF'.bdSub.trans dF'.sub) (dF'.sub hs) ?_
    obtain ⟨x, hx, ex⟩ := f1.subset (bar_mem_space hs)
    obtain ⟨y, hy, ey⟩ := e1.subset (bar_mem_space hs')
    obtain rfl := hinj (space_mono sF hx) (space_mono sD hy) (ex.trans ey.symm)
    obtain ⟨t, h1, h2, h3⟩ := common_face dF.sub dD.sub hx hy
    rw [f2, ← ex]
    exact mem_image_of_mem H (SimplicialComplex.mem_space_iff.2 ⟨t, hFD t h1 h2, h3⟩)
  · rw [space_of_iff fun _ => mem_joinCx dF'.sub dD'.sub, space_of_iff hS, f1, e1, image_union]

/-- **The image of a triangulated sphere by a piecewise affine homeomorphism.** -/
theorem exists_image_sphere (σ : IsSphCx T S) (hT : T.faces.Finite) {R : ℝ} {H : Sp 3 → Sp 3}
    {A A' : Set (Sp 3)} (hH : IsDist R H A A') (kA : IsCompact A)
    {Φ : Set ((Sp 3 →L[ℝ] ℝ) × ℝ)} (hΦ : Φ.Finite) (hA : A = {x | ∀ φ ∈ Φ, 0 ≤ affEv φ x})
    (hS : S.space ⊆ A) :
    ∃ T₁ S₁ : SimplicialComplex ℝ (Sp 3), T₁.faces.Finite ∧ T₁.space = A' ∧ IsSphCx T₁ S₁ ∧
      S₁.space = H '' S.space := by
  obtain ⟨T₀, t1, t2, t3, t4⟩ := exists_adapted hH kA hΦ hA (hT.subset σ.sub) fun s hs => S.indep hs
  have inj : InjOn H T₀.space := t2 ▸ hH.inj
  obtain ⟨G, hG, hGH, -⟩ := hH.symm
  obtain ⟨S₁, s1, s2⟩ := σ.image hT (T' := imgCx T₀ H inj t3) (imgCx_finite t1)
    (hH.contOn.mono hS) (hG.contOn.mono (hH.image ▸ image_mono hS)) (fun x hx => hGH (hS hx))
    fun K hK => by
      obtain ⟨K₀, k1, k2⟩ := t4 K.space ((space_mono hK).trans hS) fun x hx => by
        obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
        exact ⟨s, hK hs, hxs, K.convexHull_subset_space hs⟩
      refine ⟨imgCx K₀ H (inj.mono (space_mono k1)) fun s hs => t3 s (k1 hs), ?_, ?_⟩
      · rintro _ ⟨s, hs, rfl⟩; exact ⟨s, k1 hs, rfl⟩
      · rw [imgCx_space, k2]
  exact ⟨_, S₁, imgCx_finite t1, by rw [imgCx_space, t2, hH.image], s1, s2⟩

end DetCofPos.Alexander
