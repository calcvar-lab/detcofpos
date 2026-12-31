import DetCofPos.Alexander.ImageCx
import DetCofPos.Alexander.VertexLink

/-!
# Triangulated spheres and their spaces

* `SqChart.pull`, `SqChart.push`: transport of a chart onto the square.
* `nonempty_sqChart_triangle`: a triangle is a disc.
* `sphere_of_discs`: the image of a triangulated sphere is a triangulated sphere as soon as the
  images of its two discs are subcomplexes.
* `exists_common`: a common subdivision of finitely many simplices.
* `IsSphCx.of_space`: a finite complex with the same space as a triangulated sphere is a
  triangulated sphere. The proof uses the theorem of Schoenflies for a triangulated sphere
  (`IsSphCx.compl_disc`), in a common subdivision.
-/

open Set Metric Geometry Function

namespace DetCofPos.Alexander

/-! ### Charts onto the square -/

section Transport

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [T2Space F] {X : Set E}
  {Y : Set F} {φ : E → F}

/-- The chart of a set that is mapped onto a disc. -/
theorem _root_.DetCofPos.SqChart.pull (C : SqChart Y) (hX : IsCompact X) (hc : ContinuousOn φ X)
    (hi : InjOn φ X) (h : φ '' X = Y) : Nonempty (SqChart X) := by
  subst h
  have hne : Nonempty E := by
    obtain ⟨x, -, -⟩ := C.g_maps (x := (0, 0)) (by constructor <;> constructor <;> norm_num)
    exact ⟨x⟩
  have inv : ∀ x ∈ X, invFunOn φ X (φ x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have m : MapsTo (invFunOn φ X) (φ '' X) X := by
    rintro _ ⟨x, hx, rfl⟩; rwa [inv x hx]
  have r : ∀ y ∈ φ '' X, φ (invFunOn φ X y) = y := by
    rintro _ ⟨x, hx, rfl⟩; rw [inv x hx]
  exact ⟨{
    h := fun x => C.h (φ x)
    g := fun z => invFunOn φ X (C.g z)
    h_cont := C.h_cont.comp hc (mapsTo_image φ X)
    g_cont := (continuousOn_of_leftInv hX hc inv).comp C.g_cont C.g_maps
    h_maps := fun x hx => C.h_maps (mem_image_of_mem φ hx)
    g_maps := fun z hz => m (C.g_maps hz)
    gh := fun x hx => by simp only [C.gh _ (mem_image_of_mem φ hx), inv x hx]
    hg := fun z hz => by simp only [r _ (C.g_maps hz), C.hg z hz] }⟩

/-- The chart of the image of a disc. -/
theorem _root_.DetCofPos.SqChart.push (C : SqChart X) (hc : ContinuousOn φ X) (hi : InjOn φ X)
    (h : φ '' X = Y) : Nonempty (SqChart Y) := by
  subst h
  have eX : C.g '' sq = X := Subset.antisymm (image_subset_iff.2 C.g_maps) fun x hx =>
    ⟨C.h x, C.h_maps hx, C.gh x hx⟩
  have hX : IsCompact X := eX ▸ isCompact_sq.image_of_continuousOn C.g_cont
  have hne : Nonempty E := ⟨C.g 0⟩
  have inv : ∀ x ∈ X, invFunOn φ X (φ x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  exact ⟨{
    h := fun y => C.h (invFunOn φ X y)
    g := fun z => φ (C.g z)
    h_cont := C.h_cont.comp (continuousOn_of_leftInv hX hc inv) (by
      rintro _ ⟨x, hx, rfl⟩; rwa [inv x hx])
    g_cont := hc.comp C.g_cont C.g_maps
    h_maps := by rintro _ ⟨x, hx, rfl⟩; simp only [inv x hx]; exact C.h_maps hx
    g_maps := fun z hz => mem_image_of_mem φ (C.g_maps hz)
    gh := by rintro _ ⟨x, hx, rfl⟩; simp only [inv x hx, C.gh x hx]
    hg := fun z hz => by simp only [inv _ (C.g_maps hz), C.hg z hz] }⟩

end Transport

/-- The standard triangle. -/
def stdTri : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The standard triangle is a disc. The chart is piecewise affine. -/
theorem nonempty_sqChart_stdTri : Nonempty (SqChart stdTri) := by
  refine ⟨{
    h := fun p => (p.1 + min p.1 p.2, p.2 + min p.1 p.2)
    g := fun z => (z.1 - min z.1 z.2 / 2, z.2 - min z.1 z.2 / 2)
    h_cont := by fun_prop
    g_cont := by fun_prop
    h_maps := ?_
    g_maps := ?_
    gh := ?_
    hg := ?_ }⟩
  · rintro ⟨u, v⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    rcases min_cases u v with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> constructor <;> constructor <;>
      dsimp only <;> linarith
  · rintro ⟨u, v⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    rcases min_cases u v with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> refine ⟨?_, ?_, ?_⟩ <;>
      dsimp only <;> linarith
  · rintro ⟨u, v⟩ -
    rcases min_cases u v with ⟨e, h⟩ | ⟨e, h⟩ <;> simp only [e]
    · rw [min_eq_left (by linarith)]; ext <;> dsimp only <;> ring
    · rw [min_eq_right (by linarith)]; ext <;> dsimp only <;> ring
  · rintro ⟨u, v⟩ -
    rcases min_cases u v with ⟨e, h⟩ | ⟨e, h⟩ <;> simp only [e]
    · rw [min_eq_left (by linarith)]; ext <;> dsimp only <;> ring
    · rw [min_eq_right (by linarith)]; ext <;> dsimp only <;> ring

theorem sum_triple {V W : Type*} [DecidableEq V] [AddCommMonoid W] {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (F : V → W) : ∑ v ∈ {a, b, c}, F v = F a + (F b + F c) := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]

/-- **A triangle is a disc.** -/
theorem nonempty_sqChart_triangle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Finset E} (h3 : t.card = 3) (ht : AffineIndependent ℝ ((↑) : t → E)) :
    Nonempty (SqChart (convexHull ℝ (t : Set E))) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  obtain ⟨C⟩ := nonempty_sqChart_stdTri
  let w : ℝ × ℝ → E → ℝ := fun p v =>
    if v = a then 1 - p.1 - p.2 else if v = b then p.1 else p.2
  have wa : ∀ p, w p a = 1 - p.1 - p.2 := fun p => if_pos rfl
  have wb : ∀ p, w p b = p.1 := fun p => (if_neg hab.symm).trans (if_pos rfl)
  have wc : ∀ p, w p c = p.2 := fun p => by
    simp only [w]; rw [if_neg hac.symm, if_neg hbc.symm]
  have e1 : ∀ p, ∑ v ∈ {a, b, c}, w p v = 1 := fun p => by
    rw [sum_triple hab hac hbc, wa, wb, wc]; ring
  have e2 : ∀ p, ∑ v ∈ {a, b, c}, w p v • v = triMap a b c p := fun p => by
    rw [sum_triple hab hac hbc, wa, wb, wc, triMap, add_assoc]
  refine C.push (φ := triMap a b c) continuous_triMap.continuousOn ?_ ?_
  · intro p _ q _ e
    have h := weights_unique ht ((e1 p).trans (e1 q).symm) ((e2 p).trans (e.trans (e2 q).symm))
    exact Prod.ext (by simpa only [wb] using h b (by simp)) (by simpa only [wc] using h c (by simp))
  · ext x
    rw [Finset.mem_convexHull']
    constructor
    · rintro ⟨p, ⟨h1, h2, h4⟩, rfl⟩
      refine ⟨w p, fun v hv => ?_, e1 p, e2 p⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · rw [wa]; linarith
      · rwa [wb]
      · rwa [wc]
    · rintro ⟨u, h1, h2, h4⟩
      rw [sum_triple hab hac hbc] at h2 h4
      have ha := h1 a (by simp)
      refine ⟨(u b, u c), ⟨h1 b (by simp), h1 c (by simp), by dsimp only; linarith⟩, ?_⟩
      rw [triMap, ← h4, ← add_assoc]
      congr 3
      dsimp only; linarith

/-! ### The image of a sphere -/

variable {T T' S S' F D F' D' B : SimplicialComplex ℝ (Sp 3)}

/-- **The image of a triangulated sphere by a homeomorphism**, if the images of its two discs are
subcomplexes of `T'`. -/
theorem sphere_of_discs (hT : T.faces.Finite) (hT' : T'.faces.Finite) (dF : IsDiscCx T F B)
    (dD : IsDiscCx T D B) (hFD : ∀ s ∈ F.faces, s ∈ D.faces → s ∈ B.faces) {H : Sp 3 → Sp 3}
    (hc : ContinuousOn H (F.space ∪ D.space)) (hi : InjOn H (F.space ∪ D.space))
    (hF' : F'.faces ⊆ T'.faces) (hD' : D'.faces ⊆ T'.faces) (f1 : F'.space = H '' F.space)
    (e1 : D'.space = H '' D.space) :
    IsSphCx T' (joinCx T' F' D') ∧ (joinCx T' F' D').space = H '' (F.space ∪ D.space) := by
  have sF : F.space ⊆ F.space ∪ D.space := subset_union_left
  have sD : D.space ⊆ F.space ∪ D.space := subset_union_right
  -- the image of a disc
  have disc : ∀ {X X' : SimplicialComplex ℝ (Sp 3)}, IsDiscCx T X B → X.space ⊆ F.space ∪ D.space →
      X'.faces ⊆ T'.faces → X'.space = H '' X.space →
      IsDiscCx T' X' (bdryCx X') ∧ (bdryCx X').space = H '' B.space := by
    intro X X' dX XS h1 h2
    obtain ⟨C⟩ := dX.chart
    have cX := hc.mono XS
    have iX := hi.mono XS
    have kX := isCompact_space (hT.subset dX.sub)
    have d' := isDiscCx_bdryCx h1 (C.push cX iX h2.symm)
    have inv : ∀ x ∈ X.space, invFunOn H X.space (H x) = x := fun x hx =>
      iX.leftInvOn_invFunOn hx
    refine ⟨d', Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := h2.subset (space_mono d'.bdSub hy)
      by_contra k
      exact dX.not_bdry_image hT d' hT' cX iX (fun z hz => h2 ▸ mem_image_of_mem H hz) hx
        (fun k' => k (mem_image_of_mem H k')) hy
    · rintro _ ⟨x, hx, rfl⟩
      have hxX := space_mono dX.bdSub hx
      by_contra k
      refine d'.not_bdry_image hT' dX hT (H := invFunOn H X.space)
        (h2 ▸ continuousOn_of_leftInv kX cX inv) ?_ ?_
        (h2 ▸ mem_image_of_mem H hxX) k (by rwa [inv x hxX])
      · rw [h2]; rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ e
        rw [inv y hy, inv z hz] at e; rw [e]
      · rw [h2]; rintro _ ⟨y, hy, rfl⟩; rwa [inv y hy]
  obtain ⟨dF', f2⟩ := disc dF sF hF' f1
  obtain ⟨dD', e2⟩ := disc dD sD hD' e1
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
  refine ⟨isSphCx_join dF' dD' fun s hs hs' => ?_, ?_⟩
  · refine mem_of_bar (dF'.bdSub.trans dF'.sub) (dF'.sub hs) ?_
    obtain ⟨x, hx, ex⟩ := f1.subset (bar_mem_space hs)
    obtain ⟨y, hy, ey⟩ := e1.subset (bar_mem_space hs')
    obtain rfl := hi (sF hx) (sD hy) (ex.trans ey.symm)
    obtain ⟨t, h1, h2, h3⟩ := common_face dF.sub dD.sub hx hy
    rw [f2, ← ex]
    exact mem_image_of_mem H (SimplicialComplex.mem_space_iff.2 ⟨t, hFD t h1 h2, h3⟩)
  · rw [space_of_iff fun _ => mem_joinCx dF'.sub dD'.sub, f1, e1, image_union]

/-! ### Common subdivisions -/

/-- The box `[-r, r]³` is defined by affine inequalities. -/
theorem exists_box_ineq (r : ℝ) : ∃ Φ : Set ((Sp 3 →L[ℝ] ℝ) × ℝ), Φ.Finite ∧
    closedBall (0 : Sp 3) |r| = {x | ∀ φ ∈ Φ, 0 ≤ affEv φ x} := by
  let P : Fin 3 → Sp 3 →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  refine ⟨range (fun i => (P i, |r|)) ∪ range fun i => (-P i, |r|),
    (finite_range _).union (finite_range _), ?_⟩
  ext x
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg r)]
  constructor
  · rintro h _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have := (abs_le.1 (h i)).1
      change 0 ≤ x i + |r|; linarith
    · have := (abs_le.1 (h i)).2
      change 0 ≤ -x i + |r|; linarith
  · intro h i
    have h1 : 0 ≤ x i + |r| := h _ (Or.inl ⟨i, rfl⟩)
    have h2 : 0 ≤ -x i + |r| := h _ (Or.inr ⟨i, rfl⟩)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A triangulation of a cube adapted to finitely many affine functions.** A subset of the cube
that is a union of sets defined by inequalities between these functions and zero is a
subcomplex. -/
theorem exists_common_ineq (r : ℝ) {Θ : Set ((Sp 3 →L[ℝ] ℝ) × ℝ)} (fΘ : Θ.Finite) :
    ∃ T : SimplicialComplex ℝ (Sp 3), T.faces.Finite ∧ T.space = closedBall 0 |r| ∧
      ∀ Y ⊆ closedBall (0 : Sp 3) |r|, (∀ x ∈ Y, ∃ Φ ⊆ Θ, x ∈ {x | ∀ φ ∈ Φ, 0 ≤ affEv φ x} ∧
          {x | ∀ φ ∈ Φ, 0 ≤ affEv φ x} ⊆ Y) →
        ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = Y := by
  obtain ⟨Φ₀, f₀, h₀⟩ := exists_box_ineq r
  let Θ' := Φ₀ ∪ Θ
  have : Finite Θ' := (f₀.union fΘ)
  let L : Θ' → Sp 3 →L[ℝ] ℝ := fun i => i.1.1
  let b : Θ' → ℝ := fun i => i.1.2
  have cell : ∀ Φ' ⊆ Θ', ∀ x ∈ {x | ∀ φ ∈ Φ', 0 ≤ affEv φ x}, ∀ y, Fc L b y x →
      y ∈ {x | ∀ φ ∈ Φ', 0 ≤ affEv φ x} := fun Φ' hs x hx y h φ hφ =>
    cell_ineq (i := (⟨φ, hs hφ⟩ : Θ')) h (hx φ hφ)
  have hX : ∀ x ∈ closedBall (0 : Sp 3) |r|, ∀ y, Fc L b y x → y ∈ closedBall (0 : Sp 3) |r| := by
    rw [h₀]; exact cell Φ₀ subset_union_left
  have kA := isCompact_closedBall (0 : Sp 3) |r|
  have vA := convex_closedBall (0 : Sp 3) |r|
  have hc := isApex_first (L := L) (b := b) kA hX
  have fV := finite_vx (L := L) (b := b)
  refine ⟨pullCx L b _ (first L b) vA hc, (card_faces_le
    (T := pullCx L b _ (first L b) vA hc) (V := fV.toFinset) fun s hs v hv =>
      fV.mem_toFinset.2 (IsPull.isVx kA hX hs hv)).1, pullCx_space kA vA hX hc,
    fun Y hYA hY => ?_⟩
  obtain ⟨K, k1, k2⟩ := pullCx_union kA vA hX hc hYA fun x hx y h => by
    obtain ⟨Φ, hΦ, hxΦ, hΦY⟩ := hY x hx
    exact hΦY (cell Φ (hΦ.trans subset_union_right) x hxΦ y h)
  exact ⟨K, fun s hs => ((k1 s).1 hs).1, k2⟩

/-- **A common subdivision.** Each union of simplices of a finite set `𝒮` is a subcomplex. The
space is a cube that contains the ball of radius `r`. -/
theorem exists_common (r : ℝ) {𝒮 : Set (Finset (Sp 3))} (h𝒮 : 𝒮.Finite)
    (ind : ∀ s ∈ 𝒮, AffineIndependent ℝ ((↑) : s → Sp 3))
    (hr : ∀ s ∈ 𝒮, convexHull ℝ (s : Set (Sp 3)) ⊆ closedBall 0 |r|) :
    ∃ T : SimplicialComplex ℝ (Sp 3), T.faces.Finite ∧ T.space = closedBall 0 |r| ∧
      ∀ Y, (∀ x ∈ Y, ∃ s ∈ 𝒮, x ∈ convexHull ℝ (s : Set (Sp 3)) ∧
          convexHull ℝ (s : Set (Sp 3)) ⊆ Y) →
        ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = Y := by
  choose! Ψ fΨ hΨ using fun s (hs : s ∈ 𝒮) => exists_halfspaces (ind s hs)
  obtain ⟨T, t1, t2, t3⟩ := exists_common_ineq r (h𝒮.biUnion fΨ)
  refine ⟨T, t1, t2, fun Y hY => t3 Y (fun x hx => ?_) fun x hx => ?_⟩
  · obtain ⟨s, hs, hxs, -⟩ := hY x hx
    exact hr s hs hxs
  · obtain ⟨s, hs, hxs, hsY⟩ := hY x hx
    exact ⟨Ψ s, subset_biUnion_of_mem hs, hΨ s hs ▸ hxs, hΨ s hs ▸ hsY⟩

/-- **A finite complex with the same space as a triangulated sphere is a triangulated sphere.** -/
theorem IsSphCx.of_space (σ : IsSphCx T S) (hT : T.faces.Finite) (hT' : T'.faces.Finite)
    (hS' : S'.faces ⊆ T'.faces) (e : S'.space = S.space) : IsSphCx T' S' := by
  classical
  have fS := hT.subset σ.sub
  have fS' := hT'.subset hS'
  -- a common subdivision
  obtain ⟨r, hr⟩ := (isCompact_space fS).isBounded.subset_closedBall (0 : Sp 3)
  have hr' : S.space ⊆ closedBall 0 |r| := hr.trans (closedBall_subset_closedBall (le_abs_self r))
  obtain ⟨U, u1, -, u3⟩ := exists_common r (𝒮 := S.faces ∪ S'.faces) (fS.union fS')
    (by rintro s (hs | hs); exacts [S.indep hs, S'.indep hs])
    (by
      rintro s (hs | hs)
      exacts [(S.convexHull_subset_space hs).trans hr',
        (S'.convexHull_subset_space hs).trans (e ▸ hr')])
  have sub : ∀ X : SimplicialComplex ℝ (Sp 3), X.faces ⊆ S.faces ∪ S'.faces →
      ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ U.faces ∧ K.space = X.space := fun X hX =>
    u3 X.space fun x hx => by
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact ⟨s, hX hs, hxs, X.convexHull_subset_space hs⟩
  obtain ⟨S₂, σ₂, s2⟩ := σ.image hT u1 (H := id) (G := id) continuousOn_id continuousOn_id
    (fun _ _ => rfl) fun K hK => by
      rw [image_id]; exact sub K (hK.trans subset_union_left)
  rw [image_id] at s2
  -- the simplices of `S'` are subcomplexes
  have cell : ∀ s ∈ S'.faces, ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ S₂.faces ∧
      K.space = convexHull ℝ (s : Set (Sp 3)) := by
    intro s hs
    obtain ⟨K, k1, k2⟩ := u3 (convexHull ℝ (s : Set (Sp 3))) fun x hx =>
      ⟨s, Or.inr hs, hx, subset_rfl⟩
    refine ⟨K, fun t ht => mem_of_bar σ₂.sub (k1 ht) ?_, k2⟩
    rw [s2, ← e]
    exact S'.convexHull_subset_space hs (k2 ▸ bar_mem_space ht)
  -- a simplex whose barycentre is in a simplex of `S'` is contained in it
  have hull : ∀ s ∈ S'.faces, ∀ t ∈ S₂.faces, bar t ∈ convexHull ℝ (s : Set (Sp 3)) →
      convexHull ℝ (t : Set (Sp 3)) ⊆ convexHull ℝ (s : Set (Sp 3)) := by
    intro s hs t ht h
    obtain ⟨K, k1, k2⟩ := cell s hs
    rw [← k2]
    exact K.convexHull_subset_space (mem_of_bar k1 ht (k2 ▸ h))
  have card : ∀ (s t : Finset (Sp 3)), t ∈ S₂.faces →
      convexHull ℝ (t : Set (Sp 3)) ⊆ convexHull ℝ (s : Set (Sp 3)) → t.card ≤ s.card :=
    fun s t ht h => (S₂.indep ht).card_le_card_of_subset_affineSpan
      ((subset_convexHull ℝ _).trans (h.trans (convexHull_subset_affineSpan _)))
  have le3 : ∀ s ∈ S'.faces, s.card ≤ 3 := by
    intro s hs
    by_contra h4
    have h4 : s.card = 4 := le_antisymm (card_le_four hs) (by omega)
    obtain ⟨K, k1, k2⟩ := cell s hs
    have hint : (interior (convexHull ℝ (s : Set (Sp 3)))).Nonempty := by
      have h5 := interior_convexHull_nonempty_iff_affineSpan_eq_top (s := (s : Set (Sp 3)))
      refine h5.2 ?_
      have h6 := (S'.indep hs).affineSpan_eq_top_iff_card_eq_finrank_add_one.2
        (by rw [Fintype.card_coe, h4, Module.finrank_fin_fun])
      rwa [Subtype.range_coe] at h6
    obtain ⟨-, -, u, hu, hu4, -⟩ := exists_open_tetra (u1.subset (k1.trans σ₂.sub))
      isOpen_interior hint (k2 ▸ interior_subset)
    have := σ₂.card_le (k1 hu)
    omega
  have carrier : ∀ t ∈ S₂.faces, t.card = 3 → ∃ s ∈ S'.faces, s.card = 3 ∧
      convexHull ℝ (t : Set (Sp 3)) ⊆ convexHull ℝ (s : Set (Sp 3)) := by
    intro t ht h3
    obtain ⟨s, hs, hb⟩ := SimplicialComplex.mem_space_iff.1
      ((s2.trans e.symm).subset (bar_mem_space ht))
    have h := hull s hs t ht hb
    exact ⟨s, hs, le_antisymm (le3 s hs) (h3.symm.le.trans (card s t ht h)), h⟩
  -- a triangle of `S'` and its complement
  obtain ⟨F₀, D₀, B₀, dF₀, -, -, h₀⟩ := σ₂.discs
  obtain ⟨e₀, he₀, -⟩ := dF₀.exists_edge (u1.subset dF₀.sub)
  obtain ⟨τ, hτ, hτ3, -⟩ := σ₂.exists_tri u1 ((h₀ _).2 (Or.inl (dF₀.bdSub he₀)))
  obtain ⟨t₀, ht₀, h3, -⟩ := carrier τ hτ hτ3
  obtain ⟨F, f1, f2⟩ := cell t₀ ht₀
  have dF := isDiscCx_bdryCx (f1.trans σ₂.sub)
    (f2 ▸ nonempty_sqChart_triangle h3 (S'.indep ht₀))
  obtain ⟨D, dD, hDF, hS₂⟩ := σ₂.compl_disc u1 dF f1
  have sD : D.faces ⊆ S₂.faces := fun s hs => (hS₂ s).2 (Or.inl hs)
  have uF : IsUnionOfFaces S' F.space := fun x hx =>
    ⟨t₀, ht₀, f2 ▸ hx, f2.symm.subset⟩
  have uD : IsUnionOfFaces S' D.space := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, ht3, hut⟩ := dD.exists_tri u1 hu
    obtain ⟨s, hs, hs3, hts⟩ := carrier t (sD ht) ht3
    refine ⟨s, hs, hts (convexHull_mono (Finset.coe_subset.2 hut) hxu), fun y hy => ?_⟩
    have hst : s ≠ t₀ := by
      rintro rfl
      have h1 : t ∈ F.faces := mem_of_bar f1 (sD ht)
        (f2 ▸ hts (bar_mem (S₂.nonempty_of_mem_faces (sD ht))))
      have := dF.card_le (hDF t ht h1)
      omega
    obtain ⟨K, k1, k2⟩ := cell s hs
    have dK := isDiscCx_bdryCx (k1.trans σ₂.sub)
      (k2 ▸ nonempty_sqChart_triangle hs3 (S'.indep hs))
    obtain ⟨v, hv, hyv⟩ := SimplicialComplex.mem_space_iff.1 (k2.symm.subset hy)
    obtain ⟨w, hw, hw3, hvw⟩ := dK.exists_tri u1 hv
    refine D.convexHull_subset_space (((hS₂ w).1 (k1 hw)).resolve_right fun hwF => ?_)
      (convexHull_mono (Finset.coe_subset.2 hvw) hyv)
    have b1 : bar w ∈ convexHull ℝ (s : Set (Sp 3)) := k2 ▸ bar_mem_space hw
    have b2 : bar w ∈ convexHull ℝ (t₀ : Set (Sp 3)) := f2 ▸ bar_mem_space hwF
    have b3 := S'.inter_subset_convexHull hs ht₀ ⟨b1, b2⟩
    rw [← Finset.coe_inter] at b3
    have ne : (s ∩ t₀).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h
      rw [h, Finset.coe_empty, convexHull_empty] at b3; exact b3
    have h5 := card _ w (k1 hw) (hull _ (S'.down_closed hs Finset.inter_subset_left ne) w
      (k1 hw) b3)
    exact hst ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
  have r1 := restrict_space uF
  have r2 := restrict_space uD
  obtain ⟨σ', e'⟩ := sphere_of_discs u1 hT' dF dD (fun s hs hs' => hDF s hs' hs) (H := id)
    continuousOn_id (injOn_id _) (F' := restrict S' F.space) (D' := restrict S' D.space)
    (fun s hs => hS' hs.1) (fun s hs => hS' hs.1) (by rw [image_id, r1]) (by rw [image_id, r2])
  have eS : (joinCx T' (restrict S' F.space) (restrict S' D.space)).space = S'.space := by
    rw [e', image_id, e, ← s2, space_of_iff hS₂, union_comm]
  have same : joinCx T' (restrict S' F.space) (restrict S' D.space) = S' :=
    SimplicialComplex.ext (Subset.antisymm
      (fun s hs => mem_of_bar hS' (σ'.sub hs) (eS ▸ bar_mem_space hs))
      fun s hs => mem_of_bar σ'.sub (hS' hs) (eS.symm ▸ bar_mem_space hs))
  rwa [same] at σ'

end DetCofPos.Alexander
