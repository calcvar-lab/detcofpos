import DetCofPos.Alexander.WindowGood
import DetCofPos.Alexander.BoxSphere

/-!
# Steps 3 and 4 of Section 4 of [Alex], together

Let `H` be the map of Step 3, `P` the sphere and `v` one of its vertices. The assumptions of Step 4
(`IsVtxBox`) are proved for the image of `P`, in the controlled triangulation of
`exists_window_good`.

* `IsWinMap.vtxBox`: the part of the image in the box is a triangulated disc. It is the cone over
  its boundary, which is on the boundary of the box.
* `exists_window_vtx`: the triangulation, with these discs and the spheres of the boxes.
* `window_remove_vertices`: the vertices are removed (`remove_vertices`).

The map `H` is given. Its affine maps have controlled rational coefficients (`IsRatMap`), and the
domain of `H` is higher than the stack of windows. These two points are proved for the map of
`straighten` in `TowerRat.lean`, if the data are rational.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- A set preserved by a bijection of `A`. -/
theorem image_eq_of_iff {A Y : Set (Sp 3)} {H : Sp 3 → Sp 3} (hA : H '' A = A) (hY : Y ⊆ A)
    (key : ∀ x ∈ A, H x ∈ Y ↔ x ∈ Y) : H '' Y = Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x (hY hx)).2 hx
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hA.symm.subset (hY hy)
    exact ⟨x, (key x hx).1 hy, rfl⟩

/-- The faces of the box of a window, except the upper one. -/
theorem mem_boxRest_iff_wall {q : Sp 2} {r' a b : ℝ} (h0 : 0 ≤ r') {x : Sp 3} :
    x ∈ boxRest (boxO q a b) (boxR r' a b) ↔
      x ∈ wall (closedBall q r') a b ∧ (Outs q r' x ∨ x 2 = a) := by
  constructor
  · rintro ⟨k, ε, hne, hx⟩
    have hw : x ∈ wall (closedBall q r') a b := box_wall h0 ▸ hx.1
    refine ⟨hw, ?_⟩
    by_cases hk : k = 2
    · subst hk
      have := ((side_level h0 ε).subset hx).2
      cases ε
      · exact Or.inr (by simpa using this)
      · exact absurd rfl hne
    · obtain ⟨i, hi⟩ := side_lat (q := q) (r' := r') (a := a) (b := b) hk
      exact Or.inl ⟨i, ε, ((hi x ε).1 hx.2).ge⟩
  · rintro ⟨hw, ⟨i, ε, k⟩ | k⟩
    · obtain ⟨l, hl2, hl⟩ := side_lat' (q := q) (r' := r') (a := a) (b := b) i
      exact ⟨l, ε, fun e => hl2 (Prod.mk.inj e).1, (box_wall h0).symm ▸ hw,
        (hl x ε).2 (le_antisymm ((mem_sq h0).1 hw.1 i ε) k)⟩
    · exact ⟨2, false, by decide, (side_level h0 false).symm.subset ⟨hw, by simpa using k⟩⟩

section Window

variable {T : SimplicialComplex ℝ (Sp 3)} {N R₀ δ r r' a b R : ℝ} {c q : Sp 2} {v : Sp 3}
  {H : Sp 3 → Sp 3} (w : IsWin T N R₀ δ c r v q r' a b) (hE : IsWinMap T c r v q r' a b H)
  (hR : IsDist R H (wall (closedBall c r) a b) (wall (closedBall c r) a b))
include w hE hR

/-- The upper face of the box is preserved. -/
theorem IsWinMap.image_top : H '' side (boxO q a b) (boxR r' a b) 2 true =
    side (boxO q a b) (boxR r' a b) 2 true := by
  have r0 : 0 ≤ r' := w.pos.le.trans w.r'_pos
  rw [side_level r0 true]
  refine image_eq_of_iff hR.image (fun x hx => ⟨w.sub_sq hx.1.1, hx.1.2⟩) fun x hx => ?_
  simp only [mem_ofPred_eq, hE.box x hx, hE.height x hx]

/-- The union of the other faces is preserved. -/
theorem IsWinMap.image_rest : H '' boxRest (boxO q a b) (boxR r' a b) =
    boxRest (boxO q a b) (boxR r' a b) := by
  have r0 : 0 ≤ r' := w.pos.le.trans w.r'_pos
  refine image_eq_of_iff hR.image (fun x hx => ?_) fun x hx => ?_
  · have := ((mem_boxRest_iff_wall r0).1 hx).1
    exact ⟨w.sub_sq this.1, this.2⟩
  · rw [mem_boxRest_iff_wall r0, mem_boxRest_iff_wall r0, hE.box x hx, hE.out x hx,
      hE.height x hx]

/-- **The assumptions of Step 4 for the image of a sphere.** The sphere `P` is in the star of its
vertex `v` near the box. Its image is the sphere `S₁`, and `Cx` is the part of `S₁` in the box. -/
theorem IsWinMap.vtxBox {T₀ P T₁ S₁ Cx : SimplicialComplex ℝ (Sp 3)} (hT₀ : T₀.faces.Finite)
    (sph : IsSphCx T₀ P) (hv : {v} ∈ P.faces)
    (star : ∀ s ∈ P.faces,
      (convexHull ℝ (s : Set (Sp 3)) ∩ wall (closedBall q r') a b).Nonempty → v ∈ s)
    {A : Set (Sp 3)} (hc : ContinuousOn H A) (hi : InjOn H A) (hPA : P.space ⊆ A)
    (hwA : wall (closedBall c r) a b ⊆ A) (hT₁ : T₁.faces.Finite) (hS₁ : S₁.space = H '' P.space)
    (hint : wall (closedBall q r') a b ⊆ interior T₁.space) (hCT : Cx.faces ⊆ T₁.faces)
    (hCs : Cx.space = S₁.space ∩ wall (closedBall q r') a b) {M : ℝ} (hδ : Real.exp (-M) ≤ δ)
    (hR₀ : R₀ ≤ Real.exp M) :
    IsVtxBox T₁ S₁ Cx (bdryCx Cx) M v (boxO q a b) (boxR r' a b) := by
  have hδ0 := w.pos
  have h0 : 0 ≤ r' := hδ0.le.trans w.r'_pos
  have hbox := box_wall (q := q) (a := a) (b := b) h0
  have m : ∀ k, |v k - boxO q a b k| + δ ≤ boxR r' a b k := by
    intro k
    fin_cases k
    · exact w.near 0
    · exact w.near 1
    · change |v 2 - (a + b) / 2| + δ ≤ (b - a) / 2
      have : |v 2 - (a + b) / 2| ≤ (b - a) / 2 - δ := by
        rw [abs_le]; constructor <;> linarith [w.low, w.high]
      linarith
  have sub : wall (closedBall q r') a b ⊆ wall (closedBall c r) a b := fun x hx =>
    ⟨w.sub_sq hx.1, hx.2⟩
  have eX : {x | boxGauge (boxO q a b) (boxR r' a b) v x ≤ 1} = wall (closedBall q r') a b := by
    rw [← hbox]; ext x; exact (mem_box_iff_gauge hδ0 m).symm
  -- the chart of the part of `P` in the box
  obtain ⟨γ, γ1, γ2, γ3⟩ := sph.exists_link_chart hT₀ hv
  obtain ⟨Φ, Φ1, Φ2, Φ3, Φ4⟩ := exists_gauge_chart (hT₀.subset sph.sub) hv γ1 γ2 γ3
    (continuous_boxGauge (boxO q a b) (boxR r' a b) v) (fun x t ht => boxGauge_hom x ht)
    fun s hs x hx hg => star s hs ⟨x, hx, eX.subset hg⟩
  rw [eX] at Φ1 Φ2 Φ3 Φ4
  set X := P.space ∩ wall (closedBall q r') a b with hX
  have cX : IsCompact X := (isCompact_space (hT₀.subset sph.sub)).inter_right
    (isCompact_wall (isCompact_closedBall _ _) _ _).isClosed
  have XA : X ⊆ A := fun x hx => hPA hx.1
  have hGH : ∀ x ∈ A, Function.invFunOn H A (H x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have cG : ContinuousOn (Function.invFunOn H A) (H '' X) :=
    continuousOn_of_leftInv cX (hc.mono XA) fun x hx => hGH x (XA hx)
  have hCX : Cx.space = H '' X := by
    rw [hCs, hS₁, hX, hE.image_trace w hR hi hPA hwA]
  -- the chart of its image
  have cα : ContinuousOn (fun y => Φ (Function.invFunOn H A y)) Cx.space := by
    rw [hCX]
    refine Φ1.comp cG ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hGH x (XA hx)]; exact hx
  have iα : InjOn (fun y => Φ (Function.invFunOn H A y)) Cx.space := by
    rw [hCX]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ e
    simp only [hGH x (XA hx), hGH x' (XA hx')] at e
    rw [Φ2 hx hx' e]
  have sα : (fun y => Φ (Function.invFunOn H A y)) '' Cx.space = closedBall 0 1 := by
    rw [hCX, image_image, ← Φ3]
    exact image_congr fun x hx => by rw [hGH x (XA hx)]
  have dC := isDiscCx_bdryCx hCT
    (nonempty_sqChart_dbl (isCompact_space (hT₁.subset hCT)) cα iα sα)
  have bdI := hE.image_boxBd w hR
  have bdA : boxBd (boxO q a b) (boxR r' a b) ⊆ A := fun x hx =>
    hwA (sub ((mem_boxBd_iff h0).1 hx).1)
  -- the boundary of the disc is its part in the boundary of the box
  have bd : ∀ y, y ∈ (bdryCx Cx).space ↔
      y ∈ Cx.space ∧ y ∈ boxBd (boxO q a b) (boxR r' a b) := by
    intro y
    constructor
    · intro hy
      have hyC := space_mono dC.bdSub hy
      refine ⟨hyC, ?_⟩
      have h1 := (dC.mem_bdry_iff hT₁ cα iα sα hyC).1 hy
      obtain ⟨x, hx, rfl⟩ := hCX.subset hyC
      simp only [hGH x (XA hx)] at h1
      rw [Φ4 x hx] at h1
      rw [← bdI]
      exact mem_image_of_mem H ((mem_boxBd_iff_gauge hδ0 m).2 ⟨hbox.symm.subset hx.2, h1⟩)
    · rintro ⟨hyC, hyb⟩
      refine (dC.mem_bdry_iff hT₁ cα iα sα hyC).2 ?_
      obtain ⟨x, hx, rfl⟩ := hCX.subset hyC
      rw [← bdI] at hyb
      obtain ⟨x', hx', e⟩ := hyb
      obtain rfl := hi (bdA hx') (XA hx) e
      simp only [hGH x' (XA hx)]
      rw [Φ4 x' hx]
      exact ((mem_boxBd_iff_gauge hδ0 m).1 hx').2
  have eB : (bdryCx Cx).space = H '' X ∩ boxBd (boxO q a b) (boxR r' a b) := by
    ext y; rw [bd, hCX]; rfl
  have hne : (H '' X ∩ boxBd (boxO q a b) (boxR r' a b)).Nonempty := by
    have h1 : pt 1 0 ∈ closedBall (0 : Dbl ℝ) 1 := by
      rw [mem_closedBall_zero_iff, norm_dbl, pt_fst, pt_snd]; norm_num
    rw [← sα] at h1
    obtain ⟨y, hy, e⟩ := h1
    have e' : Φ (Function.invFunOn H A y) = pt 1 0 := e
    have h2 : y ∈ (bdryCx Cx).space := (dC.mem_bdry_iff hT₁ cα iα sα hy).2 (by
      rw [e', norm_dbl, pt_fst, pt_snd]; norm_num)
    exact ⟨y, eB ▸ h2⟩
  refine ⟨fun k => by linarith [m k], fun k => ?_, by rw [hbox]; exact hint, dC,
    by rw [hbox]; exact hCs, ?_, fun y hy => ((bd y).1 hy).2⟩
  · have i0 := w.inside 0
    have a0 := abs_nonneg (q 0 - c 0)
    fin_cases k
    · change r' ≤ _; linarith [w.size]
    · change r' ≤ _; linarith [w.size]
    · change (b - a) / 2 ≤ _; linarith [w.size']
  · rw [eB, hCX]
    exact hE.trace_cone w hR star hne

end Window

/-- **The triangulation for Steps 3 and 4.** The domain of `H` is higher than the windows. For each
window, the boundary of the box is a triangulated sphere. If the window is the window of a vertex
of `P`, and if each simplex of `P` that meets the box contains this vertex, the part of the image
of `P` in the box satisfies `IsVtxBox`. -/
theorem exists_window_vtx {T : ℕ → SimplicialComplex ℝ (Sp 3)} {N R₀ δ r R K₁ Q : ℝ} {c : Sp 2}
    {v : ℕ → Sp 3} {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {n : ℕ} {lo hi : ℝ}
    {P T₀ : SimplicialComplex ℝ (Sp 3)} {H : Sp 3 → Sp 3}
    (w : ∀ i ≤ n, IsWin (T i) N R₀ δ c r (v i) (q i) (r' i) (a i) (b i))
    (hsub : ∀ i ≤ n, lo < a i ∧ b i < hi)
    (hH : IsDist R H (wall (closedBall c r) lo hi) (wall (closedBall c r) lo hi))
    (hw : ∀ i ≤ n, IsWinMap (T i) c r (v i) (q i) (r' i) (a i) (b i) H ∧
      IsDist K₁ H (wall (closedBall c r) (a i) (b i)) (wall (closedBall c r) (a i) (b i)))
    (hT₀ : T₀.faces.Finite) (sph : IsSphCx T₀ P)
    (hS : P.space ⊆ interior (wall (closedBall c r) lo hi)) (hQ : 1 ≤ Q)
    (hr : IsRatMap Q H (wall (closedBall c r) lo hi)) {σ : Type} [Fintype σ] {C : σ → Fin 4 → ℤ}
    (hC : ∀ i l, |(C i l : ℝ)| ≤ Q) (hσ : (Fintype.card σ : ℝ) ≤ Q)
    (cA : CellClosed C (wall (closedBall c r) lo hi))
    (cP : ∀ s ∈ P.faces, CellClosed C (convexHull ℝ (s : Set (Sp 3))))
    (cB : ∀ i ≤ n, CellClosed C (wall (closedBall (q i) (r' i)) (a i) (b i)) ∧
      CellClosed C (side (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) 2 true) ∧
      CellClosed C (boxRest (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))))
    (hδ : Real.exp (-imgN Q R) ≤ δ) (hR₀ : R₀ ≤ Real.exp (imgN Q R)) :
    ∃ T₁ S₁ : SimplicialComplex ℝ (Sp 3),
      Good T₁ (imgN Q R) (R * (96 * (48 * Q ^ 6) ^ 5)) ∧
      T₁.space = wall (closedBall c r) lo hi ∧
      (∀ s ∈ T₁.faces, ∀ w ∈ s, IsRat (192 * Q ^ 7) w) ∧ IsSphCx T₁ S₁ ∧
      S₁.space = H '' P.space ∧ S₁.space ⊆ interior T₁.space ∧
      ∀ i ≤ n, (∃ Qb, IsSphCx T₁ Qb ∧
          Qb.space = boxBd (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))) ∧
        (∀ T₀' P' : SimplicialComplex ℝ (Sp 3), T₀'.faces.Finite → IsSphCx T₀' P' →
          P'.space = P.space → {v i} ∈ P'.faces →
          (∀ s ∈ P'.faces, (convexHull ℝ (s : Set (Sp 3)) ∩
            wall (closedBall (q i) (r' i)) (a i) (b i)).Nonempty → v i ∈ s) →
          ∃ Cx Bx, IsVtxBox T₁ S₁ Cx Bx (imgN Q R) (v i) (boxO (q i) (a i) (b i))
            (boxR (r' i) (a i) (b i))) := by
  obtain ⟨T₁, S₁, g, t3, tr, s1, s2, hint, -, hbx, img⟩ := exists_window_good w
    (fun i hi => ⟨(hsub i hi).1.le, (hsub i hi).2.le⟩) hH hw hT₀ sph hS hQ hr hC hσ cA cP
    fun i hi => ⟨(cB i hi).1, boxBd_eq _ _ ▸ (cB i hi).2.1.union (cB i hi).2.2⟩
  refine ⟨T₁, S₁, g, t3, tr, s1, s2, hint, fun i hin => ?_⟩
  obtain ⟨hE, hRi⟩ := hw i hin
  have wi := w i hin
  have r0 : 0 < r' i := wi.pos.trans_le wi.r'_pos
  have hρ : ∀ k, 0 < boxR (r' i) (a i) (b i) k := by
    intro k
    fin_cases k
    · exact r0
    · exact r0
    · change 0 < (b i - a i) / 2; linarith [wi.lt]
  have sub : wall (closedBall c r) (a i) (b i) ⊆ wall (closedBall c r) lo hi := fun x hx =>
    ⟨hx.1, (hsub i hin).1.le.trans hx.2.1, hx.2.2.trans (hsub i hin).2.le⟩
  have sub' : wall (closedBall (q i) (r' i)) (a i) (b i) ⊆ wall (closedBall c r) lo hi :=
    fun x hx => sub ⟨wi.sub_sq hx.1, hx.2⟩
  have hbox := box_wall (q := q i) (a := a i) (b := b i) r0.le
  constructor
  · obtain ⟨F, f1, f2⟩ := img _ (fun x hx => sub' (hbox.subset hx.1)) (cB i hin).2.1
    obtain ⟨D, d1, d2⟩ := img _ (fun x hx => by
      obtain ⟨k, ε, -, hx⟩ := hx
      exact sub' (hbox.subset hx.1)) (cB i hin).2.2
    rw [hE.image_top wi hRi] at f2
    rw [hE.image_rest wi hRi] at d2
    exact isSphCx_boxBd g.fin hρ f1 d1 f2 d2
  · intro T₀' P' hT₀' sph' eP hvi stari
    obtain ⟨-, Cx, c1, c2⟩ := hbx i hin
    have rpos : 0 < r := by linarith [wi.inside 0, abs_nonneg (q i 0 - c 0)]
    have hintB : wall (closedBall (q i) (r' i)) (a i) (b i) ⊆ interior T₁.space := by
      rw [t3]
      have o : IsOpen {x : Sp 3 | hor x ∈ ball c r ∧ lo < x 2 ∧ x 2 < hi} :=
        (isOpen_ball.preimage hor.continuous).inter
          ((isOpen_lt continuous_const (continuous_apply 2)).inter
            (isOpen_lt (continuous_apply 2) continuous_const))
      refine Subset.trans (fun x hx => ?_) (interior_maximal
        (fun x hx => ⟨ball_subset_closedBall hx.1, hx.2.1.le, hx.2.2.le⟩) o)
      refine ⟨?_, (hsub i hin).1.trans_le hx.2.1, hx.2.2.trans_lt (hsub i hin).2⟩
      rw [mem_ball_iff_norm, pi_norm_lt_iff rpos]
      intro k
      have h1 := (pi_norm_le_iff_of_nonneg r0.le).1 (mem_closedBall_iff_norm.1 hx.1) k
      rw [Real.norm_eq_abs, Pi.sub_apply] at h1 ⊢
      have h2 := abs_add_le (hor x k - q i k) (q i k - c k)
      rw [sub_add_sub_cancel] at h2
      linarith [wi.inside k]
    exact ⟨Cx, bdryCx Cx, hE.vtxBox wi hRi hT₀' sph' hvi stari hH.contOn hH.inj
      (by rw [eP]; exact hS.trans interior_subset) sub g.fin (by rw [eP]; exact s2) hintB
      (c1.trans s1.sub) c2 hδ hR₀⟩

/-- **Steps 3 and 4 of Section 4 of [Alex].** The vertices of the image of `P` are removed. The
logarithm of the bound increases by at most `40000200 M ^ 2` for each vertex, where `M` is the
constant `imgN Q R` of the triangulation. For each window of `I`, a triangulated sphere `P'` with
the same space as `P` is given, in which `v i` is a vertex, and each simplex that meets the box
contains `v i`. The other windows are needed for the map `H` only. -/
theorem window_remove_vertices {T : ℕ → SimplicialComplex ℝ (Sp 3)} {N R₀ δ r R K₁ Q : ℝ}
    {c : Sp 2} {v : ℕ → Sp 3} {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {n : ℕ} {lo hi : ℝ}
    {P T₀ : SimplicialComplex ℝ (Sp 3)} {H : Sp 3 → Sp 3}
    (w : ∀ i ≤ n, IsWin (T i) N R₀ δ c r (v i) (q i) (r' i) (a i) (b i))
    (hsub : ∀ i ≤ n, lo < a i ∧ b i < hi) (hord : ∀ i j, i < j → j ≤ n → b i < a j)
    (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ n)
    (hH : IsDist R H (wall (closedBall c r) lo hi) (wall (closedBall c r) lo hi))
    (hw : ∀ i ≤ n, IsWinMap (T i) c r (v i) (q i) (r' i) (a i) (b i) H ∧
      IsDist K₁ H (wall (closedBall c r) (a i) (b i)) (wall (closedBall c r) (a i) (b i)))
    (hT₀ : T₀.faces.Finite) (sph : IsSphCx T₀ P)
    (hS : P.space ⊆ interior (wall (closedBall c r) lo hi)) (hQ : 1 ≤ Q)
    (hr : IsRatMap Q H (wall (closedBall c r) lo hi)) {σ : Type} [Fintype σ] {C : σ → Fin 4 → ℤ}
    (hC : ∀ i l, |(C i l : ℝ)| ≤ Q) (hσ : (Fintype.card σ : ℝ) ≤ Q)
    (cA : CellClosed C (wall (closedBall c r) lo hi))
    (cP : ∀ s ∈ P.faces, CellClosed C (convexHull ℝ (s : Set (Sp 3))))
    (cB : ∀ i ≤ n, CellClosed C (wall (closedBall (q i) (r' i)) (a i) (b i)) ∧
      CellClosed C (side (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) 2 true) ∧
      CellClosed C (boxRest (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))))
    (hv : ∀ i ∈ I, ∃ T₀' P' : SimplicialComplex ℝ (Sp 3), T₀'.faces.Finite ∧ IsSphCx T₀' P' ∧
      P'.space = P.space ∧ {v i} ∈ P'.faces ∧
      ∀ s ∈ P'.faces, (convexHull ℝ (s : Set (Sp 3)) ∩
        wall (closedBall (q i) (r' i)) (a i) (b i)).Nonempty → v i ∈ s)
    (hδ : Real.exp (-imgN Q R) ≤ δ) (hR₀ : R₀ ≤ Real.exp (imgN Q R)) :
    ∃ T₁ S₁ S' : SimplicialComplex ℝ (Sp 3),
      Good T₁ (imgN Q R) (R * (96 * (48 * Q ^ 6) ^ 5)) ∧
      T₁.space = wall (closedBall c r) lo hi ∧
      (∀ s ∈ T₁.faces, ∀ w ∈ s, IsRat (192 * Q ^ 7) w) ∧ IsSphCx T₁ S₁ ∧
      S₁.space = H '' P.space ∧ S₁.space ⊆ interior T₁.space ∧
      IsSides S₁.space (inside S₁.space) ∧ IsSphCx T₁ S' ∧ S'.space ⊆ interior T₁.space ∧
      S'.space = (S₁.space \ ⋃ i ∈ I,
          box (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) Finset.univ) ∪
        (inside S₁.space ∩ ⋃ i ∈ I,
          boxBd (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))) ∧
      ∀ L : ℝ, Filled (Dbl ℝ) (bdConst (imgN Q R)) L (inside S'.space) S'.space →
        Filled (Dbl ℝ) (bdConst (imgN Q R))
          (Real.exp (40000200 * imgN Q R ^ 2 * I.card) * L) (inside S₁.space) S₁.space := by
  obtain ⟨T₁, S₁, g, t3, tr, s1, s2, hint, hall⟩ := exists_window_vtx w hsub hH hw hT₀ sph hS hQ hr
    hC hσ cA cP cB hδ hR₀
  have ex : ∀ i, ∃ Qb Cx Bx : SimplicialComplex ℝ (Sp 3), i ∈ I →
      (IsSphCx T₁ Qb ∧ Qb.space = boxBd (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))) ∧
      IsVtxBox T₁ S₁ Cx Bx (imgN Q R) (v i) (boxO (q i) (a i) (b i))
        (boxR (r' i) (a i) (b i)) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨⟨Qb, h1⟩, h2⟩ := hall i (hI i hi)
      obtain ⟨T₀', P', f1, f2, f3, f4, f5⟩ := hv i hi
      obtain ⟨Cx, Bx, h3⟩ := h2 T₀' P' f1 f2 f3 f4 f5
      exact ⟨Qb, Cx, Bx, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨T₁, T₁, T₁, fun k => absurd k hi⟩
  choose Qb Cx Bx hall' using ex
  have dis : ∀ i j, i < j → j ≤ n →
      Disjoint (box (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) Finset.univ)
        (box (boxO (q j) (a j) (b j)) (boxR (r' j) (a j) (b j)) Finset.univ) := by
    intro i j hij hj
    have wi := w i (hij.le.trans hj)
    have wj := w j hj
    rw [box_wall (wi.pos.le.trans wi.r'_pos), box_wall (wj.pos.le.trans wj.r'_pos)]
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    linarith [hord i j hij hj, hx.2.2, hx'.2.1]
  obtain ⟨S', h1, h2, h3, h4⟩ := remove_vertices g s1 hint (C := Cx) (B := Bx) (Q := Qb)
    (v := v) (o := fun i => boxO (q i) (a i) (b i)) (ρ := fun i => boxR (r' i) (a i) (b i))
    I
    (fun i hi j hj hne => by
      rcases lt_or_gt_of_ne hne with k | k
      · exact dis i j k (hI j hj)
      · exact (dis j i k (hI i hi)).symm)
    (fun i hi => (hall' i hi).2) fun i hi => (hall' i hi).1
  have sides : IsSides S₁.space (inside S₁.space) := by
    obtain ⟨K, -, k2, k3⟩ := s1.exists_region g.fin g.compl hint
    rw [k2] at k3
    exact k3
  exact ⟨T₁, S₁, S', g, t3, tr, s1, s2, hint, sides, h1, h2, h3, h4⟩

end DetCofPos.Alexander
