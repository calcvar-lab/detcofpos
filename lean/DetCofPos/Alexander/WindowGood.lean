import DetCofPos.Alexander.RatMap
import DetCofPos.Alexander.WindowImage

/-!
# A controlled triangulation of the surface of Step 3, with the boxes

Let `H` be the map of Step 3 in Section 4 of [Alex]. If its affine maps have controlled rational
coefficients (`IsRatMap`), one triangulation satisfies `Good` and contains the image of the sphere,
the boundaries of the boxes, and the part of the image in each box. These complexes are needed for
Step 4.

* `CellClosed C Y`: the set `Y` is a union of closed cells of the integral planes `C`.
* `IsWinMap.image_boxBd`, `IsWinMap.image_trace`: `H` preserves the boundary of the box, and sends
  the part of the sphere in the box onto the part of the image in the box.
* `exists_window_good`: the triangulation. The image of each union of closed cells is a subcomplex.

It is not proved here that `H` satisfies `IsRatMap`, nor that the part of the image in a box is a
disc, nor that the boundary of a box is a triangulated sphere (`IsSphCx`). These facts are needed
for `IsVtxBox` and `remove_vertices`. They are proved in `TowerRat.lean` (for rational data),
`WindowVtx.lean` and `BoxSphere.lean`.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

/-- `Y` is a union of closed cells of the arrangement of the integral planes `C`. -/
def CellClosed {σ : Type} (C : σ → Fin 4 → ℤ) (Y : Set (Sp 3)) : Prop :=
  ∀ x ∈ Y, ∀ y, Fc (lin C) (con C) y x → y ∈ Y

theorem CellClosed.inter {σ : Type} {C : σ → Fin 4 → ℤ} {Y Z : Set (Sp 3)} (h : CellClosed C Y)
    (h' : CellClosed C Z) : CellClosed C (Y ∩ Z) := fun x hx y hy =>
  ⟨h x hx.1 y hy, h' x hx.2 y hy⟩

theorem CellClosed.union {σ : Type} {C : σ → Fin 4 → ℤ} {Y Z : Set (Sp 3)} (h : CellClosed C Y)
    (h' : CellClosed C Z) : CellClosed C (Y ∪ Z) := fun x hx y hy =>
  hx.imp (fun k => h x k y hy) fun k => h' x k y hy

/-- A complex whose simplices are unions of closed cells. -/
theorem CellClosed.space {σ : Type} {C : σ → Fin 4 → ℤ} {K : SimplicialComplex ℝ (Sp 3)}
    (h : ∀ s ∈ K.faces, CellClosed C (convexHull ℝ (s : Set (Sp 3)))) : CellClosed C K.space := by
  intro x hx y hy
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact K.convexHull_subset_space hs (h s hs x hxs y hy)

section Window

variable {T : SimplicialComplex ℝ (Sp 3)} {N R₀ δ r r' a b R : ℝ} {c q : Sp 2} {v : Sp 3}
  {H : Sp 3 → Sp 3} (w : IsWin T N R₀ δ c r v q r' a b) (hE : IsWinMap T c r v q r' a b H)
  (hR : IsDist R H (wall (closedBall c r) a b) (wall (closedBall c r) a b))
include w hE hR

/-- **The boundary of the box is preserved.** -/
theorem IsWinMap.image_boxBd :
    H '' boxBd (boxO q a b) (boxR r' a b) = boxBd (boxO q a b) (boxR r' a b) := by
  have r0 : 0 ≤ r' := w.pos.le.trans w.r'_pos
  have sub : wall (closedBall q r') a b ⊆ wall (closedBall c r) a b := fun x hx =>
    ⟨w.sub_sq hx.1, hx.2⟩
  have key : ∀ x ∈ wall (closedBall c r) a b, H x ∈ boxBd (boxO q a b) (boxR r' a b) ↔
      x ∈ boxBd (boxO q a b) (boxR r' a b) := fun x hx => by
    rw [mem_boxBd_iff r0, mem_boxBd_iff r0, hE.box x hx, hE.out x hx, hE.height x hx]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x (sub ((mem_boxBd_iff r0).1 hx).1)).2 hx
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hR.image.symm.subset (sub ((mem_boxBd_iff r0).1 hy).1)
    exact ⟨x, (key x hx).1 hy, rfl⟩

/-- **The part of the image in the box.** The map `H` is injective on `A`, which contains `S`. -/
theorem IsWinMap.image_trace {S A : Set (Sp 3)} (hA : InjOn H A) (hS : S ⊆ A)
    (hw : wall (closedBall c r) a b ⊆ A) :
    H '' (S ∩ wall (closedBall q r') a b) = H '' S ∩ wall (closedBall q r') a b := by
  have sub : wall (closedBall q r') a b ⊆ wall (closedBall c r) a b := fun x hx =>
    ⟨w.sub_sq hx.1, hx.2⟩
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨mem_image_of_mem H h1, (hE.box x (sub h2)).2 h2⟩
  · rintro ⟨⟨x, h1, rfl⟩, h2⟩
    obtain ⟨z, hz, e⟩ := hR.image.symm.subset (sub h2)
    obtain rfl := hA (hw hz) (hS h1) e
    exact ⟨z, ⟨h1, (hE.box z hz).1 h2⟩, rfl⟩

end Window

/-- **A controlled triangulation for Steps 3 and 4.** The sphere, the boundaries of the boxes and
the boxes are unions of closed cells of integral planes, with coefficients at most `Q`. -/
theorem exists_window_good {T : ℕ → SimplicialComplex ℝ (Sp 3)} {N R₀ δ r R K₁ Q : ℝ} {c : Sp 2}
    {v : ℕ → Sp 3} {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {n : ℕ} {lo hi : ℝ}
    {P T₀ : SimplicialComplex ℝ (Sp 3)} {H : Sp 3 → Sp 3}
    (w : ∀ i ≤ n, IsWin (T i) N R₀ δ c r (v i) (q i) (r' i) (a i) (b i))
    (hsub : ∀ i ≤ n, lo ≤ a i ∧ b i ≤ hi)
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
      CellClosed C (boxBd (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)))) :
    ∃ T₁ S₁ : SimplicialComplex ℝ (Sp 3),
      Good T₁ (imgN Q R) (R * (96 * (48 * Q ^ 6) ^ 5)) ∧
      T₁.space = wall (closedBall c r) lo hi ∧
      (∀ s ∈ T₁.faces, ∀ w ∈ s, IsRat (192 * Q ^ 7) w) ∧
      IsSphCx T₁ S₁ ∧ S₁.space = H '' P.space ∧
      S₁.space ⊆ interior T₁.space ∧ IsSides S₁.space (inside S₁.space) ∧
      (∀ i ≤ n, (∃ B : SimplicialComplex ℝ (Sp 3), B.faces ⊆ T₁.faces ∧
          B.space = boxBd (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))) ∧
        ∃ D : SimplicialComplex ℝ (Sp 3), D.faces ⊆ S₁.faces ∧
          D.space = S₁.space ∩ wall (closedBall (q i) (r' i)) (a i) (b i)) ∧
      ∀ Y ⊆ wall (closedBall c r) lo hi, CellClosed C Y →
        ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T₁.faces ∧ K.space = H '' Y := by
  have kA : IsCompact (wall (closedBall c r) lo hi) := isCompact_wall (isCompact_closedBall _ _) _ _
  have vA : Convex ℝ (wall (closedBall c r) lo hi) := convex_wall (convex_closedBall _ _) _ _
  have hS' := hS.trans interior_subset
  obtain ⟨T₂, T₁, t1, -, t3, t4, tr, t5, t6⟩ := exists_image_good hQ hr hH kA vA vA hC hσ cA
  have img : ∀ Y ⊆ wall (closedBall c r) lo hi, CellClosed C Y →
      ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T₁.faces ∧ K.space = H '' Y := by
    intro Y hY hc
    obtain ⟨K, k1, rfl⟩ := t6 Y hY hc
    exact t5 K k1
  obtain ⟨G, hG, hGH, -⟩ := hH.symm
  obtain ⟨S₁, s1, s2⟩ := sph.image hT₀ t4.fin (hH.contOn.mono hS')
    (hG.contOn.mono (hH.image ▸ image_mono hS')) (fun x hx => hGH (hS' hx)) fun K hK =>
      img K.space ((space_mono hK).trans hS') (CellClosed.space fun s hs => cP s (hK hs))
  have hint : S₁.space ⊆ interior T₁.space := by
    have o := isOpen_image_three isOpen_interior (hH.contOn.mono interior_subset)
      (hH.inj.mono interior_subset)
    rw [t3, s2]
    exact (image_mono hS).trans (interior_maximal ((image_mono interior_subset).trans
      hH.image.subset) o)
  obtain ⟨K, -, k2, k3⟩ := s1.exists_region t4.fin t4.compl hint
  rw [k2] at k3
  refine ⟨T₁, S₁, t4, t3, tr, s1, s2, hint, k3, fun i hin => ?_, img⟩
  obtain ⟨hE, hR⟩ := hw i hin
  have wi := w i hin
  have r0 : 0 ≤ r' i := wi.pos.le.trans wi.r'_pos
  have sub : wall (closedBall c r) (a i) (b i) ⊆ wall (closedBall c r) lo hi := fun x hx =>
    ⟨hx.1, (hsub i hin).1.trans hx.2.1, hx.2.2.trans (hsub i hin).2⟩
  have sub' : wall (closedBall (q i) (r' i)) (a i) (b i) ⊆ wall (closedBall c r) lo hi :=
    fun x hx => sub ⟨wi.sub_sq hx.1, hx.2⟩
  constructor
  · obtain ⟨B, b1, b2⟩ := img _ (fun x hx => sub' ((mem_boxBd_iff r0).1 hx).1) (cB i hin).2
    exact ⟨B, b1, by rw [b2, hE.image_boxBd wi hR]⟩
  · obtain ⟨D, d1, d2⟩ := img (P.space ∩ wall (closedBall (q i) (r' i)) (a i) (b i))
      (inter_subset_left.trans hS') ((CellClosed.space cP).inter (cB i hin).1)
    rw [hE.image_trace wi hR hH.inj hS' sub, ← s2] at d2
    exact ⟨D, fun s hs => mem_of_bar s1.sub (d1 hs) (d2.subset (bar_mem_space hs)).1, d2⟩

end DetCofPos.Alexander
