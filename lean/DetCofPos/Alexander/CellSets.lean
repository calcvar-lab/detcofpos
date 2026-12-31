import DetCofPos.Alexander.WindowGood
import DetCofPos.Alexander.PlaneCurve

/-!
# Unions of closed cells

Sets that are unions of closed cells of an arrangement of planes: they are subcomplexes of a
triangulation adapted to the arrangement.

* `CellClosed.inter_of_frontier`: a part `V ∩ A` of a union of closed cells `A`, where `V` is closed
  and the part of the frontier of `V` in `A` is in a union of closed cells contained in `V`.
* `cellClosed_wall_part`: the wall over a closed and open part of a curve.
* `cellClosed_cyl`: the cylinder over a closed plane set, between two heights, if the wall over its
  frontier is a union of closed cells.
* `cellClosed_wall_below`, `cellClosed_wall_above`: the closed vertical wall below or above an
  event. The surface is the space of a complex whose simplices are unions of closed cells. It is
  vertical on a half-open height interval, and the wall includes the curve at the height of the
  event.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {σ : Type} {𝒞 : σ → Fin 4 → ℤ}

/-- The segment from a point of the closed cell of `x` to `x` is in a union of closed cells that
contains `x`. -/
theorem CellClosed.seg_sub {Z : Set (Sp 3)} (hZ : CellClosed 𝒞 Z) {x y : Sp 3} (hx : x ∈ Z)
    (h : Fc (lin 𝒞) (con 𝒞) y x) : segment ℝ y x ⊆ Z := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  exact hZ x hx _ (Fc.combo h (Fc.refl x) ha hb hab)

/-- **A part cut by a closed set.** -/
theorem CellClosed.inter_of_frontier {A V W : Set (Sp 3)} (hA : CellClosed 𝒞 A)
    (hW : CellClosed 𝒞 W) (hV : IsClosed V) (h1 : frontier V ∩ A ⊆ W) (h2 : W ⊆ V) :
    CellClosed 𝒞 (V ∩ A) := by
  rintro x ⟨hxV, hxA⟩ y hy
  refine ⟨?_, hA x hxA y hy⟩
  by_contra hyV
  have pc : IsPreconnected (segment ℝ y x) := (convex_segment y x).isPreconnected
  have fr : V ∩ closure Vᶜ = frontier V := by
    rw [frontier_eq_closure_inter_closure, hV.closure_eq]
  obtain ⟨z, hz, hzf⟩ := isPreconnected_closed_iff.1 pc V (closure Vᶜ) hV isClosed_closure
    (fun z _ => (em (z ∈ V)).imp id fun k => subset_closure k)
    ⟨x, right_mem_segment ℝ y x, hxV⟩ ⟨y, left_mem_segment ℝ y x, subset_closure hyV⟩
  rw [fr] at hzf
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have b0 : 0 < b := by
    rcases hb.eq_or_lt with k | k
    · exfalso
      rw [← k, zero_smul, add_zero, show a = 1 by linarith, one_smul] at hzf
      exact hyV (hV.frontier_subset hzf)
    · exact k
  have ez : a • y + b • x = b • x + (1 - b) • y := by
    rw [show a = 1 - b by linarith, add_comm]
  rw [ez] at hzf
  obtain ⟨f1, f2⟩ := Fc.open_seg hy b0 (by linarith)
  exact hyV (h2 (hW _ (h1 ⟨hzf, hA x hxA _ f1⟩) y (hy.trans f2)))

/-- **The wall over a closed and open part of a curve.** -/
theorem cellClosed_wall_part {Γ A B : Set (Sp 2)} {a b : ℝ} (h : CellClosed 𝒞 (wall Γ a b))
    (hΓ : Γ = A ∪ B) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    CellClosed 𝒞 (wall A a b) := by
  rintro x hx y hy
  have hxΓ : x ∈ wall Γ a b := ⟨hΓ ▸ Or.inl hx.1, hx.2⟩
  have sub := h.seg_sub hxΓ hy
  have hyΓ := sub (left_mem_segment ℝ y x)
  refine ⟨?_, hyΓ.2⟩
  have pc : IsPreconnected (hor '' segment ℝ y x) :=
    (convex_segment y x).isPreconnected.image _ hor.continuous.continuousOn
  by_contra hyA
  have hyB : hor y ∈ B := by
    have := hyΓ.1
    rw [hΓ] at this
    exact this.resolve_left hyA
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 pc A B hA hB
    (by
      rintro _ ⟨z, hz, rfl⟩
      have := (sub hz).1
      rwa [hΓ] at this)
    ⟨hor x, mem_image_of_mem _ (right_mem_segment ℝ y x), hx.1⟩
    ⟨hor y, mem_image_of_mem _ (left_mem_segment ℝ y x), hyB⟩
  exact Set.disjoint_left.1 hAB hz.1 hz.2

/-- **A cylinder.** -/
theorem cellClosed_cyl {P : Set (Sp 2)} {a b : ℝ} (hP : IsClosed P)
    (hs : CellClosed 𝒞 {x : Sp 3 | a ≤ x 2 ∧ x 2 ≤ b})
    (hl : CellClosed 𝒞 (wall (frontier P) a b)) : CellClosed 𝒞 (wall P a b) := by
  have e : wall P a b = hor ⁻¹' P ∩ {x : Sp 3 | a ≤ x 2 ∧ x 2 ≤ b} := rfl
  rw [e]
  refine hs.inter_of_frontier hl (hP.preimage hor.continuous) ?_ fun x hx =>
    hP.frontier_subset hx.1
  rintro x ⟨hx, hx'⟩
  exact ⟨hor.continuous.frontier_preimage_subset P hx, hx'⟩

/-- The wall at the end of a vertical part. The surface is vertical in `U`, and `A` contains the
limit points of `U`. -/
theorem cellClosed_wall_end {S₀ : SimplicialComplex ℝ (Sp 3)} (hS₀ : S₀.faces.Finite)
    (cS : ∀ t ∈ S₀.faces, CellClosed 𝒞 (convexHull ℝ (t : Set (Sp 3)))) {U A : Set (Sp 3)}
    (hA : CellClosed 𝒞 A) (cA : IsClosed A) (hU : U ⊆ A)
    (seg : ∀ x ∈ U, ∀ q ∈ A, ∀ t : ℝ, 0 ≤ t → t < 1 → x + t • (q - x) ∈ U)
    {Γ : Set (Sp 2)} (hΓ : IsClosed Γ) (hY : ∀ x ∈ U, (x ∈ S₀.space ↔ hor x ∈ Γ))
    (hcl : ∀ x ∈ A, hor x ∈ Γ → x ∈ closure {y | y ∈ U ∧ hor y ∈ Γ}) :
    CellClosed 𝒞 {x | x ∈ A ∧ hor x ∈ Γ} := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Set (Sp 3), W = ⋃ t ∈ {t ∈ S₀.faces |
      (convexHull ℝ (t : Set (Sp 3)) ∩ U).Nonempty}, convexHull ℝ (t : Set (Sp 3)) ∩ A := ⟨_, rfl⟩
  have cW : CellClosed 𝒞 W := by
    intro x hx y hy
    rw [hW] at hx ⊢
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨t, ht, ((cS t ht.1).inter hA) x hxt y hy⟩
  have W1 : W ⊆ {x | x ∈ A ∧ hor x ∈ Γ} := by
    intro q hq
    rw [hW] at hq
    obtain ⟨t, ⟨ht, x₀, hx₀t, hx₀U⟩, hqt, hqA⟩ := mem_iUnion₂.1 hq
    refine ⟨hqA, ?_⟩
    have cont : Continuous fun τ : ℝ => hor (x₀ + τ • (q - x₀)) :=
      hor.continuous.comp (by fun_prop)
    have sub : Ico (0 : ℝ) 1 ⊆ (fun τ : ℝ => hor (x₀ + τ • (q - x₀))) ⁻¹' Γ := fun τ hτ => by
      have hz := seg x₀ hx₀U q hqA τ hτ.1 hτ.2
      have hzt : x₀ + τ • (q - x₀) ∈ convexHull ℝ (t : Set (Sp 3)) :=
        (convex_convexHull ℝ (t : Set (Sp 3))).add_smul_sub_mem hx₀t hqt ⟨hτ.1, hτ.2.le⟩
      exact (hY _ hz).1 (S₀.convexHull_subset_space ht hzt)
    have one : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
      rw [closure_Ico (by norm_num)]; exact right_mem_Icc.2 zero_le_one
    have := closure_minimal sub (hΓ.preimage cont) one
    change hor (x₀ + (1 : ℝ) • (q - x₀)) ∈ Γ at this
    rwa [one_smul, add_sub_cancel] at this
  have W2 : IsClosed W := by
    rw [hW]
    refine Set.Finite.isClosed_biUnion (hS₀.subset (sep_subset _ _)) fun t _ => ?_
    exact (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.inter cA
  have W3 : {x | x ∈ A ∧ hor x ∈ Γ} ⊆ W := by
    intro x hx
    refine closure_minimal ?_ W2 (hcl x hx.1 hx.2)
    intro y hy
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 ((hY y hy.1).2 hy.2)
    rw [hW]
    exact mem_iUnion₂.2 ⟨t, ⟨ht, y, hyt, hy.1⟩, hyt, hU hy.1⟩
  rw [show {x | x ∈ A ∧ hor x ∈ Γ} = W from subset_antisymm W3 W1]
  exact cW

/-- **The closed wall below an event.** -/
theorem cellClosed_wall_below {S₀ : SimplicialComplex ℝ (Sp 3)} (hS₀ : S₀.faces.Finite)
    (cS : ∀ t ∈ S₀.faces, CellClosed 𝒞 (convexHull ℝ (t : Set (Sp 3)))) {Γ : Set (Sp 2)}
    {a s : ℝ} (has : a < s) (hs : CellClosed 𝒞 {x : Sp 3 | a ≤ x 2 ∧ x 2 ≤ s}) (hΓ : IsClosed Γ)
    (hY : ∀ x : Sp 3, a ≤ x 2 → x 2 < s → (x ∈ S₀.space ↔ hor x ∈ Γ)) :
    CellClosed 𝒞 (wall Γ a s) := by
  have key := cellClosed_wall_end hS₀ cS (U := {x : Sp 3 | a ≤ x 2 ∧ x 2 < s}) hs
    ((isClosed_le continuous_const (continuous_apply 2)).inter
      (isClosed_le (continuous_apply 2) continuous_const))
    (fun x hx => ⟨hx.1, hx.2.le⟩)
    (fun x hx q hq t t0 t1 => by
      have e : (x + t • (q - x)) 2 = x 2 + t * (q 2 - x 2) := rfl
      have h1 := mul_nonneg t0 (sub_nonneg.2 hq.1)
      have h2 := mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 hx.1)
      have h3 := mul_pos (sub_pos.2 t1) (sub_pos.2 hx.2)
      have h4 := mul_nonneg t0 (sub_nonneg.2 hq.2)
      refine ⟨?_, ?_⟩
      · rw [e]; nlinarith
      · rw [e]; nlinarith)
    hΓ (fun x hx => hY x hx.1 hx.2)
    (fun x hx hxΓ => by
      have cont : Continuous fun τ : ℝ => emb (pt (hor x) τ) :=
        continuous_embpt.comp (continuous_const.prodMk continuous_id)
      have mem : x 2 ∈ closure (Ico a s) := by rw [closure_Ico has.ne]; exact hx
      refine closure_mono ?_ (image_closure_subset_closure_image cont ⟨x 2, mem, emb_hor x⟩)
      rintro _ ⟨τ, hτ, rfl⟩
      exact ⟨⟨hτ.1, hτ.2⟩, by rw [hor_emb]; exact hxΓ⟩)
  have e : wall Γ a s = {x | x ∈ {x : Sp 3 | a ≤ x 2 ∧ x 2 ≤ s} ∧ hor x ∈ Γ} := by
    ext x; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [e]
  exact key

/-- **The closed wall above an event.** -/
theorem cellClosed_wall_above {S₀ : SimplicialComplex ℝ (Sp 3)} (hS₀ : S₀.faces.Finite)
    (cS : ∀ t ∈ S₀.faces, CellClosed 𝒞 (convexHull ℝ (t : Set (Sp 3)))) {Γ : Set (Sp 2)}
    {s b : ℝ} (hsb : s < b) (hs : CellClosed 𝒞 {x : Sp 3 | s ≤ x 2 ∧ x 2 ≤ b}) (hΓ : IsClosed Γ)
    (hY : ∀ x : Sp 3, s < x 2 → x 2 ≤ b → (x ∈ S₀.space ↔ hor x ∈ Γ)) :
    CellClosed 𝒞 (wall Γ s b) := by
  have key := cellClosed_wall_end hS₀ cS (U := {x : Sp 3 | s < x 2 ∧ x 2 ≤ b}) hs
    ((isClosed_le continuous_const (continuous_apply 2)).inter
      (isClosed_le (continuous_apply 2) continuous_const))
    (fun x hx => ⟨hx.1.le, hx.2⟩)
    (fun x hx q hq t t0 t1 => by
      have e : (x + t • (q - x)) 2 = x 2 + t * (q 2 - x 2) := rfl
      have h1 := mul_nonneg t0 (sub_nonneg.2 hq.1)
      have h2 := mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 hx.2)
      have h3 := mul_pos (sub_pos.2 t1) (sub_pos.2 hx.1)
      have h4 := mul_nonneg t0 (sub_nonneg.2 hq.2)
      refine ⟨?_, ?_⟩
      · rw [e]; nlinarith
      · rw [e]; nlinarith)
    hΓ (fun x hx => hY x hx.1 hx.2)
    (fun x hx hxΓ => by
      have cont : Continuous fun τ : ℝ => emb (pt (hor x) τ) :=
        continuous_embpt.comp (continuous_const.prodMk continuous_id)
      have mem : x 2 ∈ closure (Ioc s b) := by rw [closure_Ioc hsb.ne]; exact hx
      refine closure_mono ?_ (image_closure_subset_closure_image cont ⟨x 2, mem, emb_hor x⟩)
      rintro _ ⟨τ, hτ, rfl⟩
      exact ⟨⟨hτ.1, hτ.2⟩, by rw [hor_emb]; exact hxΓ⟩)
  have e : wall Γ s b = {x | x ∈ {x : Sp 3 | s ≤ x 2 ∧ x 2 ≤ b} ∧ hor x ∈ Γ} := by
    ext x; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [e]
  exact key

end DetCofPos.Alexander
