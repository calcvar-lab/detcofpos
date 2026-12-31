import DetCofPos.Alexander.Glue

/-!
# Test of the definitions of Section 2 of [Alex]

The upper half ball, its hemisphere and its base satisfy the hypotheses of `fill_union`.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ : ℝ}

/-- The three discs of the model, with the first projection as chart. -/
theorem graph_discChart (hW : IsPolyNorm κ W) {σ : ℝ} (hσ : |σ| ≤ 1) :
    IsDiscChart κ (lift 0 '' sphere (0 : W) 1) (graph W σ) (fun x => x.fst) := by
  obtain ⟨g, hg, -, hr⟩ := (lift_isDist hW hσ).symm
  have e : EqOn g (fun x => x.fst) (graph W σ) := fun x hx =>
    congrArg (fun z : Dbl W => z.fst) (hr hx)
  refine ⟨?_, hg.congr e, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := mem_sphere_zero_iff_norm.1 hw
    rw [lift_eq_of_norm h1 0 σ]
    exact ⟨h1.le, rfl⟩
  · rw [image_image]
    exact image_id _

omit [NormedSpace ℝ W] in
theorem graph_inter_of_ne {σ τ : ℝ} (h : σ ≠ τ) :
    graph W σ ∩ graph W τ = lift 0 '' sphere (0 : W) 1 := by
  ext x
  constructor
  · rintro ⟨⟨-, h1⟩, -, h2⟩
    have h3 : (σ - τ) * (1 - ‖x.fst‖) = 0 := by linarith
    have h4 : 1 - ‖x.fst‖ = 0 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h)
    refine ⟨x.fst, mem_sphere_zero_iff_norm.2 (by linarith), dbl_ext rfl ?_⟩
    change 0 * (1 - ‖x.fst‖) = x.snd
    rw [h1, h4]; ring
  · rintro ⟨w, hw, rfl⟩
    have h1 := mem_sphere_zero_iff_norm.1 hw
    constructor
    · rw [lift_eq_of_norm h1 0 σ]; exact ⟨h1.le, rfl⟩
    · rw [lift_eq_of_norm h1 0 τ]; exact ⟨h1.le, rfl⟩

/-- Each half ball is `Filled`, with constants that depend only on `κ`. -/
theorem half_filled (hW : IsPolyNorm κ W) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Filled W (κ + κ * κ) κ (half W s) (graph W s ∪ graph W 0) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hκ : 1 ≤ κ := one_le_two.trans hW.1
  have e₁ : EqOn id (shear s) (graph W s) := by
    rintro x ⟨-, h⟩
    refine dbl_ext rfl ?_
    change x.snd = 2 * x.snd - s * (1 - ‖x.fst‖)
    rw [h]; ring
  have e₂ : EqOn (lift (-s) ∘ fun x : Dbl W => x.fst) (shear s) (graph W 0) := by
    rintro x ⟨-, h⟩
    refine dbl_ext rfl ?_
    change -s * (1 - ‖x.fst‖) = 2 * x.snd - s * (1 - ‖x.fst‖)
    rw [h]; ring
  have d₁ := ((graph_discChart hW hs1.le).dist.isCells.id hκ).congr e₁
  have d₂ := ((lift_isDist hW (σ := -s) (by rw [abs_neg, hs1])).comp
    (graph_discChart hW (σ := 0) (by norm_num)).dist).congr e₂
  have hu := d₁.union d₂ (by
    rw [graph_inter_of_ne (fun h => hs0 (by linarith)), graph_inter_of_ne hs0]
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨lift 0 w, ⟨w, hw, rfl⟩, ?_⟩
    rw [shear_lift_zero]
    exact lift_eq_of_norm (mem_sphere_zero_iff_norm.1 hw) _ _)
  have hg : graph W s ∪ graph W (-s) = sphere 0 1 := by
    rcases hs with rfl | rfl
    · exact graph_union
    · rw [neg_neg, union_comm]; exact graph_union
  rw [hg] at hu
  refine ⟨?_, shear s, shear_isDist hW hs, hu⟩
  rintro x (⟨h, h'⟩ | ⟨h, h'⟩)
  · refine ⟨?_, ?_⟩
    · rw [h', abs_mul, hs1, abs_of_nonneg (by linarith)]; linarith
    · rw [h', ← mul_assoc, hs2]; linarith
  · refine ⟨?_, ?_⟩
    · rw [h', zero_mul, abs_zero]; linarith
    · rw [h', zero_mul, mul_zero]

/-- The hypotheses of `fill_union'` hold for the two halves of the model ball. -/
theorem ball_filled (hW : IsPolyNorm κ W) :
    ∃ L : ℝ, Filled W (2 * κ * κ) L (closedBall (0 : Dbl W) 1) (graph W 1 ∪ graph W (-1)) := by
  have h := fill_union' hW (half_filled hW (Or.inl rfl)) (half_filled hW (Or.inr rfl)) half_inter
    (graph_discChart hW (σ := 0) (by norm_num)) (graph_discChart hW (σ := 1) (by norm_num))
    (graph_discChart hW (σ := -1) (by norm_num)) (graph_inter_of_ne (by norm_num))
    (graph_inter_of_ne (by norm_num)) (graph_inter_of_ne (by norm_num)) (fun _ _ => rfl)
    (fun _ _ => rfl)
  rw [half_union] at h
  exact ⟨_, h⟩

end DetCofPos.Alexander
