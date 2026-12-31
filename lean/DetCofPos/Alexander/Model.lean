import DetCofPos.Alexander.Cone

/-!
# The model ball

The double pyramid of Section 2.1 of [Alex] is taken here as the unit ball of `W × ℝ` for the norm
`‖w‖ + |t|`, where `W` is a normed space whose unit ball plays the role of the triangle `𝔻`.

* `IsPolyNorm κ W`: the unit ball of `W` is a union of at most `κ` compact convex sets on which the
  norm is affine. `isPolyNorm_pi`: this holds for `Fin (n + 1) → ℝ` with `κ = 2 (n + 1)`.
* `lift σ`: the graph map `w ↦ (w, σ (1 - ‖w‖))`. For `σ = 1, -1, 0` its image is the upper
  hemisphere, the lower hemisphere and the disc between them.
* `shear s`: a homeomorphism of a half ball onto the ball.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The unit ball is a union of at most `κ` compact convex sets on which the norm is affine. -/
def IsPolyNorm (κ : ℝ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] : Prop :=
  2 ≤ κ ∧ ∃ (ι : Type) (_ : Fintype ι) (K : ι → Set W), (Fintype.card ι : ℝ) ≤ κ ∧
    ⋃ i, K i = closedBall 0 1 ∧ ∀ i, IsCompact (K i) ∧ Convex ℝ (K i) ∧
      AffOn (fun w : W => ‖w‖) (K i)

theorem isPolyNorm_pi (n : ℕ) : IsPolyNorm (2 * (n + 1)) (Fin (n + 1) → ℝ) := by
  refine ⟨by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], Fin (n + 1) × Bool, inferInstance,
    fun p => {w | w ∈ closedBall 0 1 ∧ ∀ j, |w j| ≤ (if p.2 then 1 else -1) * w p.1}, ?_, ?_, ?_⟩
  · simp [mul_comm]
  · ext w
    simp only [mem_iUnion, mem_ofPred_eq, Prod.exists]
    refine ⟨fun ⟨_, _, h, _⟩ => h, fun h => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |w j|)
      Finset.univ_nonempty
    rcases le_total 0 (w i) with h0 | h0
    · exact ⟨i, true, h, fun j => by simpa [abs_of_nonneg h0] using hi j (Finset.mem_univ j)⟩
    · exact ⟨i, false, h, fun j => by simpa [abs_of_nonpos h0] using hi j (Finset.mem_univ j)⟩
  · rintro ⟨i, s⟩
    dsimp only
    have he : (if s = true then (1 : ℝ) else -1) = 1 ∨ (if s = true then (1 : ℝ) else -1) = -1 := by
      cases s <;> simp
    generalize (if s = true then (1 : ℝ) else -1) = e at he ⊢
    have hconv : Convex ℝ {w : Fin (n + 1) → ℝ | w ∈ closedBall 0 1 ∧ ∀ j, |w j| ≤ e * w i} := by
      rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
      refine ⟨convex_closedBall _ _ hx hy ha hb hab, fun j => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * x j + b * y j| ≤ a * |x j| + b * |y j| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (e * x i) + b * (e * y i) :=
            add_le_add (mul_le_mul_of_nonneg_left (hx' j) ha) (mul_le_mul_of_nonneg_left (hy' j) hb)
        _ = _ := by ring
    have hnorm : ∀ w ∈ {w : Fin (n + 1) → ℝ | w ∈ closedBall 0 1 ∧ ∀ j, |w j| ≤ e * w i},
        ‖w‖ = e * w i := by
      rintro w ⟨-, hw⟩
      have h0 : 0 ≤ e * w i := (abs_nonneg _).trans (hw i)
      refine le_antisymm ((pi_norm_le_iff_of_nonneg h0).2 hw) ?_
      have := norm_le_pi_norm w i
      rw [Real.norm_eq_abs] at this
      rcases he with rfl | rfl
      · linarith [le_abs_self (w i)]
      · linarith [neg_abs_le (w i)]
    refine ⟨?_, hconv, ?_⟩
    · refine (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1).of_isClosed_subset ?_ fun w hw => hw.1
      refine isClosed_closedBall.inter ?_
      have : {w : Fin (n + 1) → ℝ | ∀ j, |w j| ≤ e * w i} = ⋂ j, {w | |w j| ≤ e * w i} := by
        ext w; simp
      change IsClosed {w : Fin (n + 1) → ℝ | ∀ j, |w j| ≤ e * w i}
      rw [this]
      exact isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
    · intro x hx y hy a b ha hb hab
      dsimp only
      rw [hnorm _ (hconv hx hy ha hb hab), hnorm x hx, hnorm y hy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

/-- The space of the model. -/
abbrev Dbl (W : Type*) := WithLp 1 (W × ℝ)

/-- The point `(w, t)`. -/
def pt (w : W) (t : ℝ) : Dbl W := WithLp.toLp 1 (w, t)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
@[simp] theorem pt_fst (w : W) (t : ℝ) : (pt w t).fst = w := rfl
omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
@[simp] theorem pt_snd (w : W) (t : ℝ) : (pt w t).snd = t := rfl

omit [NormedSpace ℝ W] in
theorem norm_dbl (x : Dbl W) : ‖x‖ = ‖x.fst‖ + |x.snd| := by
  rw [WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem dbl_ext {x y : Dbl W} (h : x.fst = y.fst) (h' : x.snd = y.snd) : x = y := by
  apply (WithLp.equiv 1 (W × ℝ)).injective
  exact Prod.ext h h'

omit [NormedSpace ℝ W] in
theorem continuous_pt : Continuous fun p : W × ℝ => pt p.1 p.2 := WithLp.prod_continuous_toLp 1 W ℝ

/-- `w ↦ (w, σ (1 - ‖w‖))`. -/
noncomputable def lift (σ : ℝ) (w : W) : Dbl W := pt w (σ * (1 - ‖w‖))

/-- The image of the unit ball by `lift σ`. -/
def graph (W : Type*) [NormedAddCommGroup W] (σ : ℝ) : Set (Dbl W) :=
  {x | ‖x.fst‖ ≤ 1 ∧ x.snd = σ * (1 - ‖x.fst‖)}

/-- The upper half ball for `s = 1`, the lower one for `s = -1`. -/
def half (W : Type*) [NormedAddCommGroup W] (s : ℝ) : Set (Dbl W) :=
  {x | ‖x.fst‖ + |x.snd| ≤ 1 ∧ 0 ≤ s * x.snd}

/-- `(w, t) ↦ (w, 2 t - s (1 - ‖w‖))`. -/
noncomputable def shear (s : ℝ) (x : Dbl W) : Dbl W :=
  pt x.fst (2 * x.snd - s * (1 - ‖x.fst‖))

theorem lift_isDist {κ : ℝ} (hW : IsPolyNorm κ W) {σ : ℝ} (hσ : |σ| ≤ 1) :
    IsDist κ (lift σ) (closedBall (0 : W) 1) (graph W σ) := by
  obtain ⟨hκ, ι, i, K, hn, hK, hp⟩ := hW
  refine ⟨by linarith, fun x _ y _ h => congrArg (fun z : Dbl W => z.fst) h, ?_, ι, i, K, hn, hK,
    fun i => ⟨(hp i).1, (hp i).2.1, ?_, ?_, ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_closedBall_zero_iff.1 hw, rfl⟩
    · rintro ⟨h, h'⟩
      exact ⟨x.fst, by simpa using h, dbl_ext rfl h'.symm⟩
  · intro x hx y hy a b ha hb hab
    refine dbl_ext rfl ?_
    have := (hp i).2.2 x hx y hy a b ha hb hab
    simp only [smul_eq_mul] at this
    change σ * (1 - ‖a • x + b • y‖) = a * (σ * (1 - ‖x‖)) + b * (σ * (1 - ‖y‖))
    rw [this]
    linear_combination -σ * hab
  · intro x _ y _
    rw [norm_dbl]
    change ‖x - y‖ + |σ * (1 - ‖x‖) - σ * (1 - ‖y‖)| ≤ _
    have e : σ * (1 - ‖x‖) - σ * (1 - ‖y‖) = σ * (‖y‖ - ‖x‖) := by ring
    have h1 : |σ * (‖y‖ - ‖x‖)| ≤ 1 * ‖x - y‖ := by
      rw [abs_mul]
      refine mul_le_mul hσ ?_ (abs_nonneg _) zero_le_one
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y
    rw [e]
    nlinarith [norm_nonneg (x - y)]
  · intro x _ y _
    rw [norm_dbl]
    change ‖x - y‖ ≤ κ * (‖x - y‖ + |σ * (1 - ‖x‖) - σ * (1 - ‖y‖)|)
    nlinarith [norm_nonneg (x - y), abs_nonneg (σ * (1 - ‖x‖) - σ * (1 - ‖y‖))]

theorem shear_isDist {κ : ℝ} (hW : IsPolyNorm κ W) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsDist κ (shear s) (half W s) (closedBall 0 1) := by
  obtain ⟨hκ, ι, i, K, hn, hK, hp⟩ := hW
  have hball : ∀ x : Dbl W, x ∈ closedBall (0 : Dbl W) 1 ↔ ‖x.fst‖ + |x.snd| ≤ 1 := fun x => by
    rw [mem_closedBall_zero_iff, norm_dbl]
  have hclosed : IsClosed (half W s) :=
    (isClosed_le (f := fun x : Dbl W => ‖x.fst‖ + |x.snd|) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun _ : Dbl W => (0 : ℝ)) continuous_const (by fun_prop))
  have hconv : Convex ℝ (half W s) := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    constructor
    · exact (hball _).1 (convex_closedBall _ _ ((hball x).2 hx) ((hball y).2 hy) ha hb hab)
    · change 0 ≤ s * (a * x.snd + b * y.snd)
      nlinarith [mul_nonneg ha hx', mul_nonneg hb hy']
  refine ⟨by linarith, ?_, ?_, ι, i, fun i => {x | x.fst ∈ K i ∧ x ∈ half W s}, hn, ?_, fun i =>
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x _ y _ h
    have h1 : (shear s x).fst = (shear s y).fst := by rw [h]
    change x.fst = y.fst at h1
    have h2 : (shear s x).snd = (shear s y).snd := by rw [h]
    change 2 * x.snd - s * (1 - ‖x.fst‖) = 2 * y.snd - s * (1 - ‖y.fst‖) at h2
    rw [h1] at h2
    exact dbl_ext h1 (by linarith)
  · ext x
    rw [hball]
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      change ‖y.fst‖ + |2 * y.snd - s * (1 - ‖y.fst‖)| ≤ 1
      have := abs_le.1 (by linarith : |y.snd| ≤ 1 - ‖y.fst‖)
      rcases hs with rfl | rfl
      · have : |2 * y.snd - 1 * (1 - ‖y.fst‖)| ≤ 1 - ‖y.fst‖ :=
          abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      · have : |2 * y.snd - -1 * (1 - ‖y.fst‖)| ≤ 1 - ‖y.fst‖ :=
          abs_le.2 ⟨by linarith, by linarith⟩
        linarith
    · intro hx
      have := abs_le.1 (by linarith : |x.snd| ≤ 1 - ‖x.fst‖)
      refine ⟨pt x.fst ((x.snd + s * (1 - ‖x.fst‖)) / 2), ⟨?_, ?_⟩, dbl_ext rfl ?_⟩
      · rw [pt_fst, pt_snd]
        have : |(x.snd + s * (1 - ‖x.fst‖)) / 2| ≤ 1 - ‖x.fst‖ := by
          rcases hs with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      · rw [pt_snd]
        rcases hs with rfl | rfl <;> linarith
      · change 2 * ((x.snd + s * (1 - ‖x.fst‖)) / 2) - s * (1 - ‖x.fst‖) = x.snd
        ring
  · ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
    have : x.fst ∈ closedBall (0 : W) 1 := by
      rw [mem_closedBall_zero_iff]; linarith [h.1, abs_nonneg x.snd]
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hK.symm ▸ this : x.fst ∈ ⋃ i, K i)
    exact ⟨j, hj, h⟩
  · refine (((hp i).1.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image
      continuous_pt).of_isClosed_subset ?_ ?_
    · exact ((hp i).1.isClosed.preimage (by fun_prop : Continuous fun x : Dbl W => x.fst)).inter
        hclosed
    · rintro x ⟨hx, hx', -⟩
      exact ⟨(x.fst, x.snd), ⟨hx, abs_le.1 (by linarith [norm_nonneg x.fst])⟩, rfl⟩
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb hab
    exact ⟨(hp i).2.1 hx hy ha hb hab, hconv hx' hy' ha hb hab⟩
  · rintro x ⟨hx, -⟩ y ⟨hy, -⟩ a b ha hb hab
    refine dbl_ext rfl ?_
    have := (hp i).2.2 _ hx _ hy a b ha hb hab
    simp only [smul_eq_mul] at this
    change 2 * (a * x.snd + b * y.snd) - s * (1 - ‖a • x.fst + b • y.fst‖) =
      a * (2 * x.snd - s * (1 - ‖x.fst‖)) + b * (2 * y.snd - s * (1 - ‖y.fst‖))
    rw [this]
    linear_combination s * hab
  all_goals
    rintro x - y -
    rw [norm_dbl, norm_dbl]
    simp only [shear, WithLp.sub_fst, WithLp.sub_snd, pt_fst, pt_snd]
    have h1 := abs_le.1 (abs_norm_sub_norm_le x.fst y.fst)
    have h2 := norm_nonneg (x.fst - y.fst)
  · have h3 : |2 * x.snd - s * (1 - ‖x.fst‖) - (2 * y.snd - s * (1 - ‖y.fst‖))| ≤
        2 * |x.snd - y.snd| + ‖x.fst - y.fst‖ := by
      have := abs_le.1 (le_refl |x.snd - y.snd|)
      rcases hs with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (x.snd - y.snd)]
  · set m := |2 * x.snd - s * (1 - ‖x.fst‖) - (2 * y.snd - s * (1 - ‖y.fst‖))| with hm
    have h3 : |x.snd - y.snd| ≤ (m + ‖x.fst - y.fst‖) / 2 := by
      have := abs_le.1 hm.ge
      rcases hs with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
    have : 0 ≤ m := abs_nonneg _
    nlinarith

omit [NormedSpace ℝ W] in
theorem shear_lift_self (s : ℝ) (w : W) : shear s (lift s w) = lift s w :=
  dbl_ext rfl (by change 2 * (s * (1 - ‖w‖)) - s * (1 - ‖w‖) = s * (1 - ‖w‖); ring)

omit [NormedSpace ℝ W] in
theorem shear_lift_zero (s : ℝ) (w : W) : shear s (lift 0 w) = lift (-s) w :=
  dbl_ext rfl (by change 2 * (0 * (1 - ‖w‖)) - s * (1 - ‖w‖) = -s * (1 - ‖w‖); ring)

omit [NormedSpace ℝ W] in
theorem lift_eq_of_norm {w : W} (hw : ‖w‖ = 1) (σ τ : ℝ) : lift σ w = lift τ w :=
  dbl_ext rfl (by change σ * (1 - ‖w‖) = τ * (1 - ‖w‖); rw [hw]; ring)

omit [NormedSpace ℝ W] in
theorem graph_union : graph W 1 ∪ graph W (-1) = sphere 0 1 := by
  ext x
  rw [mem_sphere_zero_iff_norm, norm_dbl]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> rw [h']
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  · intro h
    have h0 := abs_nonneg x.snd
    rcases le_total 0 x.snd with h1 | h1
    · rw [abs_of_nonneg h1] at h h0; exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos h1] at h h0; exact Or.inr ⟨by linarith, by linarith⟩

omit [NormedSpace ℝ W] in
theorem graph_inter : graph W 1 ∩ graph W (-1) = lift 1 '' sphere 0 1 := by
  ext x
  constructor
  · rintro ⟨⟨h, h'⟩, -, h''⟩
    exact ⟨x.fst, by rw [mem_sphere_zero_iff_norm]; linarith, dbl_ext rfl h'.symm⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨⟨hw.le, rfl⟩, hw.le, ?_⟩
    change 1 * (1 - ‖w‖) = -1 * (1 - ‖w‖); rw [hw]; ring

omit [NormedSpace ℝ W] in
theorem half_union : half W 1 ∪ half W (-1) = closedBall 0 1 := by
  ext x
  rw [mem_closedBall_zero_iff, norm_dbl]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    rcases le_total 0 x.snd with h1 | h1
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨h, by linarith⟩

omit [NormedSpace ℝ W] in
theorem half_inter : half W 1 ∩ half W (-1) = graph W 0 := by
  ext x
  constructor
  · rintro ⟨⟨h, h'⟩, -, h''⟩
    exact ⟨by linarith [abs_nonneg x.snd], by linarith⟩
  · rintro ⟨h, h'⟩
    rw [zero_mul] at h'
    constructor <;> exact ⟨by rw [h', abs_zero]; linarith, by rw [h']; linarith⟩

end DetCofPos.Alexander
