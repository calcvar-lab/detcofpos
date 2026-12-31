import DetCofPos.Poincare
import DetCofPos.Density

/-!
# Rescaling of a Sobolev map on a small cube

Let `B` be the cube of center `x₀` and side `2ρ`, that is, the ball of radius `ρ` for the sup norm.
`blowUp u x₀ ρ L a` is the map `y ↦ c + (2ρ)⁻¹ L (u (x₀ + 2ρ (y - c)) - a)` on the unit cube `Q` of
center `c`.

* `energyAt_blowUp`: for `L = F⁻¹`, `∫_Q W (F ∇v) = |B|⁻¹ ∫_B W (∇u)`.
* `eLpNorm_blowUp_sub_le`: bound of `‖v - id‖_{Lᵖ(Q)}` by `‖u - F(· - x₀) - a‖_{Lᵖ(B)}`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- The center of the unit cube. -/
noncomputable def cQ : Sp 3 := fun _ => 1 / 2

theorem unitQ_eq_ball : unitQ = ball cQ (1 / 2) := by
  rw [ball_pi _ (by norm_num), unitQ]
  congr 1; funext i
  rw [Real.ball_eq_Ioo, cQ]; norm_num

/-- The map `y ↦ x₀ + s (y - c)`. -/
noncomputable def scale (x₀ : Sp 3) (s : ℝ) (y : Sp 3) : Sp 3 := s • y + (x₀ - s • cQ)

theorem scale_eq (x₀ : Sp 3) (s : ℝ) (y : Sp 3) : scale x₀ s y = x₀ + s • (y - cQ) := by
  rw [scale, smul_sub]; abel

/-- The same map as a homeomorphism. -/
noncomputable def scaleH (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) : Sp 3 ≃ₜ Sp 3 :=
  (Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addRight (x₀ - s • cQ))

theorem scaleH_apply (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) (y : Sp 3) : scaleH x₀ hs y = scale x₀ s y :=
  rfl

theorem scaleH_symm_apply (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) (x : Sp 3) :
    (scaleH x₀ hs).symm x = s⁻¹ • (x - (x₀ - s • cQ)) := by
  rw [Homeomorph.symm_apply_eq, scaleH_apply, scale, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
    sub_add_cancel]

theorem preimage_scale (x₀ : Sp 3) {ρ : ℝ} (hρ : 0 < ρ) :
    scale x₀ (2 * ρ) ⁻¹' ball x₀ ρ = unitQ := by
  ext y
  rw [unitQ_eq_ball, mem_preimage, mem_ball_iff_norm, mem_ball_iff_norm, scale_eq,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem map_scale (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) :
    Measure.map (scale x₀ s) volume = ENNReal.ofReal (s ^ 3)⁻¹ • volume := by
  have hm : Measurable (scale x₀ s) := (scaleH x₀ hs).continuous.measurable
  ext A hA
  rw [Measure.map_apply hm hA, Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one (hm hA)]
  exact lintegral_comp_affine (N := 3) (A.indicator 1) hs _

theorem map_scale_restrict (x₀ : Sp 3) {ρ : ℝ} (hρ : 0 < ρ) :
    Measure.map (scale x₀ (2 * ρ)) (volume.restrict unitQ)
      = ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ • volume.restrict (ball x₀ ρ) := by
  have hs : 0 < 2 * ρ := by positivity
  have hm : Measurable (scale x₀ (2 * ρ)) := (scaleH x₀ hs).continuous.measurable
  rw [← preimage_scale x₀ hρ, ← Measure.restrict_map hm isOpen_ball.measurableSet, map_scale x₀ hs,
    Measure.restrict_smul]

theorem lintegral_comp_scale (x₀ : Sp 3) {ρ : ℝ} (hρ : 0 < ρ) (f : Sp 3 → ℝ≥0∞) :
    ∫⁻ y in unitQ, f (scale x₀ (2 * ρ) y)
      = ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ * ∫⁻ x in ball x₀ ρ, f x := by
  have hs : 0 < 2 * ρ := by positivity
  have h := (scaleH x₀ hs).measurableEmbedding.lintegral_map (μ := volume.restrict unitQ) f
  rw [show Measure.map (scaleH x₀ hs) (volume.restrict unitQ)
    = ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ • volume.restrict (ball x₀ ρ) from map_scale_restrict x₀ hρ,
    lintegral_smul_measure, smul_eq_mul] at h
  exact h.symm

theorem eLpNorm_comp_scale {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞} (hr : r ≠ ⊤) (x₀ : Sp 3)
    {ρ : ℝ} (hρ : 0 < ρ) (f : Sp 3 → E) :
    eLpNorm (fun y => f (scale x₀ (2 * ρ) y)) r (volume.restrict unitQ)
      = ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ ^ (1 / r).toReal
        * eLpNorm f r (volume.restrict (ball x₀ ρ)) := by
  have hs : 0 < 2 * ρ := by positivity
  have h := (scaleH x₀ hs).measurableEmbedding.eLpNorm_map_measure (μ := volume.restrict unitQ)
    (p := r) (g := f)
  rw [show Measure.map (scaleH x₀ hs) (volume.restrict unitQ)
    = ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ • volume.restrict (ball x₀ ρ) from map_scale_restrict x₀ hρ,
    eLpNorm_smul_measure_of_ne_top hr, smul_eq_mul] at h
  exact h.symm

theorem memLp_comp_scale {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞} (x₀ : Sp 3)
    {ρ : ℝ} (hρ : 0 < ρ) {f : Sp 3 → E} (hf : MemLp f r (volume.restrict (ball x₀ ρ))) :
    MemLp (fun y => f (scale x₀ (2 * ρ) y)) r (volume.restrict unitQ) := by
  have hs : 0 < 2 * ρ := by positivity
  refine ((scaleH x₀ hs).measurableEmbedding.memLp_map_measure_iff (g := f)).1 ?_
  rw [show Measure.map (scaleH x₀ hs) (volume.restrict unitQ)
    = ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ • volume.restrict (ball x₀ ρ) from map_scale_restrict x₀ hρ]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem integral_comp_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ : Sp 3) {s : ℝ}
    (hs : 0 < s) (f : Sp 3 → E) : ∫ y, f (scale x₀ s y) = (s ^ 3)⁻¹ • ∫ x, f x := by
  have h := (scaleH x₀ hs).measurableEmbedding.integral_map (μ := (volume : Measure (Sp 3))) f
  rw [show Measure.map (scaleH x₀ hs) volume = ENNReal.ofReal (s ^ 3)⁻¹ • volume from
    map_scale x₀ hs, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  exact h.symm

/-- Weak gradient of `u ∘ σ`, where `σ (y) = x₀ + s (y - c)`. -/
theorem HasWeakGrad.comp_scale {Ω : Set (Sp 3)} {u : Sp 3 → Tgt 3} {g : Sp 3 → Mat 3 3}
    (hw : HasWeakGrad Ω u g) (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) :
    HasWeakGrad (scale x₀ s ⁻¹' Ω) (fun y => u (scale x₀ s y)) fun y => s • g (scale x₀ s y) := by
  intro ψ hψ hψc hψs v
  set e := scaleH x₀ hs with he
  set ψ' : Sp 3 → ℝ := fun x => ψ (e.symm x) with hψ'
  have hψe : ∀ y, ψ y = ψ' (scale x₀ s y) := fun y => by
    rw [hψ', ← scaleH_apply x₀ hs]; simp [he]
  have hform : ψ' = fun x => ψ (s⁻¹ • (x - (x₀ - s • cQ))) := by
    funext x; rw [hψ', he]; simp only [scaleH_symm_apply]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) ψ' := by
    rw [hform]; exact hψ.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have h2 : HasCompactSupport ψ' := hψc.comp_homeomorph e.symm
  have h3 : tsupport ψ' ⊆ Ω := by
    have h4 : tsupport ψ' = e.symm ⁻¹' tsupport ψ := tsupport_comp_eq_preimage ψ e.symm
    rw [h4]
    intro x hx
    have h5 := hψs hx
    rw [mem_preimage, ← scaleH_apply x₀ hs, ← he, Homeomorph.apply_symm_apply] at h5
    exact h5
  have hd : ∀ y, fderiv ℝ ψ y v = s * fderiv ℝ ψ' (scale x₀ s y) v := by
    intro y
    have hσ : HasFDerivAt (scale x₀ s) (s • ContinuousLinearMap.id ℝ (Sp 3)) y :=
      ((hasFDerivAt_id y).const_smul s).add_const _
    have h6 := ((h1.differentiable (by simp)) (scale x₀ s y)).hasFDerivAt.comp y hσ
    have h7 : ψ = ψ' ∘ scale x₀ s := funext hψe
    conv_lhs => rw [h7]
    rw [h6.fderiv]
    simp
  have h := hw ψ' h1 h2 h3 v
  have c1 := integral_comp_scale x₀ hs fun x => fderiv ℝ ψ' x v • u x
  have c2 := integral_comp_scale x₀ hs fun x => ψ' x • g x v
  calc ∫ y, fderiv ℝ ψ y v • u (scale x₀ s y)
      = ∫ y, s • (fderiv ℝ ψ' (scale x₀ s y) v • u (scale x₀ s y)) := by
        congr 1; funext y; rw [hd, smul_smul]
    _ = s • (s ^ 3)⁻¹ • ∫ x, fderiv ℝ ψ' x v • u x := by rw [integral_smul, c1]
    _ = -(s • (s ^ 3)⁻¹ • ∫ x, ψ' x • g x v) := by rw [h, smul_neg, smul_neg]
    _ = -∫ y, s • (ψ' (scale x₀ s y) • g (scale x₀ s y) v) := by rw [integral_smul, c2]
    _ = _ := by
        congr 2; funext y
        rw [hψe, smul_comm]; rfl

/-- The linear map of a matrix. -/
noncomputable def toL (A : M3) : Tgt 3 →L[ℝ] Tgt 3 :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

theorem toL_toMatrix' (A : Mat 3 3) : toL (LinearMap.toMatrix' (A : Sp 3 →ₗ[ℝ] Tgt 3)) = A := by
  ext v : 1
  simp [toL]

theorem toL_inv_apply {F : M3} (hF : F.det ≠ 0) (v : Sp 3) : toL F⁻¹ (toL F v) = v := by
  simp [toL, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hF.isUnit]

variable {p : ℝ} {Ω : Set (Sp 3)}

/-- The rescaled map on the unit cube. -/
noncomputable def blowUp (hp : 1 < p) (u : W1p 3 3 (ENNReal.ofReal p) Ω) {x₀ : Sp 3} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : ball x₀ ρ ⊆ Ω) (L : Tgt 3 →L[ℝ] Tgt 3) (a : Tgt 3) :
    W1p 3 3 (ENNReal.ofReal p) unitQ where
  toFun := fun y => ((2 * ρ)⁻¹ • L) (u.toFun (scale x₀ (2 * ρ) y)) - (((2 * ρ)⁻¹ • L) a - cQ)
  grad := fun y => ((2 * ρ)⁻¹ • L).comp ((2 * ρ) • u.grad (scale x₀ (2 * ρ) y))
    - fderiv ℝ (fun _ : Sp 3 => ((2 * ρ)⁻¹ • L) a - cQ) y
  memLp := (((2 * ρ)⁻¹ • L).comp_memLp' (memLp_comp_scale x₀ hρ
    (u.memLp.mono_measure (Measure.restrict_mono hB le_rfl)))).sub (memLp_const _)
  memLp_grad := by
    simp only [fderiv_fun_const, Pi.zero_apply, sub_zero]
    exact ((ContinuousLinearMap.compL ℝ (Sp 3) (Tgt 3) (Tgt 3)) ((2 * ρ)⁻¹ • L)).comp_memLp'
      ((memLp_comp_scale x₀ hρ (u.memLp_grad.mono_measure
        (Measure.restrict_mono hB le_rfl))).const_smul (2 * ρ))
  weak := by
    have hp1 : 1 ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
    have m1 := memLp_comp_scale x₀ hρ (u.memLp.mono_measure (Measure.restrict_mono hB le_rfl))
    have m2 := (memLp_comp_scale x₀ hρ (u.memLp_grad.mono_measure
      (Measure.restrict_mono hB le_rfl))).const_smul (2 * ρ)
    have h1 : HasWeakGrad unitQ (fun y => u.toFun (scale x₀ (2 * ρ) y))
        fun y => (2 * ρ) • u.grad (scale x₀ (2 * ρ) y) := by
      intro ψ h1 h2 h3
      refine HasWeakGrad.comp_scale u.weak x₀ (by positivity : (0 : ℝ) < 2 * ρ) ψ h1 h2
        (h3.trans ?_)
      rw [← preimage_scale x₀ hρ]
      exact preimage_mono hB
    have h0 : fderiv ℝ (fun _ : Sp 3 => ((2 * ρ)⁻¹ • L) a - cQ) = fun _ => 0 := by
      funext y; simp
    have m3 : MemLp (fderiv ℝ (fun _ : Sp 3 => ((2 * ρ)⁻¹ • L) a - cQ)) (ENNReal.ofReal p)
        (volume.restrict unitQ) := by
      rw [h0]
      exact memLp_const (μ := volume.restrict unitQ) (p := ENNReal.ofReal p) (0 : Mat 3 3)
    exact HasWeakGrad.sub hp1 (((2 * ρ)⁻¹ • L).comp_memLp' m1)
      (((ContinuousLinearMap.compL ℝ (Sp 3) (Tgt 3) (Tgt 3)) ((2 * ρ)⁻¹ • L)).comp_memLp' m2)
      (memLp_const _) m3 (HasWeakGrad.comp_left hp1 m1 m2 h1 _)
      (hasWeakGrad_of_contDiff contDiff_const unitQ)

theorem blowUp_grad (hp : 1 < p) (u : W1p 3 3 (ENNReal.ofReal p) Ω) {x₀ : Sp 3} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : ball x₀ ρ ⊆ Ω) (L : Tgt 3 →L[ℝ] Tgt 3) (a : Tgt 3) (y : Sp 3) :
    (blowUp hp u hρ hB L a).grad y = L.comp (u.grad (scale x₀ (2 * ρ) y)) := by
  have hs : (2 * ρ) ≠ 0 := by positivity
  simp only [blowUp, fderiv_fun_const, Pi.zero_apply, sub_zero]
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- The energy of the rescaled map. -/
theorem energyAt_blowUp (hp : 1 < p) (u : W1p 3 3 (ENNReal.ofReal p) Ω) {x₀ : Sp 3} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : ball x₀ ρ ⊆ Ω) (W : M3 → ℝ≥0∞) {F : M3} (hF : F.det ≠ 0) (a : Tgt 3) :
    energyAt W F (blowUp hp u hρ hB (toL F⁻¹) a)
      = ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ * ∫⁻ x in ball x₀ ρ, W (gradM u x) := by
  rw [energyAt, ← lintegral_comp_scale x₀ hρ fun x => W (gradM u x)]
  refine lintegral_congr fun y => ?_
  congr 1
  have h1 : gradM (blowUp hp u hρ hB (toL F⁻¹) a) y
      = F⁻¹ * gradM u (scale x₀ (2 * ρ) y) := by
    rw [gradM, blowUp_grad]
    change LinearMap.toMatrix' ((Matrix.toLin' F⁻¹) ∘ₗ
      (u.grad (scale x₀ (2 * ρ) y) : Sp 3 →ₗ[ℝ] Tgt 3)) = _
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']; rfl
  rw [h1, Matrix.mul_nonsing_inv_cancel_left _ _ hF.isUnit]

/-- The distance of the rescaled map to the identity. -/
theorem eLpNorm_blowUp_sub_le (hp : 1 < p) (u : W1p 3 3 (ENNReal.ofReal p) Ω) {x₀ : Sp 3} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : ball x₀ ρ ⊆ Ω) {F : M3} (hF : F.det ≠ 0) (a : Tgt 3) :
    eLpNorm (fun y => (blowUp hp u hρ hB (toL F⁻¹) a).toFun y - y) (ENNReal.ofReal p)
        (volume.restrict unitQ)
      ≤ ENNReal.ofReal ((2 * ρ)⁻¹ * ‖toL F⁻¹‖) *
        (ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ ^ (1 / ENNReal.ofReal p).toReal *
          eLpNorm (fun x => u.toFun x - toL F (x - x₀) - a) (ENNReal.ofReal p)
            (volume.restrict (ball x₀ ρ))) := by
  have hs : (0 : ℝ) < 2 * ρ := by positivity
  rw [← eLpNorm_comp_scale ENNReal.ofReal_ne_top x₀ hρ fun x => u.toFun x - toL F (x - x₀) - a]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun y => ?_) _
  have e : (blowUp hp u hρ hB (toL F⁻¹) a).toFun y - y = (2 * ρ)⁻¹ • toL F⁻¹
      (u.toFun (scale x₀ (2 * ρ) y) - toL F (scale x₀ (2 * ρ) y - x₀) - a) := by
    have h1 : toL F⁻¹ (toL F (scale x₀ (2 * ρ) y - x₀)) = (2 * ρ) • (y - cQ) := by
      rw [toL_inv_apply hF, scale_eq, add_sub_cancel_left]
    rw [map_sub, map_sub, h1, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    simp only [blowUp, smul_apply]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), mul_assoc]
  gcongr
  exact ContinuousLinearMap.le_opNorm _ _

end DetCofPos
