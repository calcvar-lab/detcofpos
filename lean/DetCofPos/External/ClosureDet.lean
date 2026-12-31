import DetCofPos.External.WeakDeterminant
import DetCofPos.External.ClosureTools

/-!
# The weak limit has positive determinant

`closure_det_pos`: let `Ω ⊆ ℝ³` be open, `p > 3`, `q > 0` and `u_j ⇀ φ` in `W^{1,p}(Ω;ℝ³)`. If
`det ∇u_j > 0` a.e. and `sup_j ∫ (det ∇u_j)^{-q} < ∞`, then `det ∇φ > 0` a.e.

Copied from the first part of `BoundedDistortion/Closure.lean` of the project
Bounded-distortion-lean (same authors). No cited result is used.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

theorem abs_entry_le (A : Mat 3 3) (ik : Fin 3 × Fin 3) : ‖entry ik A‖ ≤ ‖A‖ := by
  calc ‖A (Pi.single ik.2 1) ik.1‖ ≤ ‖A (Pi.single ik.2 1)‖ := norm_le_pi_norm _ _
    _ ≤ ‖A‖ * ‖(Pi.single ik.2 1 : Sp 3)‖ := A.le_opNorm _
    _ = ‖A‖ := by rw [Pi.norm_single]; simp

theorem gradM_apply {p : ℝ≥0∞} {Ω : Set (Sp 3)} (u : W1p 3 3 p Ω) (x : Sp 3) (i k : Fin 3) :
    gradM u x i k = entry (i, k) (u.grad x) := by
  simp [gradM, LinearMap.toMatrix'_apply, entry]

section

variable {p : ℝ} {Ω : Set (Sp 3)} {φ : W1p 3 3 (ENNReal.ofReal p) Ω}
  {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}

/-- The determinant belongs to `L^{p/3}`, with norm at most `6 ‖∇v‖_p³`. -/
theorem memLp_det (hp : 3 < p) (v : W1p 3 3 (ENNReal.ofReal p) Ω) :
    MemLp (fun x => (gradM v x).det) (ENNReal.ofReal (p / 3)) (volume.restrict Ω) ∧
      eLpNorm (fun x => (gradM v x).det) (ENNReal.ofReal (p / 3)) (volume.restrict Ω)
        ≤ 6 * eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω) ^ (3 : ℝ) := by
  have hm : AEStronglyMeasurable (fun x => (gradM v x).det) (volume.restrict Ω) := by
    have c : Continuous fun A : Mat 3 3 => det3 (row ((cP 0).comp A)) (row ((cP 1).comp A))
        (row ((cP 2).comp A)) := by unfold det3 row; fun_prop
    exact (c.comp_aestronglyMeasurable v.memLp_grad.1).congr
      (Eventually.of_forall fun x => (det_gradM_eq v x).symm)
  have hb : ∀ x, ‖(gradM v x).det‖ ≤ 6 * ‖v.grad x‖ ^ (3 : ℝ) := by
    intro x
    rw [det_gradM_eq]
    refine (abs_det3_le _ _ _).trans ?_
    have h := fun i => (norm_row_le ((cP i).comp (v.grad x))).trans (norm_cP_comp_le i _)
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    calc _ ≤ 6 * (‖v.grad x‖ * ‖v.grad x‖ * ‖v.grad x‖) := by gcongr
      _ = _ := by norm_cast; ring
  have hle : eLpNorm (fun x => (gradM v x).det) (ENNReal.ofReal (p / 3)) (volume.restrict Ω)
      ≤ 6 * eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω) ^ (3 : ℝ) := by
    have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume.restrict Ω) (c := 6)
      (f := fun x => (gradM v x).det) (g := fun x => ‖v.grad x‖ ^ (3 : ℝ))
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖v.grad x‖ ^ (3 : ℝ))]; exact hb x)
      (ENNReal.ofReal (p / 3))
    rw [eLpNorm_norm_rpow _ (by norm_num), ← ENNReal.ofReal_mul (by linarith),
      div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at h1
    simpa using h1
  exact ⟨⟨hm, hle.trans_lt (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) v.memLp_grad.2.ne))⟩, hle⟩

/-- **Weak continuity of the determinant.** -/
theorem tendsto_integral_mul_det (hp : 3 < p) (hΩ : IsOpen Ω)
    (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) {θ : Sp 3 → ℝ}
    (hθ : MemLp θ (ENNReal.ofReal (p / 3).conjExponent) volume) {K : Set (Sp 3)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (h0 : ∀ x ∉ K, θ x = 0) :
    Tendsto (fun j => ∫ x, θ x * (gradM (u j) x).det) atTop
      (𝓝 (∫ x, θ x * (gradM φ x).det)) := by
  obtain ⟨C, hC, -, hC2⟩ := hw.exists_bound (by linarith)
  exact tendsto_integral_mul_of_smooth
    (Real.HolderConjugate.conjExponent (by linarith : 1 < p / 3)) hΩ
    (fun j => (memLp_det hp (u j)).1) (memLp_det hp φ).1 (B := 6 * C ^ (3 : ℝ)) (by finiteness)
    (fun j => (memLp_det hp (u j)).2.trans (by gcongr; exact hC2 j))
    (fun ψ h1 h2 h3 => tendsto_integral_smooth_mul_det hp hΩ hw h1 h2 h3) hθ hK hKΩ h0

/-- Tests `1_E M` with `M` essentially bounded on `E`. -/
theorem memLp_indicator_of_bound {K E : Set (Sp 3)} (hK : IsCompact K) (hE : MeasurableSet E)
    (hEK : E ⊆ K) {M : Sp 3 → ℝ} (hM : AEStronglyMeasurable M (volume.restrict K)) {C : ℝ}
    (hC : ∀ᵐ x ∂volume.restrict K, ‖M x‖ ≤ C) (s : ℝ≥0∞) : MemLp (E.indicator M) s volume := by
  have hle : volume.restrict E ≤ volume.restrict K := Measure.restrict_mono hEK le_rfl
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hEK).trans_lt hK.measure_lt_top⟩
  exact (memLp_indicator_iff_restrict hE).2
    (MemLp.of_bound (hM.mono_measure hle) C (ae_mono hle hC))

theorem integral_indicator_mul {E : Set (Sp 3)} (hE : MeasurableSet E) (M f : Sp 3 → ℝ) :
    ∫ x, E.indicator M x * f x = ∫ x in E, M x * f x := by
  rw [← integral_indicator hE]
  congr 1; funext x
  by_cases hx : x ∈ E <;> simp [hx]

/-- Convergence of `∫_E M det ∇u_j`. -/
theorem tendsto_setIntegral_mul_det (hp : 3 < p) (hΩ : IsOpen Ω)
    (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) {K E : Set (Sp 3)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hE : MeasurableSet E) (hEK : E ⊆ K) {M : Sp 3 → ℝ}
    (hM : AEStronglyMeasurable M (volume.restrict K)) {C : ℝ}
    (hC : ∀ᵐ x ∂volume.restrict K, ‖M x‖ ≤ C) :
    Tendsto (fun j => ∫ x in E, M x * (gradM (u j) x).det) atTop
      (𝓝 (∫ x in E, M x * (gradM φ x).det)) := by
  have h := tendsto_integral_mul_det hp hΩ hw (memLp_indicator_of_bound hK hE hEK hM hC _) hK hKΩ
    fun x hx => indicator_of_notMem (fun h => hx (hEK h)) _
  simpa only [integral_indicator_mul hE] using h

theorem integrableOn_det (hp : 3 < p) (v : W1p 3 3 (ENNReal.ofReal p) Ω) {K : Set (Sp 3)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : IntegrableOn (fun x => (gradM v x).det) K := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact ((memLp_det hp v).1.mono_measure (Measure.restrict_mono hKΩ le_rfl)).integrable
    (by simpa using (by linarith : (1 : ℝ) ≤ p / 3))

/-- **The weak limit has positive determinant.** This is the first assertion of Lemma 3.2 of the
article formalized in Bounded-distortion-lean. -/
theorem closure_det_pos {q : ℝ} (hp : 3 < p) (hq : 0 < q) (hΩ : IsOpen Ω)
    (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ)
    (hpos : ∀ j, ∀ᵐ x ∂volume.restrict Ω, 0 < (gradM (u j) x).det)
    (hbd : ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ j, ∫⁻ x in Ω, ENNReal.ofReal ((gradM (u j) x).det ^ (-q)) ≤ C) :
    ∀ᵐ x ∂volume.restrict Ω, 0 < (gradM φ x).det := by
  obtain ⟨C, hC, hbd⟩ := hbd
  refine ae_pos_of_weak hq hΩ (fun j K hK hKΩ => integrableOn_det hp (u j) hK hKΩ)
    (memLp_det hp φ).1.1 hpos hC.ne hbd fun K hK hKΩ E hE hEK => ?_
  simpa using tendsto_setIntegral_mul_det hp hΩ hw hK hKΩ hE hEK (M := fun _ => 1)
    aestronglyMeasurable_const (C := 1) (by simp)

end

end DetCofPos
