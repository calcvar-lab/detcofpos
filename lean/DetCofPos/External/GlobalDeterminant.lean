import DetCofPos.External.NullLagrangian
import DetCofPos.Common.WeakCalculus

/-!
# Convergence of determinants on `ℝ³` (tools for `closure_det_pos`)

`tendsto_integral_smul_det3`: if the functions have their supports in a fixed compact set, are
bounded in `W^{1,3}(ℝ³)` and converge in `L³`, then the determinants of the gradients converge
in the sense of distributions.

The proof differs from the one of the paper: neither induction on the order of the minors nor
Morrey's inequality is used. The three rows are replaced one after the other; each difference
is integrated by parts (`integral_det3_eq_zero`) and controlled by the convergence in `L³`.

Copied from `BoundedDistortion/GlobalDeterminant.lean` of the project Bounded-distortion-lean
(same authors), up to the namespace.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

theorem isW3_sub {S : Set (Sp 3)} (hS : IsClosed S) {a b : Sp 3 → Tgt 1} {A B : Sp 3 → Mat 1 3}
    (ha : IsW3 S a A) (hb : IsW3 S b B) :
    IsW3 S (fun y => a y - b y) (fun y => A y - B y) where
  memLp := ha.memLp.sub hb.memLp
  memLp_grad := ha.memLp_grad.sub hb.memLp_grad
  weak := HasWeakGrad.sub (p := 3) (by norm_num) (by simpa using ha.memLp)
    (by simpa using ha.memLp_grad) (by simpa using hb.memLp) (by simpa using hb.memLp_grad)
    ha.weak hb.weak
  supp := by
    refine closure_minimal (fun y hy => ?_) hS
    by_contra h
    exact hy (by simp [image_eq_zero_of_notMem_tsupport fun k => h (ha.supp k),
      image_eq_zero_of_notMem_tsupport fun k => h (hb.supp k)])

theorem aestronglyMeasurable_smulRight {μ : Measure (Sp 3)} {G : Sp 3 → Sp 3 →L[ℝ] ℝ}
    (hG : Continuous G) {a : Sp 3 → Tgt 1} (ha : AEStronglyMeasurable a μ) :
    AEStronglyMeasurable (fun y => (G y).smulRight (a y)) μ :=
  ((ContinuousLinearMap.smulRightL ℝ (Sp 3) (Tgt 1)).continuous₂).comp_aestronglyMeasurable
    (hG.aestronglyMeasurable.prodMk ha)

/-- Multiplication by a smooth function with compact support. -/
theorem isW3_smul {S : Set (Sp 3)} {a : Sp 3 → Tgt 1} {A : Sp 3 → Mat 1 3}
    (ha : IsW3 S a A) {ψ : Sp 3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    MemLp (fun y => (fderiv ℝ ψ y).smulRight (a y)) 3 volume ∧
    IsW3 S (fun y => ψ y • a y) (fun y => ψ y • A y + (fderiv ℝ ψ y).smulRight (a y)) := by
  have hdc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hc
  obtain ⟨D, hD⟩ := hdc.bounded_above_of_compact_support (hc.fderiv ℝ)
  have m1 : MemLp (fun y => ψ y • a y) 3 volume :=
    ha.memLp.of_le_mul (c := C) (hψ.continuous.aestronglyMeasurable.smul ha.memLp.1)
      (Eventually.of_forall fun y => by rw [norm_smul]; gcongr; exact hC y)
  have m2 : MemLp (fun y => ψ y • A y) 3 volume :=
    ha.memLp_grad.of_le_mul (c := C) (hψ.continuous.aestronglyMeasurable.smul ha.memLp_grad.1)
      (Eventually.of_forall fun y => by rw [norm_smul]; gcongr; exact hC y)
  have m3 : MemLp (fun y => (fderiv ℝ ψ y).smulRight (a y)) 3 volume := by
    refine ha.memLp.of_le_mul (c := D) ?_ (Eventually.of_forall fun y => ?_)
    · exact aestronglyMeasurable_smulRight hdc ha.memLp.1
    · rw [ContinuousLinearMap.norm_smulRight_apply]; gcongr; exact hD y
  have w1 : MemLp a 3 (volume.restrict univ) := by rw [Measure.restrict_univ]; exact ha.memLp
  have w2 : MemLp A 3 (volume.restrict univ) := by rw [Measure.restrict_univ]; exact ha.memLp_grad
  have h4 := HasWeakGrad.smul_cutoff (p := 3) (by norm_num) w1 w2 ha.weak hψ (subset_univ _)
  have h5 : tsupport (fun y => ψ y • a y) ⊆ S := (tsupport_smul_subset_right ψ a).trans ha.supp
  have h6 : MemLp (fun y => ψ y • A y + (fderiv ℝ ψ y).smulRight (a y)) 3 volume := m2.add m3
  exact ⟨m3, { memLp := m1, memLp_grad := h6, weak := h4, supp := h5 }⟩

/-- One row tends to zero in `L³` before differentiation. -/
theorem tendsto_piece {S : Set (Sp 3)} (hS : IsCompact S) {w b c : ℕ → Sp 3 → Tgt 1}
    {W B C : ℕ → Sp 3 → Mat 1 3} (hw : ∀ j, IsW3 S (w j) (W j)) (hb : ∀ j, IsW3 S (b j) (B j))
    (hc : ∀ j, IsW3 S (c j) (C j)) {D : ℝ≥0∞} (hD : D ≠ ⊤) (hB : ∀ j, eLpNorm (B j) 3 volume ≤ D)
    (hC : ∀ j, eLpNorm (C j) 3 volume ≤ D)
    (h0 : Tendsto (fun j => eLpNorm (w j) 3 volume) atTop (𝓝 0)) {ψ : Sp 3 → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun j => ∫ x, ψ x * det3 (row (W j x)) (row (B j x)) (row (C j x))) atTop (𝓝 0) := by
  have hdc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hdc.bounded_above_of_compact_support (hψc.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have rn : ∀ {G : Sp 3 → Mat 1 3}, eLpNorm (fun x => row (G x)) 3 volume ≤ eLpNorm G 3 volume :=
    eLpNorm_mono fun x => norm_row_le _
  have key : ∀ j, ‖∫ x, ψ x * det3 (row (W j x)) (row (B j x)) (row (C j x))‖ₑ
      ≤ 6 * (ENNReal.ofReal M * eLpNorm (w j) 3 volume * D * D) := by
    intro j
    obtain ⟨m3, hz⟩ := isW3_smul (hw j) hψ hψc
    have h1 := integral_det3_eq_zero hS hz (hb j) (hc j)
    have i2 := integrable_det3 (memLp_row m3) (memLp_row (hb j).memLp_grad)
      (memLp_row (hc j).memLp_grad)
    have i12 := integrable_det3 (memLp_row hz.memLp_grad) (memLp_row (hb j).memLp_grad)
      (memLp_row (hc j).memLp_grad)
    have h2 : ∫ x, ψ x * det3 (row (W j x)) (row (B j x)) (row (C j x))
        = -∫ x, det3 (row ((fderiv ℝ ψ x).smulRight (w j x))) (row (B j x)) (row (C j x)) := by
      rw [← zero_sub, ← h1, ← integral_sub i12 i2]
      congr 1; funext x
      simp only [det3, row, add_apply, FunLike.coe_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [h2, enorm_neg]
    refine (enorm_integral_det3_le (memLp_row m3) (memLp_row (hb j).memLp_grad)
      (memLp_row (hc j).memLp_grad)).trans ?_
    have h3 : eLpNorm (fun x => row ((fderiv ℝ ψ x).smulRight (w j x))) 3 volume
        ≤ ENNReal.ofReal M * eLpNorm (w j) 3 volume := by
      refine rn.trans (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun y => ?_) 3)
      rw [ContinuousLinearMap.norm_smulRight_apply]; gcongr; exact hM y
    exact mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' h3 (rn.trans (hB j))) (rn.trans (hC j)))
  have hlim : Tendsto (fun j => 6 * (ENNReal.ofReal M * eLpNorm (w j) 3 volume * D * D)) atTop
      (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := 6 * ENNReal.ofReal M * D * D) h0
      (Or.inr (by finiteness))
    rw [mul_zero] at h1
    exact h1.congr fun j => by ring
  rw [tendsto_iff_edist_tendsto_0]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun j => by simpa [edist_eq_enorm_sub] using key j

/-- Convergence of the determinants tested with a smooth function. -/
theorem tendsto_integral_smul_det3 {S : Set (Sp 3)} (hS : IsCompact S)
    {a : ℕ → Fin 3 → Sp 3 → Tgt 1} {A : ℕ → Fin 3 → Sp 3 → Mat 1 3} {a' : Fin 3 → Sp 3 → Tgt 1}
    {A' : Fin 3 → Sp 3 → Mat 1 3} (ha : ∀ j i, IsW3 S (a j i) (A j i))
    (ha' : ∀ i, IsW3 S (a' i) (A' i)) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hA : ∀ j i, eLpNorm (A j i) 3 volume ≤ D) (hA' : ∀ i, eLpNorm (A' i) 3 volume ≤ D)
    (h0 : ∀ i, Tendsto (fun j => eLpNorm (fun x => a j i x - a' i x) 3 volume) atTop (𝓝 0))
    {ψ : Sp 3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun j => ∫ x, ψ x * det3 (row (A j 0 x)) (row (A j 1 x)) (row (A j 2 x))) atTop
      (𝓝 (∫ x, ψ x * det3 (row (A' 0 x)) (row (A' 1 x)) (row (A' 2 x)))) := by
  have hd := fun j i => isW3_sub hS.isClosed (ha j i) (ha' i)
  have p0 := tendsto_piece hS (fun j => hd j 0) (fun j => ha j 1) (fun j => ha j 2) hD
    (fun j => hA j 1) (fun j => hA j 2) (h0 0) hψ hψc
  have p1 := tendsto_piece hS (fun j => hd j 1) (fun _ => ha' 0) (fun j => ha j 2) hD
    (fun _ => hA' 0) (fun j => hA j 2) (h0 1) hψ hψc
  have p2 := tendsto_piece hS (fun j => hd j 2) (fun _ => ha' 0) (fun _ => ha' 1) hD
    (fun _ => hA' 0) (fun _ => hA' 1) (h0 2) hψ hψc
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have ii : ∀ {F G H : Sp 3 → Mat 1 3}, MemLp F 3 volume → MemLp G 3 volume → MemLp H 3 volume →
      Integrable fun x => ψ x * det3 (row (F x)) (row (G x)) (row (H x)) := fun hF hG hH =>
    (integrable_det3 (memLp_row hF) (memLp_row hG) (memLp_row hH)).bdd_mul (c := C)
      hψ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have h := ((p0.sub p1).add p2).add_const
    (∫ x, ψ x * det3 (row (A' 0 x)) (row (A' 1 x)) (row (A' 2 x)))
  simp only [sub_zero, add_zero, zero_add] at h
  refine h.congr fun j => ?_
  have i0 := ii (hd j 0).memLp_grad (ha j 1).memLp_grad (ha j 2).memLp_grad
  have i1 := ii (hd j 1).memLp_grad (ha' 0).memLp_grad (ha j 2).memLp_grad
  have i2 := ii (hd j 2).memLp_grad (ha' 0).memLp_grad (ha' 1).memLp_grad
  have i3 := ii (ha' 0).memLp_grad (ha' 1).memLp_grad (ha' 2).memLp_grad
  have e1 := integral_sub i0 i1
  have e2 := integral_add (i0.sub i1) i2
  have e3 := integral_add ((i0.sub i1).add i2) i3
  simp only [Pi.sub_apply, Pi.add_apply] at e1 e2 e3
  rw [← e1, ← e2, ← e3]
  congr 1; funext x
  simp only [row_sub, det3, Pi.sub_apply]; ring

end DetCofPos
