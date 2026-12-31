import DetCofPos.Common.Sobolev

/-!
# Weak gradients and weak convergence (tools for `closure_det_pos`)

* `HasWeakGrad.smul_cutoff`: product rule with a smooth function whose support is contained in `Ω`
  (adapted from `Homogenization/Cutoff.lean`, see `NOTICE`; `Ω` need not be bounded here);
* `HasWeakGrad.comp_left`, `HasWeakGrad.sub`: linear operations;
* `exists_eLpNorm_le_of_weak`: weakly convergent sequences of scalar functions are bounded in `Lᵖ`
  (Banach–Steinhaus);
* `exists_cutoff`: cut-off functions.

Copied from `BoundedDistortion/Common/WeakCalculus.lean` of the project Bounded-distortion-lean
(same authors), up to the namespace.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

variable {N m : ℕ} {Ω : Set (Sp N)}

theorem integrable_smul_of_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {η : Sp N → ℝ} (hη : Continuous η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ Ω) {f : Sp N → E} (hf : MemLp f p (volume.restrict Ω)) :
    Integrable (fun y => η y • f y) := by
  have hfin : IsFiniteMeasure (volume.restrict (tsupport η)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  have h1 : IntegrableOn f (tsupport η) :=
    (hf.mono_measure (Measure.restrict_mono hs le_rfl)).integrable hp
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport η) ?_).1
    (h1.continuousOn_smul hη.continuousOn hc)
  intro y hy
  by_contra h
  exact hy (by simp [image_eq_zero_of_notMem_tsupport h])

theorem contDiff_fderiv_apply {φ : Sp N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : Sp N) :
    ContDiff ℝ (⊤ : ℕ∞) fun y => fderiv ℝ φ y v :=
  (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem tsupport_fderiv_apply_subset {φ : Sp N → ℝ} (v : Sp N) :
    tsupport (fun y => fderiv ℝ φ y v) ⊆ tsupport φ := by
  refine (closure_mono fun y hy => ?_).trans (tsupport_fderiv_subset ℝ (f := φ))
  intro h
  exact hy (by simp [h])

/-- Product rule with a smooth function whose support is contained in `Ω`. -/
theorem HasWeakGrad.smul_cutoff {p : ℝ≥0∞} (hp : 1 ≤ p) {w : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hw : MemLp w p (volume.restrict Ω)) (hg : MemLp g p (volume.restrict Ω))
    (hwg : HasWeakGrad Ω w g) {φ : Sp N → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : tsupport φ ⊆ Ω) :
    HasWeakGrad univ (fun y => φ y • w y)
      (fun y => φ y • g y + (fderiv ℝ φ y).smulRight (w y)) := by
  intro ψ hψ hcs _ v
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set χ : Sp N → ℝ := fun y => ψ y * φ y with hχ_def
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := hψ.mul hφ
  have hχc : HasCompactSupport χ := hcs.mul_right
  have hχs : tsupport χ ⊆ Ω := (tsupport_mul_subset_right).trans hφs
  set dφ : Sp N → ℝ := fun y => fderiv ℝ φ y v with hdφ_def
  have hdφ : ContDiff ℝ (⊤ : ℕ∞) dφ := contDiff_fderiv_apply hφ v
  set ξ : Sp N → ℝ := fun y => ψ y * dφ y with hξ_def
  have hξ : ContDiff ℝ (⊤ : ℕ∞) ξ := hψ.mul hdφ
  have hξc : HasCompactSupport ξ := hcs.mul_right
  have hξs : tsupport ξ ⊆ Ω :=
    (tsupport_mul_subset_right).trans ((tsupport_fderiv_apply_subset v).trans hφs)
  have hderiv : ∀ y, fderiv ℝ χ y v = ψ y * dφ y + φ y * fderiv ℝ ψ y v := by
    intro y
    have h := fderiv_mul (hψd y) (hφd y)
    change fderiv ℝ (ψ * φ) y v = _
    rw [h]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hdφ_def]
  have hgv : MemLp (fun y => g y v) p (volume.restrict Ω) :=
    hg.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v)
  have hi1 := integrable_smul_of_tsupport hp (contDiff_fderiv_apply hχ v).continuous
    (hχc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset v))
    ((tsupport_fderiv_apply_subset v).trans hχs) hw
  have hi2 := integrable_smul_of_tsupport hp hξ.continuous hξc hξs hw
  have hi3 := integrable_smul_of_tsupport hp hχ.continuous hχc hχs hgv
  change ∫ y, fderiv ℝ ψ y v • (φ y • w y) =
    -∫ y, ψ y • (φ y • g y + (fderiv ℝ φ y).smulRight (w y)) v
  have hL : (fun y => fderiv ℝ ψ y v • (φ y • w y)) =
      fun y => fderiv ℝ χ y v • w y - ξ y • w y := by
    funext y
    rw [hderiv y]
    simp only [hξ_def]
    module
  have hR : (fun y => ψ y • (φ y • g y + (fderiv ℝ φ y).smulRight (w y)) v) =
      fun y => χ y • g y v + ξ y • w y := by
    funext y
    simp only [hχ_def, hξ_def, hdφ_def, add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply]
    module
  rw [hL, hR, integral_sub hi1 hi2, integral_add hi3 hi2, hwg χ hχ hχc hχs v]
  abel

/-- Composition with a linear map on the left. -/
theorem HasWeakGrad.comp_left {m' : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {w : Sp N → Tgt m}
    {g : Sp N → Mat m N} (hw : MemLp w p (volume.restrict Ω)) (hg : MemLp g p (volume.restrict Ω))
    (h : HasWeakGrad Ω w g) (P : Tgt m →L[ℝ] Tgt m') :
    HasWeakGrad Ω (fun y => P (w y)) fun y => P.comp (g y) := by
  intro ψ hψ hc hs v
  have hgv : MemLp (fun y => g y v) p (volume.restrict Ω) :=
    hg.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v)
  have i1 := integrable_smul_of_tsupport hp (contDiff_fderiv_apply hψ v).continuous
    (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset v))
    ((tsupport_fderiv_apply_subset v).trans hs) hw
  have i2 := integrable_smul_of_tsupport hp hψ.continuous hc hs hgv
  have := congrArg P (h ψ hψ hc hs v)
  rw [map_neg, ← P.integral_comp_comm i1, ← P.integral_comp_comm i2] at this
  simpa using this

theorem HasWeakGrad.sub {p : ℝ≥0∞} (hp : 1 ≤ p) {w w' : Sp N → Tgt m} {g g' : Sp N → Mat m N}
    (hw : MemLp w p (volume.restrict Ω)) (hg : MemLp g p (volume.restrict Ω))
    (hw' : MemLp w' p (volume.restrict Ω)) (hg' : MemLp g' p (volume.restrict Ω))
    (h : HasWeakGrad Ω w g) (h' : HasWeakGrad Ω w' g') :
    HasWeakGrad Ω (fun y => w y - w' y) fun y => g y - g' y := by
  intro ψ hψ hc hs v
  have hv : ∀ {k : Sp N → Mat m N}, MemLp k p (volume.restrict Ω) →
      MemLp (fun y => k y v) p (volume.restrict Ω) := fun hk =>
    hk.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v)
  have hc' := hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset v)
  have i1 := fun {k : Sp N → Tgt m} (hk : MemLp k p (volume.restrict Ω)) =>
    integrable_smul_of_tsupport hp (contDiff_fderiv_apply hψ v).continuous hc'
      ((tsupport_fderiv_apply_subset v).trans hs) hk
  have i2 := fun {k : Sp N → Tgt m} (hk : MemLp k p (volume.restrict Ω)) =>
    integrable_smul_of_tsupport hp hψ.continuous hc hs hk
  simp only [smul_sub, sub_apply]
  rw [integral_sub (i1 hw) (i1 hw'), integral_sub (i2 (hv hg)) (i2 (hv hg')), h ψ hψ hc hs v,
    h' ψ hψ hc hs v]
  abel

/-- Cut-off function equal to one near a compact set. -/
theorem exists_cutoff {K U : Set (Sp N)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (⊤ : ℕ∞)) (modelWithCornersSelf ℝ (Sp N)) hK.isClosed hKL
  have hs : tsupport (f : Sp N → ℝ) ⊆ L := by
    refine closure_minimal (fun x hx => ?_) hL.isClosed
    by_contra h
    exact hx (h2 x h)
  exact ⟨f, f.contMDiff.contDiff, hL.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hLU,
    fun x => ⟨(h3 x).1, (h3 x).2⟩, h1⟩

/-- Weakly convergent sequences of scalar functions are bounded in `Lᵖ`. -/
theorem exists_eLpNorm_le_of_weak {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ}
    (hpq : p.HolderConjugate q) {f : ℕ → X → ℝ} (hf : ∀ j, MemLp (f j) (ENNReal.ofReal p) μ)
    {L : (X → ℝ) → ℝ} (h : ∀ ℓ : X → ℝ, MemLp ℓ (ENNReal.ofReal q) μ →
      Tendsto (fun j => ∫ x, ℓ x * f j x ∂μ) atTop (𝓝 (L ℓ))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j, eLpNorm (f j) (ENNReal.ofReal p) μ ≤ C := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hE : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (by positivity) (by positivity),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have f1 : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hpq.lt.le⟩
  have f2 : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using hpq.symm.lt.le⟩
  let Λ : ℕ → Lp ℝ (ENNReal.ofReal q) μ →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.ofReal p) (ENNReal.ofReal q) (hf j).toLp
  have hΛ : ∀ j ℓ, (hℓ : MemLp ℓ (ENNReal.ofReal q) μ) → Λ j hℓ.toLp = ∫ x, ℓ x * f j x ∂μ := by
    intro j ℓ hℓ
    simp only [Λ, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hℓ.coeFn_toLp, (hf j).coeFn_toLp] with x h1 h2
    simp [h1, h2, mul_comm]
  obtain ⟨C, hC⟩ := banach_steinhaus (g := Λ) (by
    intro ℓ
    have h1 := (h ℓ (Lp.memLp ℓ)).norm.bddAbove_range
    obtain ⟨C, hC⟩ := h1
    refine ⟨C, fun j => ?_⟩
    have h2 := hΛ j ℓ (Lp.memLp ℓ)
    rw [Lp.toLp_coeFn] at h2
    rw [h2]
    exact hC ⟨j, rfl⟩)
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun j => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC j)
  -- test with `|f|^{p-2} f`
  set ℓ : X → ℝ := fun x => |f j x| ^ (p - 2) * f j x with hℓd
  have hfm := (hf j).1.aemeasurable
  have hℓn : ∀ x, ‖ℓ x‖ = ‖f j x‖ ^ (p - 1) := by
    intro x
    rcases eq_or_ne (f j x) 0 with h0 | h0
    · simp [hℓd, h0, Real.zero_rpow (sub_pos.2 hpq.lt).ne']
    · have := abs_pos.2 h0
      rw [hℓd, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos this _)]
      nth_rewrite 2 [← Real.rpow_one |f j x|]
      rw [← Real.rpow_add this]; congr 1; ring
  have hℓf : ∀ x, ℓ x * f j x = ‖f j x‖ ^ p := by
    intro x
    rcases eq_or_ne (f j x) 0 with h0 | h0
    · simp [hℓd, h0, Real.zero_rpow hp0.ne']
    · have := abs_pos.2 h0
      calc ℓ x * f j x = |f j x| ^ (p - 2) * |f j x| ^ (2 : ℝ) := by
            rw [Real.rpow_two, sq_abs]; simp only [hℓd]; ring
        _ = _ := by rw [← Real.rpow_add this, Real.norm_eq_abs]; congr 1; ring
  have hℓm : AEStronglyMeasurable ℓ μ :=
    ((hfm.abs.pow_const (p - 2)).mul hfm).aestronglyMeasurable
  set e := eLpNorm (f j) (ENNReal.ofReal p) μ with he
  have het : e ≠ ⊤ := (hf j).2.ne
  have hp1q : ENNReal.ofReal q * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul hq0.le]; congr 1
    have := hpq.sub_one_mul_conj; linarith
  have hℓe : eLpNorm ℓ (ENNReal.ofReal q) μ = e ^ (p - 1) := by
    rw [← eLpNorm_norm ℓ]
    simp_rw [hℓn]
    rw [eLpNorm_norm_rpow _ (sub_pos.2 hpq.lt), hp1q]
  have hℓL : MemLp ℓ (ENNReal.ofReal q) μ :=
    ⟨hℓm, by rw [hℓe]; exact ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hpq.lt).le het⟩
  have h3 : Λ j hℓL.toLp = e.toReal ^ p := by
    rw [hΛ j ℓ hℓL]
    simp_rw [hℓf]
    rw [he, MemLp.eLpNorm_eq_integral_rpow_norm (by simpa using hp0) ENNReal.ofReal_ne_top (hf j),
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul
        (integral_nonneg fun x => by positivity), inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  have h4 : e.toReal ^ p ≤ C * e.toReal ^ (p - 1) := by
    calc e.toReal ^ p = Λ j hℓL.toLp := h3.symm
      _ ≤ ‖Λ j hℓL.toLp‖ := le_abs_self _
      _ ≤ ‖Λ j‖ * ‖hℓL.toLp‖ := (Λ j).le_opNorm _
      _ ≤ C * e.toReal ^ (p - 1) := by
          rw [Lp.norm_toLp, hℓe, ENNReal.toReal_rpow]
          gcongr; exact hC j
  rw [← ENNReal.ofReal_toReal het]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := e)) with h0 | h0
  · rw [← h0]; exact hC0
  · have h5 : e.toReal ^ p = e.toReal * e.toReal ^ (p - 1) := by
      nth_rewrite 2 [← Real.rpow_one e.toReal]
      rw [← Real.rpow_add h0]; congr 1; ring
    rw [h5] at h4
    exact le_of_mul_le_mul_right h4 (Real.rpow_pos_of_pos h0 _)

end DetCofPos
