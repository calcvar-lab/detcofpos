import DetCofPos.Poincare
import DetCofPos.External.ClosureDet

/-!
# Local compactness, and weak convergence of the gradients

* `localize`: multiplication of a Sobolev map by a cutoff function.
* `tendsto_eLpNorm_local`: if `u_j ⇀ φ` in `W^{1,p}(Ω)`, then `u_j → φ` in `Lᵖ(K)` for every compact
  `K ⊆ Ω`.
* `tendsto_entry_of_bounded`: if `z_j → 0` in `Lᵖ(Ω)` and the gradients are bounded in `Lᵖ(Ω)`, then
  the integrals of their entries against a function of `L^{p'}(Ω)` tend to zero.

No cited result is used.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

section Localize

variable {N m : ℕ} {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)]

omit hr hrt in
/-- A function vanishing off `U` has the same `Lʳ` norm on `U` and on the whole space. -/
theorem memLp_of_zero_off {E : Type*} [NormedAddCommGroup E] {U : Set (Sp N)} (hU : IsOpen U)
    {h : Sp N → E} (h0 : ∀ y ∉ U, h y = 0) (hm : MemLp h r (volume.restrict U)) :
    MemLp h r volume ∧ eLpNorm h r volume = eLpNorm h r (volume.restrict U) := by
  have e : U.indicator h = h := indicator_eq_self.2 fun y hy => by
    by_contra hyU; exact hy (h0 y hyU)
  constructor
  · rw [← e]; exact (memLp_indicator_iff_restrict hU.measurableSet).2 hm
  · conv_lhs => rw [← e]
    exact eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet

omit hr hrt in
/-- Multiplication by a cutoff function with support in `U`. -/
theorem localize_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Sp N)}
    (hU : IsOpen U) {h : Sp N → E} (hh : MemLp h r (volume.restrict U)) {χ : Sp N → ℝ}
    (χ1 : ContDiff ℝ (⊤ : ℕ∞) χ) (χ3 : tsupport χ ⊆ U) (χ4 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    MemLp (fun y => χ y • h y) r volume ∧
      eLpNorm (fun y => χ y • h y) r volume ≤ eLpNorm h r (volume.restrict U) := by
  have b1 : ∀ y, ‖χ y • h y‖ ≤ ‖h y‖ := fun y => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ4 y).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ4 y).2
  have m1 : MemLp (fun y => χ y • h y) r (volume.restrict U) :=
    hh.mono (χ1.continuous.aestronglyMeasurable.smul hh.1) (Eventually.of_forall b1)
  obtain ⟨n1, e1⟩ := memLp_of_zero_off hU (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hy (χ3 h), zero_smul]) m1
  exact ⟨n1, e1.trans_le (eLpNorm_mono b1)⟩

omit hr hrt in
/-- The term `∇χ ⊗ u`. -/
theorem localize_smulRight {U : Set (Sp N)} (hU : IsOpen U) {u : Sp N → Tgt m}
    (hu : MemLp u r (volume.restrict U)) {χ : Sp N → ℝ} (χ1 : ContDiff ℝ (⊤ : ℕ∞) χ)
    (χ3 : tsupport χ ⊆ U) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M) :
    MemLp (fun y => (fderiv ℝ χ y).smulRight (u y)) r volume ∧
      eLpNorm (fun y => (fderiv ℝ χ y).smulRight (u y)) r volume
        ≤ ENNReal.ofReal M * eLpNorm u r (volume.restrict U) := by
  have hd : Continuous (fderiv ℝ χ) := χ1.continuous_fderiv (by simp)
  have b2 : ∀ y, ‖(fderiv ℝ χ y).smulRight (u y)‖ ≤ M * ‖u y‖ := fun y => by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  have a3 : AEStronglyMeasurable (fun y => (fderiv ℝ χ y).smulRight (u y)) (volume.restrict U) :=
    ((ContinuousLinearMap.smulRightL ℝ (Sp N) (Tgt m)).continuous₂).comp_aestronglyMeasurable
      (hd.aestronglyMeasurable.prodMk hu.1)
  obtain ⟨n1, e1⟩ := memLp_of_zero_off hU (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hy (χ3 (tsupport_fderiv_subset ℝ h))]
    ext; simp) (hu.of_le_mul (c := M) a3 (Eventually.of_forall b2))
  exact ⟨n1, e1.trans_le (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall b2) r)⟩

omit hrt in
/-- Multiplication of a Sobolev map on `U` by a cutoff function with support in `U`. -/
theorem localize {U : Set (Sp N)} (hU : IsOpen U) {u : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hu : MemLp u r (volume.restrict U)) (hg : MemLp g r (volume.restrict U))
    (hw : HasWeakGrad U u g) {χ : Sp N → ℝ} (χ1 : ContDiff ℝ (⊤ : ℕ∞) χ) (χ3 : tsupport χ ⊆ U)
    (χ4 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ χ x‖ ≤ M) :
    MemLp (fun y => χ y • u y) r volume ∧
      MemLp (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) r volume ∧
      HasWeakGrad univ (fun y => χ y • u y)
        (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) ∧
      eLpNorm (fun y => χ y • u y) r volume ≤ eLpNorm u r (volume.restrict U) ∧
      eLpNorm (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) r volume
        ≤ eLpNorm g r (volume.restrict U)
          + ENNReal.ofReal M * eLpNorm u r (volume.restrict U) := by
  obtain ⟨m1, e1⟩ := localize_smul hU hu χ1 χ3 χ4
  obtain ⟨m2, e2⟩ := localize_smul hU hg χ1 χ3 χ4
  obtain ⟨m3, e3⟩ := localize_smulRight hU hu χ1 χ3 hM
  exact ⟨m1, m2.add m3, HasWeakGrad.smul_cutoff hr.out.le hu hg hw χ1 χ3, e1,
    (eLpNorm_add_le m2.1 m3.1 hr.out.le).trans (add_le_add e2 e3)⟩

end Localize

variable {p : ℝ} {Ω : Set (Sp 3)}

/-- **Local compactness.** If `u_j ⇀ φ` in `W^{1,p}(Ω)`, then `u_j → φ` in `Lᵖ(K)` for every compact
`K ⊆ Ω`. -/
theorem tendsto_eLpNorm_local (hp : 1 < p) (hΩ : IsOpen Ω)
    {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω} {φ : W1p 3 3 (ENNReal.ofReal p) Ω}
    (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) {K : Set (Sp 3)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) :
    Tendsto (fun j => eLpNorm (fun x => (u j).toFun x - φ.toFun x) (ENNReal.ofReal p)
      (volume.restrict K)) atTop (𝓝 0) := by
  have := fact_one_lt hp
  have := fact_ne_top p
  have hp1 : 1 ≤ ENNReal.ofReal p := (fact_one_lt hp).out.le
  obtain ⟨C, hC, hC1, hC2⟩ := hw.exists_bound hp
  obtain ⟨χ, χ1, χ2, χ3, χ4, χ5⟩ := exists_cutoff hK hΩ hKΩ
  obtain ⟨M, hM⟩ := (χ1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (χ2.fderiv ℝ)
  have md := fun j => (u j).memLp.sub φ.memLp
  have mg := fun j => (u j).memLp_grad.sub φ.memLp_grad
  have hl := fun j => localize hΩ (md j) (mg j) (HasWeakGrad.sub hp1 (u j).memLp (u j).memLp_grad
    φ.memLp φ.memLp_grad (u j).weak φ.weak) χ1 χ3 χ4 hM
  -- common bounds
  set A := C + eLpNorm φ.toFun (ENNReal.ofReal p) (volume.restrict Ω) with hA
  set A' := C + eLpNorm φ.grad (ENNReal.ofReal p) (volume.restrict Ω) with hA'
  have hAt : A ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, φ.memLp.2.ne⟩
  have hAt' : A' ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, φ.memLp_grad.2.ne⟩
  have bd := fun j => (eLpNorm_sub_le (u j).memLp.1 φ.memLp.1 hp1).trans
    (add_le_add (hC1 j) le_rfl)
  have bg := fun j => (eLpNorm_sub_le (u j).memLp_grad.1 φ.memLp_grad.1 hp1).trans
    (add_le_add (hC2 j) le_rfl)
  have key : Tendsto (fun j => eLpNorm (fun y => χ y • ((u j).toFun - φ.toFun) y)
      (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_weak (fun j => (hl j).1) (fun j => (hl j).2.1)
      (fun j => (hl j).2.2.1) χ2 (fun j => tsupport_smul_subset_left χ _)
      (B := A + (A' + ENNReal.ofReal M * A)) (by finiteness)
      (fun j => ((hl j).2.2.2.1.trans (bd j)).trans le_self_add)
      (fun j => ((hl j).2.2.2.2.trans (add_le_add (bg j) (by gcongr; exact bd j))).trans
        le_add_self) ?_
    intro k hk hkc
    rw [tendsto_pi_nhds]
    intro l
    have hpq := Real.HolderConjugate.conjExponent hp
    have hkχ : MemLp (fun x => k x * χ x) (ENNReal.ofReal p.conjExponent) (volume.restrict Ω) :=
      ((hk.mul χ1.continuous).memLp_of_hasCompactSupport hkc.mul_right).restrict Ω
    have h1 := hw.1 _ (fun x => (k x * χ x) • (ContinuousLinearMap.proj l : Tgt 3 →L[ℝ] ℝ))
      (holder_ofReal hpq) ((ContinuousLinearMap.toSpanSingleton ℝ _).comp_memLp' hkχ)
    have h2 := h1.sub_const (∫ x in Ω, (k x * χ x) • φ.toFun x l)
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, sub_self] at h2
    rw [Pi.zero_apply]
    refine h2.congr fun j => ?_
    have ii : ∀ v : W1p 3 3 (ENNReal.ofReal p) Ω,
        Integrable fun y => (k y * χ y) • v.toFun y := fun v =>
      integrable_smul_of_tsupport hp1 (hk.mul χ1.continuous) hkc.mul_right
        (tsupport_mul_subset_right.trans χ3) v.memLp
    have ci : ∀ v : W1p 3 3 (ENNReal.ofReal p) Ω, (∫ y, (k y * χ y) • v.toFun y) l
        = ∫ x in Ω, (k x * χ x) • v.toFun x l := by
      intro v
      have := (ContinuousLinearMap.proj l : Tgt 3 →L[ℝ] ℝ).integral_comp_comm (ii v)
      rw [ContinuousLinearMap.proj_apply] at this
      rw [← this, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
      · rfl
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport fun h => hy (χ3 h)]
    rw [← ci, ← ci, ← Pi.sub_apply, ← integral_sub (ii _) (ii _)]
    have e : (fun y => (k y * χ y) • (u j).toFun y - (k y * χ y) • φ.toFun y)
        = fun y => k y • χ y • ((u j).toFun - φ.toFun) y := by
      funext y; rw [Pi.sub_apply, smul_smul, smul_sub]
    rw [e]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ => zero_le)
    fun j => ?_
  refine (eLpNorm_mono_ae ?_).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
  refine (ae_restrict_mem hK.measurableSet).mono fun y hy => le_of_eq ?_
  have : χ y = 1 := (χ5.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds
  rw [this, one_smul, Pi.sub_apply]

/-- Hölder's inequality for the integral of a product. -/
theorem enorm_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℝ}
    (hpq : p.HolderConjugate q) {a b : X → ℝ} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) :
    ‖∫ x, a x * b x ∂μ‖ₑ ≤ eLpNorm a (ENNReal.ofReal q) μ * eLpNorm b (ENNReal.ofReal p) μ := by
  have hE : (ENNReal.ofReal q).HolderTriple (ENNReal.ofReal p) 1 :=
    ⟨by rw [inv_one, add_comm]; exact holder_ofReal hpq⟩
  have h := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal q) (q := ENNReal.ofReal p) (r := 1)
    hb ha
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  exact (enorm_integral_le_lintegral_enorm _).trans h

/-- Integration by parts for one entry of the gradient. -/
theorem integral_mul_entry (hp1 : 1 ≤ ENNReal.ofReal p) {z : Sp 3 → Tgt 3} {g : Sp 3 → Mat 3 3}
    (hz : MemLp z (ENNReal.ofReal p) (volume.restrict Ω))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict Ω)) (hw : HasWeakGrad Ω z g)
    (ik : Fin 3 × Fin 3) {ψ : Sp 3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ω) :
    ∫ x, ψ x * entry ik (g x) = -∫ x in Ω, fderiv ℝ ψ x (Pi.single ik.2 1) * z x ik.1 := by
  set v : Sp 3 := Pi.single ik.2 1 with hvdef
  have hdψ : Continuous fun y => fderiv ℝ ψ y v := (contDiff_fderiv_apply hψ v).continuous
  have hdc : HasCompactSupport fun y => fderiv ℝ ψ y v := hψc.fderiv_apply (𝕜 := ℝ) v
  have hds : tsupport (fun y => fderiv ℝ ψ y v) ⊆ Ω := (tsupport_fderiv_apply_subset v).trans hψs
  have h1 := congrFun (hw ψ hψ hψc hψs v) ik.1
  have i1 := integrable_smul_of_tsupport hp1 hdψ hdc hds hz
  have hgv : MemLp (fun y => g y v) (ENNReal.ofReal p) (volume.restrict Ω) :=
    hg.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt 3) v)
  have i2 := integrable_smul_of_tsupport hp1 hψ.continuous hψc hψs hgv
  have h2 := (ContinuousLinearMap.proj ik.1 : Tgt 3 →L[ℝ] ℝ).integral_comp_comm i1
  have h3 := (ContinuousLinearMap.proj ik.1 : Tgt 3 →L[ℝ] ℝ).integral_comp_comm i2
  rw [ContinuousLinearMap.proj_apply] at h2 h3
  rw [Pi.neg_apply, ← h2, ← h3] at h1
  have h4 : ∫ x, fderiv ℝ ψ x v * z x ik.1 = -∫ x, ψ x * entry ik (g x) := h1
  have h5 : ∫ x in Ω, fderiv ℝ ψ x v * z x ik.1 = ∫ x, fderiv ℝ ψ x v * z x ik.1 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ ψ y v)
        fun h => hy (hds h), zero_mul]
  rw [h5, h4, neg_neg]

variable {z : ℕ → Sp 3 → Tgt 3} {g : ℕ → Sp 3 → Mat 3 3}

/-- Convergence of the entries of the gradients against smooth tests. -/
theorem tendsto_smooth_entry (hp : 1 < p)
    (hz : ∀ j, MemLp (z j) (ENNReal.ofReal p) (volume.restrict Ω))
    (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) (volume.restrict Ω))
    (hw : ∀ j, HasWeakGrad Ω (z j) (g j))
    (h0 : Tendsto (fun j => eLpNorm (z j) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0))
    (ik : Fin 3 × Fin 3) {ψ : Sp 3 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ω) :
    Tendsto (fun j => ∫ x, ψ x * entry ik (g j x)) atTop (𝓝 0) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hp1 : 1 ≤ ENNReal.ofReal p := (fact_one_lt hp).out.le
  simp_rw [fun j => integral_mul_entry hp1 (hz j) (hg j) (hw j) ik hψ hψc hψs]
  rw [← neg_zero]
  refine Tendsto.neg ?_
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  have hψm : MemLp (fun y => fderiv ℝ ψ y (Pi.single ik.2 1)) (ENNReal.ofReal p.conjExponent)
      (volume.restrict Ω) := ((contDiff_fderiv_apply hψ _).continuous.memLp_of_hasCompactSupport
        (hψc.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  have h5 := ENNReal.Tendsto.const_mul (a := eLpNorm (fun y => fderiv ℝ ψ y (Pi.single ik.2 1))
    (ENNReal.ofReal p.conjExponent) (volume.restrict Ω)) h0 (Or.inr hψm.2.ne)
  rw [mul_zero] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
    fun j => ?_
  have hzi : AEStronglyMeasurable (fun x => z j x ik.1) (volume.restrict Ω) :=
    ((ContinuousLinearMap.proj ik.1 : Tgt 3 →L[ℝ] ℝ).comp_memLp' (hz j)).1
  refine (enorm_integral_mul_le hpq hψm.1 hzi).trans ?_
  gcongr
  exact eLpNorm_mono fun x => norm_le_pi_norm (z j x) ik.1

/-- If `z_j → 0` in `Lᵖ(Ω)` with gradients bounded in `Lᵖ(Ω)`, then the entries of the gradients
tend to zero against every `θ ∈ L^{p'}(Ω)`. -/
theorem tendsto_entry_of_bounded (hp : 1 < p) (hΩ : IsOpen Ω) (hv : volume Ω ≠ ⊤)
    (hz : ∀ j, MemLp (z j) (ENNReal.ofReal p) (volume.restrict Ω))
    (hg : ∀ j, MemLp (g j) (ENNReal.ofReal p) (volume.restrict Ω))
    (hw : ∀ j, HasWeakGrad Ω (z j) (g j))
    (h0 : Tendsto (fun j => eLpNorm (z j) (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hgB : ∀ j, eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict Ω) ≤ B)
    (ik : Fin 3 × Fin 3) {θ : Sp 3 → ℝ}
    (hθ : MemLp θ (ENNReal.ofReal p.conjExponent) (volume.restrict Ω)) :
    Tendsto (fun j => ∫ x in Ω, θ x * entry ik (g j x)) atTop (𝓝 0) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have hs1 : 1 ≤ ENNReal.ofReal p.conjExponent := by simpa using hpq.symm.lt.le
  have me : ∀ j, MemLp (fun x => entry ik (g j x)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun j => (entry ik).comp_memLp' (hg j)
  have be : ∀ j, eLpNorm (fun x => entry ik (g j x)) (ENNReal.ofReal p) (volume.restrict Ω)
      ≤ B := fun j => (eLpNorm_mono fun x => abs_entry_le _ ik).trans (hgB j)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hBr : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  set η : ℝ := ε / 2 / (B.toReal + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hδθ⟩ := hθ.eLpNorm_indicator_le hs1 ENNReal.ofReal_ne_top hη0
  obtain ⟨K, hKΩ, hK, hKv⟩ := hΩ.measurableSet.exists_isCompact_sdiff_lt hv
    (ENNReal.ofReal_pos.2 hδ).ne'
  have hKm := hK.measurableSet
  have hdm : MeasurableSet (Ω \ K) := hΩ.measurableSet.diff hKm
  have hθK : MemLp (K.indicator θ) (ENNReal.ofReal p.conjExponent) volume :=
    (memLp_indicator_iff_restrict hKm).2 (hθ.mono_measure (Measure.restrict_mono hKΩ le_rfl))
  have h6 := tendsto_integral_mul_of_smooth hpq hΩ me (J' := fun _ => 0) MemLp.zero' hB be
    (fun ψ h1 h2 h3 => by
      simpa using tendsto_smooth_entry hp hz hg hw h0 ik h1 h2 h3) hθK hK hKΩ
    fun x hx => indicator_of_notMem hx _
  simp only [mul_zero, integral_zero] at h6
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 h6) (ε / 2) (by positivity)
  refine ⟨n, fun j hj => ?_⟩
  have i1 : IntegrableOn (fun x => θ x * entry ik (g j x)) Ω := by
    have hE : (ENNReal.ofReal p.conjExponent).HolderTriple (ENNReal.ofReal p) 1 :=
      ⟨by rw [inv_one, add_comm]; exact holder_ofReal hpq⟩
    have := (me j).smul (p := ENNReal.ofReal p.conjExponent) (q := ENNReal.ofReal p) (r := 1) hθ
    exact memLp_one_iff_integrable.1 this
  have e1 : ∫ x, K.indicator θ x * entry ik (g j x) = ∫ x in K, θ x * entry ik (g j x) := by
    rw [← integral_indicator hKm]; congr 1; funext x
    by_cases hx : x ∈ K <;> simp [hx]
  have e2 : ∫ x in Ω, (Ω \ K).indicator θ x * entry ik (g j x)
      = ∫ x in Ω \ K, θ x * entry ik (g j x) := by
    have : (fun x => (Ω \ K).indicator θ x * entry ik (g j x))
        = (Ω \ K).indicator fun x => θ x * entry ik (g j x) := by
      funext x; by_cases hx : x ∈ Ω \ K <;> simp [hx]
    rw [this, setIntegral_indicator hdm, inter_eq_self_of_subset_right sdiff_subset]
  have hcut : ∫ x in Ω, θ x * entry ik (g j x) = (∫ x in Ω, (Ω \ K).indicator θ x *
      entry ik (g j x)) + ∫ x, K.indicator θ x * entry ik (g j x) := by
    rw [e1, e2, ← setIntegral_union disjoint_sdiff_left hKm
      (i1.mono_set sdiff_subset) (i1.mono_set hKΩ), sdiff_union_of_subset hKΩ]
  have hsmall : ‖∫ x in Ω, (Ω \ K).indicator θ x * entry ik (g j x)‖ < ε / 2 := by
    have h7 := (enorm_integral_mul_le hpq (hθ.1.indicator hdm) (me j).1).trans
      (mul_le_mul' (hδθ (Ω \ K) hdm ((Measure.restrict_apply_le _ _).trans hKv.le)) (be j))
    rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul hη0.le, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h7
    refine h7.trans_lt ?_
    calc η * B.toReal < η * (B.toReal + 1) := by gcongr; linarith
      _ = ε / 2 := by rw [hη]; field_simp
  have h8 := hn j hj
  rw [dist_zero_right] at h8 ⊢
  rw [hcut]
  calc _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hsmall h8
    _ = ε := add_halves ε

end DetCofPos
