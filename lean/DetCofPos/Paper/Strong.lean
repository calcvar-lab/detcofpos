import DetCofPos.Paper.Relax
import DetCofPos.Paper.Existence

/-!
# Strong convergence in `Lᵖ` and the minimum of the relaxed functional

This file is `co:strong`. Under the growth condition, `p > 3` and `2/s + 1/q < 1`:

* `strong_liminf` is part (i): the lower bound for sequences which converge strongly in `Lᵖ(Ω)`.
  The limit is only assumed to belong to `Lᵖ(Ω)`;
* `relaxed_min` and `exists_minimizing_sequence` are part (ii): the infimum of `E_f` on
  `u₀ + W^{1,p}_0(Ω)` is the minimum of the relaxed functional.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} {Ω : Set (Sp 3)}

/-! ## The limit belongs to `W^{1,p}(Ω)` -/

/-- A strong limit in `Lᵖ(Ω)` of maps with bounded gradients belongs to `W^{1,p}(Ω)`. -/
theorem exists_sobolev_limit (hp : 2 < p) (hb : Bornology.IsBounded Ω)
    {v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω} {φ : Sp 3 → Tgt 3}
    (hφ : MemLp φ (ENNReal.ofReal p) (volume.restrict Ω))
    (h0 : Tendsto (fun j => eLpNorm (fun y => (v j).toFun y - φ y) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hgB : ∀ j, eLpNorm (v j).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ B) :
    ∃ u : W1p 3 3 (ENNReal.ofReal p) Ω, u.toFun = φ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hpq := Real.HolderConjugate.conjExponent hp1
  set μ := volume.restrict Ω with hμ
  have hGp : ∀ j, MemLp (fun x => toEnt ((v j).grad x)) (ENNReal.ofReal p) μ := fun j =>
    toEnt.comp_memLp' (v j).memLp_grad
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hG2 : ∀ j, MemLp (fun x => toEnt ((v j).grad x)) 2 μ := fun j => (hGp j).mono_exponent h2p
  -- the bounds
  set B' : ℝ≥0∞ := ENNReal.ofReal ‖toEnt‖ * B with hB'
  have hB't : B' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hGb : ∀ j, eLpNorm (fun x => toEnt ((v j).grad x)) (ENNReal.ofReal p) μ ≤ B' := fun j =>
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => toEnt.le_opNorm _) _).trans
      (by rw [hB']; gcongr; exact hgB _)
  set c := μ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) with hc
  have hct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
    rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat, sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)) (measure_ne_top _ _)
  have hG2b : ∀ j, eLpNorm (fun x => toEnt ((v j).grad x)) 2 μ ≤ ENNReal.ofReal (B' * c).toReal :=
    fun j => by
      rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hB't hct)]
      exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2p (hGp j).1).trans (by gcongr; exact hGb j)
  obtain ⟨σ, hσ, Y, hYm, hY2, hY⟩ := exists_weak_limit_two hG2 hG2b ENNReal.toReal_nonneg
  have hint : ∀ j, ∫ x, ‖toEnt ((v j).grad x)‖ ^ p ∂μ ≤ (B' ^ p).toReal := fun j => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
      ((hGp j).1.norm.aemeasurable.pow_const p).aestronglyMeasurable]
    refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp0.le hB't) ?_
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow (hGb j) hp0.le)
    rw [eLpNorm_ofReal_rpow hp1]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hYp : MemLp Y (ENNReal.ofReal p) μ :=
    memLp_of_weak hp (fun j => hG2 (σ j)) (fun j => by
      have := (hGp (σ j)).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp0.le] at this) (fun j => hint (σ j)) hYm hY
  have hDp : MemLp (fun x => ofEnt (Y x)) (ENNReal.ofReal p) μ := ofEnt.comp_memLp' hYp
  refine ⟨⟨φ, fun x => ofEnt (Y x), hφ, hDp, ?_⟩, rfl⟩
  -- the weak gradient
  intro ψ hψ hψc hψs w
  have hdψ : Continuous fun y => fderiv ℝ ψ y w := (contDiff_fderiv_apply hψ w).continuous
  have hdc : HasCompactSupport fun y => fderiv ℝ ψ y w := hψc.fderiv_apply (𝕜 := ℝ) w
  have hds : tsupport (fun y => fderiv ℝ ψ y w) ⊆ Ω := (tsupport_fderiv_apply_subset w).trans hψs
  funext i
  -- the components of the two integrals
  have comp : ∀ {η : Sp 3 → ℝ} {G : Sp 3 → Tgt 3}, Continuous η → HasCompactSupport η →
      tsupport η ⊆ Ω → MemLp G (ENNReal.ofReal p) μ →
      (∫ y, η y • G y) i = ∫ y, η y * G y i ∂μ := by
    intro η G h1 h2 h3 hG
    have i2 := integrable_smul_of_tsupport f1.out.le h1 h2 h3 hG
    have h4 := (ContinuousLinearMap.proj i : Tgt 3 →L[ℝ] ℝ).integral_comp_comm i2
    rw [ContinuousLinearMap.proj_apply] at h4
    rw [← h4]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have : η y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (h3 h)
    simp [this]
  have evG : ∀ {G : Sp 3 → Mat 3 3}, MemLp G (ENNReal.ofReal p) μ →
      MemLp (fun y => G y w) (ENNReal.ofReal p) μ := fun hG =>
    (ContinuousLinearMap.apply ℝ (Tgt 3) w).comp_memLp' hG
  -- the convergence of the maps
  have L1 : Tendsto (fun j => ∫ y, fderiv ℝ ψ y w * (v (σ j)).toFun y i ∂μ) atTop
      (𝓝 (∫ y, fderiv ℝ ψ y w * φ y i ∂μ)) := by
    have h1 := weakLpTendsto_of_tendsto (fun j => (v (σ j)).memLp) hφ
      (h0.comp hσ.tendsto_atTop) _
      (fun y => fderiv ℝ ψ y w • (ContinuousLinearMap.proj i : Tgt 3 →L[ℝ] ℝ)) (holder_ofReal hpq)
      (((hdψ.smul continuous_const).memLp_of_hasCompactSupport hdc.smul_right).mono_measure
        Measure.restrict_le_self)
    exact h1
  -- the convergence of the gradients
  set ℓ : Mat 3 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Tgt 3) w) with hℓ
  set z : Ent := (InnerProductSpace.toDual ℝ Ent).symm (ℓ.comp ofEnt) with hz
  have hin : ∀ (y : Ent) (t : ℝ), ⟪y, t • z⟫_ℝ = t * (ofEnt y w) i := fun y t => by
    rw [inner_smul_right, real_inner_comm, hz, InnerProductSpace.toDual_symm_apply]; rfl
  have L2 := hY _ (((hψ.continuous.smul continuous_const).memLp_of_hasCompactSupport
    hψc.smul_right).mono_measure Measure.restrict_le_self : MemLp (fun y => ψ y • z) 2 μ)
  simp only [hin, ofEnt_toEnt] at L2
  rw [Pi.neg_apply, comp hdψ hdc hds hφ, comp hψ.continuous hψc hψs (evG hDp)]
  refine tendsto_nhds_unique (L1.congr fun j => ?_) L2.neg
  have h1 := congrFun ((v (σ j)).weak ψ hψ hψc hψs w) i
  rwa [Pi.neg_apply, comp hdψ hdc hds (v (σ j)).memLp,
    comp hψ.continuous hψc hψs (evG (v (σ j)).memLp_grad)] at h1

/-- **Part (i) of `co:strong`.** The gradient of the limit is `u.grad`. -/
theorem strong_liminf (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω} {φ : Sp 3 → Tgt 3}
    (hφ : MemLp φ (ENNReal.ofReal p) (volume.restrict Ω))
    (h0 : Tendsto (fun j => eLpNorm (fun y => (v j).toFun y - φ y) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    (hfin : liminf (fun j => energy W (v j)) atTop < ⊤) :
    ∃ u : W1p 3 3 (ENNReal.ofReal p) Ω, u.toFun = φ ∧
      ∫⁻ x in Ω, cellZ p W (gradM u x) ≤ liminf (fun j => energy W (v j)) atTop := by
  have hp : 3 < p := hreg.three_lt
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set L := liminf (fun j => energy W (v j)) atTop with hL
  obtain ⟨K, hK, hKb⟩ := grad_le_energy hp1 hW hb
  -- a bound of the gradients from a bound of the energies
  have hgr : ∀ {t : ℝ≥0∞}, t ≠ ⊤ → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ w : W1p 3 3 (ENNReal.ofReal p) Ω,
      energy W w < t → eLpNorm w.grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ B := by
    intro t ht
    refine ⟨ENNReal.ofReal ((K * (1 + t.toReal)) ^ (1 / p)), ENNReal.ofReal_ne_top,
      fun w hw => ?_⟩
    have h1 := hKb w (hw.trans_le le_top).ne
    have h2 : (energy W w).toReal ≤ t.toReal := ENNReal.toReal_mono ht hw.le
    have h3 : (eLpNorm w.grad (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p ≤
        K * (1 + t.toReal) := h1.trans (by gcongr)
    rw [ENNReal.le_ofReal_iff_toReal_le w.memLp_grad.2.ne (by positivity), one_div]
    exact (Real.le_rpow_inv_iff_of_pos ENNReal.toReal_nonneg (by positivity) hp0).2 h3
  -- the subsequences with energy below `t`
  have hsub : ∀ {t : ℝ≥0∞}, L < t → ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, energy W (v (σ j)) < t :=
    fun ht => extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) ht)
  obtain ⟨u, hu⟩ : ∃ u : W1p 3 3 (ENNReal.ofReal p) Ω, u.toFun = φ := by
    have ht : L < L + 1 := ENNReal.lt_add_right hfin.ne one_ne_zero
    obtain ⟨σ, hσ, hσt⟩ := hsub ht
    obtain ⟨B, hB, hBb⟩ := hgr (ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.one_ne_top⟩)
    exact exists_sobolev_limit (by linarith) hb hφ (h0.comp hσ.tendsto_atTop) hB
      fun j => hBb _ (hσt j)
  refine ⟨u, hu, le_of_forall_gt fun t ht => ?_⟩
  obtain ⟨s, hs, hst⟩ := exists_between ht
  obtain ⟨σ, hσ, hσt⟩ := hsub hs
  obtain ⟨B, hB, hBb⟩ := hgr (hst.trans_le le_top).ne
  have hw : WeakW1pTendsto (ENNReal.ofReal p) Ω (fun j => v (σ j)) u :=
    weakW1p_of_tendsto hp1 hΩ hb.measure_lt_top.ne
      (by rw [hu]; exact h0.comp hσ.tendsto_atTop) hB fun j => hBb _ (hσt j)
  refine lt_of_le_of_lt ((le_relaxed hreg hW hΩ hb u).trans (iInf₂_le (fun j => v (σ j)) hw)) ?_
  refine lt_of_le_of_lt ?_ hst
  exact (liminf_le_liminf (Eventually.of_forall fun j => (hσt j).le)).trans
    (liminf_const s).le

/-! ## The minimum of the relaxed functional -/

/-- The relaxed functional with the load `f`. -/
noncomputable def relaxedTotal (W : M3 → ℝ≥0∞) (f : Sp 3 → Sp 3)
    (u : W1p 3 3 (ENNReal.ofReal p) Ω) : EReal := (relaxed W u : EReal) - ((work f u : ℝ) : EReal)

theorem relaxedTotal_eq (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (f : Sp 3 → Sp 3) (u : W1p 3 3 (ENNReal.ofReal p) Ω) :
    relaxedTotal W f u = total (cellZ p W) f u := by
  rw [relaxedTotal, relaxed_eq hreg hW hΩ hb, total]

theorem eLpNorm_add_sub_add_le {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {r : ℝ≥0∞} {f g f' g' : X → E} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hf' : AEStronglyMeasurable f' μ)
    (hg' : AEStronglyMeasurable g' μ) (hr : 1 ≤ r) :
    eLpNorm (fun x => f x + f' x - (g x + g' x)) r μ ≤
      eLpNorm (f - g) r μ + eLpNorm (f' - g') r μ := by
  have e : (fun x => f x + f' x - (g x + g' x)) = (f - g) + (f' - g') := by
    funext x; simp only [Pi.sub_apply, Pi.add_apply]; abel
  rw [e]
  exact eLpNorm_add_le (hf.sub hg) (hf'.sub hg') hr

/-- `W^{1,p}_0(Ω)` is stable by addition. -/
theorem InAffine.trans (hp : 1 < p) {u₀ u v : W1p 3 3 (ENNReal.ofReal p) Ω} (h : InAffine u₀ u)
    (h' : InAffine u v) : InAffine u₀ v := by
  have f1 := (fact_one_lt hp).out.le
  obtain ⟨Z, ⟨φ, a1, a2, a3⟩, a4, a5⟩ := h
  obtain ⟨Z', ⟨φ', b1, b2, b3⟩, b4, b5⟩ := h'
  let Y : W1p 3 3 (ENNReal.ofReal p) Ω :=
    { toFun := fun x => Z.toFun x + Z'.toFun x
      grad := fun x => Z.grad x + Z'.grad x
      memLp := Z.memLp.add Z'.memLp
      memLp_grad := memLp_add Z.memLp_grad Z'.memLp_grad
      weak := hasWeakGrad_add f1 Z.memLp Z.memLp_grad Z'.memLp Z'.memLp_grad Z.weak Z'.weak }
  refine ⟨Y, ⟨fun n x => φ n x + φ' n x, fun n => ⟨(a1 n).1.add (b1 n).1,
    (a1 n).2.1.add (b1 n).2.1, (tsupport_add _ _).trans (union_subset (a1 n).2.2 (b1 n).2.2)⟩,
    ?_, ?_⟩, fun x => by rw [b4, a4, add_assoc], fun x => by rw [b5, a5, add_assoc]⟩
  · have h1 := a2.add b2
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    have e : (fun x => φ n x + φ' n x) - Y.toFun = (φ n - Z.toFun) + (φ' n - Z'.toFun) := by
      funext x; simp only [Pi.sub_apply, Pi.add_apply, Y]; abel
    rw [e]
    exact eLpNorm_add_le ((a1 n).1.continuous.aestronglyMeasurable.sub Z.memLp.1)
      ((b1 n).1.continuous.aestronglyMeasurable.sub Z'.memLp.1) f1
  · have h1 := a3.add b3
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    refine (eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)).trans_le (eLpNorm_add_sub_add_le
      ((a1 n).1.continuous_fderiv (by simp)).aestronglyMeasurable Z.memLp_grad.1
      ((b1 n).1.continuous_fderiv (by simp)).aestronglyMeasurable Z'.memLp_grad.1 f1)
    have := fderiv_fun_add ((a1 n).1.differentiable (by simp) x)
      ((b1 n).1.differentiable (by simp) x)
    simp only [Pi.sub_apply, Y, this]

/-- **Part (ii) of `co:strong`, the sequence.** Every `u` with finite relaxed energy is the uniform
limit of a sequence with the same boundary values along which `E_f` converges to its relaxed
value. -/
theorem exists_minimizing_sequence (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : Sp 3 → Sp 3}
    (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    {u₀ u : W1p 3 3 (ENNReal.ofReal p) Ω} (hu : InAffine u₀ u) (huE : relaxed W u < ⊤) :
    ∃ v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω, (∀ j, InAffine u₀ (v j)) ∧
      (∀ ε > 0, ∀ᶠ j in atTop, ∀ x, euc ((v j).toFun x - u.toFun x) ≤ ε) ∧
      Tendsto (fun j => total W f (v j)) atTop (𝓝 (relaxedTotal W f u)) := by
  have hp1 : 1 < p := by linarith [hreg.three_lt]
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
  have hr := relaxed_eq hreg hW hΩ hb u
  rw [hr] at huE
  obtain ⟨v, h1, h2, h3, h4⟩ := exists_recovery_sequence hreg hW hΩ hb u huE
  refine ⟨v, fun j => hu.trans hp1 (h1 j), h2, ?_⟩
  have hL : Tendsto (fun j => work f (v j)) atTop (𝓝 (work f u)) := by
    have h5 := h3.1 _ (fun x => dotL (f x)) (holder_ofReal hpq) (dotL.comp_memLp' hf)
    simp only [dotL_apply] at h5
    exact h5
  have hev : ∀ᶠ j in atTop, energy W (v j) ≠ ⊤ :=
    (h4.eventually_lt_const huE).mono fun _ h => h.ne
  have h5 := ((ENNReal.tendsto_toReal huE.ne).comp h4).sub hL
  rw [relaxedTotal_eq hreg hW hΩ hb, total_of_ne_top huE.ne]
  refine ((continuous_coe_real_ereal.tendsto _).comp h5).congr' ?_
  filter_upwards [hev] with j hj
  rw [total_of_ne_top hj]; rfl

/-- **Part (ii) of `co:strong`.** The relaxed functional has a minimizer on `u₀ + W^{1,p}_0(Ω)`, and
its minimum is the infimum of `E_f`. Every minimizer is the uniform limit of a minimizing sequence
of `E_f`. -/
theorem relaxed_min (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : Sp 3 → Sp 3}
    (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (u₀ : W1p 3 3 (ENNReal.ofReal p) Ω) (hu₀ : energy W u₀ < ⊤) :
    (∃ u, InAffine u₀ u ∧ ∀ v, InAffine u₀ v → relaxedTotal W f u ≤ relaxedTotal W f v) ∧
    ∀ u, InAffine u₀ u → (∀ v, InAffine u₀ v → relaxedTotal W f u ≤ relaxedTotal W f v) →
      (⨅ (v : W1p 3 3 (ENNReal.ofReal p) Ω) (_ : InAffine u₀ v), total W f v) =
        relaxedTotal W f u ∧
      ∃ v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω, (∀ j, InAffine u₀ (v j)) ∧
        (∀ ε > 0, ∀ᶠ j in atTop, ∀ x, euc ((v j).toFun x - u.toFun x) ≤ ε) ∧
        Tendsto (fun j => total W f (v j)) atTop (𝓝 (relaxedTotal W f u)) := by
  have hp := hreg.three_lt
  have hB := bounds_cellZ hp hreg.2.1 hW
  have hle : ∀ v : W1p 3 3 (ENNReal.ofReal p) Ω, energy (cellZ p W) v ≤ energy W v :=
    fun v => lintegral_mono fun x => cellZ_le p W _
  have hE₀ : energy (cellZ p W) u₀ < ⊤ := (hle u₀).trans_lt hu₀
  refine ⟨?_, fun u hu hmin => ?_⟩
  · obtain ⟨u, h1, h2⟩ := exists_minimizer hreg hB (fun F hF => cellZ_cellZ hreg hW hF) hΩ hb hf
      u₀ hE₀
    refine ⟨u, h1, fun v hv => ?_⟩
    rw [relaxedTotal_eq hreg hW hΩ hb, relaxedTotal_eq hreg hW hΩ hb]
    exact h2 v hv
  · have huE : relaxed W u < ⊤ := by
      rw [relaxed_eq hreg hW hΩ hb]
      refine lt_top_iff_ne_top.2 fun h => ?_
      have h1 := hmin u₀ (inAffine_self hp hΩ hb u₀)
      rw [relaxedTotal_eq hreg hW hΩ hb, relaxedTotal_eq hreg hW hΩ hb, total_of_eq_top h,
        total_of_ne_top hE₀.ne, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    obtain ⟨v, h1, h2, h3⟩ := exists_minimizing_sequence hreg hW hΩ hb hf hu huE
    refine ⟨le_antisymm (ge_of_tendsto' h3 fun j => iInf₂_le (v j) (h1 j)) ?_, v, h1, h2, h3⟩
    refine le_iInf₂ fun w hw => (hmin w hw).trans ?_
    rw [relaxedTotal_eq hreg hW hΩ hb, total, total]
    exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hle w)) le_rfl

end DetCofPos.Paper
