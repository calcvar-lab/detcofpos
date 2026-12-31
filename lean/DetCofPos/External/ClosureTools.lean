import DetCofPos.Common.WeakCalculus

/-!
# Passage to the limit in pointwise conditions (tools for `closure_det_pos`)

* `tendsto_integral_mul_of_smooth`: from smooth tests to tests in `L^{r'}`;
* `ae_nonneg_of_forall_setIntegral`: sign of a function from its integrals;
* `ae_pos_of_weak`: the limit of positive functions is positive if their negative powers have
  bounded integrals. The proof uses Hölder's inequality on the set where the limit is `≤ 0`.

Copied from `BoundedDistortion/ClosureTools.lean` of the project Bounded-distortion-lean
(same authors), up to the namespace.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

variable {N : ℕ} {Ω : Set (Sp N)}

theorem ae_restrict_of_locally (hΩ : IsOpen Ω) {P : Sp N → Prop}
    (h : ∀ K, IsCompact K → K ⊆ Ω → ∀ᵐ x ∂volume.restrict K, P x) :
    ∀ᵐ x ∂volume.restrict Ω, P x := by
  rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [mem_ofPred_eq, not_forall] at hx
  obtain ⟨hxΩ, -⟩ := hx
  obtain ⟨K, hK, hxK, hKΩ⟩ := exists_compact_subset hΩ hxΩ
  refine ⟨_, inter_mem_nhdsWithin _ (mem_interior_iff_mem_nhds.1 hxK), ?_⟩
  have h1 := h K hK hKΩ
  rw [ae_restrict_iff' hK.measurableSet, ae_iff] at h1
  refine measure_mono_null (fun y hy => ?_) h1
  have h2 : ¬(y ∈ Ω → P y) := hy.1
  change ¬(y ∈ K → P y)
  exact fun h3 => h2 fun _ => h3 hy.2

theorem ae_nonneg_of_forall_setIntegral (hΩ : IsOpen Ω) {f : Sp N → ℝ}
    (hf : ∀ K, IsCompact K → K ⊆ Ω → IntegrableOn f K)
    (h : ∀ K, IsCompact K → K ⊆ Ω → ∀ E, MeasurableSet E → E ⊆ K → 0 ≤ ∫ x in E, f x) :
    ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x := by
  refine ae_restrict_of_locally hΩ fun K hK hKΩ => ?_
  refine ae_nonneg_of_forall_setIntegral_nonneg (hf K hK hKΩ) fun E hE _ => ?_
  rw [Measure.restrict_restrict hE]
  exact h K hK hKΩ _ (hE.inter hK.measurableSet) inter_subset_right

/-- Positivity of the weak limit. -/
theorem ae_pos_of_weak {q : ℝ} (hq : 0 < q) (hΩ : IsOpen Ω) {J : ℕ → Sp N → ℝ} {J' : Sp N → ℝ}
    (hJ : ∀ j K, IsCompact K → K ⊆ Ω → IntegrableOn (J j) K)
    (hJ' : AEStronglyMeasurable J' (volume.restrict Ω))
    (hpos : ∀ j, ∀ᵐ x ∂volume.restrict Ω, 0 < J j x) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbd : ∀ j, ∫⁻ x in Ω, ENNReal.ofReal (J j x ^ (-q)) ≤ C)
    (hlim : ∀ K, IsCompact K → K ⊆ Ω → ∀ E, MeasurableSet E → E ⊆ K →
      Tendsto (fun j => ∫ x in E, J j x) atTop (𝓝 (∫ x in E, J' x))) :
    ∀ᵐ x ∂volume.restrict Ω, 0 < J' x := by
  refine ae_restrict_of_locally hΩ fun K hK hKΩ => ?_
  have hle : volume.restrict K ≤ volume.restrict Ω := Measure.restrict_mono hKΩ le_rfl
  set g := hJ'.mk J'
  have hg : Measurable g := hJ'.stronglyMeasurable_mk.measurable
  have hge : J' =ᵐ[volume.restrict K] g := ae_mono hle hJ'.ae_eq_mk
  set Z : Set (Sp N) := K ∩ {x | g x ≤ 0} with hZ
  have hZm : MeasurableSet Z := hK.measurableSet.inter (measurableSet_le hg measurable_const)
  have hZK : Z ⊆ K := inter_subset_left
  have hZle : volume.restrict Z ≤ volume.restrict K := Measure.restrict_mono hZK le_rfl
  have h1 := hlim K hK hKΩ Z hZm hZK
  have h2 : ∫ x in Z, J' x ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_mono hZle hge, ae_restrict_mem hZm] with x hx hxZ
    rw [hx]; exact hxZ.2
  have hZpos : ∀ j, ∀ᵐ x ∂volume.restrict Z, 0 < J j x := fun j =>
    ae_mono (hZle.trans hle) (hpos j)
  have h3 : Tendsto (fun j => ∫⁻ x in Z, ENNReal.ofReal (J j x)) atTop (𝓝 0) := by
    have h4 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_of_nonpos h2] at h4
    refine h4.congr fun j => ?_
    exact ofReal_integral_eq_lintegral_ofReal ((hJ j K hK hKΩ).mono_set hZK)
      ((hZpos j).mono fun x hx => hx.le)
  -- Hölder's inequality with exponents `(1+q)/q` and `1+q`
  have hq1 : (0 : ℝ) < 1 + q := by linarith
  have hconj : ((1 + q) / q).HolderConjugate (1 + q) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq).2 (by linarith), ?_⟩
    field_simp
    try ring
  have h5 : ∀ j, volume Z ≤ (∫⁻ x in Z, ENNReal.ofReal (J j x)) ^ (q / (1 + q))
      * C ^ (1 / (1 + q)) := by
    intro j
    have hm : AEMeasurable (J j) (volume.restrict Z) :=
      ((hJ j K hK hKΩ).mono_set hZK).1.aemeasurable
    have h6 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Z) hconj
      (f := fun x => ENNReal.ofReal (J j x ^ (q / (1 + q))))
      (g := fun x => ENNReal.ofReal (J j x ^ (-(q / (1 + q)))))
      (hm.pow_const _).ennreal_ofReal (hm.pow_const _).ennreal_ofReal
    have e1 : ∫⁻ x in Z, ((fun x => ENNReal.ofReal (J j x ^ (q / (1 + q)))) *
        fun x => ENNReal.ofReal (J j x ^ (-(q / (1 + q))))) x = volume Z := by
      rw [← setLIntegral_one]
      refine lintegral_congr_ae ?_
      filter_upwards [hZpos j] with x hx
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hx, add_neg_cancel,
        Real.rpow_zero, ENNReal.ofReal_one]
    have e2 : ∫⁻ x in Z, ENNReal.ofReal (J j x ^ (q / (1 + q))) ^ ((1 + q) / q)
        = ∫⁻ x in Z, ENNReal.ofReal (J j x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hZpos j] with x hx
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hx.le]
      congr 1
      rw [show q / (1 + q) * ((1 + q) / q) = 1 by field_simp, Real.rpow_one]
    have e3 : ∫⁻ x in Z, ENNReal.ofReal (J j x ^ (-(q / (1 + q)))) ^ (1 + q)
        ≤ C := by
      refine le_trans (le_of_eq (lintegral_congr_ae ?_))
        ((lintegral_mono' (hZle.trans hle) le_rfl).trans (hbd j))
      filter_upwards [hZpos j] with x hx
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hx.le]
      congr 2; field_simp
    rw [e1, e2] at h6
    refine h6.trans ?_
    rw [one_div_div]
    gcongr
  have h7 : Tendsto (fun j => (∫⁻ x in Z, ENNReal.ofReal (J j x)) ^ (q / (1 + q))
      * C ^ (1 / (1 + q))) atTop (𝓝 0) := by
    have h8 := (h3.ennrpow_const (q / (1 + q)))
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h8
    have h9 := ENNReal.Tendsto.mul_const (b := C ^ (1 / (1 + q))) h8
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC))
    rwa [zero_mul] at h9
  have h10 : volume Z = 0 := le_antisymm (ge_of_tendsto' h7 h5) bot_le
  have h11 : ∀ᵐ x ∂volume.restrict K, x ∉ Z :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 h10)
  filter_upwards [hge, h11, ae_restrict_mem hK.measurableSet] with x hx1 hx2 hx3
  rw [hx1]
  by_contra h12
  exact hx2 ⟨hx3, not_lt.1 h12⟩

/-- From smooth tests to tests in `L^{r'}` vanishing off a compact subset of `Ω`. -/
theorem tendsto_integral_mul_of_smooth {r s : ℝ} (hrs : r.HolderConjugate s) (hΩ : IsOpen Ω)
    {J : ℕ → Sp N → ℝ} {J' : Sp N → ℝ}
    (hJ : ∀ j, MemLp (J j) (ENNReal.ofReal r) (volume.restrict Ω))
    (hJ' : MemLp J' (ENNReal.ofReal r) (volume.restrict Ω)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hJB : ∀ j, eLpNorm (J j) (ENNReal.ofReal r) (volume.restrict Ω) ≤ B)
    (h : ∀ ψ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      Tendsto (fun j => ∫ x, ψ x * J j x) atTop (𝓝 (∫ x, ψ x * J' x)))
    {θ : Sp N → ℝ} (hθ : MemLp θ (ENNReal.ofReal s) volume) {K : Set (Sp N)} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (h0 : ∀ x ∉ K, θ x = 0) :
    Tendsto (fun j => ∫ x, θ x * J j x) atTop (𝓝 (∫ x, θ x * J' x)) := by
  obtain ⟨χ, χ1, χ2, χ3, χ4, χ5⟩ := exists_cutoff hK hΩ hKΩ
  have hs1 : 1 ≤ ENNReal.ofReal s := by simpa using hrs.symm.lt.le
  have hE : (ENNReal.ofReal s).HolderTriple (ENNReal.ofReal r) 1 := by
    constructor
    rw [← ENNReal.ofReal_inv_of_pos hrs.pos, ← ENNReal.ofReal_inv_of_pos hrs.symm.pos,
      ← ENNReal.ofReal_add (inv_nonneg.2 hrs.symm.pos.le) (inv_nonneg.2 hrs.pos.le),
      hrs.symm.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]
  -- the pairing
  have pair : ∀ {k : Sp N → ℝ} {f : Sp N → ℝ}, MemLp k (ENNReal.ofReal s) volume →
      MemLp f (ENNReal.ofReal r) (volume.restrict Ω) →
      Integrable (fun x => χ x * k x * f x) ∧ ‖∫ x, χ x * k x * f x‖ₑ ≤
        eLpNorm k (ENNReal.ofReal s) volume * eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω) := by
    intro k f hk hf
    have hk' : MemLp (fun x => χ x * k x) (ENNReal.ofReal s) (volume.restrict Ω) :=
      (hk.restrict Ω).of_le_mul (c := 1)
        (χ1.continuous.aestronglyMeasurable.mul (hk.restrict Ω).1)
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (χ4 x).1]
          exact mul_le_mul_of_nonneg_right (χ4 x).2 (norm_nonneg _))
    have hz : ∀ x ∉ Ω, χ x * k x * f x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (χ3 h), zero_mul, zero_mul]
    have i1 : IntegrableOn (fun x => χ x * k x * f x) Ω := by
      have := hf.smul (p := ENNReal.ofReal s) (q := ENNReal.ofReal r) (r := 1) hk'
      exact memLp_one_iff_integrable.1 this
    refine ⟨(integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 i1, ?_⟩
    · by_contra h1; exact hx (hz x h1)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    refine (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal s) (q := ENNReal.ofReal r)
      (r := 1) hf.1 hk'.1).trans ?_
    gcongr
    refine (eLpNorm_mono fun x => ?_).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (χ4 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ4 x).2
  have hθχ : ∀ f : Sp N → ℝ, (fun x => θ x * f x) = fun x => χ x * θ x * f x := by
    intro f; funext x
    by_cases hx : x ∈ K
    · rw [χ5.self_of_nhdsSet x hx, one_mul]
    · rw [h0 x hx, mul_zero]
  simp_rw [hθχ]
  set B' := max B (eLpNorm J' (ENNReal.ofReal r) (volume.restrict Ω))
  have hB' : B' ≠ ⊤ := by simp [B', hB, hJ'.2.ne]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 4 / (B'.toReal + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨g, g1, g2, g3⟩ := hθ.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top hs1 hδ
  have hg : MemLp g (ENNReal.ofReal s) volume := g2.continuous.memLp_of_hasCompactSupport g1
  have small : ∀ {f : Sp N → ℝ}, MemLp f (ENNReal.ofReal r) (volume.restrict Ω) →
      eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω) ≤ B' →
      |(∫ x, χ x * θ x * f x) - ∫ x, χ x * g x * f x| ≤ ε / 4 := by
    intro f hf hfB
    rw [← integral_sub (pair hθ hf).1 (pair hg hf).1]
    have e1 : (fun x => χ x * θ x * f x - χ x * g x * f x) = fun x => χ x * (θ - g) x * f x := by
      funext x; simp only [Pi.sub_apply]; ring
    rw [e1]
    have h1 := ((pair (hθ.sub hg) hf).2.trans (mul_le_mul' g3 hfB))
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    refine (ENNReal.toReal_mono (by finiteness) h1).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
    calc δ * B'.toReal ≤ δ * (B'.toReal + 1) := by gcongr; linarith
      _ = ε / 4 := by simp only [δ]; field_simp
  have h2 := h (fun x => χ x * g x) (χ1.mul g2) χ2.mul_right (tsupport_mul_subset_left.trans χ3)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 h2 (ε / 4) (by positivity)
  refine ⟨n, fun j hj => ?_⟩
  have h3 := hn j hj
  have h4 := small (hJ j) ((hJB j).trans (le_max_left _ _))
  have h5 := small hJ' (le_max_right _ _)
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h3 ⊢
  rw [abs_le] at h4 h5
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

end DetCofPos
