import DetCofPos.Paper.Necessity
import DetCofPos.Paper.WeakCompact

/-!
# Existence of minimizers

`exists_minimizer` and `det_pos_of_minimizer` are the two parts of `co:existence`. Under the
hypotheses of the main theorem, the functional `u ↦ E (u, Ω) - ∫ f · u` has a minimizer on
`u₀ + W^{1,p}_0(Ω)` if `u₀` has finite energy, and every minimizer satisfies `det ∇u > 0` almost
everywhere. The proof is the direct method.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} {Ω : Set (Sp 3)}

/-- The work of the force `f`: the integral of `f · u`. -/
noncomputable def work (f : Sp 3 → Sp 3) (u : W1p 3 3 (ENNReal.ofReal p) Ω) : ℝ :=
  ∫ x in Ω, ∑ i, f x i * u.toFun x i

/-- The functional `E_f(u,Ω) = E(u,Ω) - ∫ f · u`, with values in `]-∞,∞]`. -/
noncomputable def total (W : M3 → ℝ≥0∞) (f : Sp 3 → Sp 3) (u : W1p 3 3 (ENNReal.ofReal p) Ω) :
    EReal := (energy W u : EReal) - ((work f u : ℝ) : EReal)

theorem total_of_ne_top {f : Sp 3 → Sp 3} {u : W1p 3 3 (ENNReal.ofReal p) Ω}
    (h : energy W u ≠ ⊤) : total W f u = (((energy W u).toReal - work f u : ℝ) : EReal) := by
  rw [total, EReal.coe_sub, EReal.coe_ennreal_toReal h]

theorem total_of_eq_top {f : Sp 3 → Sp 3} {u : W1p 3 3 (ENNReal.ofReal p) Ω}
    (h : energy W u = ⊤) : total W f u = ⊤ := by
  rw [total, h, EReal.coe_ennreal_top, EReal.top_sub_coe]

/-- The vector `a` as a linear functional. -/
noncomputable def dotL : Sp 3 →L[ℝ] (Sp 3 →L[ℝ] ℝ) :=
  ∑ i, (ContinuousLinearMap.proj i : Sp 3 →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : Sp 3 →L[ℝ] ℝ)

theorem dotL_apply (a b : Sp 3) : dotL a b = ∑ i, a i * b i := by
  simp [dotL, sum_apply]

/-- The bound of the work. -/
theorem abs_work_le (hp : 1 < p) {f : Sp 3 → Sp 3}
    (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (u : W1p 3 3 (ENNReal.ofReal p) Ω) :
    ‖work f u‖ₑ ≤ eLpNorm (fun x => dotL (f x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) *
      eLpNorm u.toFun (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hℓ : MemLp (fun x => dotL (f x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω) :=
    dotL.comp_memLp' hf
  have hE : (ENNReal.ofReal (p / (p - 1))).HolderTriple (ENNReal.ofReal p) 1 :=
    ⟨by rw [inv_one, add_comm]; exact holder_ofReal hpq⟩
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (p / (p - 1)))
    (q := ENNReal.ofReal p) (r := 1) u.memLp.1.norm hℓ.1.norm
  rw [eLpNorm_norm, eLpNorm_norm, eLpNorm_one_eq_lintegral_enorm] at h1
  refine (lintegral_mono fun x => ?_).trans h1
  rw [← dotL_apply]
  change _ ≤ ‖‖dotL (f x)‖ • ‖u.toFun x‖‖ₑ
  rw [enorm_smul, enorm_norm, enorm_norm]
  exact (dotL (f x)).le_opENorm _

/-- The gradient is bounded by the energy. -/
theorem grad_le_energy (hp : 1 < p) (hW : Bounds p sc q W) (hb : Bornology.IsBounded Ω) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : W1p 3 3 (ENNReal.ofReal p) Ω, energy W v ≠ ⊤ →
      (eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p ≤
        K * (1 + (energy W v).toReal) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨-, c₀, C₀, hc₀, hbW⟩ := hW
  have hc : (c₀ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc₀.ne'
  set A : ℝ≥0∞ := ENNReal.ofReal (9 ^ p) * (c₀ : ℝ≥0∞)⁻¹ with hA
  have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hc)
  have hv : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hA0 := ENNReal.toReal_nonneg (a := A)
  have hv0 := ENNReal.toReal_nonneg (a := volume Ω)
  refine ⟨A.toReal * (1 + (volume Ω).toReal) + 1, by positivity, fun v hvE => ?_⟩
  have h1 : eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω) ^ p ≤
      A * (volume Ω + energy W v) := by
    rw [eLpNorm_ofReal_rpow hp]
    calc _ ≤ ∫⁻ x in Ω, A * (1 + W (gradM v x)) := by
          refine lintegral_mono fun x => (enorm_rpow_le_H (sc := sc) (q := q) hp0 (v.grad x)).trans ?_
          rw [hA, mul_assoc]
          gcongr
          rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl
            ENNReal.coe_ne_top), mul_comm]
          exact (hbW _).1
      _ = _ := by
          rw [lintegral_const_mul' _ _ hAt, lintegral_add_left measurable_const, setLIntegral_const,
            one_mul, energy]
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hAt (ENNReal.add_ne_top.2 ⟨hv, hvE⟩)) h1
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_add hv hvE] at h2
  have hE0 := ENNReal.toReal_nonneg (a := energy W v)
  refine h2.trans ?_
  nlinarith [mul_nonneg hA0 (mul_nonneg hv0 hE0), mul_nonneg hA0 hE0, mul_nonneg hA0 hv0]

/-- An element of `u₀ + W^{1,p}_0(Ω)`, written with a continuous map on the whole space. -/
theorem InAffine.exists_zeroMap (hp : 3 < p) (hΩ : IsOpen Ω)
    {u₀ v : W1p 3 3 (ENNReal.ofReal p) Ω} (h : InAffine u₀ v) :
    ∃ ζ g, ZeroMap p Ω ζ g ∧ (∀ᵐ x ∂volume.restrict Ω, v.toFun x = u₀.toFun x + ζ x) ∧
      eLpNorm g (ENNReal.ofReal p) volume ≤
        eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω) +
          eLpNorm u₀.grad (ENNReal.ofReal p) (volume.restrict Ω) := by
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  obtain ⟨Z, hZ, h1, h2⟩ := h
  obtain ⟨ζ, hζ, hae⟩ := DetCofPos.Paper.exists_zeroMap hp hΩ.measurableSet hZ
  refine ⟨ζ, _, hζ, ?_, ?_⟩
  · rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hae] with x hx hxΩ
    rw [h1, hx hxΩ]
  · refine (eLpNorm_indicator_eq_eLpNorm_restrict (f := Z.grad) hΩ.measurableSet).le.trans ?_
    have e : Z.grad = fun x => v.grad x - u₀.grad x := by
      funext x; rw [h2, add_sub_cancel_left]
    rw [e]
    exact eLpNorm_sub_le_group v.memLp_grad.1 u₀.memLp_grad.1 f1.out.le

/-- The bound of the work on `u₀ + W^{1,p}_0(Ω)`. -/
theorem work_le_grad (hp : 3 < p) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f : Sp 3 → Sp 3}
    (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (u₀ : W1p 3 3 (ENNReal.ofReal p) Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, InAffine u₀ v →
      |work f v| ≤ K * (1 + (eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω)).toReal) := by
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  obtain ⟨C, hC⟩ := exists_sup_bound hp hb
  set μ := volume.restrict Ω with hμ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  set F := eLpNorm (fun x => dotL (f x)) (ENNReal.ofReal (p / (p - 1))) μ with hF
  have hFt : F ≠ ⊤ := (dotL.comp_memLp' hf).2.ne
  set a := eLpNorm u₀.grad (ENNReal.ofReal p) μ with ha
  have hat : a ≠ ⊤ := u₀.memLp_grad.2.ne
  set b := eLpNorm u₀.toFun (ENNReal.ofReal p) μ with hbdef
  have hbt : b ≠ ⊤ := u₀.memLp.2.ne
  set c := μ univ ^ (ENNReal.ofReal p).toReal⁻¹ with hc
  have hct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  set K := F * (b + c * (C * (1 + a))) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top hFt (ENNReal.add_ne_top.2 ⟨hbt, ENNReal.mul_ne_top hct
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hat⟩))⟩)
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun v hv => ?_⟩
  obtain ⟨ζ, g, hζ, h1, h2⟩ := hv.exists_zeroMap hp hΩ
  set x := eLpNorm v.grad (ENNReal.ofReal p) μ with hx
  have hxt : x ≠ ⊤ := v.memLp_grad.2.ne
  have h3 : eLpNorm ζ (ENNReal.ofReal p) μ ≤ c * (C * (x + a)) := by
    have hD : C * (x + a) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨hxt, hat⟩)
    refine (eLpNorm_le_of_ae_bound (C := (C * (x + a)).toReal)
      (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
    · have := ENNReal.toReal_mono hD ((hC ζ g hζ y).trans (by gcongr))
      rwa [toReal_enorm] at this
    · rw [ENNReal.ofReal_toReal hD]
  have h4 : eLpNorm v.toFun (ENNReal.ofReal p) μ ≤ b + c * (C * (x + a)) := by
    rw [eLpNorm_congr_ae h1]
    exact (eLpNorm_add_le u₀.memLp.1 hζ.cont.aestronglyMeasurable f1.out.le).trans
      (add_le_add le_rfl h3)
  have h5 : ‖work f v‖ₑ ≤ K * (1 + x) := by
    refine (abs_work_le hp1 hf v).trans ?_
    rw [hK, mul_assoc]
    refine mul_le_mul' le_rfl (h4.trans ?_)
    calc b + c * (C * (x + a)) ≤ b * (1 + x) + c * (C * ((1 + a) * (1 + x))) := by
          have e1 : b ≤ b * (1 + x) := le_mul_of_one_le_right' le_self_add
          have e2 : x + a ≤ (1 + a) * (1 + x) := by
            have : (1 + a) * (1 + x) = x + a + (1 + a * x) := by ring
            rw [this]; exact le_self_add
          gcongr
      _ = _ := by ring
  have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top hKt
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hxt⟩)) h5
  rwa [toReal_enorm, Real.norm_eq_abs, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.one_ne_top hxt, ENNReal.toReal_one] at h6

theorem inAffine_self (hp : 3 < p) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (u : W1p 3 3 (ENNReal.ofReal p) Ω) : InAffine u u :=
  ⟨_, (ZeroMap.empty p).isW1p0 hp Bornology.isBounded_empty (empty_subset _) hΩ hb,
    fun x => (add_zero (u.toFun x)).symm, fun x => (add_zero (u.grad x)).symm⟩

/-- **Part (i) of `co:existence`.** -/
theorem exists_minimizer (hreg : WeakRegime p sc q) (hW : Bounds p sc q W)
    (hZ : ∀ F : M3, 0 < F.det → cellZ p W F = W F) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f : Sp 3 → Sp 3} (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (u₀ : W1p 3 3 (ENNReal.ofReal p) Ω) (hu₀ : energy W u₀ < ⊤) :
    ∃ u, InAffine u₀ u ∧ ∀ v, InAffine u₀ v → total W f u ≤ total W f v := by
  have hp : 3 < p := hreg.three_lt
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
  set μ := volume.restrict Ω with hμ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨K₁, hK₁, k1⟩ := grad_le_energy hp1 hW hb
  obtain ⟨K₂, hK₂, k2⟩ := work_le_grad hp hΩ hb hf u₀
  set N : W1p 3 3 (ENNReal.ofReal p) Ω → ℝ := fun v =>
    (eLpNorm v.grad (ENNReal.ofReal p) μ).toReal with hN
  have hN0 : ∀ v, 0 ≤ N v := fun v => ENNReal.toReal_nonneg
  -- coercivity
  have coer : ∀ v, InAffine u₀ v → energy W v ≠ ⊤ →
      N v ^ 2 ≤ 1 + K₁ * (1 + ((energy W v).toReal - work f v) + K₂ * (1 + N v)) := by
    intro v hv hE
    have h1 := k1 v hE
    have h2 := (abs_le.1 (k2 v hv)).2
    have h3 : N v ^ 2 ≤ 1 + N v ^ p := by
      rcases le_total (N v) 1 with h | h
      · have : N v ^ 2 ≤ 1 := pow_le_one₀ (hN0 v) h
        linarith [Real.rpow_nonneg (hN0 v) p]
      · have := Real.rpow_le_rpow_of_exponent_le h (show (2 : ℝ) ≤ p by linarith)
        rw [Real.rpow_two] at this
        linarith
    have h4 : K₁ * (1 + (energy W v).toReal) ≤
        K₁ * (1 + ((energy W v).toReal - work f v) + K₂ * (1 + N v)) :=
      mul_le_mul_of_nonneg_left (by linarith) hK₁.le
    linarith [show N v ^ p ≤ K₁ * (1 + (energy W v).toReal) from h1]
  -- the infimum
  set T : Set ℝ := {r | ∃ v, InAffine u₀ v ∧ energy W v ≠ ⊤ ∧ (energy W v).toReal - work f v = r}
    with hT
  have hTne : T.Nonempty := ⟨_, u₀, inAffine_self hp hΩ hb u₀, hu₀.ne, rfl⟩
  have hTb : BddBelow T := by
    refine ⟨-(1 / K₁ + 1 + K₂ + K₁ * K₂ ^ 2), ?_⟩
    rintro _ ⟨v, hv, hE, rfl⟩
    have h := coer v hv hE
    set r := (energy W v).toReal - work f v with hr
    by_contra! hlt
    have h1 : K₁ * r < -(1 + K₁ + K₁ * K₂ + K₁ * (K₁ * K₂ ^ 2)) := by
      have := mul_lt_mul_of_pos_left hlt hK₁
      have e : K₁ * -(1 / K₁ + 1 + K₂ + K₁ * K₂ ^ 2) =
          -(1 + K₁ + K₁ * K₂ + K₁ * (K₁ * K₂ ^ 2)) := by field_simp
      rwa [e] at this
    nlinarith [sq_nonneg (N v - K₁ * K₂ / 2), sq_nonneg (K₁ * K₂)]
  obtain ⟨r, hanti, hrl, hrT⟩ := exists_seq_tendsto_sInf hTne hTb
  set m := sInf T with hm
  choose v hv hvE hvr using hrT
  -- the bound of the gradients
  set R : ℝ := K₁ * K₂ + K₁ * (|r 0| + 1 + K₂) + 2 with hR
  have hNb : ∀ j, N (v j) ≤ R := fun j => by
    have h := coer (v j) (hv j) (hvE j)
    rw [hvr j] at h
    have h1 : r j ≤ |r 0| := (hanti (Nat.zero_le j)).trans (le_abs_self _)
    have h2 : K₁ * r j ≤ K₁ * |r 0| := mul_le_mul_of_nonneg_left h1 hK₁.le
    by_contra! hlt
    have h3 : 0 ≤ K₁ * K₂ := by positivity
    have h4 : 0 ≤ K₁ * (|r 0| + 1 + K₂) := by positivity
    have h5 : (1 : ℝ) ≤ N (v j) := by linarith
    have h6 : N (v j) * R ≤ N (v j) ^ 2 := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left hlt.le (hN0 _)
    have h7 : K₁ * (|r 0| + 1 + K₂) + 2 ≤ N (v j) * (K₁ * (|r 0| + 1 + K₂) + 2) :=
      le_mul_of_one_le_left (by linarith) h5
    rw [hR] at h6
    linarith
  have hNb' : ∀ j, eLpNorm (v j).grad (ENNReal.ofReal p) μ ≤ ENNReal.ofReal R := fun j =>
    (ENNReal.le_ofReal_iff_toReal_le (v j).memLp_grad.2.ne ((hN0 (v j)).trans (hNb j))).2 (hNb j)
  -- the limit
  choose ζ g hζ hvζ hgb using fun j => (hv j).exists_zeroMap hp hΩ
  obtain ⟨φ, hφ, ξ, D, hξ, hu⟩ := exists_limit hp hΩ hb hζ
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top (r := R), u₀.memLp_grad.2.ne⟩)
    fun j => (hgb j).trans (add_le_add (hNb' j) le_rfl)
  set Z := hξ.toW1p hb Ω with hZd
  let u : W1p 3 3 (ENNReal.ofReal p) Ω :=
    { toFun := fun x => u₀.toFun x + ξ x
      grad := fun x => u₀.grad x + D x
      memLp := u₀.memLp.add Z.memLp
      memLp_grad := memLp_add u₀.memLp_grad Z.memLp_grad
      weak := hasWeakGrad_add f1.out.le u₀.memLp u₀.memLp_grad Z.memLp Z.memLp_grad u₀.weak
        Z.weak }
  have huA : InAffine u₀ u := ⟨Z, hξ.isW1p0 hp hb Subset.rfl hΩ hb, fun _ => rfl, fun _ => rfl⟩
  have hstrong : Tendsto (fun j => eLpNorm (fun y => (v (φ j)).toFun y - u.toFun y)
      (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
    set c := μ univ ^ (ENNReal.ofReal p).toReal⁻¹ with hc
    have hct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ c * ENNReal.ofReal δ ≤ ε := by
      have h1 : Tendsto (fun δ : ℝ => c * ENNReal.ofReal δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := c)
          ((ENNReal.continuous_ofReal.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))) (Or.inr hct)
        simpa using this
      obtain ⟨δ, h2, h3⟩ := ((h1.eventually_le_const hε).and self_mem_nhdsWithin).exists
      exact ⟨δ, h3, h2⟩
    filter_upwards [hu δ hδ] with j hj
    refine (eLpNorm_le_of_ae_bound (C := δ) ?_).trans hδε
    filter_upwards [hvζ (φ j)] with x hx
    rw [hx]
    change ‖u₀.toFun x + ζ (φ j) x - (u₀.toFun x + ξ x)‖ ≤ δ
    rw [add_sub_add_left_eq_sub]; exact hj x
  have hw := weakW1p_of_tendsto hp1 hΩ hb.measure_lt_top.ne hstrong ENNReal.ofReal_ne_top
    fun j => hNb' (φ j)
  have hL : Tendsto (fun j => work f (v (φ j))) atTop (𝓝 (work f u)) := by
    have h1 := hw.1 _ (fun x => dotL (f x)) (holder_ofReal hpq) (dotL.comp_memLp' hf)
    simp only [dotL_apply] at h1
    exact h1
  -- the energy of the limit
  have hE : ∀ j, (energy W (v j)).toReal = r j + work f (v j) := fun j => by
    rw [← hvr j]; ring
  have hlim : Tendsto (fun j => (energy W (v (φ j))).toReal) atTop (𝓝 (m + work f u)) := by
    simp only [hE]
    exact (hrl.comp hφ.tendsto_atTop).add hL
  have hnn : 0 ≤ m + work f u := ge_of_tendsto' hlim fun _ => ENNReal.toReal_nonneg
  have hle : energy W u ≤ ENNReal.ofReal (m + work f u) := by
    refine (corollary_lsc hreg hW hZ hΩ hb hw).trans (le_of_eq ?_)
    refine ((ENNReal.tendsto_ofReal hlim).congr fun j => ?_).liminf_eq
    exact ENNReal.ofReal_toReal (hvE _)
  have huE : energy W u ≠ ⊤ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
  have hum : (energy W u).toReal - work f u ≤ m := by
    have := ENNReal.toReal_le_of_le_ofReal hnn hle
    linarith
  refine ⟨u, huA, fun w hwA => ?_⟩
  by_cases hwE : energy W w = ⊤
  · rw [total_of_eq_top hwE]; exact le_top
  · rw [total_of_ne_top huE, total_of_ne_top hwE, EReal.coe_le_coe_iff]
    exact hum.trans (csInf_le hTb ⟨w, hwA, hwE, rfl⟩)

/-- **Part (ii) of `co:existence`.** -/
theorem det_pos_of_minimizer (hp : 3 < p) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : Sp 3 → Sp 3} {u₀ u : W1p 3 3 (ENNReal.ofReal p) Ω}
    (hu₀ : energy W u₀ < ⊤) (hu : ∀ v, InAffine u₀ v → total W f u ≤ total W f v) :
    ∀ᵐ x ∂volume.restrict Ω, 0 < (gradM u x).det := by
  have h1 := hu u₀ (inAffine_self hp hΩ hb u₀)
  have h2 : energy W u ≠ ⊤ := fun h => by
    rw [total_of_eq_top h, total_of_ne_top hu₀.ne, top_le_iff] at h1
    exact EReal.coe_ne_top _ h1
  filter_upwards [ae_lt_top' (measurable_W_gradM hW u) h2] with x hx
  by_contra hdet
  obtain ⟨-, c₀, C₀, hc₀, hbW⟩ := hW
  exact hx.ne (Growth.eq_top (p := p) (sc := sc) (q := q) hc₀ hbW hdet)

end DetCofPos.Paper
