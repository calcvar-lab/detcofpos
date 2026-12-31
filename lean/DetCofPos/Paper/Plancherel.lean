import DetCofPos.Polyconvex
import DetCofPos.Analysis.Piola
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# A quadratic form which is nonnegative on the matrices of rank one

`quadP` is the quadratic form of `ex:nonpoly`. `quadP_rankOne` proves that it is nonnegative on the
matrices `x ⊗ y`. `integral_quadP_smooth` proves that the integral of `quadP (∇φ)` is nonnegative
for every smooth `φ` with compact support, by the Plancherel theorem, and `integral_quadP_nonneg`
extends this to `W^{1,p}_0(Q)`.
-/

open MeasureTheory Filter Topology Set Function SchwartzMap FourierTransform LineDeriv
open scoped ENNReal NNReal ContDiff ComplexInnerProductSpace

namespace DetCofPos.Paper

/-- The quadratic form of `ex:nonpoly`. -/
def quadP (X : M3) : ℝ :=
  X 0 0 ^ 2 + X 1 1 ^ 2 + X 2 2 ^ 2 + X 0 1 ^ 2 + X 1 2 ^ 2 + X 2 0 ^ 2 -
    2 * (X 0 0 * X 1 1 + X 1 1 * X 2 2 + X 2 2 * X 0 0)

/-! ## Rank one -/

theorem cyclic_ineq {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * (x * y * z) ≤ x ^ 2 * z + x * y ^ 2 + y * z ^ 2 := by
  have key : ∀ {a b c : ℝ}, 0 ≤ b → 0 ≤ c → a ≤ c → b ≤ c →
      3 * (a * b * c) ≤ a ^ 2 * c + a * b ^ 2 + b * c ^ 2 := fun {a b c} hb hc h1 h2 => by
    nlinarith [mul_nonneg hc (sq_nonneg (a - b)),
      mul_nonneg hb (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
  rcases le_total x y with h | h <;> rcases le_total y z with h' | h' <;>
    rcases le_total x z with h'' | h''
  all_goals first
    | linarith [key hy hz (by linarith) (by linarith) (a := x)]
    | linarith [key hz hx (by linarith) (by linarith) (a := y)]
    | linarith [key hx hy (by linarith) (by linarith) (a := z)]

/-- The form is nonnegative on the matrices of rank one. -/
theorem quadP_rankOne (x y : Fin 3 → ℝ) : 0 ≤ quadP (Matrix.of fun i a => x i * y a) := by
  simp only [quadP, Matrix.of_apply]
  generalize x 0 = u; generalize x 1 = v; generalize x 2 = w
  generalize y 0 = a; generalize y 1 = b; generalize y 2 = c
  set Q := (u * a) ^ 2 + (v * b) ^ 2 + (w * c) ^ 2 + (u * b) ^ 2 + (v * c) ^ 2 + (w * a) ^ 2 -
    2 * (u * a * (v * b) + v * b * (w * c) + w * c * (u * a)) with hQ
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with h | h
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [hQ, ha, hb]; ring_nf; positivity
  -- the first square
  set m := (b ^ 2) ^ 2 + a ^ 2 * c ^ 2 + b ^ 2 * c ^ 2 with hm
  set k := b * c * (2 * a ^ 2 + b ^ 2) with hk
  set l := (a ^ 2) ^ 2 + a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 with hl
  have e1 : (a ^ 2 + b ^ 2) * Q = ((a ^ 2 + b ^ 2) * u - a * b * v - a * c * w) ^ 2 +
      (m * v ^ 2 - 2 * k * (v * w) + l * w ^ 2) := by rw [hQ, hm, hk, hl]; ring
  have hR : 0 ≤ m * v ^ 2 - 2 * k * (v * w) + l * w ^ 2 := by
    have hm0 : 0 ≤ m := by positivity
    have hl0 : 0 ≤ l := by positivity
    rcases hm0.eq_or_lt with h0 | h0
    · have hb : b = 0 := by
        have : (b ^ 2) ^ 2 = 0 := by
          nlinarith [sq_nonneg (b ^ 2), mul_nonneg (sq_nonneg a) (sq_nonneg c),
            mul_nonneg (sq_nonneg b) (sq_nonneg c)]
        simpa using this
      have hk0 : k = 0 := by rw [hk, hb]; ring
      rw [← h0, hk0]; nlinarith [mul_nonneg hl0 (sq_nonneg w)]
    · -- the second square
      have e2 : m * (m * v ^ 2 - 2 * k * (v * w) + l * w ^ 2) = (m * v - k * w) ^ 2 +
          (a ^ 2 + b ^ 2) * ((a ^ 2) ^ 2 * c ^ 2 + a ^ 2 * (b ^ 2) ^ 2 + b ^ 2 * (c ^ 2) ^ 2 -
            3 * (a ^ 2 * b ^ 2 * c ^ 2)) * w ^ 2 := by rw [hm, hk, hl]; ring
      have h3 := cyclic_ineq (sq_nonneg a) (sq_nonneg b) (sq_nonneg c)
      have h4 : 0 ≤ m * (m * v ^ 2 - 2 * k * (v * w) + l * w ^ 2) := by
        rw [e2]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg h.le (by linarith)) (sq_nonneg w))
      exact nonneg_of_mul_nonneg_right h4 h0
  have h5 : 0 ≤ (a ^ 2 + b ^ 2) * Q := by rw [e1]; exact add_nonneg (sq_nonneg _) hR
  exact nonneg_of_mul_nonneg_right h5 h

/-! ## The form as a sum of nine products -/

/-- The coefficients. -/
def cf : Fin 9 → ℝ := ![1, 1, 1, 1, 1, 1, -2, -2, -2]
/-- The entry of the first factor. -/
def e₁ : Fin 9 → Fin 3 × Fin 3 :=
  ![(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (2, 0), (0, 0), (1, 1), (2, 2)]
/-- The entry of the second factor. -/
def e₂ : Fin 9 → Fin 3 × Fin 3 :=
  ![(0, 0), (1, 1), (2, 2), (0, 1), (1, 2), (2, 0), (1, 1), (2, 2), (0, 0)]

theorem quadP_eq_sum (X : M3) :
    quadP X = ∑ m, cf m * (X (e₁ m).1 (e₁ m).2 * X (e₂ m).1 (e₂ m).2) := by
  simp [Fin.sum_univ_succ, cf, e₁, e₂, quadP, Fin.succ]
  ring

/-! ## The Plancherel theorem -/

/-- The Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit vectors of the Euclidean space. -/
noncomputable def eE (a : Fin 3) : E3 := EuclideanSpace.single a 1

theorem integrable_inner_schwartz (f g : 𝓢(E3, ℂ)) : Integrable fun x => ⟪f x, g x⟫ := by
  have h := MemLp.integrable_mul (f.memLp 2 volume).star (g.memLp 2 volume)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- The product of two partial derivatives, on the Fourier side. -/
theorem inner_fourier_deriv (f g : 𝓢(E3, ℂ)) (a b : Fin 3) (ξ : E3) :
    ⟪𝓕 (∂_{eE a} f) ξ, 𝓕 (∂_{eE b} g) ξ⟫ =
      ((4 * Real.pi ^ 2 * (ξ a * ξ b) : ℝ) : ℂ) * ⟪𝓕 f ξ, 𝓕 g ξ⟫ := by
  have h : ∀ (k : 𝓢(E3, ℂ)) (c : Fin 3),
      𝓕 (∂_{eE c} k) ξ = (2 * Real.pi * Complex.I) * ((ξ c : ℂ) * 𝓕 k ξ) := fun k c => by
    have : (Inner.inner ℝ · (eE c)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (eE c)).hasTemperateGrowth
    rw [fourier_lineDerivOp_eq, _root_.smul_apply, smulLeftCLM_apply_apply this]
    simp [eE, EuclideanSpace.inner_single_right]
  simp only [h]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast
  ring_nf
  rw [Complex.I_sq]; ring

/-- The integral of `quadP` of the matrix of the partial derivatives of three real Schwartz
functions is nonnegative. -/
theorem schwartz_quadP_nonneg (f : Fin 3 → 𝓢(E3, ℂ)) (D : E3 → M3)
    (hD : ∀ x i a, ∂_{eE a} (f i) x = (D x i a : ℂ)) : 0 ≤ ∫ x, quadP (D x) := by
  -- one product
  have i1 : ∀ i a j b, Integrable fun x => D x i a * D x j b := fun i a j b => by
    have := (integrable_inner_schwartz (∂_{eE a} (f i)) (∂_{eE b} (f j))).re
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [hD, RCLike.inner_apply, mul_comm]
  have i2 : ∀ i a j b, Integrable fun ξ : E3 => 4 * Real.pi ^ 2 * (ξ a * ξ b) *
      (⟪𝓕 (f i) ξ, 𝓕 (f j) ξ⟫).re := fun i a j b => by
    have := (integrable_inner_schwartz (𝓕 (∂_{eE a} (f i))) (𝓕 (∂_{eE b} (f j)))).re
    refine this.congr (Eventually.of_forall fun ξ => ?_)
    change (⟪𝓕 (∂_{eE a} (f i)) ξ, 𝓕 (∂_{eE b} (f j)) ξ⟫).re = _
    rw [inner_fourier_deriv, Complex.re_ofReal_mul]
  have e : ∀ i a j b, ∫ x, D x i a * D x j b = ∫ ξ : E3, 4 * Real.pi ^ 2 * (ξ a * ξ b) *
      (⟪𝓕 (f i) ξ, 𝓕 (f j) ξ⟫).re := fun i a j b => by
    have h := integral_inner_fourier_fourier (∂_{eE a} (f i)) (∂_{eE b} (f j))
    have h1 := integral_re (integrable_inner_schwartz (∂_{eE a} (f i)) (∂_{eE b} (f j)))
    have h2 := integral_re (integrable_inner_schwartz (𝓕 (∂_{eE a} (f i))) (𝓕 (∂_{eE b} (f j))))
    rw [h, ← h1] at h2
    refine Eq.trans ?_ (h2.symm.trans ?_)
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [hD, RCLike.inner_apply, mul_comm]
    · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      change (⟪𝓕 (∂_{eE a} (f i)) ξ, 𝓕 (∂_{eE b} (f j)) ξ⟫).re = _
      rw [inner_fourier_deriv, Complex.re_ofReal_mul]
  simp only [quadP_eq_sum]
  rw [integral_finsetSum _ fun m _ => (i1 _ _ _ _).const_mul _]
  simp only [integral_const_mul, e]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun m _ => (i2 _ _ _ _).const_mul _]
  refine integral_nonneg fun ξ => ?_
  have h1 := quadP_rankOne (fun i => (𝓕 (f i) ξ).re) (fun a => ξ a)
  have h2 := quadP_rankOne (fun i => (𝓕 (f i) ξ).im) (fun a => ξ a)
  rw [quadP_eq_sum] at h1 h2
  have h3 := mul_nonneg (show 0 ≤ 4 * Real.pi ^ 2 by positivity) (add_nonneg h1 h2)
  refine h3.trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.of_apply, RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **The smooth maps.** -/
theorem integral_quadP_smooth {φ : Sp 3 → Tgt 3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) : 0 ≤ ∫ x, quadP (mt (fderiv ℝ φ x)) := by
  set L : E3 ≃L[ℝ] Sp 3 := EuclideanSpace.equiv (Fin 3) ℝ with hL
  let ψ : Fin 3 → E3 → ℂ := fun i x => ((φ (L x) i : ℝ) : ℂ)
  have h1 : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i =>
    Complex.ofRealCLM.contDiff.comp ((contDiff_pi.1 hφ i).comp L.contDiff)
  have h2 : ∀ i, HasCompactSupport (ψ i) := fun i => by
    have h := hc.comp_homeomorph L.toHomeomorph
    exact h.comp_left (g := fun v : Tgt 3 => ((v i : ℝ) : ℂ)) (by simp)
  have h := schwartz_quadP_nonneg (fun i => (h2 i).toSchwartzMap (h1 i))
    (fun x => mt (fderiv ℝ φ (L x))) fun x i a => by
      rw [lineDerivOp_apply_eq_fderiv]
      change fderiv ℝ (ψ i) x (eE a) = _
      have d1 : HasFDerivAt φ (fderiv ℝ φ (L x)) (L x) :=
        (hφ.differentiable (by simp) _).hasFDerivAt
      have d2 := (hasFDerivAt_pi'.1 (d1.comp x L.hasFDerivAt)) i
      have d3 := (Complex.ofRealCLM.hasFDerivAt (x := φ (L x) i)).comp x d2
      have d4 : fderiv ℝ (ψ i) x = _ := d3.fderiv
      rw [d4, mt_apply]
      have : L (eE a) = Pi.single a 1 := by ext b; simp [hL, eE, Pi.single_apply]
      simp [this]
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (g := fun y : Sp 3 => quadP (mt (fderiv ℝ φ y)))
  rw [← h3]
  exact h

/-! ## Density -/

/-- The integral of a product is continuous in `L²`. -/
theorem tendsto_integral_mul_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : ℕ → X → ℝ} {f₀ g₀ : X → ℝ} (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ)
    (hf₀ : MemLp f₀ 2 μ) (hg₀ : MemLp g₀ 2 μ)
    (h1 : Tendsto (fun n => eLpNorm (f n - f₀) 2 μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (g n - g₀) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, f₀ x * g₀ x ∂μ)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have t1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf f₀ hf₀).2 h1
  have t2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg g₀ hg₀).2 h2
  have e : ∀ {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ),
      Inner.inner ℝ (ha.toLp a) (hb.toLp b) = ∫ x, a x * b x ∂μ := fun ha hb => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h3 h4
    rw [h3, h4]; simp [mul_comm]
  have := t1.inner (𝕜 := ℝ) t2
  simpa only [e] using this

theorem norm_entry_le (L : Mat 3 3) (i a : Fin 3) : ‖mt L i a‖ ≤ ‖L‖ := by
  rw [mt_apply]
  refine (norm_le_pi_norm (L (Pi.single a 1)) i).trans ((L.le_opNorm _).trans ?_)
  rw [Pi.norm_single, norm_one, mul_one]

/-- **The maps of `W^{1,p}_0(Q)`.** -/
theorem integral_quadP_nonneg {p : ℝ} (hp : 3 < p) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ)
    (hζ : IsW1p0 ζ) : IntegrableOn (fun x => quadP (gradM ζ x)) unitQ ∧
      0 ≤ ∫ x in unitQ, quadP (gradM ζ x) := by
  obtain ⟨φ, hφ, -, hl⟩ := hζ
  set μ := volume.restrict unitQ with hμ
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hent : ∀ i a, Continuous fun L : Mat 3 3 => mt L i a := fun i a => by
    simp only [mt_apply]; fun_prop
  have mg : MemLp ζ.grad 2 μ := ζ.memLp_grad.mono_exponent h2p
  have m0 : ∀ i a, MemLp (fun x => gradM ζ x i a) 2 μ := fun i a =>
    mg.mono ((hent i a).comp_aestronglyMeasurable mg.1)
      (Eventually.of_forall fun x => norm_entry_le _ i a)
  have cn : ∀ n, Continuous (fderiv ℝ (φ n)) := fun n => (hφ n).1.continuous_fderiv (by simp)
  have mn' : ∀ n, MemLp (fderiv ℝ (φ n)) 2 μ := fun n =>
    ((cn n).memLp_of_hasCompactSupport ((hφ n).2.1.fderiv ℝ)).restrict _
  have mn : ∀ n i a, MemLp (fun x => mt (fderiv ℝ (φ n) x) i a) 2 μ := fun n i a =>
    (mn' n).mono ((hent i a).comp_aestronglyMeasurable (mn' n).1)
      (Eventually.of_forall fun x => norm_entry_le _ i a)
  have l2 : Tendsto (fun n => eLpNorm (fderiv ℝ (φ n) - ζ.grad) 2 μ) atTop (𝓝 0) := by
    have hK : μ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) = 1 := by
      rw [Measure.restrict_apply_univ, volume_unitQ, ENNReal.one_rpow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
      fun n => ?_
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) h2p
      ((cn n).aestronglyMeasurable.sub ζ.memLp_grad.1)
    rwa [hK, mul_one] at this
  have le : ∀ i a, Tendsto (fun n => eLpNorm ((fun x => mt (fderiv ℝ (φ n) x) i a) -
      fun x => gradM ζ x i a) 2 μ) atTop (𝓝 0) := fun i a =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l2 (fun _ => zero_le)
      fun n => eLpNorm_mono fun x => by
        have : mt (fderiv ℝ (φ n) x) i a - gradM ζ x i a =
            mt ((fderiv ℝ (φ n) - ζ.grad) x) i a := by
          simp [mt_apply, gradM, LinearMap.toMatrix'_apply]
        simp only [Pi.sub_apply] at this ⊢
        rw [this]; exact norm_entry_le _ i a
  have ip : ∀ {X : Sp 3 → M3}, (∀ i a, MemLp (fun x => X x i a) 2 μ) → ∀ m : Fin 9,
      Integrable (fun x => cf m * (X x (e₁ m).1 (e₁ m).2 * X x (e₂ m).1 (e₂ m).2)) μ :=
    fun h m => (MemLp.integrable_mul (h _ _) (h _ _)).const_mul _
  have it : Integrable (fun x => quadP (gradM ζ x)) μ := by
    simp only [quadP_eq_sum]
    exact integrable_finsetSum _ fun m _ => ip m0 m
  refine ⟨it, ?_⟩
  have ht : Tendsto (fun n => ∫ x in unitQ, quadP (mt (fderiv ℝ (φ n) x))) atTop
      (𝓝 (∫ x in unitQ, quadP (gradM ζ x))) := by
    simp only [quadP_eq_sum]
    rw [integral_finsetSum _ fun m _ => ip m0 m]
    refine Tendsto.congr (fun n => (integral_finsetSum _ fun m _ => ip (mn n) m).symm) ?_
    refine tendsto_finsetSum _ fun m _ => ?_
    simp only [integral_const_mul]
    exact (tendsto_integral_mul_two (fun n => mn n _ _)
      (fun n => mn n _ _) (m0 _ _) (m0 _ _) (le _ _) (le _ _)).const_mul _
  refine ge_of_tendsto' ht fun n => ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  · exact integral_quadP_smooth (hφ n).1 (hφ n).2.1
  · have : fderiv ℝ (φ n) x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx ((hφ n).2.2 (tsupport_fderiv_subset ℝ h))
    simp [this, quadP, mt_apply]

end DetCofPos.Paper
