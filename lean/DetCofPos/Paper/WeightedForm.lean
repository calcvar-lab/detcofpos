import DetCofPos.Paper.Nonpoly

/-!
# The quadratic form of Example 3

`quadS c` is the sum of the nine products of `quadP` with arbitrary coefficients `c`. If it is
nonnegative on the matrices of rank one, then the integral of `quadS c (∇ζ)` is nonnegative for
every `ζ` in `W^{1,p}_0(Q)` (`integral_quadS_nonneg`). The proof is that of `integral_quadP_nonneg`.
`integral_quadR_nonneg` applies this to `X ↦ quadR (X D)` with a diagonal matrix `D`.
`integral_minor` proves that two minors of `∇ζ` have a zero integral.
-/

open MeasureTheory Filter Topology Set Function SchwartzMap FourierTransform LineDeriv
open scoped ENNReal NNReal ContDiff ComplexInnerProductSpace

namespace DetCofPos.Paper

/-- The nine products of `quadP`, with arbitrary coefficients. -/
def quadS (c : Fin 9 → ℝ) (X : M3) : ℝ :=
  ∑ m, c m * (X (e₁ m).1 (e₁ m).2 * X (e₂ m).1 (e₂ m).2)

/-- The integral of `quadS c` of the matrix of the partial derivatives of three real Schwartz
functions is nonnegative. -/
theorem schwartz_quadS_nonneg {c : Fin 9 → ℝ}
    (hR : ∀ x y : Fin 3 → ℝ, 0 ≤ quadS c (Matrix.of fun i a => x i * y a))
    (f : Fin 3 → 𝓢(E3, ℂ)) (D : E3 → M3)
    (hD : ∀ x i a, ∂_{eE a} (f i) x = (D x i a : ℂ)) : 0 ≤ ∫ x, quadS c (D x) := by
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
  simp only [quadS]
  rw [integral_finsetSum _ fun m _ => (i1 _ _ _ _).const_mul _]
  simp only [integral_const_mul, e]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun m _ => (i2 _ _ _ _).const_mul _]
  refine integral_nonneg fun ξ => ?_
  have h1 := hR (fun i => (𝓕 (f i) ξ).re) (fun a => ξ a)
  have h2 := hR (fun i => (𝓕 (f i) ξ).im) (fun a => ξ a)
  simp only [quadS] at h1 h2
  have h3 := mul_nonneg (show 0 ≤ 4 * Real.pi ^ 2 by positivity) (add_nonneg h1 h2)
  refine h3.trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Matrix.of_apply, RCLike.inner_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **The smooth maps.** -/
theorem integral_quadS_smooth {c : Fin 9 → ℝ}
    (hR : ∀ x y : Fin 3 → ℝ, 0 ≤ quadS c (Matrix.of fun i a => x i * y a))
    {φ : Sp 3 → Tgt 3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) : 0 ≤ ∫ x, quadS c (mt (fderiv ℝ φ x)) := by
  set L : E3 ≃L[ℝ] Sp 3 := EuclideanSpace.equiv (Fin 3) ℝ with hL
  let ψ : Fin 3 → E3 → ℂ := fun i x => ((φ (L x) i : ℝ) : ℂ)
  have h1 : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i =>
    Complex.ofRealCLM.contDiff.comp ((contDiff_pi.1 hφ i).comp L.contDiff)
  have h2 : ∀ i, HasCompactSupport (ψ i) := fun i => by
    have h := hc.comp_homeomorph L.toHomeomorph
    exact h.comp_left (g := fun v : Tgt 3 => ((v i : ℝ) : ℂ)) (by simp)
  have h := schwartz_quadS_nonneg hR (fun i => (h2 i).toSchwartzMap (h1 i))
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
    (g := fun y : Sp 3 => quadS c (mt (fderiv ℝ φ y)))
  rw [← h3]
  exact h

/-- **The maps of `W^{1,p}_0(Q)`.** -/
theorem integral_quadS_nonneg {c : Fin 9 → ℝ}
    (hR : ∀ x y : Fin 3 → ℝ, 0 ≤ quadS c (Matrix.of fun i a => x i * y a))
    {p : ℝ} (hp : 3 < p) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ)
    (hζ : IsW1p0 ζ) : IntegrableOn (fun x => quadS c (gradM ζ x)) unitQ ∧
      0 ≤ ∫ x in unitQ, quadS c (gradM ζ x) := by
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
      Integrable (fun x => c m * (X x (e₁ m).1 (e₁ m).2 * X x (e₂ m).1 (e₂ m).2)) μ :=
    fun h m => (MemLp.integrable_mul (h _ _) (h _ _)).const_mul _
  have it : Integrable (fun x => quadS c (gradM ζ x)) μ := by
    simp only [quadS]
    exact integrable_finsetSum _ fun m _ => ip m0 m
  refine ⟨it, ?_⟩
  have ht : Tendsto (fun n => ∫ x in unitQ, quadS c (mt (fderiv ℝ (φ n) x))) atTop
      (𝓝 (∫ x in unitQ, quadS c (gradM ζ x))) := by
    simp only [quadS]
    rw [integral_finsetSum _ fun m _ => ip m0 m]
    refine Tendsto.congr (fun n => (integral_finsetSum _ fun m _ => ip (mn n) m).symm) ?_
    refine tendsto_finsetSum _ fun m _ => ?_
    simp only [integral_const_mul]
    exact (tendsto_integral_mul_two (fun n => mn n _ _)
      (fun n => mn n _ _) (m0 _ _) (m0 _ _) (le _ _) (le _ _)).const_mul _
  refine ge_of_tendsto' ht fun n => ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
  · exact integral_quadS_smooth hR (hφ n).1 (hφ n).2.1
  · have : fderiv ℝ (φ n) x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx ((hφ n).2.2 (tsupport_fderiv_subset ℝ h))
    simp [this, quadS, mt_apply]

/-! ## The form of Example 3 -/

/-- The quadratic form of Example 3. -/
def quadR (X : M3) : ℝ :=
  4 * X 0 0 ^ 2 + 4 * X 1 1 ^ 2 + X 2 2 ^ 2 + X 0 1 ^ 2 + 9 * X 1 0 ^ 2 + 4 * X 1 2 ^ 2 +
    4 * X 2 0 ^ 2 - 8 * (X 0 0 * X 1 1) - 4 * (X 1 1 * X 2 2) - 4 * (X 2 2 * X 0 0)

/-- The coefficients of `X ↦ quadP (diag (1, 2, 1) X diag (2, 1, r))`. -/
def cR (r : ℝ) : Fin 9 → ℝ := ![4, 4, r ^ 2, 1, 4 * r ^ 2, 4, -8, -4 * r, -4 * r]

theorem quadS_cR (r : ℝ) (X : M3) : quadS (cR r) X =
    quadP (Matrix.of fun i a => ![1, 2, 1] i * X i a * ![2, 1, r] a) := by
  simp [Fin.sum_univ_succ, cR, e₁, e₂, quadP, quadS, Fin.succ]
  ring

theorem quadS_cR_rankOne (r : ℝ) (x y : Fin 3 → ℝ) :
    0 ≤ quadS (cR r) (Matrix.of fun i a => x i * y a) := by
  rw [quadS_cR]
  convert quadP_rankOne (fun i => ![1, 2, 1] i * x i) (fun a => y a * ![2, 1, r] a) using 2
  ext i a; simp only [Matrix.of_apply]; ring

/-- The matrix `X diag (1, 1, r)`. -/
def dR (r : ℝ) (X : M3) : M3 := Matrix.of fun i a => X i a * ![1, 1, r] a

theorem quadR_dR (r : ℝ) (X : M3) : quadR (dR r X) = quadS (cR r) X + 9 * (X 1 0 * X 1 0) := by
  rw [quadS_cR]; simp [quadR, dR, quadP]; ring

/-- A product of two entries of the gradient is integrable. -/
theorem integrable_entry_mul {p : ℝ} (hp : 3 < p) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ)
    (i a j b : Fin 3) : IntegrableOn (fun x => gradM ζ x i a * gradM ζ x j b) unitQ := by
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hent : ∀ i a, Continuous fun L : Mat 3 3 => mt L i a := fun i a => by
    simp only [mt_apply]; fun_prop
  have mg := ζ.memLp_grad.mono_exponent h2p
  have m0 : ∀ i a, MemLp (fun x => gradM ζ x i a) 2 (volume.restrict unitQ) := fun i a =>
    mg.mono ((hent i a).comp_aestronglyMeasurable mg.1)
      (Eventually.of_forall fun x => norm_entry_le _ i a)
  exact MemLp.integrable_mul (m0 i a) (m0 j b)

theorem integral_quadR_nonneg {p : ℝ} (hp : 3 < p) (r : ℝ)
    (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ) (hζ : IsW1p0 ζ) :
    IntegrableOn (fun x => quadR (dR r (gradM ζ x))) unitQ ∧
      0 ≤ ∫ x in unitQ, quadR (dR r (gradM ζ x)) := by
  obtain ⟨h1, h2⟩ := integral_quadS_nonneg (quadS_cR_rankOne r) hp ζ hζ
  have h3 := (integrable_entry_mul hp ζ 1 0 1 0).const_mul 9
  simp only [quadR_dR]
  refine ⟨h1.add h3, ?_⟩
  rw [integral_add h1 h3, integral_const_mul]
  have : 0 ≤ ∫ x in unitQ, gradM ζ x 1 0 * gradM ζ x 1 0 :=
    integral_nonneg fun x => mul_self_nonneg _
  linarith

/-! ## The minors -/

/-- `∫ det (I + A ∇ζ) = 1` for every matrix `A`. -/
theorem integral_det_mul {p : ℝ} (hp : 3 < p) (A : M3) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ)
    (hζ : IsW1p0 ζ) : IntegrableOn (fun x => (1 + A * gradM ζ x).det) unitQ ∧
      ∫ x in unitQ, (1 + A * gradM ζ x).det = 1 := by
  obtain ⟨ζ', h1, h2⟩ := exists_isW1p0_mul hp A hζ
  obtain ⟨-, h3, h4, -⟩ := integral_of_isW1p0 hp ζ' h1
  simp only [← det_one_add_gradM] at h3 h4
  have e : EqOn (fun x => (1 + gradM ζ' x).det) (fun x => (1 + A * gradM ζ x).det) unitQ :=
    fun x hx => by simp only [h2 x hx]
  exact ⟨h3.congr_fun e isOpen_unitQ.measurableSet,
    by rw [← setIntegral_congr_fun isOpen_unitQ.measurableSet e, h4]⟩

theorem integral_entry {p : ℝ} (hp : 3 < p) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ)
    (hζ : IsW1p0 ζ) (i a : Fin 3) : IntegrableOn (fun x => gradM ζ x i a) unitQ ∧
      ∫ x in unitQ, gradM ζ x i a = 0 := by
  have h := (integral_of_isW1p0 hp ζ hζ).1 i a
  simpa only [rowW_apply] using h

/-- Two minors of the gradient have a zero integral. -/
theorem integral_minor {p : ℝ} (hp : 3 < p) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ)
    (hζ : IsW1p0 ζ) {i j : Fin 3} (hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)) :
    IntegrableOn (fun x => gradM ζ x i i * gradM ζ x j j - gradM ζ x i j * gradM ζ x j i) unitQ ∧
      ∫ x in unitQ, (gradM ζ x i i * gradM ζ x j j - gradM ζ x i j * gradM ζ x j i) = 0 := by
  have i1 : IntegrableOn (fun x => gradM ζ x i i * gradM ζ x j j - gradM ζ x i j * gradM ζ x j i)
      unitQ := (integrable_entry_mul hp ζ i i j j).sub (integrable_entry_mul hp ζ i j j i)
  refine ⟨i1, ?_⟩
  obtain ⟨-, h2⟩ := integral_det_mul hp
    (Matrix.diagonal fun k => if k = i ∨ k = j then (1 : ℝ) else 0) ζ hζ
  obtain ⟨a1, a2⟩ := integral_entry hp ζ hζ i i
  obtain ⟨b1, b2⟩ := integral_entry hp ζ hζ j j
  have i0 : IntegrableOn (fun _ : Sp 3 => (1 : ℝ)) unitQ :=
    integrableOn_const (by rw [volume_unitQ]; simp)
  have e : ∀ x, (1 + (Matrix.diagonal fun k => if k = i ∨ k = j then (1 : ℝ) else 0) *
      gradM ζ x).det = 1 + gradM ζ x i i + gradM ζ x j j +
        (gradM ζ x i i * gradM ζ x j j - gradM ζ x i j * gradM ζ x j i) := fun x => by
    rw [Matrix.det_fin_three]
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Matrix.add_apply, Matrix.diagonal_mul] <;> ring
  simp only [e] at h2
  have hv : volume.real unitQ = 1 := by simp [Measure.real, volume_unitQ]
  have h3 := integral_add ((i0.add a1).add b1) i1
  have h4 := integral_add_add i0 a1 b1
  have h5 := h3.symm.trans h2
  simp only [Pi.add_apply] at h5
  rw [h4, a2, b2, setIntegral_const, hv] at h5
  simp at h5
  linarith

end DetCofPos.Paper
