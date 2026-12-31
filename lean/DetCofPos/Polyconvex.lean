import DetCofPos.Final

/-!
# The hypotheses of the main theorem are not empty

The density `W = H` satisfies the two-sided bound `Bounds p sc q H` and the equality `Z_p H = H` on
`GL⁺(3)`, by polyconvexity (`cellZ_H`). This is `ex:model` in the article. Hence the theorems of
`DetCofPos/Final.lean` do not hold for an empty reason. For `H` the weak lower semicontinuity is
classical.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace DetCofPos

/-- The two-sided bound for `W = H`. -/
theorem bounds_H (p : ℝ) (sc : CofExp) (q : ℝ) : Bounds p sc q (H p sc q) := by
  refine ⟨?_, 1, 1, one_pos, fun A => ⟨by simp, by simp⟩⟩
  let _ : MeasurableSpace M3 := borel M3
  have : BorelSpace M3 := ⟨rfl⟩
  have h1 : Measurable fun A : M3 => A.det := (Continuous.matrix_det continuous_id).measurable
  have h2 : Measurable fun A : M3 => frob A := continuous_frob.measurable
  have h3 : Measurable fun A : M3 => cofN A := continuous_cofN.measurable
  unfold H Hr
  exact Measurable.ite (measurableSet_lt measurable_const h1)
    ((((h2.pow_const p).add (h3.pow_const _)).add (h1.pow_const (-q))).ennreal_ofReal) measurable_const

/-! ### The determinant -/

/-- The unit vectors. -/
def eR (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

theorem det3_expand (a b c : Fin 3 → ℝ) : det3 (eR 0 + a) (eR 1 + b) (eR 2 + c) =
    1 + det3 a (eR 1 + b) (eR 2 + c) + det3 b (eR 2 + c) (eR 0) + det3 c (eR 0) (eR 1) := by
  simp [det3, eR]; ring

theorem pd_coord (i k : Fin 3) (x : Sp 3) : pd k (fun y => y i) x = eR i k := by
  have h : fderiv ℝ (fun y : Sp 3 => y i) x = ContinuousLinearMap.proj i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).fderiv
  rw [pd, h, ContinuousLinearMap.proj_apply, eR, Pi.single_apply, Pi.single_apply]
  simp only [eq_comm]

theorem pd_add_coord {f : Sp 3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 3) (x : Sp 3) :
    (fun k => pd k (fun y => y i + f y) x) = eR i + fun k => pd k f x := by
  funext k
  have h1 : DifferentiableAt ℝ (fun y : Sp 3 => y i) x := by fun_prop
  have h2 : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  rw [Pi.add_apply, ← pd_coord i k x, pd, pd, pd, fderiv_fun_add h1 h2]; rfl

theorem contDiff_coord3 (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) fun y : Sp 3 => y i := contDiff_apply ℝ ℝ i

theorem pd_eq_zero {f : Sp 3 → ℝ} {Ω : Set (Sp 3)} (hs : tsupport f ⊆ Ω) {x : Sp 3} (hx : x ∉ Ω) :
    (fun k => pd k f x) = 0 := by
  funext k
  have : fderiv ℝ f x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hx (hs (tsupport_fderiv_subset ℝ h))
  simp [pd, this]

theorem integral_add_add {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b c : X → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) :
    ∫ x, a x + b x + c x ∂μ = ∫ x, a x ∂μ + ∫ x, b x ∂μ + ∫ x, c x ∂μ := by
  rw [← integral_add ha hb]; exact integral_add (ha.add hb) hc

/-- `∫_Ω det (I + Dφ) = |Ω|` for smooth `φ` with compact support in `Ω`. -/
theorem integral_det_smooth {f : Fin 3 → Sp 3 → ℝ} {Ω : Set (Sp 3)}
    (hv : volume Ω ≠ ⊤) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) (hc : ∀ i, HasCompactSupport (f i))
    (hs : ∀ i, tsupport (f i) ⊆ Ω) :
    ∫ x in Ω, det3 (eR 0 + fun k => pd k (f 0) x) (eR 1 + fun k => pd k (f 1) x)
      (eR 2 + fun k => pd k (f 2) x) = volume.real Ω := by
  have hu : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun y : Sp 3 => y i + f i y := fun i =>
    (contDiff_coord3 i).add (hf i)
  have cont : ∀ {a : Sp 3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) a → Continuous fun x => fun k => pd k a x :=
    fun ha => continuous_pi fun k => (contDiff_pd ha k).continuous
  have z : ∀ a b : Fin 3 → ℝ, det3 0 a b = 0 := fun a b => by simp [det3]
  -- a term with one factor of compact support
  have term : ∀ (i : Fin 3) {b c : Sp 3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) b → ContDiff ℝ (⊤ : ℕ∞) c →
      IntegrableOn (fun x => det3 (fun k => pd k (f i) x) (fun k => pd k b x) fun k => pd k c x) Ω ∧
      ∫ x in Ω, det3 (fun k => pd k (f i) x) (fun k => pd k b x) (fun k => pd k c x) = 0 := by
    intro i b c hb hc'
    have out : ∀ x, x ∉ Ω → det3 (fun k => pd k (f i) x) (fun k => pd k b x)
        (fun k => pd k c x) = 0 := fun x hx => by rw [pd_eq_zero (hs i) hx, z]
    have cs : HasCompactSupport fun x => det3 (fun k => pd k (f i) x) (fun k => pd k b x)
        fun k => pd k c x := by
      refine HasCompactSupport.intro (hc i) fun x hx => ?_
      rw [pd_eq_zero (Ω := tsupport (f i)) subset_rfl hx, z]
    have ci : Continuous fun x => det3 (fun k => pd k (f i) x) (fun k => pd k b x)
        fun k => pd k c x :=
      continuous_det3.comp ((cont (hf i)).prodMk ((cont hb).prodMk (cont hc')))
    refine ⟨(ci.integrable_of_hasCompactSupport cs).integrableOn, ?_⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero out]
    exact integral_det3_pd_eq_zero (hf i) (hc i) hb hc'
  obtain ⟨i1, e1⟩ := term 0 (hu 1) (hu 2)
  obtain ⟨i2, e2⟩ := term 1 (hu 2) (contDiff_coord3 0)
  obtain ⟨i3, e3⟩ := term 2 (contDiff_coord3 0) (contDiff_coord3 1)
  simp only [pd_add_coord (hf 1), pd_add_coord (hf 2), pd_coord] at i1 e1 i2 e2 i3 e3
  have i0 : IntegrableOn (fun _ : Sp 3 => (1 : ℝ)) Ω := integrableOn_const hv
  simp only [det3_expand]
  have h12 := integral_add_add i0 i1 i2
  have h := integral_add ((i0.add i1).add i2) i3
  refine h.trans ?_
  rw [e3, add_zero]
  refine h12.trans ?_
  rw [e1, e2]
  simp [Measure.real]

/-! ### The maps of `W^{1,p}_0(Q)` -/

/-- The `i`-th row of the weak gradient. -/
noncomputable def rowW {p : ℝ≥0∞} {Ω : Set (Sp 3)} (ζ : W1p 3 3 p Ω) (i : Fin 3) (x : Sp 3) :
    Fin 3 → ℝ := row ((cP i).comp (ζ.grad x))

theorem rowW_apply {p : ℝ≥0∞} {Ω : Set (Sp 3)} (ζ : W1p 3 3 p Ω) (i k : Fin 3) (x : Sp 3) :
    rowW ζ i x k = gradM ζ x i k := by
  simp [rowW, row, gradM, LinearMap.toMatrix'_apply, cP]

theorem det_one_add_gradM {p : ℝ≥0∞} {Ω : Set (Sp 3)} (ζ : W1p 3 3 p Ω) (x : Sp 3) :
    (1 + gradM ζ x).det = det3 (eR 0 + rowW ζ 0 x) (eR 1 + rowW ζ 1 x) (eR 2 + rowW ζ 2 x) := by
  rw [Matrix.det_fin_three]
  simp [det3, rowW_apply, eR]; ring

/-- The integrals of the gradient and of the determinant for a map of `W^{1,p}_0(Q)`. -/
theorem integral_of_isW1p0 {p : ℝ} (hp : 3 < p) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ)
    (hζ : IsW1p0 ζ) :
    (∀ i k, IntegrableOn (fun x => rowW ζ i x k) unitQ ∧ ∫ x in unitQ, rowW ζ i x k = 0) ∧
    IntegrableOn (fun x => det3 (eR 0 + rowW ζ 0 x) (eR 1 + rowW ζ 1 x) (eR 2 + rowW ζ 2 x)) unitQ ∧
    ∫ x in unitQ, det3 (eR 0 + rowW ζ 0 x) (eR 1 + rowW ζ 1 x) (eR 2 + rowW ζ 2 x) = 1 ∧
    ∀ i j k, IntegrableOn (fun x => det3 (rowW ζ i x) (rowW ζ j x) (eR k)) unitQ ∧
      ∫ x in unitQ, det3 (rowW ζ i x) (rowW ζ j x) (eR k) = 0 := by
  obtain ⟨φ, hφ, -, hl⟩ := hζ
  have h3p : (3 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]; exact ENNReal.ofReal_le_ofReal hp.le
  have mg : MemLp ζ.grad 3 (volume.restrict unitQ) := ζ.memLp_grad.mono_exponent h3p
  have mr : ∀ i, MemLp (rowW ζ i) 3 (volume.restrict unitQ) := fun i =>
    mg.mono ((continuous_rowcP i).comp_aestronglyMeasurable mg.1)
      (Eventually.of_forall fun x => norm_rowcP_le i _)
  have mc : ∀ v : Fin 3 → ℝ, MemLp (fun _ : Sp 3 => v) 3 (volume.restrict unitQ) := fun v =>
    memLp_const v
  -- the smooth maps
  let f : ℕ → Fin 3 → Sp 3 → ℝ := fun n i x => φ n x i
  have hf : ∀ n i, ContDiff ℝ (⊤ : ℕ∞) (f n i) := fun n i => (contDiff_pi.1 (hφ n).1) i
  have hsub : ∀ n i, support (f n i) ⊆ support (φ n) := fun n i x hx h0 =>
    hx (by change φ n x i = 0; rw [h0]; rfl)
  have hts : ∀ n i, tsupport (f n i) ⊆ tsupport (φ n) := fun n i => closure_mono (hsub n i)
  have hc : ∀ n i, HasCompactSupport (f n i) := fun n i =>
    (hφ n).2.1.of_isClosed_subset (isClosed_tsupport _) (hts n i)
  have hs : ∀ n i, tsupport (f n i) ⊆ unitQ := fun n i => (hts n i).trans (hφ n).2.2
  let g : ℕ → Fin 3 → Sp 3 → Fin 3 → ℝ := fun n i x k => pd k (f n i) x
  have hg : ∀ n i x, g n i x = row ((cP i).comp (fderiv ℝ (φ n) x)) := by
    intro n i x; funext k
    have h1 := (hasFDerivAt_pi'.1 (((hφ n).1.differentiable (by simp) x).hasFDerivAt)) i
    change fderiv ℝ (fun y => φ n y i) x (Pi.single k 1) = _
    rw [h1.fderiv]; simp [row, cP]
  have hgc : ∀ n i, Continuous (g n i) := fun n i =>
    continuous_pi fun k => (contDiff_pd (hf n i) k).continuous
  have hgs : ∀ n i, HasCompactSupport (g n i) := fun n i =>
    HasCompactSupport.intro (hc n i) fun x hx => pd_eq_zero (Ω := tsupport (f n i)) subset_rfl hx
  have mgn : ∀ n i, MemLp (g n i) 3 (volume.restrict unitQ) := fun n i =>
    ((hgc n i).memLp_of_hasCompactSupport (hgs n i)).restrict _
  have l3 : Tendsto (fun n => eLpNorm (fderiv ℝ (φ n) - ζ.grad) 3 (volume.restrict unitQ))
      atTop (𝓝 0) := by
    have hK : (volume.restrict unitQ) univ ^ (1 / (3 : ℝ≥0∞).toReal
        - 1 / (ENNReal.ofReal p).toReal) = 1 := by
      rw [Measure.restrict_apply_univ, volume_unitQ, ENNReal.one_rpow]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le)
      fun n => ?_
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict unitQ) h3p
      ((((hφ n).1.continuous_fderiv (by simp)).aestronglyMeasurable).sub ζ.memLp_grad.1)
    rwa [hK, mul_one] at this
  have lr : ∀ i, Tendsto (fun n => eLpNorm (fun x => g n i x - rowW ζ i x) 3
      (volume.restrict unitQ)) atTop (𝓝 0) := fun i =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l3 (fun _ => zero_le)
      fun n => eLpNorm_mono fun x => by
        rw [hg, rowW, ← rowcP_sub]; exact norm_rowcP_le i _
  have l0 : ∀ v : Fin 3 → ℝ, Tendsto (fun _ : ℕ => eLpNorm (fun _ : Sp 3 => v - v) 3
      (volume.restrict unitQ)) atTop (𝓝 0) := fun v => by simp
  refine ⟨fun i k => ?_, ?_, ?_, fun i j k => ?_⟩
  · -- one entry is a determinant with two constant rows
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin 3, ∀ v : Fin 3 → ℝ, det3 v (eR a) (eR b) = v k := by
      fin_cases k
      · exact ⟨1, 2, fun v => by simp [det3, eR]⟩
      · exact ⟨2, 0, fun v => by simp [det3, eR]⟩
      · exact ⟨0, 1, fun v => by simp [det3, eR]⟩
    have hz : ∀ n, ∫ x in unitQ, det3 (g n i x) (eR a) (eR b) = 0 := fun n => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hab]; exact congrFun (pd_eq_zero (hs n i) hx) k]
      have := integral_det3_pd_eq_zero (hf n i) (hc n i) (contDiff_coord3 a) (contDiff_coord3 b)
      simpa only [pd_coord] using this
    have ht := tendsto_integral_det3 (fun n => mgn n i) (fun _ => mc (eR a)) (fun _ => mc (eR b))
      (mr i) (mc (eR a)) (mc (eR b)) (lr i) (l0 _) (l0 _)
    have hi := integrable_det3 (mr i) (mc (eR a)) (mc (eR b))
    simp only [hz] at ht
    simp only [hab] at ht hi
    exact ⟨hi, (tendsto_nhds_unique ht tendsto_const_nhds)⟩
  · exact integrable_det3 ((mc _).add (mr 0)) ((mc _).add (mr 1)) ((mc _).add (mr 2))
  · have hz := fun n => integral_det_smooth (by rw [volume_unitQ]; simp) (hf n) (hc n) (hs n)
    have la : ∀ i, Tendsto (fun n => eLpNorm (fun x => (eR i + g n i x) - (eR i + rowW ζ i x)) 3
        (volume.restrict unitQ)) atTop (𝓝 0) := fun i => by
      simpa only [add_sub_add_left_eq_sub] using lr i
    have ht := tendsto_integral_det3 (fun n => (mc (eR 0)).add (mgn n 0))
      (fun n => (mc (eR 1)).add (mgn n 1)) (fun n => (mc (eR 2)).add (mgn n 2))
      ((mc _).add (mr 0)) ((mc _).add (mr 1)) ((mc _).add (mr 2)) (la 0) (la 1) (la 2)
    have h1 : volume.real unitQ = 1 := by simp [Measure.real, volume_unitQ]
    refine tendsto_nhds_unique ht ?_
    refine tendsto_const_nhds.congr fun n => ?_
    rw [← h1]; exact (hz n).symm
  · -- the minors
    have hz : ∀ n, ∫ x in unitQ, det3 (g n i x) (g n j x) (eR k) = 0 := fun n => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have : g n i x = 0 := pd_eq_zero (hs n i) hx
        rw [this]; simp [det3]]
      have := integral_det3_pd_eq_zero (hf n i) (hc n i) (hf n j) (contDiff_coord3 k)
      simpa only [pd_coord] using this
    have ht := tendsto_integral_det3 (fun n => mgn n i) (fun n => mgn n j) (fun _ => mc (eR k))
      (mr i) (mr j) (mc (eR k)) (lr i) (lr j) (l0 _)
    simp only [hz] at ht
    exact ⟨integrable_det3 (mr i) (mr j) (mc (eR k)), tendsto_nhds_unique ht tendsto_const_nhds⟩

/-- The adjugate of `1 + G`. -/
theorem adjugate_one_add (G : M3) (a b : Fin 3) : (1 + G).adjugate a b = (1 : M3) a b +
    ((G 0 0 + G 1 1 + G 2 2) * (1 : M3) a b - G a b) + det3 (G (b + 1)) (G (b + 2)) (eR a) := by
  rw [Matrix.adjugate_fin_three]
  fin_cases a <;> fin_cases b <;> simp [det3, eR] <;> ring

/-- The integral of the adjugate matrix of `1 + ∇ζ`. -/
theorem integral_adjugate {p : ℝ} (hp : 3 < p) (ζ : W1p 3 3 (ENNReal.ofReal p) unitQ)
    (hζ : IsW1p0 ζ) (a b : Fin 3) :
    IntegrableOn (fun x => (1 + gradM ζ x).adjugate a b) unitQ ∧
      ∫ x in unitQ, (1 + gradM ζ x).adjugate a b = (1 : M3) a b := by
  obtain ⟨h1, -, -, h4⟩ := integral_of_isW1p0 hp ζ hζ
  have er : ∀ i x, rowW ζ i x = gradM ζ x i := fun i x => funext fun k => rowW_apply ζ i k x
  simp only [er] at h1 h4
  have hv : volume.real unitQ = 1 := by simp [Measure.real, volume_unitQ]
  have add : ∀ {f g : Sp 3 → ℝ} {u v : ℝ}, (IntegrableOn f unitQ ∧ ∫ x in unitQ, f x = u) →
      (IntegrableOn g unitQ ∧ ∫ x in unitQ, g x = v) →
      (IntegrableOn (fun x => f x + g x) unitQ ∧ ∫ x in unitQ, f x + g x = u + v) :=
    fun hf hg => ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩
  have mul : ∀ {f : Sp 3 → ℝ} {u : ℝ} (s : ℝ), (IntegrableOn f unitQ ∧ ∫ x in unitQ, f x = u) →
      (IntegrableOn (fun x => s * f x) unitQ ∧ ∫ x in unitQ, s * f x = s * u) :=
    fun s hf => ⟨hf.1.const_mul s, by rw [integral_const_mul, hf.2]⟩
  have i0 : IntegrableOn (fun _ : Sp 3 => (1 : M3) a b) unitQ ∧
      ∫ _ in unitQ, (1 : M3) a b = (1 : M3) a b :=
    ⟨integrableOn_const (by rw [volume_unitQ]; simp), by rw [setIntegral_const, hv, one_smul]⟩
  have hs := add (add i0 (add (mul ((1 : M3) a b) (add (add (h1 0 0) (h1 1 1)) (h1 2 2)))
    (mul (-1) (h1 a b)))) (h4 (b + 1) (b + 2) a)
  have e : ∀ x, (1 + gradM ζ x).adjugate a b = (1 : M3) a b +
      ((1 : M3) a b * (gradM ζ x 0 0 + gradM ζ x 1 1 + gradM ζ x 2 2) + -1 * gradM ζ x a b) +
      det3 (gradM ζ x (b + 1)) (gradM ζ x (b + 2)) (eR a) := fun x => by
    rw [adjugate_one_add]; ring
  simp only [e]
  refine ⟨hs.1, hs.2.trans ?_⟩
  ring

/-! ### Jensen's inequality for `H` -/

/-- The scalar product of matrices. -/
def ip (A B : M3) : ℝ := ∑ i, ∑ j, A i j * B i j

theorem ip_le (A B : M3) : ip A B ≤ frob A * frob B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun z => A z.1 z.2) (fun z => B z.1 z.2)
  have h2 : ip A B ^ 2 ≤ (frob A * frob B) ^ 2 := by
    rw [mul_pow, frob_sq, frob_sq, ip]
    simpa only [Fintype.sum_prod_type] using h
  exact le_of_sq_le_sq h2 (mul_nonneg (frob_nonneg _) (frob_nonneg _))

theorem frob_pos {F : M3} (hF : 0 < F.det) : 0 < frob F := by
  refine (frob_nonneg F).lt_of_ne fun h => ?_
  have h2 : ∀ i j, F i j = 0 := fun i j => by
    have := abs_le_frob F i j
    rw [← h] at this; exact abs_nonpos_iff.1 this
  have : F = 0 := by ext i j; exact h2 i j
  rw [this, Matrix.det_zero] at hF
  exact lt_irrefl _ hF

/-- The tangent of `|·|^r` at `X`. -/
theorem tangent_rpow_le {r : ℝ} (hr : 1 ≤ r) {X Y : M3} (hX : 0 < frob X) :
    frob X ^ r * (1 + r * (ip X Y / frob X ^ 2 - 1)) ≤ frob Y ^ r := by
  have h2 : ip X Y / frob X ^ 2 ≤ frob Y / frob X := by
    rw [div_le_div_iff₀ (by positivity) hX]
    nlinarith [mul_le_mul_of_nonneg_right (ip_le X Y) hX.le]
  have h3 := one_add_mul_self_le_rpow_one_add (s := frob Y / frob X - 1)
    (by linarith [div_nonneg (frob_nonneg Y) hX.le]) hr
  rw [add_sub_cancel, Real.div_rpow (frob_nonneg Y) hX.le, le_div_iff₀ (by positivity)] at h3
  calc _ ≤ frob X ^ r * (1 + r * (frob Y / frob X - 1)) := by gcongr
    _ ≤ _ := by linarith

theorem frob_adjugate_pos {F : M3} (hF : 0 < F.det) : 0 < frob F.adjugate := by
  refine frob_pos ?_
  rw [Matrix.det_adjugate]; positivity

/-- The tangent of `H` at `F`, as a function of `D ζ = G`, of the adjugate matrix of `I + G` and of
`det (I + G)`. -/
theorem tangent_le {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) {F G : M3} (hF : 0 < F.det) :
    ENNReal.ofReal (frob F ^ p * (1 + p * (ip F (F * G) / frob F ^ 2))
      + frob F.adjugate ^ (sc : ℝ) * (1 + (sc : ℝ) *
        (ip F.adjugate ((1 + G).adjugate * F.adjugate) / frob F.adjugate ^ 2 - 1))
      + F.det ^ (-q) * (1 - q * ((1 + G).det - 1))) ≤ H p sc q (F * (1 + G)) := by
  by_cases hd : 0 < (F * (1 + G)).det
  swap
  · rw [H_of_nonpos hd]; exact le_top
  rw [H_of_pos hd]
  refine ENNReal.ofReal_le_ofReal (add_le_add (add_le_add ?_ ?_) ?_)
  · have f0 := frob_pos hF
    set A := F * (1 + G) with hA
    have e1 : ip F A = frob F ^ 2 + ip F (F * G) := by
      rw [hA, mul_add, mul_one, frob_sq]
      simp only [ip, Matrix.add_apply, mul_add, Finset.sum_add_distrib, pow_two]
    have h1 := ip_le F A
    have h2 : ip F (F * G) / frob F ^ 2 ≤ frob A / frob F - 1 := by
      rw [div_le_iff₀ (by positivity)]
      have : (frob A / frob F - 1) * frob F ^ 2 = frob F * frob A - frob F ^ 2 := by
        field_simp
      rw [this]; linarith
    have h3 := one_add_mul_self_le_rpow_one_add (s := frob A / frob F - 1)
      (by linarith [div_nonneg (frob_nonneg A) f0.le]) hp
    rw [add_sub_cancel, Real.div_rpow (frob_nonneg A) f0.le, le_div_iff₀ (by positivity)] at h3
    calc _ ≤ frob F ^ p * (1 + p * (frob A / frob F - 1)) := by gcongr
      _ ≤ _ := by linarith
  · rw [← Matrix.adjugate_mul_distrib]
    exact tangent_rpow_le sc.2 (frob_adjugate_pos hF)
  · rw [Matrix.det_mul] at hd ⊢
    have hJ : 0 < (1 + G).det := pos_of_mul_pos_right hd hF.le
    rw [Real.mul_rpow hF.le hJ.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hF.le _)
    rw [Real.rpow_def_of_pos hJ]
    have h1 := Real.add_one_le_exp (Real.log (1 + G).det * -q)
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hJ) hq.le
    linarith

theorem ofReal_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h1 : ∫ x, f x ∂μ ≤ ∫ x, max (f x) 0 ∂μ :=
    integral_mono hf hf.pos_part fun x => le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (Eventually.of_forall fun x =>
    le_max_right _ _)]
  refine lintegral_congr fun x => ?_
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- **`Z_p H (F) = H (F)` on `GL⁺(3)`**, for `p > 3` and `q > 0`. -/
theorem cellZ_H {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 3 < p) (hq : 0 < q) {F : M3} (hF : 0 < F.det) :
    cellZ p (H p sc q) F = H p sc q F := by
  refine le_antisymm ?_ (le_iInf₂ fun ζ hζ => ?_)
  · -- the competitor `ζ = 0`
    let z : W1p 3 3 (ENNReal.ofReal p) unitQ :=
      { toFun := 0, grad := 0, memLp := MemLp.zero, memLp_grad := MemLp.zero,
        weak := fun _ _ _ _ _ => by simp }
    have hz : IsW1p0 z := ⟨fun _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
      by simp [z], by simp [z]⟩
    refine (iInf₂_le z hz).trans (le_of_eq ?_)
    have : ∀ x, gradM z x = 0 := fun x => by simp [gradM, z]
    simp only [cellEnergy, this, add_zero, mul_one, lintegral_const, Measure.restrict_apply_univ,
      volume_unitQ]
  · obtain ⟨h1, h2, h3, -⟩ := integral_of_isW1p0 hp ζ hζ
    have eip : ∀ x, ip F (F * gradM ζ x) = ∑ i, ∑ j, ∑ l, F i j * F i l * rowW ζ l x j := by
      intro x
      simp only [ip, Matrix.mul_apply, Finset.mul_sum, rowW_apply, mul_assoc]
    have i1 : IntegrableOn (fun x => ip F (F * gradM ζ x)) unitQ := by
      simp only [eip]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun l _ => (h1 l j).1.const_mul _
    have e1 : ∫ x in unitQ, ip F (F * gradM ζ x) = 0 := by
      simp only [eip]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun l _ => (h1 l j).1.const_mul _]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
        (h1 l j).1.const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_finsetSum _ fun l _ => (h1 l j).1.const_mul _]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [integral_const_mul, (h1 l j).2, mul_zero]
    simp only [← det_one_add_gradM] at h2 h3
    -- the cofactors
    set C := F.adjugate with hC
    have c0 : 0 < frob C := frob_adjugate_pos hF
    have eC : ∀ K : M3, ip C (K * C) = ∑ i, ∑ j, ∑ l, C i j * C l j * K i l := fun K => by
      simp only [ip, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by ring
    have hA := integral_adjugate hp ζ hζ
    have i4 : IntegrableOn (fun x => ip C ((1 + gradM ζ x).adjugate * C)) unitQ := by
      simp only [eC]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun l _ => (hA i l).1.const_mul _
    have e4 : ∫ x in unitQ, ip C ((1 + gradM ζ x).adjugate * C) = frob C ^ 2 := by
      have e5 : frob C ^ 2 = ip C ((1 : M3) * C) := by
        rw [one_mul, frob_sq]; simp only [ip, pow_two]
      rw [e5]
      simp only [eC]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun l _ => (hA i l).1.const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
        (hA i l).1.const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun l _ => (hA i l).1.const_mul _]
      exact Finset.sum_congr rfl fun l _ => by rw [integral_const_mul, (hA i l).2]
    -- the affine function
    set c₁ := frob F ^ p with hc₁
    set c₂ := frob C ^ (sc : ℝ) with hc₂
    set c₃ := F.det ^ (-q) with hc₃
    have ea : ∀ x, c₁ * (1 + p * (ip F (F * gradM ζ x) / frob F ^ 2))
        + c₂ * (1 + (sc : ℝ) * (ip C ((1 + gradM ζ x).adjugate * C) / frob C ^ 2 - 1))
        + c₃ * (1 - q * ((1 + gradM ζ x).det - 1)) =
        (c₁ + c₂ * (1 - (sc : ℝ)) + c₃ * (1 + q)) + c₁ * p / frob F ^ 2 *
          ip F (F * gradM ζ x) + (-(c₃ * q)) * (1 + gradM ζ x).det +
          c₂ * (sc : ℝ) / frob C ^ 2 * ip C ((1 + gradM ζ x).adjugate * C) := fun x => by ring
    have i0 : IntegrableOn (fun _ : Sp 3 => c₁ + c₂ * (1 - (sc : ℝ)) + c₃ * (1 + q)) unitQ :=
      integrableOn_const (by rw [volume_unitQ]; simp)
    have i2 := i1.const_mul (c₁ * p / frob F ^ 2)
    have i3 := h2.const_mul (-(c₃ * q))
    have i5 := i4.const_mul (c₂ * (sc : ℝ) / frob C ^ 2)
    have hv : volume.real unitQ = 1 := by simp [Measure.real, volume_unitQ]
    have key : ∫ x in unitQ, (c₁ * (1 + p * (ip F (F * gradM ζ x) / frob F ^ 2))
        + c₂ * (1 + (sc : ℝ) * (ip C ((1 + gradM ζ x).adjugate * C) / frob C ^ 2 - 1))
        + c₃ * (1 - q * ((1 + gradM ζ x).det - 1))) = Hr p sc q F := by
      simp only [ea]
      refine (integral_add ((i0.add i2).add i3) i5).trans ?_
      have e6 := integral_add_add i0 i2 i3
      have e7 : c₂ * (sc : ℝ) / frob C ^ 2 * frob C ^ 2 = c₂ * (sc : ℝ) :=
        div_mul_cancel₀ _ (by positivity)
      rw [integral_const_mul, e4, e7]
      refine (congrArg (· + c₂ * (sc : ℝ)) e6).trans ?_
      rw [integral_const_mul, integral_const_mul, e1, h3, setIntegral_const, hv, Hr, cofN]
      simp only [smul_eq_mul]; ring
    have ii : IntegrableOn (fun x => c₁ * (1 + p * (ip F (F * gradM ζ x) / frob F ^ 2))
        + c₂ * (1 + (sc : ℝ) * (ip C ((1 + gradM ζ x).adjugate * C) / frob C ^ 2 - 1))
        + c₃ * (1 - q * ((1 + gradM ζ x).det - 1))) unitQ := by
      simp only [ea]; exact ((i0.add i2).add i3).add i5
    rw [H_of_pos hF, ← key]
    exact (ofReal_integral_le ii).trans (lintegral_mono fun x => tangent_le (by linarith) hq hF)

/-- **The hypotheses of the main theorem are satisfied by `W = H`**, for every `p, q` of the
regime. -/
theorem corollary_hypotheses_H {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : Regime p sc q) :
    Bounds p sc q (H p sc q) ∧ ∀ F : M3, 0 < F.det → cellZ p (H p sc q) F = H p sc q F :=
  ⟨bounds_H p sc q, fun _ hF => cellZ_H hreg.three_lt hreg.2.1 hF⟩

end DetCofPos
