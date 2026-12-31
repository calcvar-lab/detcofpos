import DetCofPos.Analysis.Injective
import DetCofPos.Compat

/-!
# Injective maps that are bi-Lipschitz on closed pieces

`PieceMap Ω U f F ℓ L`: `f` is a bijection from the open set `Ω` onto the open set `U`; near every
point of `Ω`, two consecutive closed pieces `F j`, `F (j+1)` cover `Ω`; and
`ℓ j |x - y| ≤ |f x - f y| ≤ L j |x - y|` on `F j`, for the Euclidean distance.

* `PieceMap.locLip`: `f` is locally Lipschitz.
* `PieceMap.fderiv_bounds`: bounds of the derivative in the interior of a piece.
* `PieceMap.ae_sgn_eq_one`: if `U` is connected and `f` is the identity on a nonempty open set,
  then `det Df > 0` almost everywhere. The sign of the Jacobian, seen on `U`, has a zero weak
  gradient by the Piola identity and the area formula, so it is constant.
* `PieceMap.exists_invData`: the data needed for the composition with `f⁻¹`.

This is used for the source map `A` and for the target map `Θ` of [CT].
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-! ### The Euclidean norm and the sup norm -/

theorem norm_le_eN (x : Sp 3) : ‖x‖ ≤ eN x := by
  refine (pi_norm_le_iff_of_nonneg (eN_nonneg _)).2 fun i => ?_
  refine abs_le_of_sq_le_sq ?_ (eN_nonneg x)
  rw [eN_sq]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem eN_le_two_mul_norm (x : Sp 3) : eN x ≤ 2 * ‖x‖ := by
  have h1 : ∀ i, x i ^ 2 ≤ ‖x‖ ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [eN_sq]
  nlinarith [h1 0, h1 1, h1 2, sq_nonneg ‖x‖]

/-- `ℓ |x - y| ≤ |f x - f y| ≤ L |x - y|` on `E`, for the Euclidean distance. -/
def Bi (ℓ L : ℝ) (f : Sp 3 → Sp 3) (E : Set (Sp 3)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ℓ * eN (x - y) ≤ eN (f x - f y) ∧ eN (f x - f y) ≤ L * eN (x - y)

/-- Bounds of the derivative at an interior point. -/
theorem Bi.eN_fderiv {ℓ L : ℝ} {f : Sp 3 → Sp 3} {E : Set (Sp 3)} (h : Bi ℓ L f E) {x : Sp 3}
    (hx : x ∈ interior E) (hd : DifferentiableAt ℝ f x) (v : Sp 3) :
    ℓ * eN v ≤ eN (fderiv ℝ f x v) ∧ eN (fderiv ℝ f x v) ≤ L * eN v := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have h3 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    exact h3.comp_hasDerivAt (0 : ℝ) h1
  have h3 := (continuous_eN.tendsto _).comp h2.tendsto_slope_zero
  have h4 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ℓ * eN v ≤ eN (t⁻¹ • (f (x + t • v) - f x)) ∧
      eN (t⁻¹ • (f (x + t • v) - f x)) ≤ L * eN v := by
    have h5 : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ E := by
      have : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
        have := h1.continuousAt.tendsto; rwa [zero_smul, add_zero] at this
      exact this.eventually (mem_interior_iff_mem_nhds.1 hx)
    filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < |t| := abs_pos.2 ht0
    have h6 := h _ ht x (interior_subset hx)
    rw [add_sub_cancel_left, eN_smul] at h6
    rw [eN_smul, abs_inv]
    constructor
    · rw [le_inv_mul_iff₀ ht0']; linarith [h6.1]
    · rw [inv_mul_le_iff₀ ht0']; linarith [h6.2]
  have h5 : Tendsto (fun t : ℝ => eN (t⁻¹ • (f (x + t • v) - f x))) (𝓝[≠] 0)
      (𝓝 (eN (fderiv ℝ f x v))) := by
    refine h3.congr fun t => ?_
    simp only [comp_apply, zero_add, zero_smul, add_zero]
  exact ⟨ge_of_tendsto h5 (h4.mono fun t ht => ht.1), le_of_tendsto h5 (h4.mono fun t ht => ht.2)⟩

/-- Bounds for a linear map with `ℓ |v| ≤ |L v| ≤ L |v|`. -/
theorem bounds_of_eN {ℓ L : ℝ} (hℓ : 0 < ℓ) {A : Mat 3 3}
    (h : ∀ v : Sp 3, ℓ * eN v ≤ eN (A v) ∧ eN (A v) ≤ L * eN v) :
    A.det ≠ 0 ∧ ‖A‖ ≤ 2 * L ∧ ‖A.inverse‖ ≤ 2 / ℓ := by
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
    have h1 := (h v).1
    have h2 : A v = 0 := hv0
    rw [h2, eN_eq_zero.2 rfl] at h1
    nlinarith [eN_pos hv]
  have hL : 0 ≤ L := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Sp 3)
    have h1 := h v
    have h2 := eN_pos hv
    by_contra hne
    nlinarith [h1.1, h1.2, mul_pos hℓ h2]
  refine ⟨hdet, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_⟩
  · calc ‖A v‖ ≤ eN (A v) := norm_le_eN _
      _ ≤ L * eN v := (h v).2
      _ ≤ L * (2 * ‖v‖) := by gcongr; exact eN_le_two_mul_norm v
      _ = 2 * L * ‖v‖ := by ring
  · have h1 := (h (A.inverse w)).1
    rw [apply_inverse_apply hdet] at h1
    calc ‖A.inverse w‖ ≤ eN (A.inverse w) := norm_le_eN _
      _ ≤ eN w / ℓ := by rw [le_div_iff₀ hℓ]; linarith
      _ ≤ 2 * ‖w‖ / ℓ := by gcongr; exact eN_le_two_mul_norm w
      _ = 2 / ℓ * ‖w‖ := by ring

/-! ### Weak gradients and almost everywhere equality -/

theorem memLp_zero_const {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (p : ℝ≥0∞) (μ : Measure X) : MemLp (fun _ : X => (0 : E)) p μ := MemLp.zero'

theorem eLpNorm_zero_sub {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (p : ℝ≥0∞) (μ : Measure X) : eLpNorm (fun _ : X => (0 : E) - 0) p μ = 0 := by
  simp only [sub_zero]; exact eLpNorm_zero'

/-- A function with a zero weak gradient is locally constant almost everywhere. -/
theorem ae_const_of_weakGrad_zero {U : Set (Sp 3)} (hU : IsOpen U) {s : Sp 3 → Tgt 1}
    (hs : ∀ K ⊆ U, IsCompact K → MemLp s (ENNReal.ofReal 4) (volume.restrict K))
    (h : HasWeakGrad U s fun _ => 0) {z : Sp 3} (hz : z ∈ U) :
    ∃ c : Tgt 1, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ∀ᵐ y, y ∈ V → s y = c := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU z hz
  have hK : closedBall z (R / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨w, hw, hwe⟩ := exists_continuous_ae_eq (N := 3) (p := 4) (by norm_num) hU hs
    (fun K _ _ => memLp_zero_const _ _) h (isCompact_closedBall z (R / 2)) hK
  rw [ae_restrict_iff' measurableSet_closedBall] at hwe
  have hW : WLoc (ENNReal.ofReal 4) (ball z (R / 2)) w fun _ => 0 := by
    refine ⟨hw.continuousOn, fun K _ _ => memLp_zero_const _ _,
      (h.mono (ball_subset_closedBall.trans hK)).congr_ae ?_⟩
    filter_upwards [hwe] with y hy hyB using (hy (ball_subset_closedBall hyB)).symm
  refine ⟨w z, ball z (R / 4), isOpen_ball, mem_ball_self (by positivity),
    (ball_subset_ball (by linarith)).trans hball, ?_⟩
  filter_upwards [hwe] with y hy hyB
  rw [← hy (ball_subset_closedBall (ball_subset_ball (by linarith) hyB))]
  have h1 := hW.morrey (by norm_num) isOpen_ball (c := z) (ρ := R / 4) (by positivity)
    (closedBall_subset_ball (by linarith)) (0 : Mat 1 3) hyB (mem_ball_self (by positivity))
  rw [eLpNorm_zero_sub, mul_zero, nonpos_iff_eq_zero, enorm_eq_zero] at h1
  simp only [FunLike.coe_zero, Pi.zero_apply, sub_zero] at h1
  exact sub_eq_zero.1 h1

/-! ### Piecewise bi-Lipschitz maps -/

/-- An injective map from `Ω` onto `U`, bi-Lipschitz on closed pieces. -/
structure PieceMap (Ω U : Set (Sp 3)) (f : Sp 3 → Sp 3) (F : ℕ → Set (Sp 3)) (ℓ L : ℕ → ℝ) :
    Prop where
  isOpen_dom : IsOpen Ω
  isOpen_img : IsOpen U
  injOn : InjOn f Ω
  image : f '' Ω = U
  closed : ∀ j, IsClosed (F j)
  null : ∀ j, volume (F j \ interior (F j)) = 0
  pos : ∀ j, 0 < ℓ j
  bi : ∀ j, Bi (ℓ j) (L j) f (F j)
  cover : ∀ x ∈ Ω, ∃ j, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ F j ∪ F (j + 1)
  proper : ∀ K ⊆ U, IsCompact K → ∃ L ⊆ Ω, IsCompact L ∧ ∀ x ∈ Ω, f x ∈ K → x ∈ L

namespace PieceMap

variable {Ω U : Set (Sp 3)} {f : Sp 3 → Sp 3} {F : ℕ → Set (Sp 3)} {ℓ L : ℕ → ℝ}

theorem L_nonneg {ℓ L : ℝ} (hℓ : 0 < ℓ) {f : Sp 3 → Sp 3} {E : Set (Sp 3)} (h : Bi ℓ L f E)
    {x y : Sp 3} (hx : x ∈ E) (hy : y ∈ E) (hne : x ≠ y) : 0 < L := by
  have h1 := h x hx y hy
  have h2 := eN_pos (sub_ne_zero.2 hne)
  by_contra hL
  nlinarith [mul_pos hℓ h2, h1.1, h1.2]

/-- The map is locally Lipschitz. -/
theorem locLip (h : PieceMap Ω U f F ℓ L) : LocLip Ω f := by
  intro x hx
  obtain ⟨j, V, hV, hxV, hVF⟩ := h.cover x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x hxV
  set C : ℝ := max (|L j|) (|L (j + 1)|) with hC
  have hC0 : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
  have c1 : L j ≤ C := (le_abs_self _).trans (le_max_left _ _)
  have c2 : L (j + 1) ≤ C := (le_abs_self _).trans (le_max_right _ _)
  have mixed : ∀ y ∈ ball x ε, ∀ z ∈ ball x ε, y ∈ F j → z ∈ F (j + 1) →
      eN (f y - f z) ≤ C * eN (y - z) := by
    intro y hy z hz hyF hzF
    have hseg : segment ℝ y z ⊆ ball x ε := (convex_ball x ε).segment_subset hy hz
    obtain ⟨w, hw, hw1, hw2⟩ := isPreconnected_closed_iff.1 (convex_segment y z).isPreconnected
      (F j) (F (j + 1)) (h.closed j) (h.closed (j + 1)) (hseg.trans (hball.trans hVF))
      ⟨y, left_mem_segment ℝ y z, hyF⟩ ⟨z, right_mem_segment ℝ y z, hzF⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    have e1 : y - (a • y + b • z) = b • (y - z) := by
      rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
    have e2 : a • y + b • z - z = a • (y - z) := by
      rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel
    have h1 := (h.bi j y hyF _ hw1).2
    have h2 := (h.bi (j + 1) _ hw2 z hzF).2
    rw [e1, eN_smul, abs_of_nonneg hb] at h1
    rw [e2, eN_smul, abs_of_nonneg ha] at h2
    have h0 := eN_nonneg (y - z)
    calc eN (f y - f z) ≤ eN (f y - f (a • y + b • z)) + eN (f (a • y + b • z) - f z) :=
          eN_sub_le _ _ _
      _ ≤ L j * (b * eN (y - z)) + L (j + 1) * (a * eN (y - z)) := add_le_add h1 h2
      _ ≤ C * (b * eN (y - z)) + C * (a * eN (y - z)) := by gcongr
      _ = C * ((a + b) * eN (y - z)) := by ring
      _ = C * eN (y - z) := by rw [hab, one_mul]
  have key : ∀ y ∈ ball x ε, ∀ z ∈ ball x ε, eN (f y - f z) ≤ C * eN (y - z) := by
    intro y hy z hz
    have h0 := eN_nonneg (y - z)
    rcases hVF (hball hy) with hyF | hyF <;> rcases hVF (hball hz) with hzF | hzF
    · exact (h.bi j y hyF z hzF).2.trans (by gcongr)
    · exact mixed y hy z hz hyF hzF
    · rw [eN_sub_comm (f y), eN_sub_comm y]; exact mixed z hz y hy hzF hyF
    · exact (h.bi (j + 1) y hyF z hzF).2.trans (by gcongr)
  refine ⟨(2 * C).toNNReal, ball x ε, ball_mem_nhds x hε, LipschitzOnWith.of_dist_le_mul
    fun y hy z hz => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  calc ‖f y - f z‖ ≤ eN (f y - f z) := norm_le_eN _
    _ ≤ C * eN (y - z) := key y hy z hz
    _ ≤ C * (2 * ‖y - z‖) := by gcongr; exact eN_le_two_mul_norm _
    _ = 2 * C * ‖y - z‖ := by ring

/-- The points in the interior of a piece where the map is differentiable. -/
def good (Ω : Set (Sp 3)) (f : Sp 3 → Sp 3) (F : ℕ → Set (Sp 3)) : Set (Sp 3) :=
  Ω ∩ (⋃ j, interior (F j)) ∩ {x | DifferentiableAt ℝ f x}

theorem measurableSet_good (h : PieceMap Ω U f F ℓ L) : MeasurableSet (good Ω f F) :=
  (h.isOpen_dom.inter (isOpen_iUnion fun _ => isOpen_interior)).measurableSet.inter
    (measurableSet_of_differentiableAt ℝ f)

theorem volume_good (h : PieceMap Ω U f F ℓ L) : volume (Ω \ good Ω f F) = 0 := by
  have h1 := (ae_restrict_iff' h.isOpen_dom.measurableSet).1
    (h.locLip.ae_differentiableAt h.isOpen_dom)
  refine measure_mono_null (t := (⋃ j, F j \ interior (F j)) ∪
    {x | ¬ (x ∈ Ω → DifferentiableAt ℝ f x)}) (fun x hx => ?_)
    (measure_union_null (measure_iUnion_null fun j => h.null j) h1)
  by_cases hd : DifferentiableAt ℝ f x
  · refine Or.inl ?_
    obtain ⟨j, V, -, hxV, hVF⟩ := h.cover x hx.1
    have hne : ∀ i, x ∉ interior (F i) := fun i hi =>
      hx.2 ⟨⟨hx.1, mem_iUnion.2 ⟨i, hi⟩⟩, hd⟩
    rcases hVF hxV with h2 | h2
    · exact mem_iUnion.2 ⟨j, h2, hne j⟩
    · exact mem_iUnion.2 ⟨j + 1, h2, hne (j + 1)⟩
  · exact Or.inr fun hcon => hd (hcon hx.1)

/-- Bounds of the derivative in the interior of a piece. -/
theorem fderiv_bounds (h : PieceMap Ω U f F ℓ L) {j : ℕ} {x : Sp 3} (hx : x ∈ interior (F j))
    (hd : DifferentiableAt ℝ f x) : (fderiv ℝ f x).det ≠ 0 ∧ ‖fderiv ℝ f x‖ ≤ 2 * L j ∧
      ‖(fderiv ℝ f x).inverse‖ ≤ 2 / ℓ j :=
  bounds_of_eN (h.pos j) fun v => (h.bi j).eN_fderiv hx hd v

theorem det_ne_zero (h : PieceMap Ω U f F ℓ L) {x : Sp 3} (hx : x ∈ good Ω f F) :
    (fderiv ℝ f x).det ≠ 0 := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx.1.2
  exact (h.fderiv_bounds hj hx.2).1

theorem isCompact_preimage (h : PieceMap Ω U f F ℓ L) {K : Set (Sp 3)} (hKU : K ⊆ U)
    (hK : IsCompact K) : IsCompact (Ω ∩ f ⁻¹' K) := by
  obtain ⟨C, hCΩ, hC, hCK⟩ := h.proper K hKU hK
  have e : Ω ∩ f ⁻¹' K = C ∩ f ⁻¹' K := by
    ext x
    exact ⟨fun hx => ⟨hCK x hx.1 hx.2, hx.2⟩, fun hx => ⟨hCΩ hx.1, hx.2⟩⟩
  rw [e]
  exact hC.of_isClosed_subset ((h.locLip.continuousOn.mono hCΩ).preimage_isClosed_of_isClosed
    hC.isClosed hK.isClosed) inter_subset_left

theorem left_inv (h : PieceMap Ω U f F ℓ L) {x : Sp 3} (hx : x ∈ Ω) : invFunOn f Ω (f x) = x :=
  h.injOn.leftInvOn_invFunOn hx

theorem ae_mem_image (h : PieceMap Ω U f F ℓ L) : ∀ᵐ z, z ∈ U → z ∈ f '' good Ω f F := by
  have h1 := h.locLip.volume_image_null (Z := Ω \ good Ω f F) sdiff_subset h.volume_good
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) h1
  simp only [mem_ofPred_eq, Classical.not_imp] at hz
  obtain ⟨x, hx, rfl⟩ := h.image.symm ▸ hz.1
  exact ⟨x, ⟨hx, fun hx' => hz.2 ⟨x, hx', rfl⟩⟩, rfl⟩

/-- The sign of the Jacobian, as a function on the image. -/
noncomputable def sgn (Ω : Set (Sp 3)) (f : Sp 3 → Sp 3) (z : Sp 3) : ℝ :=
  Real.sign (fderiv ℝ f (invFunOn f Ω z)).det

theorem sgn_apply (h : PieceMap Ω U f F ℓ L) {x : Sp 3} (hx : x ∈ Ω) :
    sgn Ω f (f x) = Real.sign (fderiv ℝ f x).det := by rw [sgn, h.left_inv hx]

theorem abs_mul_sign (a : ℝ) : |a| * Real.sign a = a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [abs_of_neg ha, Real.sign_of_neg ha]; ring
  · simp
  · rw [abs_of_pos ha, Real.sign_of_pos ha]; ring

theorem integrableOn_sgn (h : PieceMap Ω U f F ℓ L) {K : Set (Sp 3)} (hKU : K ⊆ U)
    (hK : IsCompact K) : IntegrableOn (sgn Ω f) K := by
  have hC := h.isCompact_preimage hKU hK
  have := isFiniteMeasure_compact hC
  set E := good Ω f F ∩ (Ω ∩ f ⁻¹' K) with hE
  have hEm : MeasurableSet E := h.measurableSet_good.inter hC.measurableSet
  obtain ⟨M, hM⟩ := h.locLip.exists_bound hC inter_subset_left
  have hdet : IntegrableOn (fun x => (fderiv ℝ f x).det) (Ω ∩ f ⁻¹' K) := by
    refine Measure.integrableOn_of_bounded (M := 6 * |M| ^ 3) hC.measure_lt_top.ne
      (continuous_clmDet.measurable.comp (measurable_fderiv ℝ f)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hC.measurableSet] with x hx
    refine (abs_det_le _).trans ?_
    gcongr; exact (hM x hx).trans (le_abs_self M)
  have h1 : IntegrableOn (sgn Ω f) (f '' E) := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hEm
      (fun x hx => hx.1.2.hasFDerivAt.hasFDerivWithinAt)
      (h.injOn.mono fun x hx => hx.1.1.1)]
    refine (hdet.mono_set inter_subset_right).congr_fun (fun x hx => ?_) hEm
    simp only [h.sgn_apply hx.1.1.1, smul_eq_mul, abs_mul_sign]
  refine h1.mono_set_ae ?_
  filter_upwards [h.ae_mem_image] with y hy hyK
  obtain ⟨x, hxD, rfl⟩ := hy (hKU hyK)
  exact ⟨x, ⟨hxD, hxD.1.1, hyK⟩, rfl⟩

/-- The integral of `∂_j φ (f) det Df` vanishes. -/
theorem integral_fderiv_comp_mul_det (h : PieceMap Ω U f F ℓ L) {φ : Sp 3 → ℝ}
    (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : HasCompactSupport φ) (h3 : tsupport φ ⊆ U) (j : Fin 3) :
    ∫ x in Ω, fderiv ℝ φ (f x) (Pi.single j 1) * (fderiv ℝ f x).det = 0 := by
  have hC := h.isCompact_preimage h3 h2.isCompact
  obtain ⟨χ, c1, c2, c3, -, c5⟩ := DetCofPos.exists_cutoff hC h.isOpen_dom inter_subset_left
  have key : ∀ x ∈ Ω, f x ∈ tsupport φ → χ x = 1 ∧ fderiv ℝ χ x = 0 := by
    intro x hx hxK
    have hx1 : ∀ᶠ y in 𝓝 x, χ y = 1 := eventually_nhdsSet_iff_forall.1 c5 x ⟨hx, hxK⟩
    have e : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hx1
    exact ⟨hx1.self_of_nhds, by rw [e.fderiv_eq]; simp⟩
  have f0 : ∀ y ∉ tsupport φ, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have f1 : ∀ y ∉ tsupport φ, fderiv ℝ φ y = 0 := fun y hy => by
    by_contra hne
    exact hy (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
  have hone : WLoc 3 Ω (fun _ => (fun _ => 1 : Tgt 1)) fun _ => 0 := by
    refine (wloc_of_contDiff 3 Ω (contDiff_const (c := (fun _ => 1 : Tgt 1)) :
      ContDiff ℝ 1 fun _ : Sp 3 => (fun _ => 1 : Tgt 1))).congr (fun _ _ => rfl) fun x _ => ?_
    simp
  have P := piola_identity le_rfl h.isOpen_dom (h.locLip.wloc 3) hone h1 c1 c2 c3 j
  have hSm : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have e2 : ∫ x in tsupport χ, φ (f x) * (1 : ℝ) * fderiv ℝ χ x (cofv j (fderiv ℝ f x)) = 0 := by
    rw [setIntegral_congr_fun hSm (g := fun _ => (0 : ℝ)) fun x hx => ?_, integral_zero]
    by_cases hxK : f x ∈ tsupport φ
    · simp only [(key x (c3 hx) hxK).2, FunLike.coe_zero, Pi.zero_apply, mul_zero]
    · simp only [f0 _ hxK, zero_mul]
  simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero, integral_zero, zero_add] at P
  rw [e2, zero_add] at P
  rw [← P, ← integral_indicator hSm, ← integral_indicator h.isOpen_dom.measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ω
  · by_cases hxK : f x ∈ tsupport φ
    · have hxS : x ∈ tsupport χ := subset_tsupport χ (by
        rw [mem_support, (key x hx hxK).1]; exact one_ne_zero)
      simp only [indicator_of_mem hx, indicator_of_mem hxS, (key x hx hxK).1, mul_one]
    · rw [indicator_of_mem hx, f1 _ hxK]
      by_cases hxS : x ∈ tsupport χ
      · rw [indicator_of_mem hxS, f1 _ hxK]; simp
      · rw [indicator_of_notMem hxS]; simp
  · rw [indicator_of_notMem hx, indicator_of_notMem fun h' => hx (c3 h')]

/-- The sign of the Jacobian has a zero weak gradient on the image. -/
theorem hasWeakGrad_sgn (h : PieceMap Ω U f F ℓ L) :
    HasWeakGrad U (fun z => (fun _ => sgn Ω f z : Tgt 1)) fun _ => 0 := by
  have hDm := h.measurableSet_good
  refine hasWeakGrad_of_basis (fun K hKU hK => ?_) (fun K _ hK => ?_) fun φ h1 h2 h3 j k => ?_
  · have := (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ).integrable_comp
      (h.integrableOn_sgn hKU hK)
    exact this
  · exact memLp_one_iff_integrable.1 (memLp_zero_const 1 (volume.restrict K))
  · have f1 : ∀ y ∉ U, fderiv ℝ φ y = 0 := fun y hy => by
      by_contra hne
      exact hy (h3 (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
    have e1 : ∫ z, fderiv ℝ φ z (Pi.single j 1) * sgn Ω f z
        = ∫ z in f '' good Ω f F, fderiv ℝ φ z (Pi.single j 1) * sgn Ω f z := by
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
      filter_upwards [h.ae_mem_image] with z hz hzD
      rw [f1 z fun hU => hzD (hz hU)]; simp
    have e2 : ∫ x in good Ω f F, fderiv ℝ φ (f x) (Pi.single j 1) * (fderiv ℝ f x).det
        = ∫ x in Ω, fderiv ℝ φ (f x) (Pi.single j 1) * (fderiv ℝ f x).det := by
      refine setIntegral_congr_set ?_
      refine (LE.le.eventuallyLE fun x hx => hx.1.1).antisymm ?_
      exact ae_le_set.2 h.volume_good
    simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero, integral_zero, neg_zero]
    rw [e1, integral_image_eq_integral_abs_det_fderiv_smul volume hDm
      (fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt) (h.injOn.mono fun x hx => hx.1.1),
      ← h.integral_fderiv_comp_mul_det h1 h2 h3 j, ← e2]
    refine setIntegral_congr_fun hDm fun x hx => ?_
    simp only [h.sgn_apply hx.1.1, smul_eq_mul]
    calc |(fderiv ℝ f x).det| * (fderiv ℝ φ (f x) (Pi.single j 1) * Real.sign (fderiv ℝ f x).det)
        = fderiv ℝ φ (f x) (Pi.single j 1) *
          (|(fderiv ℝ f x).det| * Real.sign (fderiv ℝ f x).det) := by ring
      _ = _ := by rw [abs_mul_sign]

theorem exists_mem_of_ae {V : Set (Sp 3)} (hV : IsOpen V) (hne : V.Nonempty) {P : Sp 3 → Prop}
    (hP : ∀ᵐ y, P y) : ∃ y ∈ V, P y := by
  obtain ⟨y, hy, hyV⟩ := (Measure.dense_of_ae hP).exists_mem_open hV hne
  exact ⟨y, hyV, hy⟩

/-- **Orientation.** If `U` is connected and `f` is the identity on a nonempty open set, then the
Jacobian is positive almost everywhere. -/
theorem ae_sgn_eq_one (h : PieceMap Ω U f F ℓ L) (hUc : IsPreconnected U) {W : Set (Sp 3)}
    (hW : IsOpen W) (hWn : W.Nonempty) (hWΩ : W ⊆ Ω) (hid : ∀ x ∈ W, f x = x) :
    ∀ᵐ z, z ∈ U → sgn Ω f z = 1 := by
  have hU := h.isOpen_img
  -- the values are `±1`
  have hval : ∀ᵐ z, z ∈ U → sgn Ω f z = 1 ∨ sgn Ω f z = -1 := by
    filter_upwards [h.ae_mem_image] with z hz hzU
    obtain ⟨x, hx, rfl⟩ := hz hzU
    rw [h.sgn_apply hx.1.1]
    rcases lt_or_gt_of_ne (h.det_ne_zero hx) with h1 | h1
    · exact Or.inr (Real.sign_of_neg h1)
    · exact Or.inl (Real.sign_of_pos h1)
  let Q : ℝ → Set (Sp 3) := fun c => {z | ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
    ∀ᵐ y, y ∈ V → sgn Ω f y = c}
  have hQo : ∀ c, IsOpen (Q c) := fun c => isOpen_iff_mem_nhds.2 fun z ⟨V, hV, hzV, hVU, hae⟩ =>
    mem_of_superset (hV.mem_nhds hzV) fun y hy => ⟨V, hV, hy, hVU, hae⟩
  have hmem : ∀ K ⊆ U, IsCompact K →
      MemLp (fun z => (fun _ => sgn Ω f z : Tgt 1)) (ENNReal.ofReal 4) (volume.restrict K) := by
    intro K hKU hK
    have := isFiniteMeasure_compact hK
    have h1 := (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ).integrable_comp
      (h.integrableOn_sgn hKU hK)
    refine MemLp.of_bound h1.1 1 (Eventually.of_forall fun z => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => ?_
    rw [Real.norm_eq_abs, sgn]
    rcases Real.sign_apply_eq (fderiv ℝ f (invFunOn f Ω z)).det with h2 | h2 | h2 <;> rw [h2] <;>
      norm_num
  have hcov : U ⊆ Q 1 ∪ Q (-1) := by
    intro z hz
    obtain ⟨c, V, hV, hzV, hVU, hae⟩ := ae_const_of_weakGrad_zero hU hmem h.hasWeakGrad_sgn hz
    have hae' : ∀ᵐ y, y ∈ V → sgn Ω f y = c 0 := hae.mono fun y hy hyV => congrFun (hy hyV) 0
    obtain ⟨y, hyV, hy1, hy2⟩ := exists_mem_of_ae hV ⟨z, hzV⟩ (hae'.and hval)
    have h1 := hy1 hyV
    rcases hy2 (hVU hyV) with h2 | h2
    · exact Or.inl ⟨V, hV, hzV, hVU, by rwa [← h1, h2] at hae'⟩
    · exact Or.inr ⟨V, hV, hzV, hVU, by rwa [← h1, h2] at hae'⟩
  have hWU : W ⊆ U := fun x hx => h.image ▸ ⟨x, hWΩ hx, hid x hx⟩
  have hWQ : W ⊆ Q 1 := by
    intro x hx
    refine ⟨W, hW, hx, hWU, Eventually.of_forall fun y hy => ?_⟩
    have h1 : f =ᶠ[𝓝 y] fun y => y := by
      filter_upwards [hW.mem_nhds hy] with w hw using hid w hw
    have h2 := h.sgn_apply (hWΩ hy)
    rw [hid y hy, h1.fderiv_eq] at h2
    rw [h2]
    have h3 : (fderiv ℝ (fun y : Sp 3 => y) y).det = 1 := by
      have : fderiv ℝ (fun y : Sp 3 => y) y = ContinuousLinearMap.id ℝ (Sp 3) := fderiv_id
      rw [this]; exact LinearMap.det_id
    rw [h3]; exact Real.sign_of_pos one_pos
  have hall : ∀ z ∈ U, z ∈ Q 1 := by
    intro z hz
    by_contra hne
    have hz' : z ∈ Q (-1) := (hcov hz).resolve_left hne
    obtain ⟨x, hx⟩ := hWn
    obtain ⟨y, -, ⟨V₁, hV₁, hy₁, -, h1⟩, V₂, hV₂, hy₂, -, h2⟩ :=
      hUc (Q 1) (Q (-1)) (hQo 1) (hQo (-1)) hcov ⟨x, hWU hx, hWQ hx⟩ ⟨z, hz, hz'⟩
    obtain ⟨w, hw, hw1, hw2⟩ := exists_mem_of_ae (hV₁.inter hV₂) ⟨y, hy₁, hy₂⟩ (h1.and h2)
    have e1 := hw1 hw.1
    have e2 := hw2 hw.2
    rw [e1] at e2; norm_num at e2
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun z hz => ?_
  simp only [mem_ofPred_eq, Classical.not_imp] at hz
  obtain ⟨V, hV, hzV, hVU, hae⟩ := hall z hz.1
  refine ⟨{y | ¬ (y ∈ U → sgn Ω f y = 1)} ∩ V, inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (hV.mem_nhds hzV)), measure_mono_null (fun y hy => ?_) (ae_iff.1 hae)⟩
  exact fun hcon => hy.1 fun _ => hcon hy.2

theorem exists_invData (h : PieceMap Ω U f F ℓ L) (hUc : IsPreconnected U) {W : Set (Sp 3)}
    (hW : IsOpen W) (hWn : W.Nonempty) (hWΩ : W ⊆ Ω) (hid : ∀ x ∈ W, f x = x) (r : ℝ≥0∞) :
    ∃ D, InvData r Ω U f (fderiv ℝ f) D (invFunOn f Ω) ∧ D ⊆ good Ω f F := by
  have h1 := h.ae_sgn_eq_one hUc hW hWn hWΩ hid
  obtain ⟨Z, hZs, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have hDm := h.measurableSet_good
  have hder : ∀ x ∈ good Ω f F, HasFDerivWithinAt f (fderiv ℝ f x) (good Ω f F) x := fun x hx =>
    hx.2.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn f (good Ω f F) := h.injOn.mono fun x hx => hx.1.1
  have hpre : volume (good Ω f F ∩ f ⁻¹' Z) = 0 :=
    volume_inter_preimage_null hDm hder (fun x hx => h.det_ne_zero hx) hinj hZ0
  have hpreD : volume (Ω \ (good Ω f F \ (good Ω f F ∩ f ⁻¹' Z))) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h.volume_good hpre)
    by_cases hxg : x ∈ good Ω f F
    · refine Or.inr ?_
      by_contra hne
      exact hx.2 ⟨hxg, hne⟩
    · exact Or.inl ⟨hx.1, hxg⟩
  refine ⟨good Ω f F \ (good Ω f F ∩ f ⁻¹' Z), ⟨h.locLip.wloc r, fun x hx => hx.1.1.1,
    hDm.diff (measurableSet_inter_preimage hDm
      (h.locLip.continuousOn.mono fun x hx => hx.1.1) hZm), hpreD,
    fun x hx => hx.1.2.hasFDerivAt, fun x hx => ?_, hinj.mono sdiff_subset, ?_,
    fun K hKU hK => h.isCompact_preimage hKU hK, fun x hx => h.left_inv hx.1.1.1⟩, sdiff_subset⟩
  · have hxU : f x ∈ U := h.image ▸ ⟨x, hx.1.1.1, rfl⟩
    have h2 : sgn Ω f (f x) = 1 := by
      by_contra hne
      exact hx.2 ⟨hx.1, hZs fun hcon => hne (hcon hxU)⟩
    rw [h.sgn_apply hx.1.1.1] at h2
    by_contra hneg
    rcases (not_lt.1 hneg).lt_or_eq with h3 | h3
    · rw [Real.sign_of_neg h3] at h2; norm_num at h2
    · rw [h3, Real.sign_zero] at h2; norm_num at h2
  · refine measure_mono_null (fun z hz => ?_) (h.locLip.volume_image_null sdiff_subset hpreD)
    obtain ⟨x, hx, rfl⟩ := h.image.symm ▸ hz.1
    exact ⟨x, ⟨hx, fun hx' => hz.2 ⟨x, hx', rfl⟩⟩, rfl⟩

end PieceMap

end DetCofPos
