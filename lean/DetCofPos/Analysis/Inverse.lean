import DetCofPos.Analysis.Piola
import DetCofPos.External.ClosureDet

/-!
# Composition with the inverse of a Sobolev map

`InvData r Ω U A DA D B`: `A` is a continuous map of class `W^{1,r}_loc` on `Ω`; on a set `D` of
full measure, it is differentiable and injective, with a positive Jacobian; `A (D)` covers almost
all of `U`, `A` is proper over `U`, and `B` is the inverse of `A` on `A (D)`.

* `InvData.integral_eq`: change of variables `y = A x`.
* `InvData.hasWeakGrad`: if `w ∈ W^{1,r}_loc(Ω)` is continuous and `r ≥ 3`, then `w ∘ B` has the
  weak gradient `(Dw (DA)⁻¹) ∘ B` in `U`.

The proof uses the Piola identity and the area formula of Mathlib for injective maps. With
`w = id`, it gives the regularity of the inverse map.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-! ### The adjugate as a linear map -/

/-- The linear map with a given matrix. -/
noncomputable def ofMt (M : M3) : Mat 3 3 := LinearMap.toContinuousLinearMap (Matrix.toLin' M)

theorem ofMt_apply (M : M3) (v : Sp 3) : ofMt M v = M.mulVec v := by simp [ofMt]

theorem mt_ofMt (M : M3) : mt (ofMt M) = M := by
  ext i k; rw [mt_apply, ofMt_apply, Matrix.mulVec_single_one]; rfl

theorem ofMt_mt (L : Mat 3 3) : ofMt (mt L) = L :=
  ContinuousLinearMap.ext fun v => by rw [ofMt_apply, mulVec_mt]

theorem mt_injective : Injective mt := fun A B h => by rw [← ofMt_mt A, h, ofMt_mt]

theorem continuous_ofMt : Continuous ofMt :=
  LinearMap.continuous_of_finiteDimensional
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Sp 3) (F' := Tgt 3)).toLinearMap ∘ₗ
      (Matrix.toLin' (R := ℝ) (m := Fin 3) (n := Fin 3)).toLinearMap)

/-- The adjugate of a linear map. -/
noncomputable def adjL (L : Mat 3 3) : Mat 3 3 := ofMt (mt L).adjugate

theorem continuous_adjL : Continuous adjL := continuous_ofMt.comp continuous_mt.matrix_adjugate

theorem adjL_single (L : Mat 3 3) (j : Fin 3) : adjL L (Pi.single j 1) = cofv j L := by
  rw [adjL, ofMt_apply, Matrix.mulVec_single_one]; rfl

/-- `L (adj L v) = det L • v`. -/
theorem apply_adjL (L : Mat 3 3) (v : Sp 3) : L (adjL L v) = L.det • v := by
  rw [← mulVec_mt, adjL, ofMt_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, det_mt,
    Matrix.smul_mulVec, Matrix.one_mulVec]

theorem adjL_apply (L : Mat 3 3) (v : Sp 3) : adjL L (L v) = L.det • v := by
  rw [← mulVec_mt L, adjL, ofMt_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, det_mt,
    Matrix.smul_mulVec, Matrix.one_mulVec]

theorem abs_mt_le (L : Mat 3 3) (i k : Fin 3) : |mt L i k| ≤ ‖L‖ := by
  rw [mt_apply]; exact abs_entry_le L (i, k)

theorem norm_adjL_le (L : Mat 3 3) : ‖adjL L‖ ≤ 18 * ‖L‖ ^ 2 := by
  refine (norm_le_sum_entry _).trans ?_
  have h : ∀ ik : Fin 3 × Fin 3, ‖entry ik (adjL L)‖ ≤ 2 * ‖L‖ ^ 2 := by
    have hp : ∀ a b c d : Fin 3, |mt L a b * mt L c d| ≤ ‖L‖ ^ 2 := fun a b c d => by
      rw [abs_mul, sq]
      exact mul_le_mul (abs_mt_le L a b) (abs_mt_le L c d) (abs_nonneg _) (norm_nonneg _)
    rintro ⟨i, k⟩
    have e : entry (i, k) (adjL L) = (mt L).adjugate i k := by
      change adjL L (Pi.single k 1) i = _
      rw [adjL_single]; rfl
    rw [e, Real.norm_eq_abs, Matrix.adjugate_fin_three]
    have h2 := fun a b c d => abs_le.1 (hp a b c d)
    fin_cases i <;> fin_cases k <;> simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> rw [abs_le] <;>
      constructor <;>
      linarith [h2 1 1 2 2, h2 1 2 2 1, h2 0 1 2 2, h2 0 2 2 1, h2 0 1 1 2, h2 0 2 1 1, h2 1 0 2 2,
        h2 1 2 2 0, h2 0 0 2 2, h2 0 2 2 0, h2 0 0 1 2, h2 0 2 1 0, h2 1 0 2 1, h2 1 1 2 0,
        h2 0 0 2 1, h2 0 1 2 0, h2 0 0 1 1, h2 0 1 1 0]
  calc ∑ ik, ‖entry ik (adjL L)‖ ≤ ∑ _ik : Fin 3 × Fin 3, 2 * ‖L‖ ^ 2 :=
        Finset.sum_le_sum fun ik _ => h ik
    _ = 18 * ‖L‖ ^ 2 := by simp; ring

/-- `|det L| ≤ 6 |L|³`. -/
theorem abs_det_le (L : Mat 3 3) : |L.det| ≤ 6 * ‖L‖ ^ 3 := by
  rw [det_eq_det3]
  refine (abs_det3_le _ _ _).trans ?_
  have h : ∀ i, ‖row ((cP i).comp L)‖ ≤ ‖L‖ := fun i =>
    (norm_row_le _).trans (norm_cP_comp_le i L)
  calc 6 * (‖row ((cP 0).comp L)‖ * ‖row ((cP 1).comp L)‖ * ‖row ((cP 2).comp L)‖)
      ≤ 6 * (‖L‖ * ‖L‖ * ‖L‖) := by gcongr <;> exact h _
    _ = 6 * ‖L‖ ^ 3 := by ring

/-- For an invertible map, `det L • L⁻¹ = adj L`. -/
theorem det_smul_inverse {L : Mat 3 3} (hL : L.det ≠ 0) : L.det • L.inverse = adjL L := by
  have e : L = (ContinuousLinearEquiv.equivOfInverse L ((L.det)⁻¹ • adjL L)
      (fun v => by simp [adjL_apply, smul_smul, inv_mul_cancel₀ hL])
      (fun v => by simp [apply_adjL, smul_smul, inv_mul_cancel₀ hL]) : Sp 3 →L[ℝ] Tgt 3) := by
    ext v; rfl
  conv_lhs => rw [show L.inverse = (L.det)⁻¹ • adjL L by
    conv_lhs => rw [e]
    rw [ContinuousLinearMap.inverse_equiv]; rfl]
  rw [smul_smul, mul_inv_cancel₀ hL, one_smul]

theorem inverse_apply_apply {L : Mat 3 3} (hL : L.det ≠ 0) (v : Sp 3) : L.inverse (L v) = v := by
  have h := congrArg (fun T : Mat 3 3 => T (L v)) (det_smul_inverse hL)
  simp only [FunLike.coe_smul, Pi.smul_apply, adjL_apply] at h
  exact smul_right_injective _ hL h

theorem apply_inverse_apply {L : Mat 3 3} (hL : L.det ≠ 0) (v : Sp 3) : L (L.inverse v) = v := by
  have h := congrArg (fun T : Mat 3 3 => L (T v)) (det_smul_inverse hL)
  simp only [FunLike.coe_smul, Pi.smul_apply, apply_adjL, map_smul] at h
  exact smul_right_injective _ hL h

/-! ### Weak gradients: components and directions -/

theorem WLoc.comp_clm {N m m' : ℕ} {r : ℝ≥0∞} (hr : 1 ≤ r) {Ω : Set (Sp N)} {u : Sp N → Tgt m}
    {g : Sp N → Mat m N} (h : WLoc r Ω u g) (P : Tgt m →L[ℝ] Tgt m') :
    WLoc r Ω (fun y => P (u y)) (fun y => P.comp (g y)) := by
  refine ⟨P.continuous.comp_continuousOn h.cont, fun K hK hc => ?_, fun ψ h1 h2 h3 v => ?_⟩
  · exact (h.memLp K hK hc).continuousLinearMap_comp
      ((ContinuousLinearMap.compL ℝ (Sp N) (Tgt m) (Tgt m')) P)
  · have hc := h2.isCompact
    have m1 : MemLp u r (volume.restrict (tsupport ψ)) :=
      memLp_of_continuousOn hc (h.cont.mono h3)
    have m2 : MemLp (fun y => g y v) r (volume.restrict (tsupport ψ)) :=
      (h.memLp _ h3 hc).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v)
    have i1 := integrable_smul_of_tsupport hr (contDiff_fderiv_apply h1 v).continuous
      (h2.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset v))
      (tsupport_fderiv_apply_subset v) m1
    have i2 := integrable_smul_of_tsupport hr h1.continuous h2 le_rfl m2
    have := congrArg P (h.weak ψ h1 h2 h3 v)
    rw [map_neg, ← P.integral_comp_comm i1, ← P.integral_comp_comm i2] at this
    simpa using this

/-- It is enough to test a weak gradient on the vectors of the canonical basis, component by
component. -/
theorem hasWeakGrad_of_basis {m : ℕ} {U : Set (Sp 3)} {u : Sp 3 → Tgt m} {g : Sp 3 → Mat m 3}
    (hu : ∀ K ⊆ U, IsCompact K → IntegrableOn u K) (hg : ∀ K ⊆ U, IsCompact K → IntegrableOn g K)
    (h : ∀ ψ : Sp 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∀ (j : Fin 3) (k : Fin m), ∫ y, fderiv ℝ ψ y (Pi.single j 1) * u y k
        = -∫ y, ψ y * g y (Pi.single j 1) k) : HasWeakGrad U u g := by
  intro ψ h1 h2 h3 v
  have hc := h2.isCompact
  have m1 : MemLp u 1 (volume.restrict (tsupport ψ)) := memLp_one_iff_integrable.2 (hu _ h3 hc)
  have m2 : ∀ v, MemLp (fun y => g y v) 1 (volume.restrict (tsupport ψ)) := fun v =>
    (memLp_one_iff_integrable.2 (hg _ h3 hc)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ (Tgt m) v)
  have i1 : ∀ v, Integrable fun y => fderiv ℝ ψ y v • u y := fun v =>
    integrable_smul_of_tsupport le_rfl (contDiff_fderiv_apply h1 v).continuous
      (h2.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset v))
      (tsupport_fderiv_apply_subset v) m1
  have i2 : ∀ v, Integrable fun y => ψ y • g y v := fun v =>
    integrable_smul_of_tsupport le_rfl h1.continuous h2 le_rfl (m2 v)
  -- the basis vectors
  have hb : ∀ j : Fin 3, ∫ y, fderiv ℝ ψ y (Pi.single j 1) • u y
      = -∫ y, ψ y • g y (Pi.single j 1) := by
    intro j
    funext k
    have e1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm
      (i1 (Pi.single j 1))
    have e2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm
      (i2 (Pi.single j 1))
    simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [Pi.neg_apply, ← e1, ← e2]
    exact h ψ h1 h2 h3 j k
  have hv : v = ∑ j, v j • (Pi.single j 1 : Sp 3) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have e3 : (fun y => fderiv ℝ ψ y v • u y)
      = fun y => ∑ j, v j • (fderiv ℝ ψ y (Pi.single j 1) • u y) := by
    funext y
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_smul, smul_smul]
  have e4 : (fun y => ψ y • g y v) = fun y => ∑ j, v j • (ψ y • g y (Pi.single j 1)) := by
    funext y
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have s1 : ∫ y, ∑ j, v j • (fderiv ℝ ψ y (Pi.single j 1) • u y)
      = ∑ j, ∫ y, v j • (fderiv ℝ ψ y (Pi.single j 1) • u y) :=
    integral_finsetSum _ fun j _ => (i1 _).smul (v j)
  have s2 : ∫ y, ∑ j, v j • (ψ y • g y (Pi.single j 1))
      = ∑ j, ∫ y, v j • (ψ y • g y (Pi.single j 1)) :=
    integral_finsetSum _ fun j _ => (i2 _).smul (v j)
  rw [e3, e4, s1, s2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul, integral_smul, hb j, smul_neg]

/-! ### Inverse of a Sobolev map -/

/-- A Sobolev map `A` on `Ω`, differentiable and injective with a positive Jacobian on a set `D`
of full measure, proper over `U`, whose image covers almost all of `U`, with inverse `B`. -/
structure InvData (r : ℝ≥0∞) (Ω U : Set (Sp 3)) (A : Sp 3 → Tgt 3) (DA : Sp 3 → Mat 3 3)
    (D : Set (Sp 3)) (B : Tgt 3 → Sp 3) : Prop where
  wloc : WLoc r Ω A DA
  sub : D ⊆ Ω
  meas : MeasurableSet D
  full : volume (Ω \ D) = 0
  der : ∀ x ∈ D, HasFDerivAt A (DA x) x
  pos : ∀ x ∈ D, 0 < (DA x).det
  inj : InjOn A D
  onto : volume (U \ A '' D) = 0
  proper : ∀ K ⊆ U, IsCompact K → IsCompact (Ω ∩ A ⁻¹' K)
  inv : ∀ x ∈ D, B (A x) = x

namespace InvData

variable {r : ℝ≥0∞} {Ω U D : Set (Sp 3)} {A : Sp 3 → Tgt 3} {DA : Sp 3 → Mat 3 3}
  {B : Tgt 3 → Sp 3}

theorem ae_mem (h : InvData r Ω U A DA D B) : ∀ᵐ y : Tgt 3, y ∈ U → y ∈ A '' D := by
  have := h.onto
  rw [ae_iff]
  convert this using 2
  ext y; simp

theorem ae_mem_dom (h : InvData r Ω U A DA D B) : ∀ᵐ x : Sp 3, x ∈ Ω → x ∈ D := by
  have := h.full
  rw [ae_iff]
  convert this using 2
  ext y; simp

/-- **Change of variables** `y = A x`. -/
theorem integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : InvData r Ω U A DA D B) {F : Tgt 3 → E} (hF : ∀ y ∉ U, F y = 0) :
    ∫ y, F y = ∫ x in D, (DA x).det • F (A x) := by
  have h1 : ∫ y in A '' D, F y = ∫ y, F y := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [h.ae_mem] with y hy hyD
    exact hF y fun hU => hyD (hy hU)
  rw [← h1, integral_image_eq_integral_abs_det_fderiv_smul volume h.meas
    (fun x hx => (h.der x hx).hasFDerivWithinAt) h.inj]
  refine setIntegral_congr_fun h.meas fun x hx => ?_
  simp only [abs_of_pos (h.pos x hx)]

theorem lintegral_eq (h : InvData r Ω U A DA D B) {F : Tgt 3 → ℝ≥0∞} (hF : ∀ y ∉ U, F y = 0) :
    ∫⁻ y, F y = ∫⁻ x in D, ENNReal.ofReal (DA x).det * F (A x) := by
  have hm : MeasurableSet (A '' D) := measurable_image_of_fderivWithin h.meas
    (fun x hx => (h.der x hx).hasFDerivWithinAt) h.inj
  have h1 : ∫⁻ y in A '' D, F y = ∫⁻ y, F y := by
    rw [← lintegral_indicator hm]
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_mem] with y hy
    by_cases hyD : y ∈ A '' D
    · rw [indicator_of_mem hyD]
    · rw [indicator_of_notMem hyD, hF y fun hU => hyD (hy hU)]
  rw [← h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume h.meas
    (fun x hx => (h.der x hx).hasFDerivWithinAt) h.inj]
  refine setLIntegral_congr_fun h.meas fun x hx => ?_
  simp only [abs_of_pos (h.pos x hx)]

/-- A cut-off function equal to one near `Ω ∩ A⁻¹(K)`. -/
theorem exists_cutoff (h : InvData r Ω U A DA D B) (hΩ : IsOpen Ω) {K : Set (Tgt 3)}
    (hK : IsCompact K) (hKU : K ⊆ U) : ∃ χ : Sp 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧ (∀ x ∈ Ω, A x ∈ K → χ x = 1 ∧ fderiv ℝ χ x = 0) ∧
      ∀ x ∈ Ω, A x ∈ K → x ∈ tsupport χ := by
  obtain ⟨χ, h1, h2, h3, -, h5⟩ := DetCofPos.exists_cutoff (h.proper K hKU hK) hΩ inter_subset_left
  have key : ∀ x ∈ Ω, A x ∈ K → χ x = 1 ∧ fderiv ℝ χ x = 0 := by
    intro x hx hxK
    have hx1 : ∀ᶠ y in 𝓝 x, χ y = 1 := (eventually_nhdsSet_iff_forall.1 h5) x ⟨hx, hxK⟩
    refine ⟨hx1.self_of_nhds, ?_⟩
    have : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hx1
    rw [this.fderiv_eq]; simp
  refine ⟨χ, h1, h2, h3, key, fun x hx hxK => subset_tsupport χ ?_⟩
  rw [mem_support, (key x hx hxK).1]; exact one_ne_zero

/-- Integrals over a compact subset of `Ω` containing `Ω ∩ A⁻¹(K)`, restricted to `D`. -/
theorem setIntegral_eq_dom (h : InvData r Ω U A DA D B) {S : Set (Sp 3)} (hS : MeasurableSet S)
    (hSΩ : S ⊆ Ω) {F G : Sp 3 → ℝ} (hFG : ∀ x ∈ Ω, F x = G x) (hG : ∀ x ∈ Ω, x ∉ S → G x = 0) :
    ∫ x in S, F x = ∫ x in D, G x := by
  rw [setIntegral_congr_fun hS fun x hx => hFG x (hSΩ hx), ← integral_indicator hS,
    ← integral_indicator h.meas]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_mem_dom] with x hx
  by_cases hxS : x ∈ S
  · rw [indicator_of_mem hxS, indicator_of_mem (hx (hSΩ hxS))]
  · by_cases hxD : x ∈ D
    · rw [indicator_of_notMem hxS, indicator_of_mem hxD, hG x (h.sub hxD) hxS]
    · rw [indicator_of_notMem hxS, indicator_of_notMem hxD]

/-- The formula for the weak gradient of `w ∘ B`, for scalar `w`, on the basis vectors. -/
theorem integral_fderiv_mul [Fact (1 < r)] [Fact (r ≠ ⊤)] (h : InvData r Ω U A DA D B)
    (hr3 : 3 ≤ r) (hΩ : IsOpen Ω) {w : Sp 3 → Tgt 1} {Dw : Sp 3 → Mat 1 3} (hw : WLoc r Ω w Dw)
    {f : Tgt 3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfU : tsupport f ⊆ U) (j : Fin 3) :
    ∫ y, fderiv ℝ f y (Pi.single j 1) * w (B y) 0
      = -∫ y, f y * Dw (B y) ((DA (B y)).inverse (Pi.single j 1)) 0 := by
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := h.exists_cutoff hΩ hfc.isCompact hfU
  have f0 : ∀ y ∉ tsupport f, f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have f1 : ∀ y ∉ tsupport f, fderiv ℝ f y = 0 := fun y hy => by
    by_contra hne
    exact hy (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
  have P := piola_identity hr3 hΩ h.wloc hw hf c1 c2 c3 j
  have hSm : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have P1 : ∫ x in tsupport χ, f (A x) * χ x * Dw x (cofv j (DA x)) 0
      = ∫ x in D, f (A x) * Dw x (cofv j (DA x)) 0 := by
    refine h.setIntegral_eq_dom hSm c3 (fun x hx => ?_) fun x hx hxS => ?_
    · by_cases hK : A x ∈ tsupport f
      · rw [(c4 x hx hK).1, mul_one]
      · rw [f0 _ hK]; ring
    · rw [f0 _ fun hK => hxS (c5 x hx hK), zero_mul]
  have P2 : ∫ x in tsupport χ, f (A x) * w x 0 * fderiv ℝ χ x (cofv j (DA x))
      = ∫ x in D, (0 : ℝ) := by
    refine h.setIntegral_eq_dom hSm c3 (fun x hx => ?_) fun x _ _ => rfl
    by_cases hK : A x ∈ tsupport f
    · rw [(c4 x hx hK).2]; simp
    · rw [f0 _ hK]; ring
  have P3 : ∫ x in tsupport χ, fderiv ℝ f (A x) (Pi.single j 1) * χ x * w x 0 * (DA x).det
      = ∫ x in D, fderiv ℝ f (A x) (Pi.single j 1) * w x 0 * (DA x).det := by
    refine h.setIntegral_eq_dom hSm c3 (fun x hx => ?_) fun x hx hxS => ?_
    · by_cases hK : A x ∈ tsupport f
      · rw [(c4 x hx hK).1, mul_one]
      · rw [f1 _ hK]; simp
    · rw [f1 _ fun hK => hxS (c5 x hx hK)]; simp
  rw [P1, P2, P3] at P
  rw [integral_zero, add_zero] at P
  rw [h.integral_eq (F := fun y => fderiv ℝ f y (Pi.single j 1) * w (B y) 0) fun y hy => by
      rw [f1 y fun hK => hy (hfU hK)]; simp,
    h.integral_eq (F := fun y => f y * Dw (B y) ((DA (B y)).inverse (Pi.single j 1)) 0)
      fun y hy => by rw [f0 y fun hK => hy (hfU hK), zero_mul]]
  have e1 : ∫ x in D, (DA x).det • (fderiv ℝ f (A x) (Pi.single j 1) * w (B (A x)) 0)
      = ∫ x in D, fderiv ℝ f (A x) (Pi.single j 1) * w x 0 * (DA x).det :=
    setIntegral_congr_fun h.meas fun x hx => by
      simp only [h.inv x hx, smul_eq_mul]; ring
  have e2 : ∫ x in D, (DA x).det •
        (f (A x) * Dw (B (A x)) ((DA (B (A x))).inverse (Pi.single j 1)) 0)
      = ∫ x in D, f (A x) * Dw x (cofv j (DA x)) 0 :=
    setIntegral_congr_fun h.meas fun x hx => by
      have hd := det_smul_inverse (h.pos x hx).ne'
      have e3 : cofv j (DA x) = (DA x).det • (DA x).inverse (Pi.single j 1) := by
        rw [← adjL_single, ← hd]; rfl
      simp only [h.inv x hx, e3, map_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, e2]
  linarith

/-- Integrability over a compact subset of `U`, after the change of variables. -/
theorem integrableOn_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : InvData r Ω U A DA D B) {K : Set (Tgt 3)} (hK : IsCompact K) (hKU : K ⊆ U)
    {F : Sp 3 → E} (hF : IntegrableOn (fun x => (DA x).det • F x) (Ω ∩ A ⁻¹' K)) :
    IntegrableOn (fun y => F (B y)) K := by
  have hKm : MeasurableSet (Ω ∩ A ⁻¹' K) := (h.proper K hKU hK).measurableSet
  set D' := D ∩ (Ω ∩ A ⁻¹' K) with hD'
  have hm : MeasurableSet D' := h.meas.inter hKm
  have h1 : IntegrableOn (fun y => F (B y)) (A '' D') := by
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
      (fun x hx => (h.der x hx.1).hasFDerivWithinAt) (h.inj.mono inter_subset_left)]
    refine (hF.mono_set inter_subset_right).congr_fun (fun x hx => ?_) hm
    simp only [abs_of_pos (h.pos x hx.1), h.inv x hx.1]
  refine h1.mono_set_ae ?_
  filter_upwards [h.ae_mem] with y hy hyK
  obtain ⟨x, hxD, rfl⟩ := hy (hKU hyK)
  exact ⟨x, ⟨hxD, h.sub hxD, hyK⟩, rfl⟩

/-- The gradient of `w ∘ B`. -/
noncomputable def grad {m : ℕ} (Dw : Sp 3 → Mat m 3) (DA : Sp 3 → Mat 3 3) (B : Tgt 3 → Sp 3)
    (y : Tgt 3) : Mat m 3 := (Dw (B y)).comp (DA (B y)).inverse

theorem integrableOn_grad_aux {m : ℕ} (hr3 : 3 ≤ r) {S : Set (Sp 3)} (hS : IsCompact S)
    {Dw : Sp 3 → Mat m 3} (h1 : MemLp Dw r (volume.restrict S))
    (h2 : MemLp DA r (volume.restrict S)) :
    IntegrableOn (fun x => (Dw x).comp (adjL (DA x))) S := by
  have := isFiniteMeasure_compact hS
  have m1 : MemLp Dw 3 (volume.restrict S) := h1.mono_exponent hr3
  have m2 : MemLp DA 3 (volume.restrict S) := h2.mono_exponent hr3
  have i1 : Integrable (fun x => ‖Dw x‖ ^ (3 : ℕ)) (volume.restrict S) := by
    simpa using m1.integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun x => ‖DA x‖ ^ (3 : ℕ)) (volume.restrict S) := by
    simpa using m2.integrable_norm_pow (by norm_num)
  refine Integrable.mono' ((i1.add i2).const_mul 18) ?_ (Eventually.of_forall fun x => ?_)
  · have hcomp := (ContinuousLinearMap.compL ℝ (Sp 3) (Tgt 3) (Tgt m)).continuous₂
    exact hcomp.comp_aestronglyMeasurable
      (m1.1.prodMk (continuous_adjL.comp_aestronglyMeasurable m2.1))
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h3 := norm_adjL_le (DA x)
    have a0 := norm_nonneg (Dw x)
    have b0 := norm_nonneg (DA x)
    have h4 : ‖Dw x‖ * ‖DA x‖ ^ 2 ≤ ‖Dw x‖ ^ 3 + ‖DA x‖ ^ 3 := by
      nlinarith [mul_nonneg a0 b0, mul_nonneg (add_nonneg a0 b0) (sq_nonneg (‖Dw x‖ - ‖DA x‖)),
        pow_nonneg a0 3, pow_nonneg b0 3]
    calc ‖Dw x‖ * ‖adjL (DA x)‖ ≤ ‖Dw x‖ * (18 * ‖DA x‖ ^ 2) := by gcongr
      _ = 18 * (‖Dw x‖ * ‖DA x‖ ^ 2) := by ring
      _ ≤ 18 * (‖Dw x‖ ^ 3 + ‖DA x‖ ^ 3) := by gcongr

theorem integrableOn_grad {m : ℕ} (h : InvData r Ω U A DA D B) (hr3 : 3 ≤ r)
    {w : Sp 3 → Tgt m} {Dw : Sp 3 → Mat m 3} (hw : WLoc r Ω w Dw) {K : Set (Tgt 3)}
    (hK : IsCompact K) (hKU : K ⊆ U) : IntegrableOn (grad Dw DA B) K := by
  have hc := h.proper K hKU hK
  refine h.integrableOn_comp hK hKU (F := fun x => (Dw x).comp (DA x).inverse) ?_
  refine (integrableOn_grad_aux hr3 hc (hw.memLp _ inter_subset_left hc)
    (h.wloc.memLp _ inter_subset_left hc)).congr ?_
  have h1 := h.ae_mem_dom
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hc.measurableSet] with x hx hxS
  rw [← det_smul_inverse (h.pos x (hx hxS.1)).ne', ContinuousLinearMap.comp_smul]

theorem integrableOn_fun {m : ℕ} (h : InvData r Ω U A DA D B) (hr3 : 3 ≤ r) {w : Sp 3 → Tgt m}
    (hw : ContinuousOn w Ω) {K : Set (Tgt 3)} (hK : IsCompact K) (hKU : K ⊆ U) :
    IntegrableOn (fun y => w (B y)) K := by
  have hc := h.proper K hKU hK
  have := isFiniteMeasure_compact hc
  refine h.integrableOn_comp hK hKU ?_
  have m2 : MemLp DA 3 (volume.restrict (Ω ∩ A ⁻¹' K)) :=
    (h.wloc.memLp _ inter_subset_left hc).mono_exponent hr3
  have i2 : Integrable (fun x => ‖DA x‖ ^ (3 : ℕ)) (volume.restrict (Ω ∩ A ⁻¹' K)) := by
    simpa using m2.integrable_norm_pow (by norm_num)
  have i3 : Integrable (fun x => (DA x).det) (volume.restrict (Ω ∩ A ⁻¹' K)) := by
    refine Integrable.mono' (i2.const_mul 6)
      (continuous_clmDet.comp_aestronglyMeasurable m2.1) (Eventually.of_forall fun x => ?_)
    exact abs_det_le (DA x)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (hw.mono inter_subset_left)
  refine i3.smul_bdd C ?_ ?_
  · exact (hw.mono inter_subset_left).aestronglyMeasurable hc.measurableSet
  · filter_upwards [ae_restrict_mem hc.measurableSet] with x hx using hC x hx

/-- **Weak gradient of `w ∘ B`.** -/
theorem hasWeakGrad [Fact (1 < r)] [Fact (r ≠ ⊤)] {m : ℕ} (h : InvData r Ω U A DA D B)
    (hr3 : 3 ≤ r) (hΩ : IsOpen Ω) {w : Sp 3 → Tgt m} {Dw : Sp 3 → Mat m 3}
    (hw : WLoc r Ω w Dw) : HasWeakGrad U (fun y => w (B y)) (grad Dw DA B) := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr3
  refine hasWeakGrad_of_basis (fun K hKU hK => h.integrableOn_fun hr3 hw.cont hK hKU)
    (fun K hKU hK => h.integrableOn_grad hr3 hw hK hKU) fun ψ h1 h2 h3 j k => ?_
  let P : Tgt m →L[ℝ] Tgt 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj k
  exact h.integral_fderiv_mul hr3 hΩ (hw.comp_clm hr1 P) h1 h2 h3 j

end InvData

end DetCofPos
