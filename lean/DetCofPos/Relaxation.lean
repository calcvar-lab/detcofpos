import DetCofPos.Compactness

/-!
# A quantitative form of the definition of `B W (F)`

`exists_delta_of_lt_relB`: if `t < B W (F)`, there is `δ > 0` such that `∫_Q W (F ∇v) ≥ t` for every
`v ∈ W^{1,p}(Q)` with `‖v - id‖_{Lᵖ(Q)} ≤ δ`. The number `δ` comes from an argument by
contradiction, so it has no known expression.

No cited result is used.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

variable {p : ℝ}

theorem eLpNorm_ofReal_rpow {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    (hp : 1 < p) (f : X → E) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have := fact_one_lt hp
  have := fact_ne_top p
  have h := eLpNorm_rpow_toReal (r := ENNReal.ofReal p) (μ := μ) f
  rwa [ENNReal.toReal_ofReal (by linarith)] at h

/-- Strong convergence implies weak convergence. -/
theorem weakLpTendsto_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (Sp 3)} {f : ℕ → Sp 3 → E} {f' : Sp 3 → E}
    (hf : ∀ j, MemLp (f j) (ENNReal.ofReal p) (volume.restrict Ω))
    (hf' : MemLp f' (ENNReal.ofReal p) (volume.restrict Ω))
    (h0 : Tendsto (fun j => eLpNorm (fun x => f j x - f' x) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0)) :
    WeakLpTendsto (ENNReal.ofReal p) Ω f f' := by
  intro q ℓ hq hℓ
  have hE : q.HolderTriple (ENNReal.ofReal p) 1 := ⟨by rw [inv_one, add_comm]; exact hq⟩
  have meas : ∀ {h : Sp 3 → E}, MemLp h (ENNReal.ofReal p) (volume.restrict Ω) →
      AEStronglyMeasurable (fun x => ℓ x (h x)) (volume.restrict Ω) := fun hh =>
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hℓ.1.prodMk hh.1)
  have holder : ∀ {h : Sp 3 → E}, MemLp h (ENNReal.ofReal p) (volume.restrict Ω) →
      ∫⁻ x in Ω, ‖ℓ x (h x)‖ₑ ≤ eLpNorm ℓ q (volume.restrict Ω)
        * eLpNorm h (ENNReal.ofReal p) (volume.restrict Ω) := by
    intro h hh
    have h1 := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := ENNReal.ofReal p) (r := 1)
      (f := fun x => ‖h x‖) (φ := fun x => ‖ℓ x‖) hh.1.norm hℓ.1.norm
    rw [eLpNorm_norm, eLpNorm_norm, eLpNorm_one_eq_lintegral_enorm] at h1
    refine (lintegral_mono fun x => ?_).trans h1
    change _ ≤ ‖‖ℓ x‖ * ‖h x‖‖ₑ
    rw [enorm_mul, enorm_norm, enorm_norm]
    exact ContinuousLinearMap.le_opENorm _ _
  have int : ∀ {h : Sp 3 → E}, MemLp h (ENNReal.ofReal p) (volume.restrict Ω) →
      IntegrableOn (fun x => ℓ x (h x)) Ω := fun hh =>
    ⟨meas hh, (holder hh).trans_lt (ENNReal.mul_lt_top hℓ.2 hh.2)⟩
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_enorm_tendsto_zero]
  have h5 := ENNReal.Tendsto.const_mul (a := eLpNorm ℓ q (volume.restrict Ω)) h0
    (Or.inr hℓ.2.ne)
  rw [mul_zero] at h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le)
    fun j => ?_
  rw [← integral_sub (int (hf j)) (int hf')]
  simp_rw [← map_sub]
  exact (enorm_integral_le_lintegral_enorm _).trans (holder ((hf j).sub hf'))

/-- The matrix with one entry equal to one. -/
noncomputable def unitMat (ik : Fin 3 × Fin 3) : Mat 3 3 :=
  (ContinuousLinearMap.proj ik.2 : Sp 3 →L[ℝ] ℝ).smulRight (Pi.single ik.1 1)

theorem eq_sum_unitMat (A : Mat 3 3) : A = ∑ ik, entry ik A • unitMat ik := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  have h : A v i = ∑ k, v k * entry (i, k) A := by
    conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Sp 3) from by
      funext l; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Finset.sum_apply]
    simp [entry]
  rw [h, Fintype.sum_prod_type]
  simp [unitMat, Finset.sum_apply, Pi.single_apply, mul_comm]

theorem clm_eq_sum (ℓ : Mat 3 3 →L[ℝ] ℝ) (A : Mat 3 3) :
    ℓ A = ∑ ik, ℓ (unitMat ik) * entry ik A := by
  conv_lhs => rw [eq_sum_unitMat A]
  rw [map_sum]
  exact Finset.sum_congr rfl fun ik _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- If `u_j → φ` in `Lᵖ(Ω)` with gradients bounded in `Lᵖ(Ω)`, then `u_j ⇀ φ` in `W^{1,p}(Ω)`. -/
theorem weakW1p_of_tendsto (hp : 1 < p) {Ω : Set (Sp 3)} (hopen : IsOpen Ω) (hv : volume Ω ≠ ⊤)
    {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω} {φ : W1p 3 3 (ENNReal.ofReal p) Ω}
    (h0 : Tendsto (fun j => eLpNorm (fun y => (u j).toFun y - φ.toFun y) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hgB : ∀ j, eLpNorm (u j).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ B) :
    WeakW1pTendsto (ENNReal.ofReal p) Ω u φ := by
  have hp1 : 1 ≤ ENNReal.ofReal p := (fact_one_lt hp).out.le
  have hpq := Real.HolderConjugate.conjExponent hp
  refine ⟨weakLpTendsto_of_tendsto (fun j => (u j).memLp) φ.memLp h0, ?_⟩
  intro q ℓ hq hℓ
  have hqe : q = ENNReal.ofReal p.conjExponent := by
    have h1 := (ENNReal.add_right_inj (by simpa using by linarith :
      (ENNReal.ofReal p)⁻¹ ≠ ⊤)).1 (hq.trans (holder_ofReal hpq).symm)
    exact inv_injective h1
  subst hqe
  have mg : ∀ j, MemLp (fun x => (u j).grad x - φ.grad x) (ENNReal.ofReal p)
      (volume.restrict Ω) := fun j => (u j).memLp_grad.sub φ.memLp_grad
  have bg : ∀ j, eLpNorm (fun x => (u j).grad x - φ.grad x) (ENNReal.ofReal p)
      (volume.restrict Ω) ≤ B + eLpNorm φ.grad (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun j => (eLpNorm_sub_le (u j).memLp_grad.1 φ.memLp_grad.1 hp1).trans
      (add_le_add (hgB j) le_rfl)
  have hθ : ∀ ik, MemLp (fun x => ℓ x (unitMat ik)) (ENNReal.ofReal p.conjExponent)
      (volume.restrict Ω) := fun ik =>
    hℓ.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ (unitMat ik))
  have hE : (ENNReal.ofReal p.conjExponent).HolderTriple (ENNReal.ofReal p) 1 :=
    ⟨by rw [inv_one, add_comm]; exact hq⟩
  have int : ∀ {h : Sp 3 → Mat 3 3}, MemLp h (ENNReal.ofReal p) (volume.restrict Ω) → ∀ ik,
      IntegrableOn (fun x => ℓ x (unitMat ik) * entry ik (h x)) Ω := fun hh ik =>
    memLp_one_iff_integrable.1 (((entry ik).comp_memLp' hh).smul
      (p := ENNReal.ofReal p.conjExponent) (q := ENNReal.ofReal p) (r := 1) (hθ ik))
  have key := tendsto_finsetSum Finset.univ fun (ik : Fin 3 × Fin 3) _ =>
    tendsto_entry_of_bounded hp hopen hv
      (fun j => (u j).memLp.sub φ.memLp) mg
      (fun j => HasWeakGrad.sub hp1 (u j).memLp (u j).memLp_grad φ.memLp φ.memLp_grad (u j).weak
        φ.weak) h0 (ENNReal.add_ne_top.2 ⟨hB, φ.memLp_grad.2.ne⟩) bg ik (hθ ik)
  rw [Finset.sum_const_zero] at key
  rw [← tendsto_sub_nhds_zero_iff]
  refine key.congr fun j => ?_
  have e : ∀ {h : Sp 3 → Mat 3 3}, MemLp h (ENNReal.ofReal p) (volume.restrict Ω) →
      ∫ x in Ω, ℓ x (h x) = ∑ ik, ∫ x in Ω, ℓ x (unitMat ik) * entry ik (h x) := by
    intro h hh
    simp_rw [fun x => clm_eq_sum (ℓ x) (h x)]
    exact integral_finsetSum _ fun ik _ => int hh ik
  change _ = (∫ x in Ω, ℓ x ((u j).grad x)) - ∫ x in Ω, ℓ x (φ.grad x)
  rw [e (u j).memLp_grad, e φ.memLp_grad, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ik _ => ?_
  rw [← integral_sub (int (u j).memLp_grad ik) (int φ.memLp_grad ik)]
  congr 1; funext x
  rw [map_sub, mul_sub]

/-- If `u_j → id` in `Lᵖ(Q)` with gradients bounded in `Lᵖ(Q)`, then `u_j ⇀ id` in `W^{1,p}(Q)`. -/
theorem tendsToId_of_tendsto (hp : 1 < p) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ}
    (h0 : Tendsto (fun j => eLpNorm (fun y => (u j).toFun y - y) (ENNReal.ofReal p)
      (volume.restrict unitQ)) atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hgB : ∀ j, eLpNorm (u j).grad (ENNReal.ofReal p) (volume.restrict unitQ) ≤ B) :
    TendsToId u :=
  weakW1p_of_tendsto (Ω := unitQ) (φ := idW (ENNReal.ofReal p)) hp
    (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
    (by rw [volume_unitQ]; exact ENNReal.one_ne_top) h0 hB hgB

/-! ## Coercivity -/

theorem enorm_rpow_le_H {sc : CofExp} {q : ℝ} (hp : 0 < p) (A : Mat 3 3) :
    ‖A‖ₑ ^ p ≤ ENNReal.ofReal (9 ^ p) *
      (1 + H p sc q (LinearMap.toMatrix' (A : Sp 3 →ₗ[ℝ] Tgt 3))) := by
  set M : M3 := LinearMap.toMatrix' (A : Sp 3 →ₗ[ℝ] Tgt 3) with hM
  have hent : ∀ ik, ‖entry ik A‖ ≤ frob M := by
    intro ik
    have h1 : entry ik A = M ik.1 ik.2 := by simp [hM, LinearMap.toMatrix'_apply, entry]
    rw [h1, Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (frob_nonneg M)
    rw [frob_sq]
    exact (Finset.single_le_sum (f := fun k => M ik.1 k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ ik.2)).trans (Finset.single_le_sum (f := fun i => ∑ k, M i k ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ ik.1))
  have hA : ‖A‖ ≤ 9 * frob M := by
    refine (norm_le_sum_entry A).trans ((Finset.sum_le_card_nsmul _ _ _ fun ik _ => hent ik).trans
      (le_of_eq ?_))
    simp
  by_cases hdet : 0 < M.det
  · rw [one_add_H_of_pos hdet, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := Real.rpow_le_rpow (norm_nonneg _) hA hp.le
    rw [Real.mul_rpow (by norm_num) (frob_nonneg M)] at h2
    refine h2.trans ?_
    gcongr
    rw [Hr]
    linarith [Real.rpow_nonneg hdet.le (-q), Real.rpow_nonneg (cofN_nonneg M) (sc : ℝ)]
  · rw [H_of_nonpos hdet, add_top, ENNReal.mul_top (by simpa using by positivity)]
    exact le_top

/-- **Quantitative form of the definition of `B W (F)`.** -/
theorem exists_delta_of_lt_relB {sc : CofExp} {q : ℝ} (hp : 1 < p) {W : M3 → ℝ≥0∞} (hW : Bounds p sc q W) {F : M3}
    (hF : 0 < F.det) {t : ℝ≥0∞} (ht : t < relB p W F) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ v : W1p 3 3 (ENNReal.ofReal p) unitQ,
      eLpNorm (fun y => v.toFun y - y) (ENNReal.ofReal p) (volume.restrict unitQ) ≤ δ →
        t ≤ energyAt W F v := by
  by_contra! hcon
  have hp0 : 0 < p := by linarith
  have h1 : ∀ n : ℕ, ∃ v : W1p 3 3 (ENNReal.ofReal p) unitQ,
      eLpNorm (fun y => v.toFun y - y) (ENNReal.ofReal p) (volume.restrict unitQ)
        ≤ ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ∧ energyAt W F v < t :=
    fun n => hcon _ (by positivity)
  choose v hv1 hv2 using h1
  obtain ⟨CF, -, hCF⟩ := hW.at_matrix hp0.le hF
  have hb : ∀ n, eLpNorm (v n).grad (ENNReal.ofReal p) (volume.restrict unitQ)
      ≤ (ENNReal.ofReal (9 ^ p) * (CF * (1 + t))) ^ (1 / p) := by
    intro n
    rw [← ENNReal.rpow_le_rpow_iff hp0, eLpNorm_ofReal_rpow hp, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    calc ∫⁻ x in unitQ, ‖(v n).grad x‖ₑ ^ p
        ≤ ∫⁻ x in unitQ, ENNReal.ofReal (9 ^ p) * (CF * (1 + W (F * gradM (v n) x))) :=
          lintegral_mono fun x => (enorm_rpow_le_H (sc := sc) (q := q) hp0 _).trans
            (mul_le_mul' le_rfl (hCF _).1)
      _ = ENNReal.ofReal (9 ^ p) * (CF * (1 + energyAt W F (v n))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
            lintegral_const, Measure.restrict_apply_univ, volume_unitQ, one_mul]
          rfl
      _ ≤ _ := by gcongr; exact (hv2 n).le
  have hBt : (ENNReal.ofReal (9 ^ p) * (CF * (1 + t))) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ht.ne_top⟩)))
  have h0 : Tendsto (fun j => eLpNorm (fun y => (v j).toFun y - y) (ENNReal.ofReal p)
      (volume.restrict unitQ)) atTop (𝓝 0) := by
    have h3 := ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rw [ENNReal.coe_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) hv1
  have h2 : relB p W F ≤ t := (iInf₂_le v (tendsToId_of_tendsto hp h0 hBt hb)).trans
    ((liminf_le_liminf (Eventually.of_forall fun n => (hv2 n).le)).trans (liminf_const t).le)
  exact absurd h2 (not_le.2 ht)

end DetCofPos
