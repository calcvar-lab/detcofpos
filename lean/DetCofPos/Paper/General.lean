import DetCofPos.Paper.Relax

/-!
# Lower semicontinuity without growth condition

This file is `rem:general`. Let `1 < p`, and let `W` be a Borel function on the `3 × 3` matrices
with values in `[0, ∞]`. For every matrix `F`, singular or not, `cellB p W F` is the infimum of
`liminf_j ∫_Q W (Dv_j)` over the sequences which converge weakly to `x ↦ F x` in `W^{1,p}(Q)`.

* `cellB_eq_relB`: `cellB p W F = relB p W F` if `det F ≠ 0`.
* `lsc_of_cellB_eq`: the lower semicontinuity along a sequence, if `cellB p W = W` at almost every
  gradient of the limit.
* `cellB_eq_iff_lsc`: `cellB p W = W` on all matrices if and only if the energy is sequentially
  weakly lower semicontinuous on `W^{1,p}(Ω)` for every bounded open set `Ω`.
* `cellB_eq_top`: under the growth condition, `cellB p W F = ∞` if `det F ≤ 0`.

No growth and no coercivity is assumed. The coercive case is applied to `W + ε |·|^p`, and `ε`
tends to zero.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} {Ω : Set (Sp 3)}

/-- The image of a Sobolev map by a linear map. -/
noncomputable def compL (hp : 1 < p) (L : Tgt 3 →L[ℝ] Tgt 3) (u : W1p 3 3 (ENNReal.ofReal p) Ω) :
    W1p 3 3 (ENNReal.ofReal p) Ω where
  toFun := fun x => L (u.toFun x)
  grad := fun x => L.comp (u.grad x)
  memLp := L.comp_memLp' u.memLp
  memLp_grad := ((ContinuousLinearMap.compL ℝ (Sp 3) (Tgt 3) (Tgt 3)) L).comp_memLp' u.memLp_grad
  weak := HasWeakGrad.comp_left (fact_one_lt hp).out.le u.memLp u.memLp_grad u.weak L

/-- The linear map `x ↦ F x` on the unit cube. -/
noncomputable def linW (hp : 1 < p) (F : M3) : W1p 3 3 (ENNReal.ofReal p) unitQ :=
  compL hp (toL F) (idW (ENNReal.ofReal p))

theorem gradM_compL (hp : 1 < p) (F : M3) (u : W1p 3 3 (ENNReal.ofReal p) Ω) (x : Sp 3) :
    gradM (compL hp (toL F) u) x = F * gradM u x := by
  rw [gradM_eq_mt, gradM_eq_mt]
  change mt ((toL F).comp (u.grad x)) = _
  rw [mt_comp', mt_toL]

theorem gradM_linW (hp : 1 < p) (F : M3) (x : Sp 3) : gradM (linW hp F) x = F := by
  rw [linW, gradM_compL, gradM_idW, mul_one]

theorem weakLp_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {r : ℝ≥0∞} {f : ℕ → Sp 3 → E} {g : Sp 3 → E} (h : WeakLpTendsto r Ω f g)
    (L : E →L[ℝ] G) : WeakLpTendsto r Ω (fun j x => L (f j x)) fun x => L (g x) := by
  intro s ℓ hs hℓ
  exact h s (fun x => (ℓ x).comp L) hs
    (((ContinuousLinearMap.compL ℝ E G ℝ).flip L).comp_memLp' hℓ)

theorem weakW1p_compL (hp : 1 < p) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}
    {φ : W1p 3 3 (ENNReal.ofReal p) Ω} (h : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ)
    (L : Tgt 3 →L[ℝ] Tgt 3) :
    WeakW1pTendsto (ENNReal.ofReal p) Ω (fun j => compL hp L (u j)) (compL hp L φ) :=
  ⟨weakLp_comp h.1 L, weakLp_comp h.2 (ContinuousLinearMap.compL ℝ (Sp 3) (Tgt 3) (Tgt 3) L)⟩

/-- The infimum of `liminf_j ∫_Q W (Dv_j)` over the sequences `v_j ⇀ F x` in `W^{1,p}(Q)`. -/
noncomputable def cellB (hp : 1 < p) (W : M3 → ℝ≥0∞) (F : M3) : ℝ≥0∞ :=
  ⨅ (v : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ)
    (_ : WeakW1pTendsto (ENNReal.ofReal p) unitQ v (linW hp F)),
    liminf (fun j => energy W (v j)) atTop

theorem cellB_le_liminf (hp : 1 < p) (W : M3 → ℝ≥0∞) {F : M3}
    {v : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ}
    (h : WeakW1pTendsto (ENNReal.ofReal p) unitQ v (linW hp F)) :
    cellB hp W F ≤ liminf (fun j => energy W (v j)) atTop :=
  iInf₂_le v h

theorem energy_linW (hp : 1 < p) (W : M3 → ℝ≥0∞) (F : M3) : energy W (linW hp F) = W F := by
  simp only [energy, gradM_linW]
  rw [setLIntegral_const, volume_unitQ, mul_one]

theorem cellB_le (hp : 1 < p) (W : M3 → ℝ≥0∞) (F : M3) : cellB hp W F ≤ W F := by
  have h : WeakW1pTendsto (ENNReal.ofReal p) unitQ (fun _ => linW hp F) (linW hp F) :=
    ⟨fun _ _ _ _ => tendsto_const_nhds, fun _ _ _ _ => tendsto_const_nhds⟩
  refine (cellB_le_liminf hp W h).trans_eq ?_
  rw [liminf_const, energy_linW]

theorem cellB_mono (hp : 1 < p) {V : M3 → ℝ≥0∞} (h : ∀ A, W A ≤ V A) (F : M3) :
    cellB hp W F ≤ cellB hp V F := by
  refine le_iInf₂ fun v hv => (iInf₂_le v hv).trans (liminf_le_liminf ?_)
  exact Eventually.of_forall fun j => lintegral_mono fun x => h (gradM (v j) x)

/-- **The two cell values coincide** at the invertible matrices. -/
theorem cellB_eq_relB (hp : 1 < p) (W : M3 → ℝ≥0∞) {F : M3} (hF : F.det ≠ 0) :
    cellB hp W F = relB p W F := by
  refine le_antisymm (le_iInf₂ fun u hu => ?_) (le_iInf₂ fun v hv => ?_)
  · have h : WeakW1pTendsto (ENNReal.ofReal p) unitQ u (idW (ENNReal.ofReal p)) := hu
    refine (cellB_le_liminf hp W (weakW1p_compL hp h (toL F))).trans_eq ?_
    simp only [energy, gradM_compL, energyAt]
  · have h := weakW1p_compL hp hv (toL F⁻¹)
    have e : ∀ x : Sp 3, toL F⁻¹ (toL F x) = x := fun x => toL_inv_apply hF x
    have h' : TendsToId fun j => compL hp (toL F⁻¹) (v j) := by
      refine ⟨?_, ?_⟩
      · have := h.1
        rwa [show (compL hp (toL F⁻¹) (linW hp F)).toFun = fun x => x from funext e] at this
      · have := h.2
        rwa [show (compL hp (toL F⁻¹) (linW hp F)).grad =
          fun _ => ContinuousLinearMap.id ℝ (Sp 3) from
            funext fun _ => ContinuousLinearMap.ext e] at this
    refine (iInf₂_le _ h').trans_eq ?_
    simp only [energy, gradM_compL, energyAt, Matrix.mul_nonsing_inv_cancel_left _ _ hF.isUnit]

/-! ## The coercive case -/

/-- **Quantitative form of the definition**, for a coercive function. -/
theorem exists_delta_of_lt_cellB (hp : 1 < p) {ε : ℝ≥0} (hε : 0 < ε)
    (hW : ∀ A : M3, ε * ‖toL A‖ₑ ^ p ≤ W A) {F : M3} {t : ℝ≥0∞} (ht : t < cellB hp W F) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ v : W1p 3 3 (ENNReal.ofReal p) unitQ,
      eLpNorm (fun y => v.toFun y - toL F y) (ENNReal.ofReal p) (volume.restrict unitQ) ≤ δ →
        t ≤ energy W v := by
  by_contra! hcon
  have hp0 : 0 < p := by linarith
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε.ne'
  have h1 : ∀ n : ℕ, ∃ v : W1p 3 3 (ENNReal.ofReal p) unitQ,
      eLpNorm (fun y => v.toFun y - toL F y) (ENNReal.ofReal p) (volume.restrict unitQ)
        ≤ ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) ∧ energy W v < t :=
    fun n => hcon _ (by positivity)
  choose v hv1 hv2 using h1
  have hb : ∀ n, eLpNorm (v n).grad (ENNReal.ofReal p) (volume.restrict unitQ)
      ≤ ((ε : ℝ≥0∞)⁻¹ * t) ^ (1 / p) := by
    intro n
    rw [← ENNReal.rpow_le_rpow_iff hp0, eLpNorm_ofReal_rpow hp, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    calc ∫⁻ x in unitQ, ‖(v n).grad x‖ₑ ^ p
        ≤ ∫⁻ x in unitQ, (ε : ℝ≥0∞)⁻¹ * W (gradM (v n) x) := by
          refine lintegral_mono fun x => ?_
          have h := hW (gradM (v n) x)
          rw [show toL (gradM (v n) x) = (v n).grad x from toL_toMatrix' _] at h
          rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hε0)
            (Or.inl ENNReal.coe_ne_top), mul_comm]
          exact h
      _ = (ε : ℝ≥0∞)⁻¹ * energy W (v n) :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hε0)
      _ ≤ _ := by gcongr; exact (hv2 n).le
  have hBt : ((ε : ℝ≥0∞)⁻¹ * t) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hε0) ht.ne_top)
  have h0 : Tendsto (fun j => eLpNorm (fun y => (v j).toFun y - (linW hp F).toFun y)
      (ENNReal.ofReal p) (volume.restrict unitQ)) atTop (𝓝 0) := by
    have h3 := ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    rw [ENNReal.coe_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) hv1
  have h2 : cellB hp W F ≤ t := (iInf₂_le v (weakW1p_of_tendsto hp isOpen_unitQ
    (by rw [volume_unitQ]; exact ENNReal.one_ne_top) h0 hBt hb)).trans
    ((liminf_le_liminf (Eventually.of_forall fun n => (hv2 n).le)).trans (liminf_const t).le)
  exact absurd h2 (not_le.2 ht)

theorem energy_blowUp_id (hp : 1 < p) (u : W1p 3 3 (ENNReal.ofReal p) Ω) {x₀ : Sp 3} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : ball x₀ ρ ⊆ Ω) (W : M3 → ℝ≥0∞) (a : Tgt 3) :
    energy W (blowUp hp u hρ hB (ContinuousLinearMap.id ℝ (Tgt 3)) a)
      = ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ * ∫⁻ x in ball x₀ ρ, W (gradM u x) := by
  rw [energy, ← lintegral_comp_scale x₀ hρ fun x => W (gradM u x)]
  refine lintegral_congr fun y => ?_
  rw [gradM, blowUp_grad, ContinuousLinearMap.id_comp]
  rfl

theorem eLpNorm_blowUp_id_sub_le (hp : 1 < p) (u : W1p 3 3 (ENNReal.ofReal p) Ω) {x₀ : Sp 3}
    {ρ : ℝ} (hρ : 0 < ρ) (hB : ball x₀ ρ ⊆ Ω) (F : M3) (a : Tgt 3) :
    eLpNorm (fun y => (blowUp hp u hρ hB (ContinuousLinearMap.id ℝ (Tgt 3))
        (a + (2 * ρ) • (cQ - toL F cQ))).toFun y - toL F y) (ENNReal.ofReal p)
        (volume.restrict unitQ)
      ≤ ENNReal.ofReal (2 * ρ)⁻¹ *
        (ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ ^ (1 / ENNReal.ofReal p).toReal *
          eLpNorm (fun x => u.toFun x - toL F (x - x₀) - a) (ENNReal.ofReal p)
            (volume.restrict (ball x₀ ρ))) := by
  have hs : (0 : ℝ) < 2 * ρ := by positivity
  rw [← eLpNorm_comp_scale ENNReal.ofReal_ne_top x₀ hρ fun x => u.toFun x - toL F (x - x₀) - a]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun y => ?_) _
  have e : (blowUp hp u hρ hB (ContinuousLinearMap.id ℝ (Tgt 3))
      (a + (2 * ρ) • (cQ - toL F cQ))).toFun y - toL F y = (2 * ρ)⁻¹ •
      (u.toFun (scale x₀ (2 * ρ) y) - toL F (scale x₀ (2 * ρ) y - x₀) - a) := by
    have h1 : toL F (scale x₀ (2 * ρ) y - x₀) = (2 * ρ) • (toL F y - toL F cQ) := by
      rw [scale_eq, add_sub_cancel_left, map_smul, map_sub]
    rw [h1]
    simp only [blowUp, smul_apply, ContinuousLinearMap.id_apply, smul_sub, smul_add, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]

/-- **The blow-up argument at a point**, for a coercive function. -/
theorem eventually_le_cellB (hp : 1 < p) {ε : ℝ≥0} (hε : 0 < ε)
    (hW : ∀ A : M3, ε * ‖toL A‖ₑ ^ p ≤ W A)
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}
    {φ : W1p 3 3 (ENNReal.ofReal p) Ω} (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ)
    {x₀ : Sp 3} (hxΩ : x₀ ∈ Ω)
    (hx : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun y => φ.grad y - φ.grad x₀) (ENNReal.ofReal p)
        (volume.restrict (closedBall x₀ ρ)) ≤
          ε * volume (closedBall x₀ ρ) ^ (1 / (ENNReal.ofReal p).toReal))
    {t : ℝ≥0∞} (ht : t < cellB hp W (gradM φ x₀)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      t * volume (ball x₀ ρ) ≤ ∫⁻ x in ball x₀ ρ, W (gradM (u j) x) := by
  have := fact_one_lt hp
  have := fact_ne_top p
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := (fact_one_lt hp).out.le
  have hv : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hv
  obtain ⟨δ, hδ, hQL⟩ := exists_delta_of_lt_cellB hp hε hW ht
  set F := gradM φ x₀ with hF
  have hFL : toL F = φ.grad x₀ := toL_toMatrix' (φ.grad x₀)
  -- the small parameter
  set η : ℝ≥0 := δ / 10 with hη
  have hη0 : 0 < η := by positivity
  have hηδ : (10 : ℝ≥0∞) * η ≤ δ := by
    have h1 : 10 * η = δ := by rw [hη]; field_simp
    exact_mod_cast h1.le
  -- the affine map
  set A : Sp 3 → Tgt 3 := fun x => toL F (x - x₀) with hA
  have hAc : ContDiff ℝ (⊤ : ℕ∞) A :=
    (toL F).contDiff.comp (contDiff_id.sub contDiff_const)
  have hAd : fderiv ℝ A = fun _ => φ.grad x₀ := by
    funext x
    have h1 : HasFDerivAt A ((toL F).comp (ContinuousLinearMap.id ℝ (Sp 3))) x :=
      (toL F).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
    rw [h1.fderiv, ContinuousLinearMap.comp_id, hFL]
  have hAw : HasWeakGrad Ω A fun _ => φ.grad x₀ := by
    rw [← hAd]; exact hasWeakGrad_of_contDiff hAc Ω
  have hAm : MemLp A (ENNReal.ofReal p) (volume.restrict Ω) := by
    obtain ⟨C, hC⟩ := (hb.isCompact_closure.image hAc.continuous).isBounded.exists_norm_le
    refine MemLp.of_bound hAc.continuous.aestronglyMeasurable C ?_
    exact (ae_restrict_mem hΩ.measurableSet).mono fun x hx =>
      hC _ (mem_image_of_mem _ (subset_closure hx))
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hxΩ
  filter_upwards [hx η hη0, self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hR)] with ρ
    hρ1 (hρ : 0 < ρ) hρR
  have hcB : closedBall x₀ ρ ⊆ Ω := (closedBall_subset_ball hρR).trans hball
  have hB : ball x₀ ρ ⊆ Ω := ball_subset_closedBall.trans hcB
  have hs : (0 : ℝ) < 2 * ρ := by positivity
  -- the measure of the cube
  have hvol : volume (closedBall x₀ ρ) = ENNReal.ofReal ((2 * ρ) ^ 3) := by
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, Real.volume_pi_ball _ hρ, Fintype.card_fin]
  have hvolb : volume (ball x₀ ρ) = ENNReal.ofReal ((2 * ρ) ^ 3) := by
    rw [Real.volume_pi_ball _ hρ, Fintype.card_fin]
  set S : ℝ≥0∞ := ENNReal.ofReal (2 * ρ) with hS
  set V : ℝ≥0∞ := ENNReal.ofReal ((2 * ρ) ^ 3) with hV
  have hS0 : S ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hSt : S ≠ ⊤ := ENNReal.ofReal_ne_top
  have hV0 : V ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hVt : V ≠ ⊤ := ENNReal.ofReal_ne_top
  set κ : ℝ≥0∞ := V ^ (1 / p) with hκ
  have hκ0 : κ ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVt).ne'
  have hκt : κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hVt
  have hE0 : S * κ * η ≠ 0 := mul_ne_zero (mul_ne_zero hS0 hκ0) (ENNReal.coe_ne_zero.2 hη0.ne')
  have hEt : S * κ * η ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hSt hκt) ENNReal.coe_ne_top
  -- Poincaré's inequality for `φ - A`
  rw [hvol, ENNReal.toReal_ofReal hp0.le, ← hκ] at hρ1
  obtain ⟨a, ha⟩ := exists_poincare hΩ (φ.memLp.sub hAm) (φ.memLp_grad.sub (memLp_const _))
    (HasWeakGrad.sub hp1 φ.memLp φ.memLp_grad hAm (memLp_const _) φ.weak hAw) hρ hcB
    (ENNReal.toReal_pos hE0 hEt)
  rw [ENNReal.ofReal_toReal hEt] at ha
  have ha' : eLpNorm (fun x => φ.toFun x - A x - a) (ENNReal.ofReal p)
      (volume.restrict (ball x₀ ρ)) ≤ 9 * (S * κ * η) := by
    refine ha.trans ?_
    have h1 := (eLpNorm_mono_measure (fun y => φ.grad y - φ.grad x₀)
      (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans hρ1
    calc S * 2 ^ 3 * eLpNorm (fun y => φ.grad y - φ.grad x₀) (ENNReal.ofReal p)
          (volume.restrict (ball x₀ ρ)) + S * κ * η
        ≤ S * 2 ^ 3 * (η * κ) + S * κ * η := by gcongr
      _ = 9 * (S * κ * η) := by ring
  -- strong convergence on the cube
  have h2 := (tendsto_eLpNorm_local hp hΩ hw (isCompact_closedBall x₀ ρ) hcB).eventually
    (gt_mem_nhds (pos_iff_ne_zero.2 hE0))
  filter_upwards [h2] with j hj
  have h3 : eLpNorm (fun x => (u j).toFun x - toL F (x - x₀) - a) (ENNReal.ofReal p)
      (volume.restrict (ball x₀ ρ)) ≤ 10 * (S * κ * η) := by
    have e : (fun x => (u j).toFun x - toL F (x - x₀) - a)
        = (fun x => (u j).toFun x - φ.toFun x) + fun x => φ.toFun x - A x - a := by
      funext x; simp only [Pi.add_apply, hA]; abel
    have hle := Measure.restrict_mono hB (le_refl (volume : Measure (Sp 3)))
    rw [e]
    refine (eLpNorm_add_le (((u j).memLp.sub φ.memLp).1.mono_measure hle)
      ((((φ.memLp.sub hAm).1).mono_measure hle).sub aestronglyMeasurable_const) hp1).trans ?_
    calc _ ≤ S * κ * η + 9 * (S * κ * η) := by
          refine add_le_add (le_trans ?_ hj.le) ha'
          exact eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)
      _ = _ := by ring
  -- the rescaled map is close to the linear map
  have h4 : eLpNorm (fun y => (blowUp hp (u j) hρ hB (ContinuousLinearMap.id ℝ (Tgt 3))
      (a + (2 * ρ) • (cQ - toL F cQ))).toFun y - toL F y) (ENNReal.ofReal p)
      (volume.restrict unitQ) ≤ δ := by
    refine (eLpNorm_blowUp_id_sub_le hp (u j) hρ hB F a).trans (le_trans ?_ hηδ)
    have e2 : ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ ^ (1 / ENNReal.ofReal p).toReal = κ⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_rpow, hκ, one_div,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
    rw [ENNReal.ofReal_inv_of_pos hs, e2]
    calc S⁻¹ * (κ⁻¹ * eLpNorm (fun x => (u j).toFun x - toL F (x - x₀) - a) (ENNReal.ofReal p)
          (volume.restrict (ball x₀ ρ))) ≤ S⁻¹ * (κ⁻¹ * (10 * (S * κ * η))) := by gcongr
      _ = (S⁻¹ * S) * (κ⁻¹ * κ) * (10 * η) := by ring
      _ = 10 * η := by
          rw [ENNReal.inv_mul_cancel hS0 hSt, ENNReal.inv_mul_cancel hκ0 hκt, one_mul, one_mul]
  have h5 := hQL _ h4
  rw [energy_blowUp_id, ENNReal.ofReal_inv_of_pos (by positivity)] at h5
  rw [hvolb]
  calc t * V ≤ (V⁻¹ * ∫⁻ x in ball x₀ ρ, W (gradM (u j) x)) * V := by gcongr
    _ = (V⁻¹ * V) * ∫⁻ x in ball x₀ ρ, W (gradM (u j) x) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hV0 hVt, one_mul]

/-! ## The general case -/

theorem aemeasurable_comp_gradM (hW : Measurable[borel M3] W)
    (v : W1p 3 3 (ENNReal.ofReal p) Ω) :
    AEMeasurable (fun x => W (gradM v x)) (volume.restrict Ω) := by
  have hc : Continuous fun A : Mat 3 3 => (LinearMap.toMatrix' (A : Sp 3 →ₗ[ℝ] Tgt 3) : M3) := by
    refine continuous_matrix fun i k => ?_
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    fun_prop
  have h1 : AEStronglyMeasurable (fun x => gradM v x) (volume.restrict Ω) :=
    hc.comp_aestronglyMeasurable v.memLp_grad.1
  let _ : MeasurableSpace M3 := borel M3
  have : BorelSpace M3 := ⟨rfl⟩
  have : TopologicalSpace.PseudoMetrizableSpace M3 :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  exact hW.comp_aemeasurable h1.aemeasurable

/-- **Lower semicontinuity along a sequence.** No growth and no coercivity is assumed. The equality
of the cell values is used only at almost every gradient of the limit. -/
theorem lsc_of_cellB_eq (hp : 1 < p) (hWm : Measurable[borel M3] W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}
    {φ : W1p 3 3 (ENNReal.ofReal p) Ω} (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ)
    (hB : ∀ᵐ x ∂volume.restrict Ω, cellB hp W (gradM φ x) = W (gradM φ x)) :
    energy W φ ≤ liminf (fun j => energy W (u j)) atTop := by
  have := fact_one_lt hp
  have := fact_ne_top p
  have hp0 : 0 < p := by linarith
  have hv : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  obtain ⟨C, hC, -, hCg⟩ := hw.exists_bound hp
  have hCp : C ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hC
  -- the inequality for `W + ε |·|^p`
  have key : ∀ ε : ℝ≥0, 0 < ε →
      energy W φ ≤ liminf (fun j => energy W (u j)) atTop + ε * C ^ p := by
    intro ε hε
    set V : M3 → ℝ≥0∞ := fun A => W A + ε * ‖toL A‖ₑ ^ p with hV
    have h1 : energy W φ ≤ liminf (fun j => ∫⁻ x in Ω, V (gradM (u j) x)) atTop := by
      refine lintegral_le_liminf_of_local hΩ hv (aemeasurable_comp_gradM hWm φ) ?_
      filter_upwards [hB, ae_lebesgue_point hΩ hv φ.memLp_grad,
        ae_restrict_mem hΩ.measurableSet] with x hx1 hx2 hxΩ t ht
      refine eventually_le_cellB hp hε (fun A => le_add_self) hΩ hb hw hxΩ hx2 (ht.trans_le ?_)
      rw [← hx1]
      exact cellB_mono hp (fun A => le_self_add) _
    have h2 : ∀ j, ∫⁻ x in Ω, V (gradM (u j) x) ≤ energy W (u j) + ε * C ^ p := by
      intro j
      rw [hV, lintegral_add_left' (aemeasurable_comp_gradM hWm (u j)),
        lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
      have e : ∀ x, toL (gradM (u j) x) = (u j).grad x := fun x => toL_toMatrix' _
      simp only [e]
      rw [← eLpNorm_ofReal_rpow hp]
      exact ENNReal.rpow_le_rpow (hCg j) hp0.le
    refine h1.trans ((liminf_le_liminf (Eventually.of_forall h2)).trans (le_of_eq ?_))
    exact liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)
  -- `ε` tends to zero
  have h3 : Tendsto (fun n : ℕ => liminf (fun j => energy W (u j)) atTop +
      ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * C ^ p) atTop
      (𝓝 (liminf (fun j => energy W (u j)) atTop + 0 * C ^ p)) := by
    refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr hCp))
    simpa using ENNReal.tendsto_coe.2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  rw [zero_mul, add_zero] at h3
  exact ge_of_tendsto' h3 fun n => key _ (by positivity)

/-- **The equivalence of `rem:general`.** The implication from right to left uses only the unit
cube. -/
theorem cellB_eq_iff_lsc (hp : 1 < p) (hWm : Measurable[borel M3] W) :
    (∀ F : M3, cellB hp W F = W F) ↔
      ∀ Ω : Set (Sp 3), IsOpen Ω → Bornology.IsBounded Ω → WeaklyLsc p W Ω := by
  refine ⟨fun h Ω hΩ hb φ u hw => lsc_of_cellB_eq hp hWm hΩ hb hw
    (Eventually.of_forall fun x => h _), fun h F => le_antisymm (cellB_le hp W F) ?_⟩
  refine le_iInf₂ fun v hv => ?_
  have := h unitQ isOpen_unitQ isBounded_unitQ _ _ hv
  rwa [energy_linW] at this

/-- **The matrices with nonpositive determinant.** Under the growth condition the cell value is
infinite there. Proposition `th:lsc` is therefore a particular case of `cellB_eq_iff_lsc`. -/
theorem cellB_eq_top (hp : 3 < p) (hq : 0 < q) (hW : Bounds p sc q W) {F : M3} (hF : ¬ 0 < F.det) :
    cellB (by linarith : 1 < p) W F = ⊤ := by
  have hp1 : 1 < p := by linarith
  have hv : volume unitQ ≠ ⊤ := by rw [volume_unitQ]; exact ENNReal.one_ne_top
  refine top_le_iff.1 (le_iInf₂ fun v hw => ?_)
  by_contra hL
  rw [top_le_iff] at hL
  have hfr : ∃ᶠ j in atTop, energy W (v j) < liminf (fun j => energy W (v j)) atTop + 1 :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL one_ne_zero)
  obtain ⟨σ, hσ, hσb⟩ := extraction_of_frequently_atTop hfr
  have hwσ : WeakW1pTendsto (ENNReal.ofReal p) unitQ (fun n => v (σ n)) (linW hp1 F) :=
    ⟨fun r ℓ h1 h2 => (hw.1 r ℓ h1 h2).comp hσ.tendsto_atTop,
      fun r ℓ h1 h2 => (hw.2 r ℓ h1 h2).comp hσ.tendsto_atTop⟩
  have hdet := ae_det_pos_of_bounded hp hq hW isOpen_unitQ hv hwσ
    (ENNReal.add_ne_top.2 ⟨hL, ENNReal.one_ne_top⟩) fun n => (hσb n).le
  simp only [gradM_linW] at hdet
  have : NeBot (ae (volume.restrict unitQ)) := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, volume_unitQ]; exact one_ne_zero
  exact hF hdet.exists.choose_spec

end DetCofPos.Paper
