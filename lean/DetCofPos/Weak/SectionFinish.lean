import DetCofPos.Weak.SectionEnergy

/-!
# Conclusion: `J (h) ≤ C T` for the filling `V = A ∘ h ∘ Θ⁻¹`
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

namespace ReverseSetup

variable {p : ℝ} {sc : CofExp} {q b M c C : ℝ} {T : ℝ≥0} {h : W1p 3 3 (ENNReal.ofReal p) shellC} {u : Sp 3 → Sp 3}
  {Z : SphereSystem u b M}

theorem three_le (H : ReverseSetup p sc q b M c C T h Z) : 3 ≤ ENNReal.ofReal p := by
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
  exact ENNReal.ofReal_le_ofReal H.hp.le

theorem hasWeakGrad_punc (H : ReverseSetup p sc q b M c C T h Z) :
    HasWeakGrad puncB (revV h Z (Rk c b)) (revGradV h Z (Rk c b)) := by
  have hp3 := H.hp
  have f1 := fact_one_lt (show 1 < p by linarith)
  have f2 := fact_ne_top (p := p)
  obtain ⟨D, hD⟩ := H.exists_data
  have hΩ : IsOpen (revDom Z c) := H.layersT.pieceMap.locLip.continuousOn.isOpen_inter_preimage
    H.layersT.pieceMap.isOpen_dom isOpen_puncB
  have h1 := hD.hasWeakGrad H.three_le hΩ H.wloc_mapW
  exact h1.congr (fun z hz => (revV_of_ne h Z _ hz.1).symm) fun z _ => rfl

theorem aesm_gradV (H : ReverseSetup p sc q b M c C T h Z) :
    AEStronglyMeasurable (revGradV h Z (Rk c b)) (volume.restrict puncB) := by
  obtain ⟨D, hD⟩ := H.exists_data
  have h1 : LocallyIntegrableOn (revGradV h Z (Rk c b)) puncB :=
    (locallyIntegrableOn_iff isOpen_puncB.isLocallyClosed).2 fun K hK hKc =>
      hD.integrableOn_grad H.three_le H.wloc_mapW hKc hK
  exact h1.aestronglyMeasurable

theorem memLp_gradV (H : ReverseSetup p sc q b M c C T h Z) :
    MemLp (revGradV h Z (Rk c b)) (ENNReal.ofReal p) (volume.restrict unitBall) := by
  have hp : 0 < p := by linarith [H.hp]
  rw [restrict_unitBall]
  refine ⟨H.aesm_gradV, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).2 ?_⟩
  rw [ENNReal.toReal_ofReal hp.le]
  calc ∫⁻ z in puncB, ‖revGradV h Z (Rk c b) z‖ₑ ^ p
      ≤ ∫⁻ z in puncB, ENNReal.ofReal (9 ^ p) * DetCofPos.H p sc q (mt (revGradV h Z (Rk c b) z)) :=
        lintegral_mono fun z => enorm_rpow_le_H_mt hp _
    _ = ENNReal.ofReal (9 ^ p) * ∫⁻ z in puncB, DetCofPos.H p sc q (mt (revGradV h Z (Rk c b) z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (9 ^ p) * (ENNReal.ofReal C * T) := mul_le_mul' le_rfl H.energy_le
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)

theorem exists_bound_revV (H : ReverseSetup p sc q b M c C T h Z) :
    ∃ B, ∀ z ∈ unitBall, ‖revV h Z (Rk c b) z‖ ≤ B := by
  have hK : IsCompact {z : Sp 3 | eN z ≤ 95 / 100} :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_eN continuous_const)
      ((isBounded_eN_lt 1).subset fun z hz => by
        have : eN z ≤ 95 / 100 := hz
        change eN z < 1; linarith)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (H.continuousOn_revV.mono fun z hz => by
    have : eN z ≤ 95 / 100 := hz
    change eN z < 1; linarith)
  refine ⟨max B 2, fun z hz => ?_⟩
  have hz1 : eN z < 1 := hz
  by_cases h1 : eN z ≤ 95 / 100
  · exact (hB z h1).trans (le_max_left _ _)
  · have h2 := not_le.1 h1
    rw [H.revV_eq h2 hz1]
    refine ((norm_le_eN _).trans ?_).trans (le_max_right _ _)
    linarith [(H.near (x := z) ⟨by linarith, hz1⟩).2]

theorem memLp_revV (H : ReverseSetup p sc q b M c C T h Z) :
    MemLp (revV h Z (Rk c b)) (ENNReal.ofReal p) (volume.restrict unitBall) := by
  have := Setup.isFiniteMeasure_unitBall
  obtain ⟨B, hB⟩ := H.exists_bound_revV
  exact MemLp.of_bound (H.continuousOn_revV.aestronglyMeasurable isOpen_unitBall.measurableSet) B
    ((ae_restrict_mem isOpen_unitBall.measurableSet).mono hB)

/-- **The filling**, as an element of `W^{1,p}` of the unit ball. -/
noncomputable def filling (H : ReverseSetup p sc q b M c C T h Z) :
    W1p 3 3 (ENNReal.ofReal p) unitBall where
  toFun := revV h Z (Rk c b)
  grad := revGradV h Z (Rk c b)
  memLp := H.memLp_revV
  memLp_grad := H.memLp_gradV
  weak := by
    refine hasWeakGrad_of_diff_zero H.continuousOn_revV (fun K hK _ => ?_) (by
      rw [unitBall_diff_zero]; exact H.hasWeakGrad_punc)
    have := Setup.isFiniteMeasure_unitBall
    have hp1 : 1 ≤ ENNReal.ofReal p := le_trans (by norm_num) H.three_le
    exact (memLp_one_iff_integrable.1 (H.memLp_gradV.mono_exponent hp1)).mono_measure
      (Measure.restrict_mono hK le_rfl)

theorem fills (H : ReverseSetup p sc q b M c C T h Z) : Fills H.filling h := by
  refine ⟨⟨H.continuousOn_revV, ?_⟩, 95 / 100, ⟨by norm_num, by norm_num⟩,
    fun x h1 h2 => H.revV_eq h1 h2⟩
  rw [restrict_unitBall]
  filter_upwards [ae_restrict_of_ae H.ae_det_pos, ae_restrict_mem isOpen_puncB.measurableSet]
    with z hz hzB
  change 0 < (mt (revGradV h Z (Rk c b) z)).det
  rw [det_mt]; exact hz hzB

end ReverseSetup

/-- **The energy of the filling `A ∘ h ∘ Θ⁻¹` bounds `J (h)`.** -/
theorem fillJ_reverse {p : ℝ} {sc : CofExp} {q b M c C : ℝ} {T : ℝ≥0}
    {h : W1p 3 3 (ENNReal.ofReal p) shellC} {u : Sp 3 → Sp 3} {Z : SphereSystem u b M}
    (H : ReverseSetup p sc q b M c C T h Z) :
    fillJ p sc q h ≤ ENNReal.ofReal C * T := by
  refine (iInf₂_le H.filling H.fills).trans ?_
  rw [restrict_unitBall]
  exact H.energy_le

end DetCofPos.ReverseFilling
