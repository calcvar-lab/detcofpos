import DetCofPos.CT.FillEnergy
import DetCofPos.Statements

/-!
# The contraction estimate

`ctFilling : CTFillingStatement`. For `b ∈ ]1, b_*[` and `M ≥ 1` there is a constant `C`, depending
only on `p, q, b, M`, such that `J (h) ≤ C T` for every `h ∈ V(T)` that has a system of spheres of
type `(b, M)`.

The Jordan–Brouwer theorem and the topological degree are not used. The positivity of `det DΘ` is
obtained from the connectedness of `ℝ³ \ {0}` and the Piola identity. The constants are those of the
sup norm of `ℝ³`.

The existence of a system of spheres for every map of the class `V(T)` is a hypothesis here. It is
proved for `3/s + 2/q < 1` in `DetCofPos/Sel/HypGFinal.lean`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

theorem enorm_rpow_le_H_mt {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 0 < p) (G : Mat 3 3) :
    ‖G‖ₑ ^ p ≤ ENNReal.ofReal (9 ^ p) * H p sc q (mt G) := by
  by_cases hd : 0 < (mt G).det
  · rw [H_of_pos hd, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ‖G‖ ^ p ≤ (9 * frob (mt G)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_le_frob G) hp.le
    rw [Real.mul_rpow (by norm_num) (frob_nonneg _)] at h1
    refine h1.trans ?_
    gcongr
    rw [Hr, add_assoc]
    have := cofN_nonneg (mt G)
    exact le_add_of_nonneg_right (by positivity)
  · rw [H_of_nonpos hd, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top

theorem restrict_unitBall : volume.restrict unitBall = volume.restrict puncB := by
  refine Measure.restrict_congr_set ?_
  rw [← unitBall_diff_zero]
  exact (sdiff_null_ae_eq_self (measure_singleton 0)).symm

namespace Setup

variable {p : ℝ} {sc : CofExp} {q b M c : ℝ} {T : ℝ≥0∞} {h : W1p 3 3 (ENNReal.ofReal p) shellC}
  {Z : SphereSystem h.toFun b M}

theorem three_le (H : Setup p sc q b M T h Z c) : 3 ≤ ENNReal.ofReal p := by
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
  exact ENNReal.ofReal_le_ofReal H.hpq.three_lt.le

theorem hasWeakGrad_punc (H : Setup p sc q b M T h Z c) :
    HasWeakGrad puncB (Z.mapV (Rk c b)) (Z.gradV (Rk c b) h.grad) := by
  have hp3 := H.hpq.three_lt
  have f1 := fact_one_lt (show 1 < p by linarith)
  have f2 := fact_ne_top (p := p)
  obtain ⟨D, hD⟩ := H.exists_data
  have hΩ : IsOpen (dom Z c) := H.layersA.pieceMap.locLip.continuousOn.isOpen_inter_preimage
    H.layersA.pieceMap.isOpen_dom isOpen_puncB
  have h1 := hD.hasWeakGrad H.three_le hΩ H.wloc_mapW
  exact h1.congr (fun z hz => (Z.mapV_of_ne _ hz.1).symm) fun z _ => rfl

theorem aesm_gradV (H : Setup p sc q b M T h Z c) :
    AEStronglyMeasurable (Z.gradV (Rk c b) h.grad) (volume.restrict puncB) := by
  obtain ⟨D, hD⟩ := H.exists_data
  have h1 : LocallyIntegrableOn (Z.gradV (Rk c b) h.grad) puncB :=
    (locallyIntegrableOn_iff isOpen_puncB.isLocallyClosed).2 fun K hK hKc =>
      hD.integrableOn_grad H.three_le H.wloc_mapW hKc hK
  exact h1.aestronglyMeasurable

theorem memLp_gradV (H : Setup p sc q b M T h Z c) :
    MemLp (Z.gradV (Rk c b) h.grad) (ENNReal.ofReal p) (volume.restrict unitBall) := by
  have hp : 0 < p := H.hpq.p_pos
  rw [restrict_unitBall]
  refine ⟨H.aesm_gradV, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).2 ?_⟩
  rw [ENNReal.toReal_ofReal hp.le]
  calc ∫⁻ z in puncB, ‖Z.gradV (Rk c b) h.grad z‖ₑ ^ p
      ≤ ∫⁻ z in puncB, ENNReal.ofReal (9 ^ p) * DetCofPos.H p sc q (mt (Z.gradV (Rk c b) h.grad z)) :=
        lintegral_mono fun z => enorm_rpow_le_H_mt hp _
    _ = ENNReal.ofReal (9 ^ p) * ∫⁻ z in puncB, DetCofPos.H p sc q (mt (Z.gradV (Rk c b) h.grad z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (9 ^ p) * (ENNReal.ofReal (constC p sc q b M c) * T) :=
        mul_le_mul' le_rfl H.energy_le
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top H.hT)

theorem exists_bound_mapV (H : Setup p sc q b M T h Z c) :
    ∃ C, ∀ z ∈ unitBall, ‖Z.mapV (Rk c b) z‖ ≤ C := by
  have hK : IsCompact {z : Sp 3 | eN z ≤ 95 / 100} :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_eN continuous_const)
      ((isBounded_eN_lt 1).subset fun z hz => by
        have : eN z ≤ 95 / 100 := hz
        change eN z < 1; linarith)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (H.continuousOn_mapV.mono fun z hz => by
    have : eN z ≤ 95 / 100 := hz
    change eN z < 1; linarith)
  refine ⟨max C 2, fun z hz => ?_⟩
  have hz1 : eN z < 1 := hz
  by_cases h1 : eN z ≤ 95 / 100
  · exact (hC z h1).trans (le_max_left _ _)
  · have h2 := not_le.1 h1
    rw [H.mapV_eq (by linarith) hz1]
    refine ((norm_le_eN _).trans ?_).trans (le_max_right _ _)
    linarith [(H.near (x := z) ⟨by linarith, hz1⟩).2]

theorem isFiniteMeasure_unitBall : IsFiniteMeasure (volume.restrict unitBall) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_eN_lt 1).measure_lt_top⟩

theorem memLp_mapV (H : Setup p sc q b M T h Z c) :
    MemLp (Z.mapV (Rk c b)) (ENNReal.ofReal p) (volume.restrict unitBall) := by
  have := isFiniteMeasure_unitBall
  obtain ⟨C, hC⟩ := H.exists_bound_mapV
  exact MemLp.of_bound (H.continuousOn_mapV.aestronglyMeasurable isOpen_unitBall.measurableSet) C
    ((ae_restrict_mem isOpen_unitBall.measurableSet).mono hC)

/-- **The filling**, as an element of `W^{1,p}` of the unit ball. -/
noncomputable def filling (H : Setup p sc q b M T h Z c) : W1p 3 3 (ENNReal.ofReal p) unitBall where
  toFun := Z.mapV (Rk c b)
  grad := Z.gradV (Rk c b) h.grad
  memLp := H.memLp_mapV
  memLp_grad := H.memLp_gradV
  weak := by
    refine hasWeakGrad_of_diff_zero H.continuousOn_mapV (fun K hK _ => ?_) (by
      rw [unitBall_diff_zero]; exact H.hasWeakGrad_punc)
    have := isFiniteMeasure_unitBall
    have hp1 : 1 ≤ ENNReal.ofReal p := le_trans (by norm_num) H.three_le
    exact (memLp_one_iff_integrable.1 (H.memLp_gradV.mono_exponent hp1)).mono_measure
      (Measure.restrict_mono hK le_rfl)

theorem fills (H : Setup p sc q b M T h Z c) : Fills H.filling h := by
  refine ⟨⟨H.continuousOn_mapV, ?_⟩, 94 / 100, ⟨by norm_num, by norm_num⟩,
    fun x h1 h2 => H.mapV_eq h1 h2⟩
  rw [restrict_unitBall]
  filter_upwards [ae_restrict_of_ae H.ae_det_pos, ae_restrict_mem isOpen_puncB.measurableSet]
    with z hz hzB
  change 0 < (mt (Z.gradV (Rk c b) h.grad z)).det
  rw [det_mt]; exact hz hzB

theorem fillJ_le (H : Setup p sc q b M T h Z c) :
    fillJ p sc q h ≤ ENNReal.ofReal (constC p sc q b M c) * T := by
  refine (iInf₂_le H.filling H.fills).trans ?_
  rw [restrict_unitBall]
  exact H.energy_le

end Setup

/-- `η (b) > 0` for `1 < b < b_*`. -/
theorem etaC_pos {p : ℝ} {sc : CofExp} {q b : ℝ} (hb : b ∈ Ioo 1 (bStar p sc q)) : 0 < etaC p sc q b := by
  have hne : {β | 1 < β ∧ ∀ b ∈ Ioo 1 β, 0 < etaC p sc q b}.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have := hb.2
    rw [bStar, h0, Real.sSup_empty] at this
    linarith [hb.1]
  obtain ⟨β, hβ, hbβ⟩ := exists_lt_of_lt_csSup hne hb.2
  exact hβ.2 b ⟨hb.1, hbβ⟩

/-- **Theorem 1.2 of [CT].** -/
theorem ctFilling : CTFillingStatement := by
  intro p sc q hpq b hb M hM
  have hη := etaC_pos hb
  have hb1 : 0 < b - 1 := by linarith [hb.1]
  set c := max 1 (max (Real.log 2 / (b - 1))
    (M * (3 + p * b ^ 2 + 2 * (sc : ℝ) * b ^ 2 + 3 * q * (1 + b ^ 2)) / etaC p sc q b)) with hc
  have c1 : 1 ≤ c := le_max_left _ _
  have c2 : Real.log 2 ≤ c * (b - 1) := by
    rw [← div_le_iff₀ hb1]; exact (le_max_left _ _).trans (le_max_right _ _)
  have c3 : M * (3 + p * b ^ 2 + 2 * (sc : ℝ) * b ^ 2 + 3 * q * (1 + b ^ 2)) ≤ c * etaC p sc q b := by
    rw [← div_le_iff₀ hη]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hC : 1 ≤ constC p sc q b M c := le_max_left _ _
  refine ⟨(constC p sc q b M c).toNNReal, ?_, fun T _ h hh ⟨Z⟩ => ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; exact hC
  · have H : Setup p sc q b M T h Z c :=
      ⟨hpq, hb.1, hM, by linarith, c2, c3, ENNReal.coe_lt_top, hh⟩
    exact H.fillJ_le

end DetCofPos
