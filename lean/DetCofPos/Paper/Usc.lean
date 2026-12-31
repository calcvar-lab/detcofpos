import DetCofPos.Paper.Trace
import DetCofPos.Polyconvex

/-!
# The Dirichlet cell value

`Z_p W` is upper semicontinuous on the matrices with positive determinant, it is Borel measurable,
and it satisfies the growth condition with the constants of `W`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞}

/-- The growth condition with the constants `c₀` and `C₀`. -/
def Growth (p : ℝ) (sc : CofExp) (q : ℝ) (c₀ C₀ : ℝ≥0) (W : M3 → ℝ≥0∞) : Prop :=
  ∀ A, c₀ * (1 + H p sc q A) ≤ 1 + W A ∧ 1 + W A ≤ C₀ * (1 + H p sc q A)

theorem Growth.eq_top {c₀ C₀ : ℝ≥0} (hc : 0 < c₀) (h : Growth p sc q c₀ C₀ W) {A : M3}
    (hA : ¬ 0 < A.det) : W A = ⊤ := by
  have h1 := (h A).1
  rw [H_of_nonpos hA, add_top, ENNReal.mul_top (by exact_mod_cast hc.ne'), top_le_iff] at h1
  exact (ENNReal.add_eq_top.1 h1).resolve_left ENNReal.one_ne_top

theorem mt_comp' (L M : Mat 3 3) : mt (L.comp M) = mt L * mt M := LinearMap.toMatrix'_comp _ _

theorem mt_add' (L M : Mat 3 3) : mt (L + M) = mt L + mt M :=
  map_add LinearMap.toMatrix' (L : Sp 3 →ₗ[ℝ] Tgt 3) (M : Sp 3 →ₗ[ℝ] Tgt 3)

theorem mt_zero' : mt 0 = 0 := map_zero LinearMap.toMatrix'

theorem mt_id' : mt (ContinuousLinearMap.id ℝ (Sp 3)) = 1 := LinearMap.toMatrix'_id

/-- **`Z_p W (F) = ∞` when `det F ≤ 0`.** -/
theorem cellZ_of_nonpos (hp : 3 < p) {c₀ C₀ : ℝ≥0} (hc : 0 < c₀) (hW : Growth p sc q c₀ C₀ W)
    (hWm : Measurable[borel M3] W) {F : M3} (hF : ¬ 0 < F.det) : cellZ p W F = ⊤ := by
  rw [cellZ, iInf_eq_top]
  intro ζ
  rw [iInf_eq_top]
  intro hζ
  by_contra hne
  obtain ⟨-, h1, h2, -⟩ := integral_of_isW1p0 hp ζ hζ
  have hd : ∀ x, det3 (eR 0 + rowW ζ 0 x) (eR 1 + rowW ζ 1 x) (eR 2 + rowW ζ 2 x) =
      (1 + gradM ζ x).det := fun x => (det_one_add_gradM ζ x).symm
  simp_rw [hd] at h1 h2
  let _ : MeasurableSpace M3 := borel M3
  have : BorelSpace M3 := ⟨rfl⟩
  have hm : AEMeasurable (fun x => W (F * (1 + gradM ζ x))) (volume.restrict unitQ) := by
    have e : (fun x => W (F * (1 + gradM ζ x))) =
        (fun L : Mat 3 3 => W (F * (1 + mt L))) ∘ ζ.grad := by
      funext x; simp only [comp_apply, gradM_eq_mt]
    rw [e]
    have hcm : Continuous fun L : Mat 3 3 => F * (1 + mt L) :=
      continuous_const.matrix_mul (continuous_const.add continuous_mt)
    exact (hWm.comp hcm.measurable).comp_aemeasurable ζ.memLp_grad.1.aemeasurable
  have h3 := ae_lt_top' hm hne
  have h4 : ∀ᵐ x ∂volume.restrict unitQ, 0 < F.det * (1 + gradM ζ x).det := by
    filter_upwards [h3] with x hx
    by_contra h5
    rw [← Matrix.det_mul] at h5
    rw [hW.eq_top hc h5] at hx
    exact lt_irrefl _ hx
  have h5 : ∀ᵐ x ∂volume.restrict unitQ, (1 + gradM ζ x).det ≤ 0 := by
    filter_upwards [h4] with x hx
    by_contra h6
    exact absurd hx (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hF) (not_le.1 h6).le))
  have h6 := integral_nonpos_of_ae (μ := volume.restrict unitQ) h5
  rw [h2] at h6
  linarith

theorem cellZ_le (p : ℝ) (W : M3 → ℝ≥0∞) (F : M3) : cellZ p W F ≤ W F := by
  have h0 := (ZeroMap.empty p).mono (empty_subset unitQ)
  have hφ : IsW1p0 ((ZeroMap.empty p).toW1p Bornology.isBounded_empty unitQ) := by
    refine ⟨fun _ _ => 0, fun _ => ⟨contDiff_const, HasCompactSupport.zero, ?_⟩, ?_, ?_⟩
    · rw [show tsupport (fun _ : Sp 3 => (0 : Tgt 3)) = ∅ from tsupport_eq_empty_iff.2 rfl]
      exact empty_subset _
    · refine tendsto_const_nhds.congr fun _ => ?_
      rw [show ((fun _ => 0) - ((ZeroMap.empty p).toW1p Bornology.isBounded_empty unitQ).toFun :
        Sp 3 → Tgt 3) = 0 from by funext x; exact sub_self _, eLpNorm_zero]
    · refine tendsto_const_nhds.congr fun _ => ?_
      rw [show (fderiv ℝ (fun _ : Sp 3 => (0 : Tgt 3)) -
        ((ZeroMap.empty p).toW1p Bornology.isBounded_empty unitQ).grad) = 0 from by
          funext x; simp [ZeroMap.toW1p], eLpNorm_zero]
  refine (iInf₂_le _ hφ).trans (le_of_eq ?_)
  have : ∀ x, gradM ((ZeroMap.empty p).toW1p Bornology.isBounded_empty unitQ) x = 0 := fun x => by
    rw [gradM_eq_mt]; exact mt_zero'
  simp only [cellEnergy, this, add_zero, mul_one, lintegral_const, Measure.restrict_apply_univ,
    volume_unitQ]

/-- **The growth condition for `Z_p W`**, with the same constants. -/
theorem growth_cellZ (hp : 3 < p) (hq : 0 < q) {c₀ C₀ : ℝ≥0} (hc : 0 < c₀)
    (hW : Growth p sc q c₀ C₀ W) (hWm : Measurable[borel M3] W) : Growth p sc q c₀ C₀ (cellZ p W) := by
  intro F
  by_cases hF : 0 < F.det
  · refine ⟨?_, (add_le_add_right (cellZ_le p W F) 1).trans (hW F).2⟩
    rw [← tsub_le_iff_left]
    refine le_iInf₂ fun ζ hζ => ?_
    rw [tsub_le_iff_left]
    have h1 : H p sc q F ≤ cellEnergy (H p sc q) F ζ := by
      conv_lhs => rw [← cellZ_H hp hq hF]
      exact iInf₂_le ζ hζ
    calc _ ≤ c₀ * (1 + cellEnergy (H p sc q) F ζ) := by gcongr
      _ = ∫⁻ x in unitQ, c₀ * (1 + H p sc q (F * (1 + gradM ζ x))) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const,
            setLIntegral_const, volume_unitQ, one_mul, cellEnergy]
      _ ≤ ∫⁻ x in unitQ, 1 + W (F * (1 + gradM ζ x)) := lintegral_mono fun x => (hW _).1
      _ = _ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, volume_unitQ, one_mul,
            cellEnergy]
  · rw [cellZ_of_nonpos hp hc hW hWm hF, H_of_nonpos hF, add_top]
    refine ⟨le_top, ?_⟩
    rw [ENNReal.mul_top]
    have h1 := (hW F).2
    rw [hW.eq_top hc hF, add_top, H_of_nonpos hF, add_top] at h1
    intro h0
    rw [h0, zero_mul] at h1
    exact absurd h1 (by simp)

theorem continuousAt_Hr (hp : 0 ≤ p) {F : M3} (hF : 0 < F.det) : ContinuousAt (Hr p sc q) F := by
  have hd : Continuous fun A : M3 => A.det := continuous_id.matrix_det
  have hf : Continuous frob := by
    unfold frob
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun j _ => (continuous_id.matrix_elem i j).pow 2)
  exact (((hf.rpow_const fun _ => Or.inr hp).continuousAt).add
    ((continuous_cofN.rpow_const fun _ => Or.inr sc.pos.le).continuousAt)).add
    (hd.continuousAt.rpow_const (Or.inl hF.ne'))

/-- `H` is bounded near a matrix with positive determinant. -/
theorem H_near (hp : 0 ≤ p) {F : M3} (hF : 0 < F.det) : ∀ᶠ A in 𝓝 F, H p sc q A ≤ H p sc q F + 1 := by
  have hd : Continuous fun A : M3 => A.det := continuous_id.matrix_det
  have h1 := continuousAt_Hr (sc := sc) (q := q) hp hF
  filter_upwards [h1.eventually_lt_const (lt_add_one _),
    (isOpen_lt continuous_const hd).mem_nhds hF] with A hA hA'
  rw [H_of_pos hA', H_of_pos hF, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Hr_nonneg p sc q hF)
    zero_le_one]
  exact ENNReal.ofReal_le_ofReal hA.le

/-- The cube of center `cQ` and side `l`. -/
theorem unscale_mem {l : ℝ} (hl : 0 < l) (x : Sp 3) :
    unscale cQ l x ∈ unitQ ↔ x ∈ ball cQ (l / 2) := by
  rw [unitQ_eq_ball, unscale, mem_ball_iff_norm, add_sub_cancel_left, mem_ball_iff_norm, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl), inv_mul_lt_iff₀ hl]
  ring_nf

theorem lintegral_unscale {l : ℝ} (hl : 0 < l) (f : Sp 3 → ℝ≥0∞) :
    ∫⁻ x in ball cQ (l / 2), f (unscale cQ l x) =
      ENNReal.ofReal (l ^ 3) * ∫⁻ y in unitQ, f y := by
  have h := lintegral_comp_scale cQ (half_pos hl) fun x => f (unscale cQ l x)
  rw [show 2 * (l / 2) = l by ring] at h
  simp_rw [unscale_scale cQ hl] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

/-- **Comparison of the cell values** at two close matrices. -/
theorem cellZ_near (hp : 3 < p) {c₀ C₀ : ℝ≥0} (hW : Growth p sc q c₀ C₀ W) {F : M3} (hF : 0 < F.det)
    {ζ : W1p 3 3 (ENNReal.ofReal p) unitQ} (hζ : IsW1p0 ζ) {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    ∀ᶠ A in 𝓝 F, cellZ p W A ≤ ENNReal.ofReal (l ^ 3) * cellEnergy W F ζ +
      C₀ * (1 + (H p sc q F + 1)) * ENNReal.ofReal (1 - l ^ 3) := by
  have hp1 : 1 < p := by linarith
  have hQo := isOpen_unitQ
  have hQb := isBounded_unitQ
  obtain ⟨ζ', hζ', hae⟩ := exists_zeroMap hp hQo.measurableSet hζ
  set g := unitQ.indicator ζ.grad with hg
  have hlQ : closedBall cQ (l / 2) ⊆ unitQ := by
    rw [unitQ_eq_ball]; exact closedBall_subset_ball (by linarith)
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1⟩ := exists_cutoff (isCompact_closedBall cQ (l / 2)) hQo hlQ
  -- the bound of the derivative of the cut-off function
  obtain ⟨K, hK⟩ := ((hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχc.fderiv ℝ))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  -- the affine part
  set D : M3 → Mat 3 3 := fun A => ofMt (A⁻¹ * F - 1) with hD
  set φ : M3 → Sp 3 → Sp 3 := fun A x => χ x • D A (x - cQ) with hφ
  have hφs : ∀ A, ContDiff ℝ (⊤ : ℕ∞) (φ A) := fun A =>
    hχ.smul ((D A).contDiff.comp (contDiff_id.sub contDiff_const))
  have hφt : ∀ A, tsupport (φ A) ⊆ tsupport χ := fun A => tsupport_smul_subset_left χ _
  have hφd : ∀ A x v, fderiv ℝ (φ A) x v = χ x • D A v + fderiv ℝ χ x v • D A (x - cQ) := by
    intro A x v
    have h1 : HasFDerivAt (fun y : Sp 3 => D A (y - cQ)) (D A) x := by
      have := (D A).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const cQ)
      simpa using this
    have h2 := ((hχ.differentiable (by simp) x).hasFDerivAt.smul h1).fderiv
    change (fderiv ℝ (fun y => χ y • D A (y - cQ)) x) v = _
    rw [show fderiv ℝ (fun y => χ y • D A (y - cQ)) x = _ from h2]
    simp
  -- the competitor
  have hZ : ∀ A, ZeroMap p unitQ
      (fun x => φ A x + ofMt (A⁻¹ * F) (l • ζ' (unscale cQ l x)))
      fun x => fderiv ℝ (φ A) x + (ofMt (A⁻¹ * F)).comp (g (unscale cQ l x)) := fun A => by
    refine (ZeroMap.of_contDiff (hφs A) (hχc.of_isClosed_subset (isClosed_tsupport _) (hφt A))
      ((hφt A).trans hχs)).add hp1 (((hζ'.scaled hp1 cQ hl).comp_clm hp1 _).mono fun x hx => ?_)
    exact hlQ (ball_subset_closedBall ((unscale_mem hl x).1 hx))
  -- the matrices far from the small cube
  have hnear : ∀ᶠ A in 𝓝 F, 0 < A.det ∧ ∀ x ∈ unitQ,
      H p sc q (A * (1 + mt (fderiv ℝ (φ A) x))) ≤ H p sc q F + 1 := by
    have hN := H_near (sc := sc) (q := q) (by linarith : 0 ≤ p) hF
    -- uniform convergence
    set Ψ : M3 → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) → M3 := fun A z =>
      A + z.1 • (F - A) + Matrix.vecMulVec ((F - A).mulVec z.2.1) z.2.2 with hΨ
    have hΨc : Continuous fun y : M3 × (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) => Ψ y.1 y.2 := by
      simp only [hΨ]
      refine (continuous_fst.add (continuous_snd.fst.smul (continuous_const.sub
        continuous_fst))).add ?_
      exact ((continuous_const.sub continuous_fst).matrix_mulVec
        continuous_snd.snd.fst).matrix_vecMulVec continuous_snd.snd.snd
    set Kc : Set (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      Icc 0 1 ×ˢ closedBall 0 1 ×ˢ closedBall 0 K with hKc
    have hKcc : IsCompact Kc := isCompact_Icc.prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hev : ∀ᶠ A in 𝓝 F, ∀ z ∈ Kc, H p sc q (Ψ A z) ≤ H p sc q F + 1 := by
      refine hKcc.eventually_forall_of_forall_eventually fun z _ => ?_
      have h1 : Tendsto (fun y : M3 × (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) => Ψ y.1 y.2) (𝓝 (F, z))
          (𝓝 F) := by
        have h2 := hΨc.tendsto (F, z)
        have h3 : Ψ F z = F := by
          simp only [hΨ, sub_self, smul_zero, add_zero, Matrix.zero_mulVec]
          ext i k
          simp
        simpa only [h3] using h2
      exact h1.eventually hN
    have hdet : ∀ᶠ A : M3 in 𝓝 F, 0 < A.det :=
      (isOpen_lt continuous_const continuous_id.matrix_det).mem_nhds hF
    filter_upwards [hev, hdet] with A hA hAd
    refine ⟨hAd, fun x hx => ?_⟩
    set w : Fin 3 → ℝ := fun k => fderiv ℝ χ x (Pi.single k 1) with hw
    have hu : IsUnit A.det := hAd.ne'.isUnit
    have e : A * (1 + mt (fderiv ℝ (φ A) x)) = Ψ A (χ x, x - cQ, w) := by
      have e1 : mt (fderiv ℝ (φ A) x) = χ x • (A⁻¹ * F - 1) +
          Matrix.vecMulVec ((A⁻¹ * F - 1).mulVec (x - cQ)) w := by
        ext i k
        rw [mt_apply, hφd]
        simp only [hD, ofMt_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply,
          Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mulVec_single_one, Matrix.col_apply, hw]
        ring
      have e2 : A * (A⁻¹ * F - 1) = F - A := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
          Matrix.mul_one]
      rw [e1, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, e2,
        Matrix.mul_vecMulVec, Matrix.mulVec_mulVec, e2, ← add_assoc]
    rw [e]
    refine hA _ ⟨⟨(hχ01 x).1, (hχ01 x).2⟩, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have := unitQ_eq_ball ▸ hx
      rw [mem_ball_iff_norm] at this
      exact this.le.trans (by norm_num)
    · rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg hK0).2 fun k => ?_
      refine ((fderiv ℝ χ x).le_opNorm _).trans ?_
      have : ‖(Pi.single k 1 : Sp 3)‖ = 1 := by rw [Pi.norm_single]; simp
      rw [this, mul_one]; exact hK x
  filter_upwards [hnear] with A hA
  obtain ⟨hAd, hA⟩ := hA
  have hu : IsUnit A.det := hAd.ne'.isUnit
  have hAF : A * (A⁻¹ * F) = F := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  refine (iInf₂_le _ ((hZ A).isW1p0 hp hQb Subset.rfl hQo hQb)).trans ?_
  have eg : ∀ x, gradM ((hZ A).toW1p hQb unitQ) x =
      mt (fderiv ℝ (φ A) x) + (A⁻¹ * F) * mt (g (unscale cQ l x)) := fun x => by
    rw [gradM_eq_mt]
    change mt (fderiv ℝ (φ A) x + (ofMt (A⁻¹ * F)).comp (g (unscale cQ l x))) = _
    rw [mt_add', mt_comp', mt_ofMt]
  rw [cellEnergy]
  simp_rw [eg]
  have hsub : unitQ ⊆ ball cQ (l / 2) ∪ (unitQ \ ball cQ (l / 2)) := fun x hx => by
    by_cases h : x ∈ ball cQ (l / 2)
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
  · have h1 := lintegral_unscale hl fun y => W (F * (1 + mt (g y)))
    have h2 : ∫⁻ y in unitQ, W (F * (1 + mt (g y))) = cellEnergy W F ζ := by
      refine setLIntegral_congr_fun hQo.measurableSet fun y hy => ?_
      simp only [hg, indicator_of_mem hy, gradM_eq_mt]
    rw [← h2, ← h1]
    refine le_of_eq (setLIntegral_congr_fun measurableSet_ball fun x hx => ?_)
    have h3 : χ =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_nhdsSet_iff_forall.1 hχ1) x (ball_subset_closedBall hx)
    have h4 : fderiv ℝ (φ A) x = D A := by
      ext v : 1
      rw [hφd, h3.self_of_nhds, h3.fderiv_eq]; simp
    simp only [h4, hD, mt_ofMt]
    congr 1
    rw [← add_assoc, add_sub_cancel, Matrix.mul_add, ← Matrix.mul_assoc A (A⁻¹ * F), hAF,
      Matrix.mul_add, Matrix.mul_one]
  · have hv : volume (unitQ \ ball cQ (l / 2)) = ENNReal.ofReal (1 - l ^ 3) := by
      rw [measure_sdiff (ball_subset_closedBall.trans hlQ) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, volume_unitQ, Real.volume_pi_ball _ (half_pos hl),
        ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
      congr 2
      simp only [Fintype.card_fin]; ring
    rw [← hv, ← setLIntegral_const]
    refine setLIntegral_mono' (hQo.measurableSet.diff measurableSet_ball) fun x hx => ?_
    have h3 : g (unscale cQ l x) = 0 := hζ'.gzero _ fun h => hx.2 ((unscale_mem hl x).1 h)
    rw [h3, mt_zero', Matrix.mul_zero, add_zero]
    refine le_add_self.trans ((hW _).2.trans ?_)
    gcongr
    exact hA x hx.1

/-- **Upper semicontinuity of `Z_p W`** on the matrices with positive determinant. -/
theorem cellZ_usc (hp : 3 < p) {c₀ C₀ : ℝ≥0} (hW : Growth p sc q c₀ C₀ W) :
    UpperSemicontinuousOn (cellZ p W) {F : M3 | 0 < F.det} := by
  intro F hF t ht
  have hF : 0 < F.det := hF
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  obtain ⟨ζ, hζ⟩ := iInf_lt_iff.1 (show cellZ p W F < t from ht)
  obtain ⟨hζ0, hE⟩ := iInf_lt_iff.1 hζ
  set E := cellEnergy W F ζ with hEdef
  set R : ℝ≥0∞ := C₀ * (1 + (H p sc q F + 1)) with hR
  have hRt : R ≠ ⊤ := by
    rw [hR, H_of_pos hF]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)
  have h1 : Tendsto (fun l : ℝ => ENNReal.ofReal (l ^ 3) * E + R * ENNReal.ofReal (1 - l ^ 3))
      (𝓝[<] 1) (𝓝 E) := by
    have k1 : Tendsto (fun l : ℝ => ENNReal.ofReal (l ^ 3)) (𝓝[<] 1) (𝓝 1) := by
      have := ENNReal.tendsto_ofReal (((continuous_pow 3).tendsto (1 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Iio 1)))
      simpa using this
    have k2 : Tendsto (fun l : ℝ => ENNReal.ofReal (1 - l ^ 3)) (𝓝[<] 1) (𝓝 0) := by
      have h3 : Continuous fun l : ℝ => 1 - l ^ 3 := by fun_prop
      have := ENNReal.tendsto_ofReal ((h3.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))
      simpa using this
    have := (ENNReal.Tendsto.mul_const k1 (Or.inr (ne_top_of_lt hE))).add
      (ENNReal.Tendsto.const_mul k2 (Or.inr hRt))
    simpa using this
  have h2 : ∀ᶠ l : ℝ in 𝓝[<] 1, 0 < l := (lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨l, ⟨hl, hl0⟩, hl1⟩ :=
    (((h1.eventually_lt_const hE).and h2).and self_mem_nhdsWithin).exists
  filter_upwards [cellZ_near hp hW hF hζ0 hl0 hl1] with A hA using hA.trans_lt hl

/-- **`Z_p W` is Borel measurable.** -/
theorem measurable_cellZ (hp : 3 < p) {c₀ C₀ : ℝ≥0} (hc : 0 < c₀) (hW : Growth p sc q c₀ C₀ W)
    (hWm : Measurable[borel M3] W) : Measurable[borel M3] (cellZ p W) := by
  let _ : MeasurableSpace M3 := borel M3
  have : BorelSpace M3 := ⟨rfl⟩
  refine measurable_of_Iio fun t => IsOpen.measurableSet ?_
  have ho : IsOpen {F : M3 | 0 < F.det} := isOpen_lt continuous_const continuous_id.matrix_det
  refine isOpen_iff_mem_nhds.2 fun F hF => ?_
  have hF' : 0 < F.det := by
    by_contra h
    have h1 : cellZ p W F < t := hF
    rw [cellZ_of_nonpos hp hc hW hWm h] at h1
    exact absurd h1 not_top_lt
  have h1 := cellZ_usc hp hW F hF' t hF
  rwa [ho.nhdsWithin_eq hF'] at h1

/-- **`lem:usc`.** The function `Z_p W` is equal to `∞` on the matrices with nonpositive
determinant. It is upper semicontinuous on the matrices with positive determinant, Borel measurable,
and satisfies the growth condition with the same constants. -/
theorem usc_cellZ (hp : 3 < p) (hq : 0 < q) (hWm : Measurable[borel M3] W) {c₀ C₀ : ℝ≥0}
    (hc : 0 < c₀) (hW : ∀ A, c₀ * (1 + H p sc q A) ≤ 1 + W A ∧ 1 + W A ≤ C₀ * (1 + H p sc q A)) :
    (∀ F : M3, ¬ 0 < F.det → cellZ p W F = ⊤) ∧
      UpperSemicontinuousOn (cellZ p W) {F : M3 | 0 < F.det} ∧
      Measurable[borel M3] (cellZ p W) ∧
      ∀ A, c₀ * (1 + H p sc q A) ≤ 1 + cellZ p W A ∧ 1 + cellZ p W A ≤ C₀ * (1 + H p sc q A) :=
  ⟨fun _ hF => cellZ_of_nonpos hp hc hW hWm hF, cellZ_usc hp hW, measurable_cellZ hp hc hW hWm,
    growth_cellZ hp hq hc hW hWm⟩

theorem bounds_cellZ (hp : 3 < p) (hq : 0 < q) (hW : Bounds p sc q W) : Bounds p sc q (cellZ p W) := by
  obtain ⟨hWm, c₀, C₀, hc, h⟩ := hW
  exact ⟨measurable_cellZ hp hc h hWm, c₀, C₀, hc, growth_cellZ hp hq hc h hWm⟩

end DetCofPos.Paper
