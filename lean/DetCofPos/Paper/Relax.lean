import DetCofPos.Paper.Recovery
import DetCofPos.Final

/-!
# Relaxation

`relax` is `th:relax`: the relaxed functional of `E` is the integral of `Z_p W`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} {Ω : Set (Sp 3)}

/-- The energy `E (u, Ω)`. -/
noncomputable def energy (W : M3 → ℝ≥0∞) (u : W1p 3 3 (ENNReal.ofReal p) Ω) : ℝ≥0∞ :=
  ∫⁻ x in Ω, W (gradM u x)

/-- The relaxed functional: the infimum of `liminf E (u_j, Ω)` over all sequences which converge
weakly to `u` in `W^{1,p}(Ω)`. -/
noncomputable def relaxed (W : M3 → ℝ≥0∞) (u : W1p 3 3 (ENNReal.ofReal p) Ω) : ℝ≥0∞ :=
  ⨅ (v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω) (_ : WeakW1pTendsto (ENNReal.ofReal p) Ω v u),
    liminf (fun j => energy W (v j)) atTop

/-- The affine image `x ↦ F (x + ζ (x))`. -/
noncomputable def affW (hp : 1 < p) (F : M3) (Z : W1p 3 3 (ENNReal.ofReal p) unitQ) :
    W1p 3 3 (ENNReal.ofReal p) unitQ where
  toFun := fun x => toL F (x + Z.toFun x)
  grad := fun x => (toL F).comp (ContinuousLinearMap.id ℝ (Sp 3) + Z.grad x)
  memLp := (toL F).comp_memLp' ((idW (ENNReal.ofReal p)).memLp.add Z.memLp)
  memLp_grad := ((ContinuousLinearMap.compL ℝ (Sp 3) (Tgt 3) (Tgt 3)) (toL F)).comp_memLp'
    (memLp_add (idW (ENNReal.ofReal p)).memLp_grad Z.memLp_grad)
  weak := by
    have h1 := (fact_one_lt hp).out.le
    exact HasWeakGrad.comp_left h1 ((idW (ENNReal.ofReal p)).memLp.add Z.memLp)
      (memLp_add (idW (ENNReal.ofReal p)).memLp_grad Z.memLp_grad)
      (hasWeakGrad_add h1 (idW _).memLp (idW _).memLp_grad Z.memLp Z.memLp_grad (idW _).weak Z.weak)
      _

theorem mt_toL (F : M3) : mt (toL F) = F := LinearMap.toMatrix'_toLin' _

theorem gradM_affW (hp : 1 < p) (F : M3) (Z : W1p 3 3 (ENNReal.ofReal p) unitQ) (x : Sp 3) :
    gradM (affW hp F Z) x = F * (1 + gradM Z x) := by
  rw [gradM_eq_mt, gradM_eq_mt]
  change mt ((toL F).comp (ContinuousLinearMap.id ℝ (Sp 3) + Z.grad x)) = _
  rw [mt_comp', mt_toL, mt_add', mt_id']

/-- **`Z_p (Z_p W) = Z_p W`** on the matrices with positive determinant. -/
theorem cellZ_cellZ (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) {F : M3} (hF : 0 < F.det) :
    cellZ p (cellZ p W) F = cellZ p W F := by
  have hp : 3 < p := hreg.three_lt
  have hp1 : 1 < p := by linarith
  refine le_antisymm (cellZ_le p _ F) (le_iInf₂ fun Z hZ => ?_)
  by_cases hfin : cellEnergy (cellZ p W) F Z = ⊤
  · rw [hfin]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  set u := affW hp1 F Z with hu
  have hue : ∫⁻ x in unitQ, cellZ p W (gradM u x) = cellEnergy (cellZ p W) F Z := by
    simp only [hu, gradM_affW]; rfl
  obtain ⟨ξ, g, h1, -, h3⟩ := exists_zeroMap_recovery hreg hW isOpen_unitQ isBounded_unitQ u
    (by rw [hue]; exact hfin) (NNReal.coe_pos.2 hη)
  obtain ⟨ζ, h4, -⟩ := exists_zeroMap hp isOpen_unitQ.measurableSet hZ
  have h5 := h4.add hp1 (h1.comp_clm hp1 (toL F⁻¹))
  refine (iInf₂_le _
    (h5.isW1p0 hp isBounded_unitQ Subset.rfl isOpen_unitQ isBounded_unitQ)).trans ?_
  rw [hue, ENNReal.ofReal_coe_nnreal] at h3
  refine le_trans (le_of_eq ?_) h3
  refine setLIntegral_congr_fun isOpen_unitQ.measurableSet fun x hx => ?_
  have e1 : F * (1 + gradM (h5.toW1p isBounded_unitQ unitQ) x) = mt (u.grad x + g x) := by
    rw [gradM_eq_mt]
    change F * (1 + mt (unitQ.indicator Z.grad x + (toL F⁻¹).comp (g x))) = _
    rw [indicator_of_mem hx, mt_add', mt_comp', mt_toL, mt_add', ← gradM_eq_mt u, hu, gradM_affW,
      ← add_assoc, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hF.ne'.isUnit,
      Matrix.one_mul, gradM_eq_mt]
  simp only [e1]

/-- The integral of `Z_p W` is a lower bound of the relaxed functional. -/
theorem le_relaxed (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (u : W1p 3 3 (ENNReal.ofReal p) Ω) :
    energy (cellZ p W) u ≤ relaxed W u :=
  le_iInf₂ fun v hv => (corollary_lsc hreg (bounds_cellZ hreg.three_lt hreg.2.1 hW)
    (fun _ hF => cellZ_cellZ hreg hW hF) hΩ hb hv).trans
      (liminf_le_liminf (Eventually.of_forall fun _ => lintegral_mono fun _ => cellZ_le p W _))

theorem norm_le_euc (x : Sp 3) : ‖x‖ ≤ euc x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

/-- The recovery sequence. -/
theorem exists_recovery_sequence (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (u : W1p 3 3 (ENNReal.ofReal p) Ω)
    (hu : energy (cellZ p W) u < ⊤) :
    ∃ v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω, (∀ j, InAffine u (v j)) ∧
      (∀ ε > 0, ∀ᶠ j in atTop, ∀ x, euc ((v j).toFun x - u.toFun x) ≤ ε) ∧
      WeakW1pTendsto (ENNReal.ofReal p) Ω v u ∧
      Tendsto (fun j => energy W (v j)) atTop (𝓝 (energy (cellZ p W) u)) := by
  have hp : 3 < p := hreg.three_lt
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hv : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hv
  choose v h1 h2 h3 using fun j : ℕ => recovery hreg hW hΩ hb u hu
    (show 0 < 1 / ((j : ℝ) + 1) by positivity)
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlimE : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  have hle1 : ∀ j : ℕ, ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ 1 := fun j => by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  -- the weak convergence
  have hstrong : Tendsto (fun j => eLpNorm (fun y => (v j).toFun y - u.toFun y) (ENNReal.ofReal p)
      (volume.restrict Ω)) atTop (𝓝 0) := by
    set c := (volume.restrict Ω) univ ^ (ENNReal.ofReal p).toReal⁻¹ with hc
    have hct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    have h4 : Tendsto (fun j : ℕ => c * ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hlimE (Or.inr hct)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
      fun j => eLpNorm_le_of_ae_bound (Eventually.of_forall fun x => ?_)
    exact (norm_le_euc _).trans (h2 j x)
  have hbd : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ j, eLpNorm (v j).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ B := by
    obtain ⟨-, c₀, C, hc₀, hbW⟩ := hW
    have hc : (c₀ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc₀.ne'
    set A : ℝ≥0∞ := ENNReal.ofReal (9 ^ p) * (c₀ : ℝ≥0∞)⁻¹ with hA
    have hAt : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hc)
    set B₀ : ℝ≥0∞ := A * (volume Ω + (energy (cellZ p W) u + 1)) with hB₀
    have hB₀t : B₀ ≠ ⊤ := ENNReal.mul_ne_top hAt (ENNReal.add_ne_top.2 ⟨hv,
      ENNReal.add_ne_top.2 ⟨hu.ne, ENNReal.one_ne_top⟩⟩)
    refine ⟨B₀ ^ (1 / p), ENNReal.rpow_ne_top_of_nonneg (by positivity) hB₀t, fun j => ?_⟩
    rw [one_div, ENNReal.le_rpow_inv_iff hp0, eLpNorm_ofReal_rpow hp1]
    calc _ ≤ ∫⁻ x in Ω, A * (1 + W (gradM (v j) x)) := by
          refine lintegral_mono fun x => (enorm_rpow_le_H (sc := sc) (q := q) hp0 ((v j).grad x)).trans ?_
          rw [hA, mul_assoc]
          gcongr
          rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl
            ENNReal.coe_ne_top), mul_comm]
          exact (hbW _).1
      _ = A * (volume Ω + ∫⁻ x in Ω, W (gradM (v j) x)) := by
          rw [lintegral_const_mul' _ _ hAt, lintegral_add_left measurable_const, setLIntegral_const,
            one_mul]
      _ ≤ _ := by
          rw [hB₀]
          gcongr
          exact (h3 j).trans (by gcongr; exacts [le_rfl, hle1 j])
  obtain ⟨B, hB, hgB⟩ := hbd
  have hweak := weakW1p_of_tendsto hp1 hΩ hv hstrong hB hgB
  refine ⟨v, h1, fun ε hε => ?_, hweak, ?_⟩
  · filter_upwards [hlim.eventually_le_const hε] with j hj x using (h2 j x).trans hj
  · have h5 : energy (cellZ p W) u ≤ liminf (fun j => energy W (v j)) atTop :=
      (le_relaxed hreg hW hΩ hb u).trans (iInf₂_le v hweak)
    have h6 : Tendsto (fun j : ℕ => energy (cellZ p W) u + ENNReal.ofReal (1 / ((j : ℝ) + 1)))
        atTop (𝓝 (energy (cellZ p W) u)) := by
      simpa using hlimE.const_add (energy (cellZ p W) u)
    refine tendsto_of_le_liminf_of_limsup_le h5 ?_
    rw [← h6.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall h3)

/-- **The relaxed functional is the integral of `Z_p W`.** -/
theorem relaxed_eq (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (u : W1p 3 3 (ENNReal.ofReal p) Ω) :
    relaxed W u = energy (cellZ p W) u := by
  refine le_antisymm ?_ (le_relaxed hreg hW hΩ hb u)
  by_cases hu : energy (cellZ p W) u = ⊤
  · rw [hu]; exact le_top
  obtain ⟨v, -, -, h1, h2⟩ := exists_recovery_sequence hreg hW hΩ hb u (lt_top_iff_ne_top.2 hu)
  rw [← h2.liminf_eq]
  exact iInf₂_le v h1

/-- The energy `E` is sequentially weakly lower semicontinuous on `W^{1,p}(Ω)`. -/
def WeaklyLsc (p : ℝ) (W : M3 → ℝ≥0∞) (Ω : Set (Sp 3)) : Prop :=
  ∀ (u : W1p 3 3 (ENNReal.ofReal p) Ω) (v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω),
    WeakW1pTendsto (ENNReal.ofReal p) Ω v u → energy W u ≤ liminf (fun j => energy W (v j)) atTop

/-- **`th:relax`.** The first part is (i), with the same constants in the growth condition. The
second part is (ii), and the third part is (iii). -/
theorem relax (hreg : WeakRegime p sc q) (hWm : Measurable[borel M3] W) {c₀ C₀ : ℝ≥0} (hc : 0 < c₀)
    (hW : ∀ A, c₀ * (1 + H p sc q A) ≤ 1 + W A ∧ 1 + W A ≤ C₀ * (1 + H p sc q A)) :
    (Measurable[borel M3] (cellZ p W) ∧
      (∀ A, c₀ * (1 + H p sc q A) ≤ 1 + cellZ p W A ∧ 1 + cellZ p W A ≤ C₀ * (1 + H p sc q A)) ∧
      ∀ F : M3, 0 < F.det → cellZ p (cellZ p W) F = cellZ p W F) ∧
    (∀ Ω : Set (Sp 3), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ u : W1p 3 3 (ENNReal.ofReal p) Ω,
        relaxed W u = ∫⁻ x in Ω, cellZ p W (gradM u x) ∧
        (∫⁻ x in Ω, cellZ p W (gradM u x) < ⊤ →
          ∃ v : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω, (∀ j, InAffine u (v j)) ∧
            (∀ ε > 0, ∀ᶠ j in atTop, ∀ x, euc ((v j).toFun x - u.toFun x) ≤ ε) ∧
            WeakW1pTendsto (ENNReal.ofReal p) Ω v u ∧
            Tendsto (fun j => energy W (v j)) atTop (𝓝 (relaxed W u)))) ∧
    ((∀ Ω : Set (Sp 3), IsOpen Ω → Bornology.IsBounded Ω → WeaklyLsc p W Ω) ↔
      ∀ F : M3, 0 < F.det → cellZ p W F = W F) := by
  have hp : 3 < p := hreg.three_lt
  have hp1 : 1 < p := by linarith
  have hB : Bounds p sc q W := ⟨hWm, c₀, C₀, hc, hW⟩
  obtain ⟨-, -, h1, h2⟩ := usc_cellZ hp hreg.2.1 hWm hc hW
  refine ⟨⟨h1, h2, fun F hF => cellZ_cellZ hreg hB hF⟩, fun Ω hΩ hb u =>
    ⟨relaxed_eq hreg hB hΩ hb u, fun hu => ?_⟩, fun h F hF => ?_, fun h Ω hΩ hb u v hv =>
    corollary_lsc hreg hB h hΩ hb hv⟩
  · rw [relaxed_eq hreg hB hΩ hb u]
    exact exists_recovery_sequence hreg hB hΩ hb u hu
  · refine le_antisymm (cellZ_le p W F) ?_
    set Z := (ZeroMap.empty p).toW1p Bornology.isBounded_empty unitQ with hZ
    set u := affW hp1 F Z with hu
    have hg : ∀ x, gradM u x = F := fun x => by
      rw [hu, gradM_affW, gradM_eq_mt]
      change F * (1 + mt 0) = F
      rw [mt_zero', add_zero, mul_one]
    have hE : ∀ V : M3 → ℝ≥0∞, energy V u = V F := fun V => by
      simp only [energy, hg]
      rw [setLIntegral_const, volume_unitQ, mul_one]
    rw [← hE W, ← hE (cellZ p W), ← relaxed_eq hreg hB isOpen_unitQ isBounded_unitQ u]
    exact le_iInf₂ fun v hv => h unitQ isOpen_unitQ isBounded_unitQ u v hv

end DetCofPos.Paper
