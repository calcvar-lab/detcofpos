import DetCofPos.Paper.Fill
import DetCofPos.Paper.Point

/-!
# Approximating maps

`recovery` is `prop:recovery`: every map `u` with `∫_Ω Z_p W (∇u) < ∞` is uniformly approximated by
maps of `u + W^{1,p}_0(Ω)` with the energy of `W` at most `∫_Ω Z_p W (∇u) + η`.

* `GoodPoint.exists_filled`: Step 1, the construction in a small cube centered at a good point.
* `exists_zeroMap_recovery`: Step 2, the exhaustion of `Ω`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} {Ω : Set (Sp 3)}

/-- **Step 1.** -/
theorem GoodPoint.exists_filled (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : W1p 3 3 (ENNReal.ofReal p) Ω}
    (hdet : ∀ᵐ x, x ∈ Ω → 0 < (gradM u x).det) {x₀ : Sp 3} (hx : GoodPoint p sc q W u x₀)
    {η η₀ : ℝ} (hη : 0 < η) (hη₀ : 0 < η₀) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ S ⊆ closedBall x₀ ρ, volume tors * volume (closedBall x₀ ρ) ≤ volume S ∧
      Filled p (fun x A => W (mt (u.grad x + A)))
        (fun x => cellZ p W (gradM u x) + ENNReal.ofReal η₀) η S := by
  have hp : 3 < p := hreg.three_lt
  have hq : 0 < q := hreg.2.1
  have hp1 : 1 < p := by linarith
  set F := gradM u x₀ with hF
  have hFd : 0 < F.det := hx.det
  have hZb := bounds_cellZ hp hq hW
  have hZF : cellZ p W F ≠ ⊤ := (hZb.lt_top hFd).ne
  obtain ⟨CF, hCF, hCb⟩ := hW.at_matrix (by linarith : 0 ≤ p) hFd
  set t : ℝ := (volume tors).toReal with ht
  have htE : volume tors = ENNReal.ofReal t := (ENNReal.ofReal_toReal volume_tors_lt.ne).symm
  have ht0 : 0 < t := ENNReal.toReal_pos volume_tors_pos.ne' volume_tors_lt.ne
  set κ : ℝ := η₀ * t / 4 with hκ
  have hκ0 : 0 < κ := by positivity
  -- the map in the solid torus
  obtain ⟨ϑ, D, hϑ, hϑ1, hϑE⟩ := exists_fill hp hW hFd
    (ENNReal.lt_add_right hZF (ENNReal.ofReal_pos.2 (show 0 < η₀ / 4 by positivity)).ne')
    (ENNReal.ofReal_pos.2 hκ0)
  -- the map outside the solid torus
  obtain ⟨C₀, M₃, n₂, hC₀, hM₃, hn₂, key⟩ := exists_reverse_near hreg
  obtain ⟨m, hm⟩ := exists_nat_ge (CF * M₃ / κ)
  set n := max n₂ m with hn
  have hn0 : (0 : ℝ) < n := by
    have : (n₂ : ℝ) ≤ n := Nat.cast_le.2 (le_max_left _ _)
    linarith
  have hnm : CF * M₃ * (1 / n) ≤ κ := by
    have h1 : CF * M₃ / κ ≤ n := hm.trans (Nat.cast_le.2 (le_max_right _ _))
    rw [div_le_iff₀ hκ0] at h1
    rw [mul_one_div, div_le_iff₀ hn0]; linarith
  obtain ⟨δ, hδ, key⟩ := key n (le_max_left _ _)
  have hKQ := outer_sub hC₀ hn₂ (le_max_left n₂ m)
  rw [← hn] at hKQ
  set h : ℝ := 1 / n with hh
  have hh0 : 0 < h := by positivity
  set K := {x : Sp 3 | -(2 * C₀ * h) ≤ dep x} with hK
  have hKc : IsClosed K := isClosed_le continuous_const continuous_dep
  have hTK : tors ⊆ K := fun x hx => by
    have h1 : 0 < dep x := hx
    have h2 : 0 ≤ 2 * C₀ * h := by positivity
    change -(2 * C₀ * h) ≤ dep x; linarith
  -- the small radii
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ‖toL F‖ * (2 * ρ * (M₃ * h + 1)) < η := by
    have h1 : Tendsto (fun ρ : ℝ => ‖toL F‖ * (2 * ρ * (M₃ * h + 1))) (𝓝 0)
        (𝓝 (‖toL F‖ * (2 * 0 * (M₃ * h + 1)))) :=
      ((tendsto_id.const_mul 2).mul_const _).const_mul _
    rw [mul_zero, zero_mul, mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually_lt_const hη)
  filter_upwards [hx.blowUp_near hp hΩ hb hdet hδ, hsmall,
    hx.lebZ (ENNReal.ofReal κ) (ENNReal.ofReal_pos.2 hκ0)] with ρ ⟨hρ, hB, a, hv⟩ hρs hρZ
  obtain ⟨e1, e2, e3⟩ := hv
  set v := blowUp hp1 u hρ hB (toL F⁻¹) a with hvdef
  obtain ⟨ζ, g, hG⟩ := key v e1 e2 e3
  have hs : (0 : ℝ) < 2 * ρ := by positivity
  set σ := unscale x₀ (2 * ρ) with hσ
  have hσc : Continuous σ := by rw [hσ]; unfold unscale; fun_prop
  set S := σ ⁻¹' K with hS
  have hSB : S ⊆ ball x₀ ρ := fun z hz => by
    have h1 : z ∈ σ ⁻¹' unitQ := hKQ hz
    rwa [hσ, unscale_preimage_unitQ x₀ hs, mul_div_cancel_left₀ _ (two_ne_zero)] at h1
  have hSc : IsCompact S := (isCompact_closedBall x₀ ρ).of_isClosed_subset (hKc.preimage hσc)
    (hSB.trans ball_subset_closedBall)
  set V := ENNReal.ofReal ((2 * ρ) ^ 3) with hV
  have hvB : volume (ball x₀ ρ) = V := volume_ball_three' _ hρ
  have hvS : V * volume tors ≤ volume S := by
    rw [hS, volume_unscale x₀ hs hKc.measurableSet]; gcongr
  -- the perturbation
  have hZ := (((hG.map.add hp1 (hϑ.mono hTK)).scaled hp1 x₀ hs).comp_clm hp1 (toL F))
  refine ⟨S, hSB.trans ball_subset_closedBall, ?_, hSc, _, _, hZ, fun z => ?_, ?_⟩
  · rw [volume_closedBall_eq, hvB, mul_comm]; exact hvS
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (le_trans ?_ hρs.le)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    gcongr
    exact (norm_add_le _ _).trans (add_le_add (hG.bound _) (hϑ1 _))
  -- the energy
  have hpt : ∀ z, mt (u.grad z + (toL F).comp (g (σ z) + D (σ z))) =
      F * mt (v.grad (σ z) + g (σ z) + D (σ z)) := fun z => by
    have h1 : v.grad (σ z) = (toL F⁻¹).comp (u.grad z) := by
      rw [hvdef, blowUp_grad, hσ, scale_unscale x₀ hs]
    have h2 : u.grad z = (toL F).comp (v.grad (σ z)) := by
      ext w : 1
      rw [h1]
      simp [toL, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hFd.ne'.isUnit]
    have h3 : mt (toL F) = F := LinearMap.toMatrix'_toLin' _
    conv_lhs => rw [h2]
    rw [← ContinuousLinearMap.comp_add, mt_comp', h3, add_assoc]
  have hKE : ∫⁻ y in K, W (F * mt (v.grad y + g y + D y)) ≤
      cellZ p W F * ENNReal.ofReal t + ENNReal.ofReal (3 * κ) := by
    have hsub : K ⊆ tors ∪ ({x | -(2 * C₀ * h) < dep x ∧ dep x ≤ 0} ∪
        {x | dep x = -(2 * C₀ * h)}) := fun x hx => by
      have hx : -(2 * C₀ * h) ≤ dep x := hx
      by_cases h1 : 0 < dep x
      · exact Or.inl h1
      · rcases hx.lt_or_eq with h2 | h2
        · exact Or.inr (Or.inl ⟨h2, not_lt.1 h1⟩)
        · exact Or.inr (Or.inr h2.symm)
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    have i1 : ∫⁻ y in tors, W (F * mt (v.grad y + g y + D y)) ≤
        (cellZ p W F + ENNReal.ofReal (η₀ / 4)) * volume tors + ENNReal.ofReal κ := by
      refine le_trans (le_of_eq ?_) hϑE
      refine setLIntegral_congr_fun isOpen_tors.measurableSet fun y hy => ?_
      simp only [hG.grad_inside y hy, mt_add', mt_id']
    have hRm : MeasurableSet {x : Sp 3 | -(2 * C₀ * h) < dep x ∧ dep x ≤ 0} :=
      (isOpen_lt continuous_const continuous_dep).measurableSet.inter
        (isClosed_le continuous_dep continuous_const).measurableSet
    have i2 : ∫⁻ y in {x | -(2 * C₀ * h) < dep x ∧ dep x ≤ 0}, W (F * mt (v.grad y + g y + D y)) ≤
        ENNReal.ofReal κ := by
      calc _ ≤ ∫⁻ y in {x | -(2 * C₀ * h) < dep x ∧ dep x ≤ 0},
            (CF : ℝ≥0∞) * (1 + H p sc q (mt (v.grad y + g y))) := by
            refine setLIntegral_mono' hRm fun y hy => ?_
            rw [hϑ.gzero y fun h' => absurd (show 0 < dep y from h') (not_lt.2 hy.2), add_zero]
            exact le_add_self.trans (hCb _).2
        _ = CF * ∫⁻ y in {x | -(2 * C₀ * h) < dep x ∧ dep x ≤ 0},
            1 + H p sc q (mt (v.grad y + g y)) := lintegral_const_mul' _ _ ENNReal.coe_ne_top
        _ ≤ CF * ENNReal.ofReal (M₃ * h) := by gcongr; exact hG.energy
        _ = ENNReal.ofReal (CF * M₃ * h) := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hnm
    have i3 : ∫⁻ y in {x | dep x = -(2 * C₀ * h)}, W (F * mt (v.grad y + g y + D y)) = 0 :=
      setLIntegral_measure_zero _ _ (volume_dep_eq _)
    calc _ ≤ ((cellZ p W F + ENNReal.ofReal (η₀ / 4)) * volume tors + ENNReal.ofReal κ) +
          (ENNReal.ofReal κ + 0) :=
          add_le_add i1 ((lintegral_union_le _ _ _).trans (add_le_add i2 i3.le))
      _ = cellZ p W F * ENNReal.ofReal t + ENNReal.ofReal (3 * κ) := by
          rw [htE, add_mul, ← ENNReal.ofReal_mul (by positivity), add_zero, add_assoc, add_assoc,
            ← ENNReal.ofReal_add hκ0.le hκ0.le, ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 2; rw [hκ]; ring
  -- the comparison with `Z_p W (∇u)`
  set zz : Sp 3 → ℝ := fun y => (cellZ p W (gradM u y)).toReal with hzz
  have hcomp : cellZ p W F * (V * volume tors) ≤
      (∫⁻ z in S, cellZ p W (gradM u z)) + ENNReal.ofReal κ * V := by
    have hTm : MeasurableSet (σ ⁻¹' tors) := (isOpen_tors.preimage hσc).measurableSet
    have hTS : σ ⁻¹' tors ⊆ S := preimage_mono hTK
    have hle : ∀ z, cellZ p W F ≤ cellZ p W (gradM u z) + ‖zz z - zz x₀‖ₑ := fun z => by
      by_cases hz : cellZ p W (gradM u z) = ⊤
      · rw [hz, top_add]; exact le_top
      · rw [← ENNReal.ofReal_toReal hz, ← ENNReal.ofReal_toReal hZF, ← ofReal_norm,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs]
        have := neg_abs_le (zz z - zz x₀)
        change zz x₀ ≤ zz z + _
        linarith
    have hmz : AEMeasurable (fun z => cellZ p W (gradM u z)) (volume.restrict (σ ⁻¹' tors)) :=
      (measurable_W_gradM hZb u).mono_measure
        (Measure.restrict_mono (hTS.trans (hSB.trans hB)) le_rfl)
    calc cellZ p W F * (V * volume tors) = ∫⁻ _ in σ ⁻¹' tors, cellZ p W F := by
          rw [setLIntegral_const, volume_unscale x₀ hs isOpen_tors.measurableSet]
      _ ≤ ∫⁻ z in σ ⁻¹' tors, cellZ p W (gradM u z) + ‖zz z - zz x₀‖ₑ := lintegral_mono hle
      _ = (∫⁻ z in σ ⁻¹' tors, cellZ p W (gradM u z)) + ∫⁻ z in σ ⁻¹' tors, ‖zz z - zz x₀‖ₑ :=
          lintegral_add_left' hmz _
      _ ≤ _ := by
          refine add_le_add (lintegral_mono_set hTS) ((lintegral_mono_set (hTS.trans hSB)).trans ?_)
          rw [← hvB]; exact hρZ
  calc ∫⁻ z in S, W (mt (u.grad z + (toL F).comp (g (σ z) + D (σ z))))
      = ∫⁻ z in S, W (F * mt (v.grad (σ z) + g (σ z) + D (σ z))) := by simp_rw [hpt]
    _ = V * ∫⁻ y in K, W (F * mt (v.grad y + g y + D y)) :=
        lintegral_comp_unscale x₀ hs hKc.measurableSet fun y => W (F * mt (v.grad y + g y + D y))
    _ ≤ V * (cellZ p W F * ENNReal.ofReal t + ENNReal.ofReal (3 * κ)) := by gcongr
    _ = cellZ p W F * (V * volume tors) + V * ENNReal.ofReal (3 * κ) := by rw [htE]; ring
    _ ≤ ((∫⁻ z in S, cellZ p W (gradM u z)) + ENNReal.ofReal κ * V) +
          V * ENNReal.ofReal (3 * κ) := by
        gcongr
    _ = (∫⁻ z in S, cellZ p W (gradM u z)) + ENNReal.ofReal η₀ * (V * volume tors) := by
        rw [htE, add_assoc]
        congr 1
        calc _ = V * (ENNReal.ofReal κ + ENNReal.ofReal (3 * κ)) := by ring
          _ = V * ENNReal.ofReal (η₀ * t) := by
              rw [← ENNReal.ofReal_add hκ0.le (by positivity)]; congr 2; rw [hκ]; ring
          _ = _ := by rw [ENNReal.ofReal_mul hη₀.le]; ring
    _ ≤ (∫⁻ z in S, cellZ p W (gradM u z)) + ENNReal.ofReal η₀ * volume S := by gcongr
    _ = ∫⁻ z in S, (cellZ p W (gradM u z) + ENNReal.ofReal η₀) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]

/-- **Step 2.** The perturbation is given by its continuous representative. -/
theorem exists_zeroMap_recovery (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (u : W1p 3 3 (ENNReal.ofReal p) Ω)
    (hu : ∫⁻ x in Ω, cellZ p W (gradM u x) ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ ζ g, ZeroMap p Ω ζ g ∧ (∀ x, ‖ζ x‖ ≤ η) ∧
      ∫⁻ x in Ω, W (mt (u.grad x + g x)) ≤
        (∫⁻ x in Ω, cellZ p W (gradM u x)) + ENNReal.ofReal η := by
  have hp : 3 < p := hreg.three_lt
  have hq : 0 < q := hreg.2.1
  have hp1 : 1 < p := by linarith
  have hv : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hZb := bounds_cellZ hp hq hW
  have hH := lintegral_H_lt_top hZb hv hu
  have hdet := ae_det_pos hΩ hH
  -- `W (∇u)` is integrable
  have hWu : ∫⁻ x in Ω, W (gradM u x) ≠ ⊤ := by
    obtain ⟨-, c₀, C, -, hbd⟩ := hW
    refine ((lintegral_mono fun x => le_add_self.trans (hbd (gradM u x)).2).trans_lt ?_).ne
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hH
  set w := (volume Ω).toReal with hw
  have hwE : volume Ω = ENNReal.ofReal w := (ENNReal.ofReal_toReal hv).symm
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  set η₀ := η / (2 * (1 + w)) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  have hη₀w : η₀ * w ≤ η / 2 := by
    rw [hη₀, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  obtain ⟨δ, hδ, hsm⟩ := exists_pos_setLIntegral_lt_of_measure_lt hWu
    (ENNReal.ofReal_pos.2 (half_pos hη)).ne'
  obtain ⟨K, hKΩ, ⟨hKc, ζ, g, h1, h2, h3⟩, h4⟩ := exists_filled hp1 hΩ hv hη.le volume_tors_pos.ne'
    ((ae_goodPoint hp (by linarith [hreg.two_lt_sc]) hq hW hΩ hv hu).mono fun x hx hxΩ =>
      (hx hxΩ).exists_filled hreg hW hΩ hb hdet hη hη₀0) hδ
  refine ⟨ζ, g, h1.mono hKΩ, h2, ?_⟩
  have hOm : MeasurableSet (Ω \ K) := hΩ.measurableSet.diff hKc.measurableSet
  have e1 : ∫⁻ x in Ω \ K, W (mt (u.grad x + g x)) ≤ ENNReal.ofReal (η / 2) := by
    have h5 := hsm (Ω \ K) (by rwa [Measure.restrict_apply hOm, inter_eq_left.2 sdiff_subset])
    rw [Measure.restrict_restrict hOm, inter_eq_left.2 sdiff_subset] at h5
    refine le_trans (le_of_eq ?_) h5.le
    refine setLIntegral_congr_fun hOm fun x hx => ?_
    simp only [h1.gzero x hx.2, add_zero, gradM_eq_mt]
  calc ∫⁻ x in Ω, W (mt (u.grad x + g x))
      ≤ (∫⁻ x in K, W (mt (u.grad x + g x))) + ∫⁻ x in Ω \ K, W (mt (u.grad x + g x)) := by
        exact le_trans (lintegral_mono_set (union_sdiff_cancel hKΩ).ge) (lintegral_union_le _ _ _)
    _ ≤ (∫⁻ x in K, cellZ p W (gradM u x) + ENNReal.ofReal η₀) + ENNReal.ofReal (η / 2) :=
        add_le_add h3 e1
    _ ≤ (∫⁻ x in Ω, cellZ p W (gradM u x) + ENNReal.ofReal η₀) + ENNReal.ofReal (η / 2) := by
        gcongr
    _ = (∫⁻ x in Ω, cellZ p W (gradM u x)) +
          (ENNReal.ofReal (η₀ * w) + ENNReal.ofReal (η / 2)) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, hwE,
          ← ENNReal.ofReal_mul hη₀0.le, add_assoc]
    _ ≤ _ := by
        gcongr
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

theorem hasWeakGrad_add {r : ℝ≥0∞} (hr : 1 ≤ r) {u w : Sp 3 → Tgt 3} {g g' : Sp 3 → Mat 3 3}
    (hu : MemLp u r (volume.restrict Ω)) (hg : MemLp g r (volume.restrict Ω))
    (hw : MemLp w r (volume.restrict Ω)) (hg' : MemLp g' r (volume.restrict Ω))
    (h : HasWeakGrad Ω u g) (h' : HasWeakGrad Ω w g') :
    HasWeakGrad Ω (fun x => u x + w x) fun x => g x + g' x := by
  have h1 : HasWeakGrad Ω (fun x => -w x) fun x => -g' x := fun ψ a b c v => by
    simp only [smul_neg, neg_apply, integral_neg]
    rw [h' ψ a b c v]
  have h2 := HasWeakGrad.sub hr hu hg hw.neg hg'.neg h h1
  simpa only [Pi.neg_apply, sub_neg_eq_add] using h2

/-- `v ∈ u + W^{1,p}_0(Ω)`. -/
def InAffine (u v : W1p 3 3 (ENNReal.ofReal p) Ω) : Prop :=
  ∃ Z : W1p 3 3 (ENNReal.ofReal p) Ω, IsW1p0 Z ∧ (∀ x, v.toFun x = u.toFun x + Z.toFun x) ∧
    ∀ x, v.grad x = u.grad x + Z.grad x

/-- The Euclidean norm on `ℝ³`. -/
noncomputable def euc (x : Sp 3) : ℝ := Real.sqrt (∑ i, x i ^ 2)

theorem euc_le (x : Sp 3) : euc x ≤ 2 * ‖x‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ i, x i ^ 2 ≤ ‖x‖ ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
  rw [Fin.sum_univ_three]
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖x‖]

/-- **`prop:recovery`.** -/
theorem recovery (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (u : W1p 3 3 (ENNReal.ofReal p) Ω)
    (hu : ∫⁻ x in Ω, cellZ p W (gradM u x) < ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ v : W1p 3 3 (ENNReal.ofReal p) Ω, InAffine u v ∧ (∀ x, euc (v.toFun x - u.toFun x) ≤ η) ∧
      ∫⁻ x in Ω, W (gradM v x) ≤
        (∫⁻ x in Ω, cellZ p W (gradM u x)) + ENNReal.ofReal η := by
  have hp : 3 < p := hreg.three_lt
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  obtain ⟨ζ, g, h1, h2, h3⟩ := exists_zeroMap_recovery hreg hW hΩ hb u hu.ne (half_pos hη)
  set Z := h1.toW1p hb Ω with hZ
  let v : W1p 3 3 (ENNReal.ofReal p) Ω :=
    { toFun := fun x => u.toFun x + ζ x
      grad := fun x => u.grad x + g x
      memLp := u.memLp.add Z.memLp
      memLp_grad := memLp_add u.memLp_grad Z.memLp_grad
      weak := hasWeakGrad_add f1.out.le u.memLp u.memLp_grad Z.memLp Z.memLp_grad u.weak Z.weak }
  refine ⟨v, ⟨Z, h1.isW1p0 hp hb Subset.rfl hΩ hb, fun _ => rfl, fun _ => rfl⟩, fun x => ?_, ?_⟩
  · change euc (u.toFun x + ζ x - u.toFun x) ≤ η
    rw [add_sub_cancel_left]
    linarith [euc_le (ζ x), h2 x]
  · have e : ∀ x, gradM v x = mt (u.grad x + g x) := fun x => gradM_eq_mt _ _
    simp_rw [e]
    refine h3.trans ?_
    gcongr
    linarith

end DetCofPos.Paper
