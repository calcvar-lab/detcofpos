import DetCofPos.Relaxation
import DetCofPos.BlowUp

/-!
# Weak lower semicontinuity from `B W = W`

`lsc_of_relB_eq`: let `p > 3`, `q > 0`, let `W` satisfy the two-sided bounds, and suppose that
`B W (F) = W (F)` for every `F` with `det F > 0`. Then `u ↦ ∫_Ω W (∇u)` is sequentially lower
semicontinuous for the weak convergence of `W^{1,p}(Ω; ℝ³)`, for every bounded open set `Ω ⊆ ℝ³`.

The proof is the blow-up argument of Section `sec:local` of the article. The measures
`W (Du_j) dx` are not extracted. The lower bound is proved on small cubes and
the cubes are added with the covering theorem of Besicovitch and Vitali.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-! ## Adding local lower bounds -/

/-- Fatou's lemma for sums over a countable set. -/
theorem tsum_liminf_le {ι : Type*} (a : ℕ → ι → ℝ≥0∞) :
    ∑' i, liminf (fun j => a j i) atTop ≤ liminf (fun j => ∑' i, a j i) atTop := by
  let _ : MeasurableSpace ι := ⊤
  have h : ∫⁻ i, liminf (fun j => a j i) atTop ∂(Measure.count : Measure ι)
      ≤ liminf (fun j => ∫⁻ i, a j i ∂(Measure.count : Measure ι)) atTop :=
    lintegral_liminf_le fun j => measurable_from_top
  simpa only [lintegral_count] using h

/-- If `f` has, near almost every point of `Ω`, the local lower bounds
`t |B| ≤ ∫_B e_j` for `t < f (x)`, small cubes `B` centered at `x` and large `j`, then
`∫_Ω f ≤ liminf_j ∫_Ω e_j`. -/
theorem lintegral_le_liminf_of_local {Ω : Set (Sp 3)} (hΩ : IsOpen Ω) (hv : volume Ω ≠ ⊤)
    {f : Sp 3 → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict Ω)) {e : ℕ → Sp 3 → ℝ≥0∞}
    (h : ∀ᵐ x ∂volume.restrict Ω, ∀ t < f x, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      t * volume (ball x ρ) ≤ ∫⁻ y in ball x ρ, e j y) :
    ∫⁻ x in Ω, f x ≤ liminf (fun j => ∫⁻ x in Ω, e j x) atTop := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hv
  -- truncation
  have hsup : ∀ x, f x = ⨆ n : ℕ, min (f x) n := fun x => by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [lintegral_congr hsup, lintegral_iSup' (fun n => hf.min aemeasurable_const)
    (Eventually.of_forall fun x a b hab => min_le_min le_rfl (by exact_mod_cast hab))]
  refine iSup_le fun n => ?_
  set g : Sp 3 → ℝ≥0∞ := Ω.indicator fun x => min (f x) n with hg
  have hgm : AEMeasurable g volume :=
    (aemeasurable_indicator_iff hΩ.measurableSet).2 (hf.min aemeasurable_const)
  have hgi : ∫⁻ x, g x ≠ ⊤ := by
    rw [hg, lintegral_indicator hΩ.measurableSet]
    refine ((lintegral_mono fun x => min_le_right _ _).trans_lt ?_).ne
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hv.lt_top
  rw [← lintegral_indicator hΩ.measurableSet]
  change ∫⁻ x, g x ≤ _
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  -- a small parameter
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ≥0, 0 < η ∧ 2 * (η : ℝ≥0∞) * volume Ω ≤ ε := by
    refine ⟨ε / (2 * ((volume Ω).toNNReal + 1)), by positivity, ?_⟩
    rw [← ENNReal.coe_toNNReal hv]
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    have h1 : (0 : ℝ) ≤ (volume Ω).toNNReal := NNReal.coe_nonneg _
    have h2 : (0 : ℝ) < ε := hε
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- good radii
  let good : Sp 3 → Set ℝ := fun x => {ρ | closedBall x ρ ⊆ Ω ∧
    ∫⁻ y in closedBall x ρ, g y ≤ (g x + η) * volume (closedBall x ρ) ∧
    ∀ᶠ j in atTop, (g x - η) * volume (ball x ρ) ≤ ∫⁻ y in ball x ρ, e j y}
  have hgood : ∀ᵐ x ∂volume.restrict Ω, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ good x := by
    have h1 := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (Sp 3))
      1).ae_tendsto_lintegral_div hgm hgi
    filter_upwards [h, ae_restrict_of_ae h1, ae_restrict_mem hΩ.measurableSet] with x hx1 hx2 hxΩ
    have h3 := hx2.comp (IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume (K := 1)
      (fun _ : ℝ => x) (fun ρ => ρ) tendsto_id (by
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        exact mem_closedBall_self (by positivity)))
    have hgx : g x ≠ ⊤ := by
      rw [hg, indicator_of_mem hxΩ]
      exact ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
    have h4 := h3.eventually (gt_mem_nhds (ENNReal.lt_add_right hgx
      (ENNReal.coe_ne_zero.2 hη.ne')))
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
    have h5 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
        (g x - η) * volume (ball x ρ) ≤ ∫⁻ y in ball x ρ, e j y := by
      rcases le_or_gt (g x) η with h6 | h6
      · refine Eventually.of_forall fun ρ => Eventually.of_forall fun j => ?_
        rw [tsub_eq_zero_of_le h6, zero_mul]; exact zero_le
      · refine hx1 _ (lt_of_lt_of_le (ENNReal.sub_lt_self hgx (ne_bot_of_gt h6)
          (ENNReal.coe_ne_zero.2 hη.ne')) ?_)
        rw [hg, indicator_of_mem hxΩ]; exact min_le_left _ _
    filter_upwards [h4, h5, self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hR)] with ρ
      hρ1 hρ2 (hρ0 : 0 < ρ) hρR
    refine ⟨(closedBall_subset_ball hρR).trans hball, ?_, hρ2⟩
    exact (ENNReal.div_le_iff (measure_closedBall_pos volume x hρ0).ne'
      measure_closedBall_lt_top.ne).1 hρ1.le
  -- the covering
  set G : Set (Sp 3) := {x | x ∈ Ω ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ good x} with hG
  have hGv : volume (Ω \ G) = 0 := by
    have h1 := (ae_restrict_iff' hΩ.measurableSet).1 hgood
    refine measure_mono_null (fun x hx => ?_) h1
    intro h2
    exact hx.2 ⟨hx.1, h2 hx.1⟩
  obtain ⟨T, r, hTc, hTG, hTr, hTv, hTd⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae
    (volume : Measure (Sp 3)) good G (fun x hx δ hδ => by
      obtain ⟨ρ, h1, h2⟩ := (hx.2.and (Ioo_mem_nhdsGT hδ)).exists
      exact ⟨ρ, h1, h2⟩) (fun _ => 1) fun _ _ => one_pos
  have hTv' : volume (Ω \ ⋃ x ∈ T, closedBall x (r x)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null hGv hTv)
    by_cases hxG : x ∈ G
    · exact Or.inr ⟨hxG, hx.2⟩
    · exact Or.inl ⟨hx.1, hxG⟩
  have hgT : ∀ x : T, r x ∈ good x := fun x => (hTr x x.2).1
  have hrT : ∀ x : T, 0 < r x := fun x => (hTr x x.2).2.1
  have hsub : ⋃ x ∈ T, closedBall x (r x) ⊆ Ω := iUnion₂_subset fun x hx => (hgT ⟨x, hx⟩).1
  have hbm : ∀ x ∈ T, MeasurableSet (closedBall x (r x)) :=
    fun _ _ => isClosed_closedBall.measurableSet
  have hvb : ∀ x : T, volume (closedBall (x : Sp 3) (r x)) = volume (ball (x : Sp 3) (r x)) :=
    fun x => Measure.addHaar_closedBall_eq_addHaar_ball volume _ _
  -- the sum of the measures
  have hsum : ∑' x : T, volume (closedBall (x : Sp 3) (r x)) ≤ volume Ω := by
    rw [← measure_biUnion hTc hTd hbm]; exact measure_mono hsub
  have h1 : ∫⁻ x, g x = ∑' x : T, ∫⁻ y in closedBall (x : Sp 3) (r x), g y := by
    rw [← lintegral_biUnion hTc hbm hTd]
    have h2 : ∫⁻ x, g x = ∫⁻ x in Ω, g x := by
      conv_lhs => rw [hg, lintegral_indicator hΩ.measurableSet]
      exact setLIntegral_congr_fun hΩ.measurableSet fun x hx => by rw [hg, indicator_of_mem hx]
    rw [h2]
    refine (setLIntegral_congr ?_)
    refine ae_eq_set.2 ⟨hTv', ?_⟩
    rw [sdiff_eq_empty.2 hsub, measure_empty]
  rw [h1]
  calc ∑' x : T, ∫⁻ y in closedBall (x : Sp 3) (r x), g y
      ≤ ∑' x : T, (liminf (fun j => ∫⁻ y in ball (x : Sp 3) (r x), e j y) atTop
          + 2 * η * volume (closedBall (x : Sp 3) (r x))) := by
        refine ENNReal.tsum_le_tsum fun x => (hgT x).2.1.trans ?_
        have h3 : (g x - η) * volume (ball (x : Sp 3) (r x))
            ≤ liminf (fun j => ∫⁻ y in ball (x : Sp 3) (r x), e j y) atTop :=
          le_liminf_of_le (by isBoundedDefault) (hgT x).2.2
        calc (g x + η) * volume (closedBall (x : Sp 3) (r x))
            ≤ ((g x - η) + 2 * η) * volume (closedBall (x : Sp 3) (r x)) := by
              refine mul_le_mul' ?_ le_rfl
              calc g x + η ≤ ((g x - η) + η) + η := add_le_add le_tsub_add le_rfl
                _ = (g x - η) + 2 * η := by rw [two_mul, add_assoc]
          _ = (g x - η) * volume (ball (x : Sp 3) (r x))
                + 2 * η * volume (closedBall (x : Sp 3) (r x)) := by rw [add_mul, hvb x]
          _ ≤ _ := by gcongr
    _ = (∑' x : T, liminf (fun j => ∫⁻ y in ball (x : Sp 3) (r x), e j y) atTop)
          + 2 * η * ∑' x : T, volume (closedBall (x : Sp 3) (r x)) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ liminf (fun j => ∑' x : T, ∫⁻ y in ball (x : Sp 3) (r x), e j y) atTop
          + 2 * η * volume Ω := by gcongr; exact tsum_liminf_le _
    _ ≤ liminf (fun j => ∫⁻ x in Ω, e j x) atTop + ε := by
        refine add_le_add (liminf_le_liminf (Eventually.of_forall fun j => ?_)) hηε
        have h4 : ∑' x : T, ∫⁻ y in ball (x : Sp 3) (r x), e j y
            ≤ ∑' x : T, ∫⁻ y in closedBall (x : Sp 3) (r x), e j y :=
          ENNReal.tsum_le_tsum fun x => lintegral_mono_set ball_subset_closedBall
        refine h4.trans ?_
        rw [← lintegral_biUnion hTc hbm hTd]
        exact lintegral_mono_set hsub

/-! ## The local lower bound -/

variable {p : ℝ} {Ω : Set (Sp 3)}

/-- **The blow-up argument at a point.** Let `u_j ⇀ φ` in `W^{1,p}(Ω)`. Let `x₀ ∈ Ω` be a point
where the averages of `|Dφ - Dφ (x₀)|^p` tend to zero, with `det Dφ (x₀) > 0`. For every
`t < B W (Dφ (x₀))`, `t |B| ≤ ∫_B W (Du_j)` for every small cube `B` centered at `x₀` and every
large `j`. -/
theorem eventually_le_of_point {sc : CofExp} {q : ℝ} (hp : 1 < p) {W : M3 → ℝ≥0∞} (hW : Bounds p sc q W)
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}
    {φ : W1p 3 3 (ENNReal.ofReal p) Ω} (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ)
    {x₀ : Sp 3} (hxΩ : x₀ ∈ Ω)
    (hx : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      eLpNorm (fun y => φ.grad y - φ.grad x₀) (ENNReal.ofReal p)
        (volume.restrict (closedBall x₀ ρ)) ≤
          ε * volume (closedBall x₀ ρ) ^ (1 / (ENNReal.ofReal p).toReal))
    (hdet : 0 < (gradM φ x₀).det) {t : ℝ≥0∞} (ht : t < relB p W (gradM φ x₀)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
      t * volume (ball x₀ ρ) ≤ ∫⁻ x in ball x₀ ρ, W (gradM (u j) x) := by
  have := fact_one_lt hp
  have := fact_ne_top p
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := (fact_one_lt hp).out.le
  have hv : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hv
  obtain ⟨δ, hδ, hQL⟩ := exists_delta_of_lt_relB hp hW hdet ht
  set F := gradM φ x₀ with hF
  have hFL : toL F = φ.grad x₀ := toL_toMatrix' (φ.grad x₀)
  set K : ℝ≥0 := ‖toL F⁻¹‖₊ with hK
  -- the small parameter
  set η : ℝ≥0 := δ / (10 * (K + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηδ : (10 : ℝ≥0∞) * K * η ≤ δ := by
    have h1 : 10 * K * η ≤ δ := by
      rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hδ (show (0 : ℝ≥0) < 10 by norm_num), mul_comm K δ, zero_le (a := K)]
    exact_mod_cast h1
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
  -- the rescaled map is close to the identity
  have h4 : eLpNorm (fun y => (blowUp hp (u j) hρ hB (toL F⁻¹) a).toFun y - y) (ENNReal.ofReal p)
      (volume.restrict unitQ) ≤ δ := by
    refine (eLpNorm_blowUp_sub_le hp (u j) hρ hB hdet.ne' a).trans (le_trans ?_ hηδ)
    have e1 : ENNReal.ofReal ((2 * ρ)⁻¹ * ‖toL F⁻¹‖) = S⁻¹ * K := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hs, hK,
        ofReal_norm, enorm_eq_nnnorm]
    have e2 : ENNReal.ofReal ((2 * ρ) ^ 3)⁻¹ ^ (1 / ENNReal.ofReal p).toReal = κ⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_rpow, hκ, one_div,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal hp0.le, one_div]
    rw [e1, e2]
    calc S⁻¹ * K * (κ⁻¹ * eLpNorm (fun x => (u j).toFun x - toL F (x - x₀) - a) (ENNReal.ofReal p)
          (volume.restrict (ball x₀ ρ))) ≤ S⁻¹ * K * (κ⁻¹ * (10 * (S * κ * η))) := by gcongr
      _ = (S⁻¹ * S) * (κ⁻¹ * κ) * (10 * K * η) := by ring
      _ = 10 * K * η := by
          rw [ENNReal.inv_mul_cancel hS0 hSt, ENNReal.inv_mul_cancel hκ0 hκt, one_mul, one_mul]
  have h5 := hQL _ h4
  rw [energyAt_blowUp hp (u j) hρ hB W hdet.ne' a, ENNReal.ofReal_inv_of_pos (by positivity)] at h5
  rw [hvolb]
  calc t * V ≤ (V⁻¹ * ∫⁻ x in ball x₀ ρ, W (gradM (u j) x)) * V := by gcongr
    _ = (V⁻¹ * V) * ∫⁻ x in ball x₀ ρ, W (gradM (u j) x) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hV0 hVt, one_mul]

/-- **The blow-up argument.** Let `u_j ⇀ φ` in `W^{1,p}(Ω)`. For almost every `x₀ ∈ Ω` with
`det Dφ (x₀) > 0` and every `t < B W (Dφ (x₀))`, `t |B| ≤ ∫_B W (Du_j)` for every small cube `B`
centered at `x₀` and every large `j`. -/
theorem ae_eventually_le {sc : CofExp} {q : ℝ} (hp : 1 < p) {W : M3 → ℝ≥0∞} (hW : Bounds p sc q W) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}
    {φ : W1p 3 3 (ENNReal.ofReal p) Ω} (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) :
    ∀ᵐ x₀ ∂volume.restrict Ω, 0 < (gradM φ x₀).det → ∀ t < relB p W (gradM φ x₀),
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop,
        t * volume (ball x₀ ρ) ≤ ∫⁻ x in ball x₀ ρ, W (gradM (u j) x) := by
  have := fact_one_lt hp
  have := fact_ne_top p
  filter_upwards [ae_lebesgue_point hΩ hb.measure_lt_top.ne φ.memLp_grad,
    ae_restrict_mem hΩ.measurableSet] with x₀ hx hxΩ hdet t ht
  exact eventually_le_of_point hp hW hΩ hb hw hxΩ hx hdet ht

/-! ## The limit has positive determinant -/

theorem measurable_W_gradM {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞} (hW : Bounds p sc q W)
    (v : W1p 3 3 (ENNReal.ofReal p) Ω) :
    AEMeasurable (fun x => W (gradM v x)) (volume.restrict Ω) := by
  have hc : Continuous fun A : Mat 3 3 => (LinearMap.toMatrix' (A : Sp 3 →ₗ[ℝ] Tgt 3) : M3) := by
    refine continuous_matrix fun i k => ?_
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    fun_prop
  have hW1 : Measurable[borel M3] W := hW.1
  have h1 : AEStronglyMeasurable (fun x => gradM v x) (volume.restrict Ω) :=
    hc.comp_aestronglyMeasurable v.memLp_grad.1
  let _ : MeasurableSpace M3 := borel M3
  have : BorelSpace M3 := ⟨rfl⟩
  have : TopologicalSpace.PseudoMetrizableSpace M3 :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 3 → Fin 3 → ℝ))
  exact hW1.comp_aemeasurable h1.aemeasurable

/-- If the energies are bounded, then `det > 0` almost everywhere for the maps and for the limit. -/
theorem ae_det_pos_of_bounded {sc : CofExp} {q : ℝ} (hp : 3 < p) (hq : 0 < q) {W : M3 → ℝ≥0∞}
    (hW : Bounds p sc q W) (hΩ : IsOpen Ω) (hv : volume Ω ≠ ⊤)
    {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω} {φ : W1p 3 3 (ENNReal.ofReal p) Ω}
    (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbd : ∀ j, ∫⁻ x in Ω, W (gradM (u j) x) ≤ C) :
    ∀ᵐ x ∂volume.restrict Ω, 0 < (gradM φ x).det := by
  obtain ⟨hWm, c₀, C₀, hc₀, hWb⟩ := id hW
  have hc₀' : (c₀ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc₀.ne'
  -- `H ≤ c₀⁻¹ (1 + W)`
  have hH : ∀ A, H p sc q A ≤ (c₀ : ℝ≥0∞)⁻¹ * (1 + W A) := fun A => by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hc₀') (Or.inl
      ENNReal.coe_ne_top), mul_comm]
    exact (mul_le_mul' le_rfl le_add_self).trans (hWb A).1
  have hpos : ∀ j, ∀ᵐ x ∂volume.restrict Ω, 0 < (gradM (u j) x).det := by
    intro j
    filter_upwards [ae_lt_top' (measurable_W_gradM hW (u j)) ((hbd j).trans_lt hC.lt_top).ne]
      with x hx
    by_contra hdet
    have h1 := hH (gradM (u j) x)
    rw [H_of_nonpos hdet, top_le_iff] at h1
    exact absurd h1 (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc₀')
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hx.ne⟩))
  refine closure_det_pos hp hq hΩ hw hpos ⟨(c₀ : ℝ≥0∞)⁻¹ * (volume Ω + C), ?_, fun j => ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hc₀'))
      (ENNReal.add_lt_top.2 ⟨hv.lt_top, hC.lt_top⟩)
  · calc ∫⁻ x in Ω, ENNReal.ofReal ((gradM (u j) x).det ^ (-q))
        ≤ ∫⁻ x in Ω, (c₀ : ℝ≥0∞)⁻¹ * (1 + W (gradM (u j) x)) := by
          refine lintegral_mono_ae ((hpos j).mono fun x hx => ?_)
          refine le_trans ?_ (hH _)
          rw [H_of_pos hx]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Hr]
          linarith [Real.rpow_nonneg (frob_nonneg (gradM (u j) x)) p,
            Real.rpow_nonneg (cofN_nonneg (gradM (u j) x)) (sc : ℝ)]
      _ = (c₀ : ℝ≥0∞)⁻¹ * (volume Ω + ∫⁻ x in Ω, W (gradM (u j) x)) := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc₀'),
            lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
            one_mul]
      _ ≤ _ := by gcongr; exact hbd j

/-- **Weak lower semicontinuity from `B W = W`.** -/
theorem lsc_of_relB_eq {sc : CofExp} {q : ℝ} (hp : 3 < p) (hq : 0 < q) {W : M3 → ℝ≥0∞} (hW : Bounds p sc q W)
    (hB : ∀ F : M3, 0 < F.det → relB p W F = W F) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω} {φ : W1p 3 3 (ENNReal.ofReal p) Ω}
    (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) :
    ∫⁻ x in Ω, W (gradM φ x) ≤ liminf (fun j => ∫⁻ x in Ω, W (gradM (u j) x)) atTop := by
  have hv : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  by_cases hL : liminf (fun j => ∫⁻ x in Ω, W (gradM (u j) x)) atTop = ⊤
  · rw [hL]; exact le_top
  -- a subsequence with bounded energies
  set L := liminf (fun j => ∫⁻ x in Ω, W (gradM (u j) x)) atTop with hLdef
  have hfr : ∃ᶠ j in atTop, ∫⁻ x in Ω, W (gradM (u j) x) < L + 1 :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL one_ne_zero)
  obtain ⟨σ, hσ, hσb⟩ := extraction_of_frequently_atTop hfr
  have hwσ : WeakW1pTendsto (ENNReal.ofReal p) Ω (fun n => u (σ n)) φ :=
    ⟨fun r ℓ h1 h2 => (hw.1 r ℓ h1 h2).comp hσ.tendsto_atTop,
      fun r ℓ h1 h2 => (hw.2 r ℓ h1 h2).comp hσ.tendsto_atTop⟩
  have hdet := ae_det_pos_of_bounded hp hq hW hΩ hv hwσ
    (ENNReal.add_ne_top.2 ⟨hL, ENNReal.one_ne_top⟩) fun n => (hσb n).le
  refine lintegral_le_liminf_of_local hΩ hv (measurable_W_gradM hW φ) ?_
  filter_upwards [hdet, ae_eventually_le (by linarith : 1 < p) hW hΩ hb hw] with x hx1 hx2 t ht
  exact hx2 hx1 t (by rwa [hB _ hx1])

end DetCofPos
