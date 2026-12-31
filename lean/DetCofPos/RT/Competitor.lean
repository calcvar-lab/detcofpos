import DetCofPos.RT.Glue

/-!
# The competitor

The glued map is close to the identity near the boundary of the solid torus, and it is equal to `u`
far from the boundary. So the glued map, extended by the identity, is a competitor in the
quasiconvexity inequality on the cube.

* `glu_near`: the distance to the identity is at most a constant times `msc`.
* `glu_far`: at depth at least `2 C₀ h`, the glued map is `u`.
* `exists_competitor`: the element of `W^{1,p}_0` of the cube.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

namespace RTSet

variable {C₀ c₀ r₀ B h : ℝ} {γ : Sp 3 → Sp 3} {P : Set (Sp 3)} (S : RTSet C₀ c₀ r₀ B h γ P)
  {s₀ p : ℝ} {sc : CofExp} {q ε ρ : ℝ} {T : ℝ≥0∞} {u : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}
  {E : ℝ≥0∞} {M : ℝ} {G : Sp 3 → W1p 3 3 (ENNReal.ofReal p) unitBall} {σ : Sp 3 → ℝ}
include S

/-- **The glued map is close to the identity near the boundary.** -/
theorem glu_near (hu : UDataOn s₀ p sc q ε ρ T u g) (hε : 16 * C₀ * ε ≤ c₀ * h)
    (hG : HFill p sc q c₀ r₀ B h γ u P E M G σ) {x : Sp 3} (hx0 : 0 < dep x) :
    ‖glu c₀ r₀ B h γ u P G x - x‖ ≤ (|M| + 1) * msc B h x := by
  have hm := S.mpos hx0
  have hh := S.hh
  by_cases hx : ∃ a ∈ P, x ∈ hole r₀ B h a
  · obtain ⟨a, ha, hxa⟩ := hx
    have hR := S.rad_pos ha
    set ξ := (rad r₀ B h a)⁻¹ • (x - a) with hξ
    have hξ1 : ξ ∈ unitBall := by
      change eN ξ < 1
      rw [hξ, eN_smul, abs_of_pos (inv_pos.2 hR), inv_mul_lt_iff₀ hR, mul_one]
      exact hxa
    have h1 := hG.bound a ha ξ hξ1
    have e : glu c₀ r₀ B h γ u P G x - x = rad r₀ B h a • ((G a).toFun ξ - ξ) := by
      rw [(S.glu_hole (g := g) ha hxa).1, ← hξ, smul_sub]
      have : rad r₀ B h a • ξ = x - a := by
        rw [hξ, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      rw [this]; abel
    rw [e, norm_smul_of_nonneg hR.le]
    obtain ⟨-, h2, -⟩ := S.hole_scale ha (le_of_lt hxa)
    have hma := S.mpos (S.gam.mem a ha).1
    have h3 : r₀ * msc B h a ≤ 1 / 60 * msc B h a := by gcongr; exact S.hr'
    have h4 : rad r₀ B h a ≤ msc B h x := by rw [rad]; linarith
    calc _ ≤ msc B h x * |M| := by gcongr; exact h1.trans (le_abs_self M)
      _ ≤ _ := by nlinarith [abs_nonneg M]
  · push Not at hx
    have hok := S.out_sub_ok (S.out_of_not_hole hx0 hx)
    rw [(glu_out (g := g) hx).1]
    refine (S.lft_spec hε hok (hu.near _ (S.maps' hx0))).2.2.trans ?_
    have hC := S.C0pos
    have h1 : 2 * C₀ * (msc B h x / h) * ε = (16 * C₀ * ε) * (msc B h x / h) / 8 := by ring
    have h2 : (16 * C₀ * ε) * (msc B h x / h) ≤ c₀ * h * (msc B h x / h) := by gcongr
    have h3 : c₀ * h * (msc B h x / h) = c₀ * msc B h x := by field_simp
    have h4 : c₀ * msc B h x ≤ 1 / 40 * msc B h x := by gcongr; exact S.hc'
    have h5 : 0 ≤ |M| * msc B h x := by positivity
    linarith

/-- **Far from the boundary, the glued map is `u`.** -/
theorem glu_far (hu : UDataOn s₀ p sc q ε ρ T u g) (hε : 16 * C₀ * ε ≤ c₀ * h) {x : Sp 3}
    (hx : 2 * C₀ * h ≤ dep x) :
    glu c₀ r₀ B h γ u P G x = u x ∧ Dglu c₀ r₀ B h γ u g P G x = g x := by
  have hC := S.C0pos
  have hh := S.hh
  have hCh : 0 < C₀ * h := by positivity
  have hx0 : 0 < dep x := by linarith
  have hn : ∀ a ∈ P, x ∉ hole r₀ B h a := fun a ha h' => by
    have := (S.hole_col ha h').2
    linarith
  have hok := S.out_sub_ok (S.out_of_not_hole hx0 hn)
  have hid : ∀ y, C₀ * h < dep y → γ y = y ∧ fderiv ℝ γ y = ContinuousLinearMap.id ℝ (Sp 3) := by
    intro y hy
    refine ⟨S.gam.far y hy.le, ?_⟩
    have h1 : γ =ᶠ[𝓝 y] fun z => z := by
      filter_upwards [(isOpen_lt continuous_const continuous_dep).mem_nhds hy] with z hz
      exact S.gam.far z (le_of_lt hz)
    rw [h1.fderiv_eq]
    exact fderiv_fun_id
  obtain ⟨h1, h2, -⟩ := S.lft_spec hε hok (hu.near _ (S.maps' hx0))
  have hxC : C₀ * h < dep x := by linarith
  have h3 : C₀ * h < dep (lft c₀ B h γ u x) := by
    rw [mem_ball, dist_eq_norm] at h1
    have h4 := (abs_le.1 (dep_lip (lft c₀ B h γ u x) x)).1
    have h5 := msc_le B h x
    have hm := S.mpos hx0
    have h6 : c₀ * msc B h x ≤ 1 / 40 * msc B h x := by gcongr; exact S.hc'
    have h7 : h ≤ C₀ * h := le_mul_of_one_le_left hh.le S.hC
    linarith
  rw [(hid _ h3).1, (hid x hxC).1] at h2
  rw [(glu_out (g := g) hn).1, (glu_out hn).2]
  refine ⟨h2, ?_⟩
  rw [Dlft, (hid _ h3).2, (hid x hxC).2, (hid x hxC).1, ContinuousLinearMap.inverse_id]
  rfl

end RTSet

/-! ## The volume of the levels of the depth -/

theorem closedBall_sub_unitQ : closedBall cQ (2 / 5) ⊆ unitQ := by
  rw [unitQ_eq_ball]
  exact closedBall_subset_ball (by norm_num)

theorem tors_sub : tors ⊆ closedBall cQ (2 / 5) := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (torus_subset hx i).le

theorem closedBall_sub_cub : closedBall cQ (2 / 5) ⊆ cub := closedBall_subset_ball (by norm_num)

/-- The solid torus is not empty. -/
theorem volume_tors_pos : 0 < volume tors := by
  refine isOpen_tors.measure_pos volume ⟨![4 / 5, 1 / 2, 1 / 2], ?_⟩
  change 0 < dep _
  have h1 : rad2 ![4 / 5, 1 / 2, 1 / 2] = 3 := by
    rw [rad2]
    have : (⟨10 * ((![4 / 5, 1 / 2, 1 / 2] : Sp 3) 0 - 1 / 2),
        10 * ((![4 / 5, 1 / 2, 1 / 2] : Sp 3) 1 - 1 / 2)⟩ : ℂ) = ((3 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp; norm_num
      · simp
    rw [this, Complex.norm_real]
    norm_num
  rw [dep, h1]
  have : (⟨3 - 3, 10 * ((![4 / 5, 1 / 2, 1 / 2] : Sp 3) 2 - 1 / 2)⟩ : ℂ) = 0 := by
    apply Complex.ext
    · simp
    · simp
  rw [this, norm_zero]
  norm_num

/-! ## The competitor -/

theorem mt_sub_id (L : Mat 3 3) : mt (L - ContinuousLinearMap.id ℝ (Sp 3)) = mt L - 1 := by
  have h1 : mt (L - ContinuousLinearMap.id ℝ (Sp 3)) =
      mt L - mt (ContinuousLinearMap.id ℝ (Sp 3)) :=
    map_sub LinearMap.toMatrix' (L : Sp 3 →ₗ[ℝ] Tgt 3) (ContinuousLinearMap.id ℝ (Sp 3))
  rw [h1]
  congr 1
  exact LinearMap.toMatrix'_id

/-- A map whose energy density is integrable is in `Lᵖ`. -/
theorem memLp_of_lintegral {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    {p : ℝ} (hp : 1 < p) {f : X → E} (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤) : MemLp f (ENNReal.ofReal p) μ := by
  refine ⟨hf, ?_⟩
  rw [← eLpNorm_ofReal_rpow hp] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by linarith)).1 h

theorem lintegral_lt_top_of_memLp {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ} (hp : 1 < p) {f : X → E} (h : MemLp f (ENNReal.ofReal p) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ⊤ := by
  rw [← eLpNorm_ofReal_rpow hp]
  exact ENNReal.rpow_lt_top_of_nonneg (by linarith) h.eLpNorm_ne_top

namespace RTSet

variable {C₀ c₀ r₀ B h : ℝ} {γ : Sp 3 → Sp 3} {P : Set (Sp 3)} (S : RTSet C₀ c₀ r₀ B h γ P)
  {p : ℝ} {sc : CofExp} {q ε ρ : ℝ} {T : ℝ≥0∞} {u : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}
  {E : ℝ≥0∞} {M : ℝ} {G : Sp 3 → W1p 3 3 (ENNReal.ofReal p) unitBall} {σ : Sp 3 → ℝ}
include S

/-- The regularity of the glued map when `u` is regular in the whole cube. -/
theorem wloc_glu_tors (hp : 3 < p) (hu : UData p sc q ε ρ T u g) (hε : 16 * C₀ * ε ≤ c₀ * h)
    (hG : HFill p sc q c₀ r₀ B h γ u P E M G σ) :
    WLoc (ENNReal.ofReal p) tors (glu c₀ r₀ B h γ u P G) (Dglu c₀ r₀ B h γ u g P G) :=
  (S.wloc_glu hp (hu.on 2) (by linarith [S.hCh]) hε hG).mono fun x hx =>
    ⟨hx, (dep_le_one x).trans_lt one_lt_two⟩

/-- The gradient of the glued map is in `Lᵖ` of the solid torus. -/
theorem glu_memLp (hp : 3 < p) (hq : 0 < q) (hu : UData p sc q ε ρ T u g)
    (hε : 16 * C₀ * ε ≤ c₀ * h) (hG : HFill p sc q c₀ r₀ B h γ u P E M G σ) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ c₀) (hρ : ρ = 2 * C₀ * t * h) (hE : E ≠ ⊤) (hT : T ≠ ⊤) :
    MemLp (Dglu c₀ r₀ B h γ u g P G) (ENNReal.ofReal p) (volume.restrict tors) := by
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  refine memLp_of_lintegral hp1 ((S.wloc_glu_tors hp hu hε hG).aesm f1.out.le isOpen_tors) ?_
  set far : Set (Sp 3) := {x | 2 * C₀ * h ≤ dep x} with hfar
  have hfm : MeasurableSet far := (isClosed_le continuous_const continuous_dep).measurableSet
  have hCh : 0 < 2 * C₀ * h := by have := S.C0pos; have := S.hh; positivity
  have hft : far ⊆ tors := fun x hx => lt_of_lt_of_le hCh hx
  have hsub : tors ⊆ col (2 * C₀ * h) ∪ far := fun x hx => by
    by_cases h1 : dep x < 2 * C₀ * h
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr (not_lt.1 h1)
  have hcv : volume (col (3 * C₀ * h)) < ⊤ :=
    (measure_mono fun x hx => tors_sub hx.1).trans_lt (isCompact_closedBall _ _).measure_lt_top
  refine (lintegral_mono_set hsub).trans_lt ((lintegral_union_le _ _ _).trans_lt
    (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · calc _ ≤ ∫⁻ x in col (2 * C₀ * h), ENNReal.ofReal (9 ^ p) *
          H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x)) :=
          lintegral_mono fun x => enorm_rpow_le_H_mt (by linarith) _
      _ = ENNReal.ofReal (9 ^ p) * ∫⁻ x in col (2 * C₀ * h),
          H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((S.glu_energy hp1 hq (hu.on 2) (by linarith [S.hCh]) hε hG ht0 ht hρ).trans_lt
            (ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨hE.lt_top, ENNReal.mul_lt_top (by simp)
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT.lt_top)⟩) hcv))
  · rw [setLIntegral_congr_fun hfm fun x hx => by rw [(S.glu_far (hu.on 2) hε hx).2]]
    exact (lintegral_mono_set (hft.trans tors_sub)).trans_lt
      (lintegral_lt_top_of_memLp hp1
        (hu.wloc.memLp _ closedBall_sub_cub (isCompact_closedBall _ _)))

/-- **The competitor.** The glued map minus the identity, extended by zero, is an element of
`W^{1,p}_0` of the cube. -/
theorem exists_competitor (hp : 3 < p) (hq : 0 < q) (hu : UData p sc q ε ρ T u g)
    (hε : 16 * C₀ * ε ≤ c₀ * h) (hG : HFill p sc q c₀ r₀ B h γ u P E M G σ) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ c₀) (hρ : ρ = 2 * C₀ * t * h) (hE : E ≠ ⊤) (hT : T ≠ ⊤) :
    ∃ Z : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 Z ∧
      (∀ x ∈ tors, 1 + gradM Z x = mt (Dglu c₀ r₀ B h γ u g P G x)) ∧
        ∀ x ∉ tors, 1 + gradM Z x = 1 := by
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have hw := S.wloc_glu_tors hp hu hε hG
  have hw' := hw.sub_id f1.out.le
  set ζ : Sp 3 → Sp 3 := tors.indicator fun x => glu c₀ r₀ B h γ u P G x - x with hζ
  have hin : ∀ x ∈ tors, ζ x = glu c₀ r₀ B h γ u P G x - x := fun x hx =>
    indicator_of_mem (s := tors) hx _
  have hout : ∀ x ∉ tors, ζ x = 0 := fun x hx => indicator_of_notMem (s := tors) hx _
  have hB : 0 < B := by linarith [S.hB]
  have hb : ∀ y, ‖ζ y‖ ≤ (|M| + 1) * max (msc B h y) 0 := by
    intro y
    by_cases hy : y ∈ tors
    · rw [hin y hy]
      exact (S.glu_near (hu.on 2) hε hG hy).trans (by gcongr; exact le_max_left _ _)
    · rw [hout y hy, norm_zero]; positivity
  have hc : Continuous ζ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ tors
    · refine (hw'.cont.continuousAt (isOpen_tors.mem_nhds hx)).congr ?_
      filter_upwards [isOpen_tors.mem_nhds hx] with y hy using (hin y hy).symm
    · have h1 : msc B h x ≤ 0 := (min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hx) hB.le)
      have h2 : Tendsto (fun y => (|M| + 1) * max (msc B h y) 0) (𝓝 x) (𝓝 0) := by
        have h3 : Continuous fun y => (|M| + 1) * max (msc B h y) 0 :=
          continuous_const.mul ((continuous_msc B h).max continuous_const)
        have h4 := h3.tendsto x
        rwa [max_eq_right h1, mul_zero] at h4
      rw [ContinuousAt, hout x hx]
      exact squeeze_zero_norm hb h2
  have hfin : IsFiniteMeasure (volume.restrict tors) :=
    isFiniteMeasure_restrict.2 ((measure_mono tors_sub).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne
  obtain ⟨Z, hZ, hZg⟩ := exists_isW1p0 hp isOpen_tors (isCompact_closedBall _ _) tors_sub
    closedBall_sub_unitQ hc hout (hw'.congr (fun x hx => (hin x hx).symm) fun _ _ => rfl)
    (memLp_sub' (S.glu_memLp hp hq hu hε hG ht0 ht hρ hE hT) (memLp_const _))
  refine ⟨Z, hZ, fun x hx => ?_, fun x hx => ?_⟩
  · rw [gradM_eq_mt, hZg, indicator_of_mem (s := tors) hx, mt_sub_id, add_sub_cancel]
  · rw [gradM_eq_mt, hZg, indicator_of_notMem (s := tors) hx]
    have : mt (0 : Mat 3 3) = 0 := map_zero LinearMap.toMatrix'
    rw [this, add_zero]

end RTSet

end DetCofPos
