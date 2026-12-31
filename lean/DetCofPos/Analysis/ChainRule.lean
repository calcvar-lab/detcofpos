import DetCofPos.Analysis.Injective

/-!
# The inverse as a Sobolev homeomorphism, and the chain rule for a locally Lipschitz outer map

Let `A : Ω → U` be as in `InvData`, injective on `Ω`, with an integrable power `(det DA)^{-q}`.

* `InvData.subset_image`, `InvData.continuousOn_inv`: `A` is a homeomorphism from `Ω` onto `U`.
* `InvData.symm`: the inverse map satisfies the conditions of `InvData`, with the exponent `σ`.
* `InvData.wloc_comp`: if `Θ` is locally Lipschitz on an open set `Ω'`, then `Θ ∘ A` is in
  `W^{1,p}_loc (Ω ∩ A⁻¹(Ω'))`, with the gradient `DΘ (A x) DA (x)`. The composition is seen as
  `Θ ∘ (A⁻¹)⁻¹`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

theorem det_inverse {L : Mat 3 3} (hL : L.det ≠ 0) : L.inverse.det = (L.det)⁻¹ := by
  have h1 : L.comp L.inverse = ContinuousLinearMap.id ℝ (Sp 3) :=
    ContinuousLinearMap.ext fun v => apply_inverse_apply hL v
  have h2 : L.det * L.inverse.det = 1 := by
    have h3 := congrArg ContinuousLinearMap.det h1
    have h4 : (L.comp L.inverse).det = L.det * L.inverse.det := LinearMap.det_comp _ _
    rw [h4] at h3
    rw [h3]; exact LinearMap.det_id
  exact eq_inv_of_mul_eq_one_right h2

theorem inverse_inverse {L : Mat 3 3} (hL : L.det ≠ 0) : L.inverse.inverse = L := by
  have h1 : L.inverse.det ≠ 0 := by rw [det_inverse hL]; exact inv_ne_zero hL
  refine ContinuousLinearMap.ext fun v => ?_
  have h2 := inverse_apply_apply h1 (L v)
  rwa [inverse_apply_apply hL] at h2

namespace InvData

variable {r : ℝ≥0∞} {Ω U D : Set (Sp 3)} {A : Sp 3 → Tgt 3} {DA : Sp 3 → Mat 3 3}
  {B : Tgt 3 → Sp 3}

/-- Restriction to an open subset of the image. -/
theorem restrict (h : InvData r Ω U A DA D B) {U' : Set (Tgt 3)} (hU' : IsOpen U') (hs : U' ⊆ U) :
    InvData r (Ω ∩ A ⁻¹' U') U' A DA (D ∩ A ⁻¹' U') B := by
  have h1 : volume ((Ω ∩ A ⁻¹' U') \ (D ∩ A ⁻¹' U')) = 0 :=
    measure_mono_null (t := Ω \ D) (fun x hx => ⟨hx.1.1, fun h' => hx.2 ⟨h', hx.1.2⟩⟩) h.full
  have h2 : volume (U' \ A '' (D ∩ A ⁻¹' U')) = 0 := by
    refine measure_mono_null (t := U \ A '' D) (fun y hy => ⟨hs hy.1, fun h' => ?_⟩) h.onto
    obtain ⟨x, hx, rfl⟩ := h'
    exact hy.2 ⟨x, ⟨hx, hy.1⟩, rfl⟩
  refine ⟨h.wloc.mono inter_subset_left, fun x hx => ⟨h.sub hx.1, hx.2⟩,
    measurableSet_inter_preimage h.meas (h.wloc.cont.mono h.sub) hU'.measurableSet, h1,
    fun x hx => h.der x hx.1, fun x hx => h.pos x hx.1, h.inj.mono inter_subset_left, h2,
    fun K hK hKc => ?_, fun x hx => h.inv x hx.1⟩
  have e : Ω ∩ A ⁻¹' U' ∩ A ⁻¹' K = Ω ∩ A ⁻¹' K := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hK hx.2⟩, hx.2⟩⟩
  rw [e]; exact h.proper K (hK.trans hs) hKc

/-- The image of `A` is `U`. -/
theorem subset_image (h : InvData r Ω U A DA D B) (hU : IsOpen U) : U ⊆ A '' Ω := by
  intro y hy
  obtain ⟨K, hK, hyK, hKU⟩ := exists_compact_subset hU hy
  have hS : IsCompact (A '' (Ω ∩ A ⁻¹' K)) :=
    (h.proper K hKU hK).image_of_continuousOn (h.wloc.cont.mono inter_subset_left)
  have h1 : y ∈ closure (A '' (Ω ∩ A ⁻¹' K)) := by
    rw [_root_.mem_closure_iff]
    intro V hV hyV
    obtain ⟨z, hz, hzV⟩ := (Measure.dense_of_ae h.ae_mem).exists_mem_open
      (hV.inter isOpen_interior) ⟨y, hyV, hyK⟩
    obtain ⟨x, hx, rfl⟩ := hz (hKU (interior_subset hzV.2))
    have hxK : A x ∈ K := interior_subset hzV.2
    exact ⟨A x, hzV.1, x, ⟨h.sub hx, hxK⟩, rfl⟩
  rw [hS.isClosed.closure_eq] at h1
  obtain ⟨x, hx, rfl⟩ := h1
  exact ⟨x, hx.1, rfl⟩

theorem apply_inv (h : InvData r Ω U A DA D B) (hU : IsOpen U) {y : Tgt 3} (hy : y ∈ U) :
    invFunOn A Ω y ∈ Ω ∧ A (invFunOn A Ω y) = y :=
  invFunOn_pos (h.subset_image hU hy)

/-- The inverse of `A` is continuous on `U`. -/
theorem continuousOn_inv (h : InvData r Ω U A DA D B) (hU : IsOpen U) (hinj : InjOn A Ω) :
    ContinuousOn (invFunOn A Ω) U := by
  intro y hy
  obtain ⟨K, hK, hyK, hKU⟩ := exists_compact_subset hU hy
  have h1 : ContinuousOn (invFunOn A Ω) K := by
    rw [continuousOn_iff_isClosed]
    intro Z hZ
    refine ⟨A '' (Ω ∩ A ⁻¹' K ∩ Z), (((h.proper K hKU hK).inter_right hZ).image_of_continuousOn
      (h.wloc.cont.mono fun x hx => hx.1.1)).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hzK⟩
      have h2 := h.apply_inv hU (hKU hzK)
      exact ⟨⟨invFunOn A Ω z, ⟨⟨h2.1, by change A _ ∈ K; rwa [h2.2]⟩, hz⟩, h2.2⟩, hzK⟩
    · rintro ⟨⟨x, hx, rfl⟩, hzK⟩
      refine ⟨?_, hzK⟩
      change invFunOn A Ω (A x) ∈ Z
      rw [hinj.leftInvOn_invFunOn hx.1.1]; exact hx.2
  exact (h1.continuousAt (mem_interior_iff_mem_nhds.1 hyK)).continuousWithinAt

theorem ae_inv_eq (h : InvData r Ω U A DA D B) (hinj : InjOn A Ω) :
    ∀ᵐ y, y ∈ U → B y = invFunOn A Ω y := by
  filter_upwards [h.ae_mem] with y hy hyU
  obtain ⟨x, hx, rfl⟩ := hy hyU
  rw [h.inv x hx, hinj.leftInvOn_invFunOn (h.sub hx)]

/-- The gradient of the inverse map. -/
noncomputable def dinv (A : Sp 3 → Tgt 3) (Ω : Set (Sp 3)) (DA : Sp 3 → Mat 3 3) (y : Tgt 3) :
    Mat 3 3 := (DA (invFunOn A Ω y)).inverse

/-- **The inverse map** satisfies the conditions of `InvData`. -/
theorem symm {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : Regime p sc q) (h : InvData (ENNReal.ofReal p) Ω U A DA D B)
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hAU : MapsTo A Ω U)
    (hq : ∀ K ⊆ Ω, IsCompact K → ∫⁻ x in K, ENNReal.ofReal (cofN (mt (DA x)) ^ (sc : ℝ) +
      (DA x).det ^ (-q)) < ⊤) :
    ∃ D', InvData (ENNReal.ofReal (sigmaC p sc q)) U Ω (invFunOn A Ω) (dinv A Ω DA) D' A := by
  have hσ := hpq.three_lt_sigmaC
  have hp3 := hpq.three_lt
  have f1 := fact_one_lt (show 1 < p by linarith)
  have f2 := fact_ne_top (p := p)
  have hr3 : 3 ≤ ENNReal.ofReal p := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]; exact ENNReal.ofReal_le_ofReal hp3.le
  have hinj := h.injOn_dom hpq hΩ hU hAU hq
  have hid : WLoc (ENNReal.ofReal p) Ω (fun x => x) fun _ => ContinuousLinearMap.id ℝ (Sp 3) :=
    (wloc_of_contDiff _ _ (contDiff_id (𝕜 := ℝ) (E := Sp 3) (n := 1))).congr (fun _ _ => rfl)
      fun x _ => fderiv_id
  have hB := h.ae_inv_eq hinj
  have hg : ∀ᵐ y, y ∈ U → grad (fun _ => ContinuousLinearMap.id ℝ (Sp 3)) DA B y
      = dinv A Ω DA y := by
    filter_upwards [hB] with y hy hyU
    rw [grad, hy hyU]; exact ContinuousLinearMap.id_comp _
  have hw : WLoc (ENNReal.ofReal (sigmaC p sc q)) U (invFunOn A Ω) (dinv A Ω DA) := by
    refine ⟨h.continuousOn_inv hU hinj, fun K hKU hK => ?_,
      ((h.hasWeakGrad hr3 hΩ hid).congr_ae hB).congr_ae_grad hg⟩
    refine (memLp_congr_ae ?_).1 (h.memLp_grad_inv hpq hq hK hKU)
    rw [EventuallyEq, ae_restrict_iff' hK.measurableSet]
    filter_upwards [hg] with y hy hyK using hy (hKU hyK)
  -- the set where the inverse is differentiable
  have hP : ∀ᵐ y, y ∈ U → HasFDerivAt (invFunOn A Ω) (dinv A Ω DA y) y ∧ y ∈ A '' D := by
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1
      (hw.ae_hasFDerivAt (by exact_mod_cast hσ) hU), h.ae_mem] with y h1 h2 hy
    exact ⟨h1 hy, h2 hy⟩
  obtain ⟨Z, hZs, hZm, hZ0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hgood : ∀ y ∈ U \ Z, HasFDerivAt (invFunOn A Ω) (dinv A Ω DA y) y ∧ y ∈ A '' D := by
    intro y hy
    by_contra hne
    exact hy.2 (hZs fun hcon => hne (hcon hy.1))
  refine ⟨U \ Z, ⟨hw, sdiff_subset, hU.measurableSet.diff hZm,
    measure_mono_null (fun y hy => by_contra fun h' => hy.2 ⟨hy.1, h'⟩) hZ0,
    fun y hy => (hgood y hy).1, fun y hy => ?_, fun y hy y' hy' he => ?_, ?_, fun K hK hKc => ?_,
    fun y hy => (h.apply_inv hU hy.1).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := (hgood y hy).2
    have hpos := h.pos x hx
    rw [dinv, hinj.leftInvOn_invFunOn (h.sub hx), det_inverse hpos.ne']
    exact inv_pos.2 hpos
  · rw [← (h.apply_inv hU hy.1).2, he, (h.apply_inv hU hy'.1).2]
  · refine measure_mono_null (fun x hx => ?_) (h.volume_preimage_null hZ0)
    refine ⟨hx.1, ?_⟩
    by_contra hne
    exact hx.2 ⟨A x, ⟨hAU hx.1, hne⟩, hinj.leftInvOn_invFunOn hx.1⟩
  · have e : U ∩ invFunOn A Ω ⁻¹' K = A '' K := by
      ext y
      constructor
      · rintro ⟨hy, hyK⟩; exact ⟨_, hyK, (h.apply_inv hU hy).2⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hAU (hK hx), ?_⟩
        change invFunOn A Ω (A x) ∈ K
        rwa [hinj.leftInvOn_invFunOn (hK hx)]
    rw [e]; exact hKc.image_of_continuousOn (h.wloc.cont.mono hK)

/-- **Chain rule** for a locally Lipschitz outer map. -/
theorem wloc_comp {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : Regime p sc q) (h : InvData (ENNReal.ofReal p) Ω U A DA D B)
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hAU : MapsTo A Ω U)
    (hq : ∀ K ⊆ Ω, IsCompact K → ∫⁻ x in K, ENNReal.ofReal (cofN (mt (DA x)) ^ (sc : ℝ) +
      (DA x).det ^ (-q)) < ⊤)
    {Ω' : Set (Tgt 3)} (hΩ' : IsOpen Ω') {Θ : Tgt 3 → Tgt 3} (hΘ : LocLip Ω' Θ) :
    WLoc (ENNReal.ofReal p) (Ω ∩ A ⁻¹' Ω') (fun x => Θ (A x))
      fun x => (fderiv ℝ Θ (A x)).comp (DA x) := by
  have hσ := hpq.three_lt_sigmaC
  have f1 := fact_one_lt (show 1 < sigmaC p sc q by linarith)
  have f2 := fact_ne_top (p := sigmaC p sc q)
  have hr3 : 3 ≤ ENNReal.ofReal (sigmaC p sc q) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]; exact ENNReal.ofReal_le_ofReal hσ.le
  have hinj := h.injOn_dom hpq hΩ hU hAU hq
  obtain ⟨D', hD'⟩ := h.symm hpq hΩ hU hAU hq
  set O := Ω ∩ A ⁻¹' Ω' with hO
  have hOo : IsOpen O := h.wloc.cont.isOpen_inter_preimage hΩ hΩ'
  have hres := hD'.restrict hOo inter_subset_left
  set U' := U ∩ invFunOn A Ω ⁻¹' O with hU'
  have hU'o : IsOpen U' := hD'.wloc.cont.isOpen_inter_preimage hU hOo
  have hU'Ω : U' ⊆ Ω' := fun y hy => by
    have := hy.2.2
    change A _ ∈ Ω' at this
    rwa [(h.apply_inv hU hy.1).2] at this
  refine ⟨hΘ.continuousOn.comp (h.wloc.cont.mono inter_subset_left) fun x hx => hx.2,
    fun K hK hKc => ?_, ?_⟩
  · have hAK : IsCompact (A '' K) :=
      hKc.image_of_continuousOn (h.wloc.cont.mono (hK.trans inter_subset_left))
    obtain ⟨C, hC⟩ := hΘ.exists_bound hAK (by rintro _ ⟨x, hx, rfl⟩; exact (hK hx).2)
    have m1 := h.wloc.memLp K (hK.trans inter_subset_left) hKc
    have m2 : AEMeasurable A (volume.restrict K) :=
      (h.wloc.cont.mono (hK.trans inter_subset_left)).aemeasurable hKc.measurableSet
    refine m1.of_le_mul (c := C) ?_ ?_
    · have hcomp := (ContinuousLinearMap.compL ℝ (Sp 3) (Tgt 3) (Tgt 3)).continuous₂
      exact hcomp.comp_aestronglyMeasurable
        (((measurable_fderiv ℝ Θ).comp_aemeasurable m2).aestronglyMeasurable.prodMk m1.1)
    · filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr; exact hC _ ⟨x, hx, rfl⟩
  · refine (hres.hasWeakGrad hr3 hU'o ((hΘ.mono hU'Ω).wloc _)).congr_ae_grad ?_
    filter_upwards [h.ae_mem_dom] with x hx hxO
    have hpos := h.pos x (hx hxO.1)
    rw [grad, dinv, hinj.leftInvOn_invFunOn hxO.1, inverse_inverse hpos.ne']

end InvData

end DetCofPos
