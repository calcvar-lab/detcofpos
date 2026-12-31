import DetCofPos.Analysis.WLoc

/-!
# Weak gradients are local, and locally Lipschitz maps are Sobolev maps

* `hasWeakGrad_of_locally`: being a weak gradient is a local property (partition of unity).
* `LocLip Ω u`: `u` is Lipschitz near every point of `Ω`.
* `LocLip.wloc`: a locally Lipschitz map has its pointwise gradient as weak gradient.
* `LocLip.ae_differentiableAt` (Rademacher) and `LocLip.volume_image_null`.

`lipschitzWith_hasWeakGrad` is copied from `Homogenization/AffSobolev.lean` of the first project of
`NOTICE` (Apache License 2.0), up to the namespace.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal Manifold

namespace DetCofPos

variable {N m : ℕ} {Ω : Set (Sp N)} {u : Sp N → Tgt m} {g : Sp N → Mat m N}

/-- **Being a weak gradient is a local property.** -/
theorem hasWeakGrad_of_locally (hu : ContinuousOn u Ω)
    (hg : ∀ K ⊆ Ω, IsCompact K → IntegrableOn g K)
    (h : ∀ x ∈ Ω, ∃ U, IsOpen U ∧ x ∈ U ∧ HasWeakGrad U u g) : HasWeakGrad Ω u g := by
  intro ψ hψ hc hs v
  choose! U hUo hxU hU using h
  obtain ⟨t, htK, hcover⟩ := hc.isCompact.elim_nhds_subcover U
    fun x hx => (hUo x (hs hx)).mem_nhds (hxU x (hs hx))
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Sp N)
    (isClosed_tsupport ψ) (fun i : t => U i) (fun i => hUo i (hs (htK i i.2)))
    (by simpa [iUnion_subtype] using hcover)
  -- the pieces of the test function
  set ψi : t → Sp N → ℝ := fun i y => f i y * ψ y with hψi
  have h1 : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψi i) := fun i => (f i).contMDiff.contDiff.mul hψ
  have h2 : ∀ i, tsupport (ψi i) ⊆ tsupport ψ := fun i => tsupport_mul_subset_right
  have h3 : ∀ i, tsupport (ψi i) ⊆ U i := fun i => tsupport_mul_subset_left.trans (hf i)
  have h4 : ∀ i, HasCompactSupport (ψi i) := fun i =>
    hc.of_isClosed_subset (isClosed_tsupport _) (h2 i)
  have hsum : ∀ y, ψ y = ∑ i, ψi i y := by
    intro y
    by_cases hy : y ∈ tsupport ψ
    · have := f.sum_eq_one hy
      rw [finsum_eq_sum_of_fintype] at this
      simp only [hψi, ← Finset.sum_mul, this, one_mul]
    · simp [hψi, image_eq_zero_of_notMem_tsupport hy]
  have hdsum : ∀ y, fderiv ℝ ψ y v = ∑ i, fderiv ℝ (ψi i) y v := by
    intro y
    have e : ψ = fun y => ∑ i, ψi i y := funext hsum
    rw [e, fderiv_fun_sum fun i _ => ((h1 i).differentiable (by simp)).differentiableAt]
    simp
  -- integrability
  have m1 : MemLp u 1 (volume.restrict (tsupport ψ)) :=
    memLp_of_continuousOn hc.isCompact (hu.mono hs)
  have m2 : MemLp (fun y => g y v) 1 (volume.restrict (tsupport ψ)) :=
    (memLp_one_iff_integrable.2 (hg _ hs hc.isCompact)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ (Tgt m) v)
  have i1 : ∀ i, Integrable fun y => fderiv ℝ (ψi i) y v • u y := fun i =>
    integrable_smul_of_tsupport le_rfl (contDiff_fderiv_apply (h1 i) v).continuous
      ((h4 i).of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset v))
      ((tsupport_fderiv_apply_subset v).trans (h2 i)) m1
  have i2 : ∀ i, Integrable fun y => ψi i y • g y v := fun i =>
    integrable_smul_of_tsupport le_rfl (h1 i).continuous (h4 i) (h2 i) m2
  simp_rw [hdsum, hsum, Finset.sum_smul]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hU i (hs (htK i i.2)) (ψi i) (h1 i) (h4 i) (h3 i) v

/-- A globally Lipschitz map has its pointwise gradient as weak gradient. -/
theorem lipschitzWith_hasWeakGrad {φ : Sp N → Tgt m} {K : ℝ≥0} (hK : LipschitzWith K φ)
    (U : Set (Sp N)) : HasWeakGrad U φ (fderiv ℝ φ) := by
  intro ψ hψ hcs _ v
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hψ (by simp)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφc : Continuous φ := hK.continuous
  have hF1 : Integrable (fun y => fderiv ℝ ψ y v • φ y) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).smul hφc
    · refine (hcs.fderiv (𝕜 := ℝ)).mono fun y hy => ?_
      rw [mem_support] at hy ⊢
      intro h; apply hy; rw [h]; simp
  have hF2 : Integrable (fun y => ψ y • fderiv ℝ φ y v) := by
    obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hcs
    rw [← memLp_one_iff_integrable]
    refine (hcs.smul_right (f' := fun y => fderiv ℝ φ y v)).memLp_of_bound ?_ (Cψ * (K * ‖v‖)) ?_
    · exact hψ.continuous.aestronglyMeasurable.smul
        ((measurable_fderiv_apply_const ℝ φ v).aestronglyMeasurable)
    · refine Eventually.of_forall fun y => ?_
      change ‖ψ y • fderiv ℝ φ y v‖ ≤ _
      rw [norm_smul]
      exact mul_le_mul (hCψ y) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hK) (norm_nonneg _)))
        (norm_nonneg _) ((norm_nonneg _).trans (hCψ y))
  funext k
  have e1 : (∫ y, fderiv ℝ ψ y v • φ y) k = ∫ y, fderiv ℝ ψ y v * φ y k :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm
      hF1).symm
  have e2 : (∫ y, ψ y • fderiv ℝ φ y v) k = ∫ y, ψ y * fderiv ℝ φ y v k :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).integral_comp_comm
      hF2).symm
  rw [Pi.neg_apply, e1, e2]
  have hfk : LipschitzWith K (fun y => φ y k) :=
    LipschitzWith.of_dist_le_mul fun x y => (dist_le_pi_dist (φ x) (φ y) k).trans
      (hK.dist_le_mul x y)
  have hIBP := hfk.integral_lineDeriv_mul_eq (μ := volume) hC hcs v
  have hL : (fun y => lineDeriv ℝ (fun y => φ y k) y v * ψ y) =ᵐ[volume]
      fun y => ψ y * fderiv ℝ φ y v k := by
    filter_upwards [hK.ae_differentiableAt (μ := volume)] with y hy
    have hd : HasFDerivAt (fun y => φ y k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).comp (fderiv ℝ φ y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).hasFDerivAt.comp y
        hy.hasFDerivAt
    rw [(hd.hasLineDerivAt v).lineDeriv, mul_comm]
    rfl
  have hR : (fun y => lineDeriv ℝ ψ y (-v) * φ y k) = fun y => -(fderiv ℝ ψ y v * φ y k) := by
    funext y
    rw [(hψd y).lineDeriv_eq_fderiv, map_neg, neg_mul]
  rw [integral_congr_ae hL, hR, integral_neg] at hIBP
  rw [hIBP, neg_neg]

/-- `u` is Lipschitz near every point of `Ω`. -/
def LocLip (Ω : Set (Sp N)) (u : Sp N → Tgt m) : Prop :=
  ∀ x ∈ Ω, ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K u U

theorem LocLip.continuousOn (h : LocLip Ω u) : ContinuousOn u Ω := fun x hx => by
  obtain ⟨K, U, hU, hL⟩ := h x hx
  exact (hL.continuousOn.continuousAt hU).continuousWithinAt

theorem LocLip.mono {Ω' : Set (Sp N)} (h : LocLip Ω u) (hs : Ω' ⊆ Ω) : LocLip Ω' u :=
  fun x hx => h x (hs hx)

/-- Near every point, a locally Lipschitz map coincides with a Lipschitz map. -/
theorem LocLip.exists_extension (h : LocLip Ω u) {x : Sp N} (hx : x ∈ Ω) :
    ∃ (K : ℝ≥0) (U : Set (Sp N)) (f : Sp N → Tgt m), IsOpen U ∧ x ∈ U ∧ LipschitzWith K f ∧
      EqOn f u U := by
  obtain ⟨K, U, hU, hL⟩ := h x hx
  obtain ⟨f, hf, he⟩ := hL.extend_pi
  exact ⟨K, interior U, f, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, hf,
    fun y hy => (he (interior_subset hy)).symm⟩

theorem eqOn_fderiv_of_isOpen {U : Set (Sp N)} (hU : IsOpen U) {f u : Sp N → Tgt m}
    (h : EqOn f u U) : EqOn (fderiv ℝ f) (fderiv ℝ u) U := fun _ hy =>
  (h.eventuallyEq_of_mem (hU.mem_nhds hy)).fderiv_eq

/-- The gradient of a locally Lipschitz map is bounded on the compact subsets. -/
theorem LocLip.exists_bound (h : LocLip Ω u) {K : Set (Sp N)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ, ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ C := by
  refine hK.induction_on (p := fun s => ∃ C : ℝ, ∀ x ∈ s, ‖fderiv ℝ u x‖ ≤ C) ⟨0, by simp⟩
    (fun s t hst ⟨C, hC⟩ => ⟨C, fun x hx => hC x (hst hx)⟩)
    (fun s t ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun x hx => hx.elim
      (fun h => (hC x h).trans (le_max_left _ _)) fun h => (hD x h).trans (le_max_right _ _)⟩)
    fun x hx => ?_
  obtain ⟨L, U, hU, hL⟩ := h x (hKΩ hx)
  refine ⟨interior U, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds
    (mem_interior_iff_mem_nhds.2 hU)), L, fun y hy => ?_⟩
  exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 hy) hL

/-- **A locally Lipschitz map is a Sobolev map**, with its pointwise gradient. -/
theorem LocLip.wloc (h : LocLip Ω u) (p : ℝ≥0∞) : WLoc p Ω u (fderiv ℝ u) := by
  have hm : ∀ K ⊆ Ω, IsCompact K → ∀ p : ℝ≥0∞, MemLp (fderiv ℝ u) p (volume.restrict K) := by
    intro K hK hc p
    have := isFiniteMeasure_compact hc
    obtain ⟨C, hC⟩ := h.exists_bound hc hK
    exact MemLp.of_bound (measurable_fderiv ℝ u).aestronglyMeasurable C
      ((ae_restrict_mem hc.measurableSet).mono fun x hx => hC x hx)
  refine ⟨h.continuousOn, fun K hK hc => hm K hK hc p, hasWeakGrad_of_locally h.continuousOn
    (fun K hK hc => memLp_one_iff_integrable.1 (hm K hK hc 1)) fun x hx => ?_⟩
  obtain ⟨K, U, f, hU, hxU, hf, he⟩ := h.exists_extension hx
  exact ⟨U, hU, hxU, (lipschitzWith_hasWeakGrad hf U).congr he (eqOn_fderiv_of_isOpen hU he)⟩

/-- A countable family of Lipschitz maps covering a locally Lipschitz map. -/
theorem LocLip.exists_countable (h : LocLip Ω u) : ∃ (t : Set (Sp N)) (K : Sp N → ℝ≥0)
    (U : Sp N → Set (Sp N)) (f : Sp N → Sp N → Tgt m), t.Countable ∧ Ω ⊆ ⋃ x ∈ t, U x ∧
      ∀ x ∈ t, IsOpen (U x) ∧ LipschitzWith (K x) (f x) ∧ EqOn (f x) u (U x) := by
  choose! K U f h1 h2 h3 h4 using fun x (hx : x ∈ Ω) => h.exists_extension hx
  obtain ⟨t, htΩ, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := Ω) (f := U) fun x hx => mem_nhdsWithin_of_mem_nhds ((h1 x hx).mem_nhds (h2 x hx))
  exact ⟨t, K, U, f, htc, hcov, fun x hx => ⟨h1 x (htΩ hx), h3 x (htΩ hx), h4 x (htΩ hx)⟩⟩

/-- Rademacher's theorem for locally Lipschitz maps. -/
theorem LocLip.ae_differentiableAt (hΩ : IsOpen Ω) (h : LocLip Ω u) :
    ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ u x := by
  obtain ⟨t, K, U, f, htc, hcov, ht⟩ := h.exists_countable
  have hall : ∀ᵐ y ∂(volume : Measure (Sp N)), ∀ x ∈ t, DifferentiableAt ℝ (f x) y :=
    (ae_ball_iff htc).2 fun x hx => (ht x hx).2.1.ae_differentiableAt
  filter_upwards [ae_restrict_mem hΩ.measurableSet, ae_restrict_of_ae hall] with y hy hd
  obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.1 (hcov hy)
  exact (hd x hx).congr_of_eventuallyEq
    ((ht x hx).2.2.symm.eventuallyEq_of_mem ((ht x hx).1.mem_nhds hyU))

theorem volume_image_null_of_lipschitz {f : Sp N → Sp N} {K : ℝ≥0} (hf : LipschitzWith K f)
    {Z : Set (Sp N)} (hZ : volume Z = 0) : volume (f '' Z) = 0 := by
  have h := hf.hausdorffMeasure_image_le (d := (Fintype.card (Fin N) : ℝ)) (by positivity) Z
  rw [hausdorffMeasure_pi_real, hZ, mul_zero] at h
  exact le_antisymm h zero_le

/-- A locally Lipschitz map sends null sets to null sets. -/
theorem LocLip.volume_image_null {u : Sp N → Sp N} (h : LocLip Ω u) {Z : Set (Sp N)}
    (hZΩ : Z ⊆ Ω) (hZ : volume Z = 0) : volume (u '' Z) = 0 := by
  obtain ⟨t, K, U, f, htc, hcov, ht⟩ := h.exists_countable
  refine measure_mono_null (t := ⋃ x ∈ t, f x '' (Z ∩ U x)) ?_
    ((measure_biUnion_null_iff htc).2 fun x hx => volume_image_null_of_lipschitz (ht x hx).2.1
      (measure_mono_null inter_subset_left hZ))
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.1 (hcov (hZΩ hy))
  exact mem_iUnion₂.2 ⟨x, hx, y, ⟨hy, hyU⟩, (ht x hx).2.2 hyU⟩

end DetCofPos
