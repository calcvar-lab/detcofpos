import DetCofPos.RT.Competitor

/-!
# Continuous maps with zero trace

`ZeroMap p A ζ g` says that `ζ` is continuous on the whole space, is zero outside `A`, and has the
weak gradient `g ∈ Lᵖ`, which is zero outside `A`. For `p > 3` and a bounded open set `Ω`, the maps
of this class for `A = Ω` are the elements of `W^{1,p}_0(Ω)`:

* `ZeroMap.isW1p0`: such a map belongs to `W^{1,p}_0(Ω)`;
* `exists_zeroMap`: every element of `W^{1,p}_0(Ω)` has a representative of this class.

The class is stable under sums, extension by zero, and changes of scale.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

/-- Continuous maps of `W^{1,p}` of the whole space that are zero outside `A`. -/
structure ZeroMap (p : ℝ) (A : Set (Sp 3)) (ζ : Sp 3 → Sp 3) (g : Sp 3 → Mat 3 3) : Prop where
  cont : Continuous ζ
  zero : ∀ x ∉ A, ζ x = 0
  gzero : ∀ x ∉ A, g x = 0
  memLp : MemLp g (ENNReal.ofReal p) volume
  weak : HasWeakGrad univ ζ g

namespace ZeroMap

variable {p : ℝ} {A A' Ω : Set (Sp 3)} {ζ ζ' : Sp 3 → Sp 3} {g g' : Sp 3 → Mat 3 3}

theorem wloc (h : ZeroMap p A ζ g) : WLoc (ENNReal.ofReal p) univ ζ g :=
  ⟨h.cont.continuousOn, fun _ _ _ => h.memLp.mono_measure Measure.restrict_le_self, h.weak⟩

theorem mono (h : ZeroMap p A ζ g) (hA : A ⊆ A') : ZeroMap p A' ζ g :=
  ⟨h.cont, fun x hx => h.zero x fun h' => hx (hA h'), fun x hx => h.gzero x fun h' => hx (hA h'),
    h.memLp, h.weak⟩

theorem of_wloc (hp : 3 < p) (hA : IsOpen A) (hAb : Bornology.IsBounded A) (hζ : Continuous ζ)
    (h0 : ∀ x ∉ A, ζ x = 0) (hw : WLoc (ENNReal.ofReal p) A ζ g)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict A)) : ZeroMap p A ζ (A.indicator g) :=
  ⟨hζ, h0, fun _ hx => indicator_of_notMem hx g, memLp_indicator_volume hA.measurableSet hg,
    (exists_isW1p0_of_open hp hA hAb Subset.rfl hA hAb.measure_lt_top.ne hζ h0 hw hg).1⟩

theorem add (hp : 1 < p) (h : ZeroMap p A ζ g) (h' : ZeroMap p A ζ' g') :
    ZeroMap p A (fun x => ζ x + ζ' x) fun x => g x + g' x :=
  ⟨h.cont.add h'.cont, fun x hx => by rw [h.zero x hx, h'.zero x hx, add_zero],
    fun x hx => by rw [h.gzero x hx, h'.gzero x hx, add_zero], memLp_add h.memLp h'.memLp,
    (WLoc.add (fact_one_lt hp).out.le h.wloc h'.wloc).weak⟩

theorem comp_clm (hp : 1 < p) (h : ZeroMap p A ζ g) (L : Mat 3 3) :
    ZeroMap p A (fun x => L (ζ x)) fun x => L.comp (g x) :=
  ⟨L.continuous.comp h.cont, fun x hx => by rw [h.zero x hx, map_zero],
    fun x hx => by rw [h.gzero x hx, ContinuousLinearMap.comp_zero],
    ((ContinuousLinearMap.compL ℝ (Sp 3) (Tgt 3) (Tgt 3)) L).comp_memLp' h.memLp,
    (WLoc.comp_clm (fact_one_lt hp).out.le h.wloc L).weak⟩

theorem congr_grad (h : ZeroMap p A ζ g) (hg : ∀ᵐ x, g x = g' x) (h0 : ∀ x ∉ A, g' x = 0) :
    ZeroMap p A ζ g' :=
  ⟨h.cont, h.zero, h0, h.memLp.ae_eq hg, h.weak.congr_ae_grad (hg.mono fun _ hx _ => hx)⟩

theorem empty (p : ℝ) : ZeroMap p ∅ (fun _ => 0) fun _ => 0 :=
  ⟨continuous_const, fun _ _ => rfl, fun _ _ => rfl, MemLp.zero', fun ψ _ _ _ v => by simp⟩

theorem of_contDiff {φ : Sp 3 → Sp 3} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ A) : ZeroMap p A φ (fderiv ℝ φ) :=
  ⟨hφ.continuous, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hs h),
    fun x hx => by
      by_contra hne
      exact hx (hs (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))),
    (hφ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ),
    hasWeakGrad_of_contDiff hφ _⟩

theorem hasCompactSupport (h : ZeroMap p A ζ g) (hA : Bornology.IsBounded A) :
    HasCompactSupport ζ :=
  HasCompactSupport.intro hA.isCompact_closure fun x hx => h.zero x fun h' =>
    hx (subset_closure h')

theorem exists_bound (h : ZeroMap p A ζ g) (hA : Bornology.IsBounded A) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖ζ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.cont.bounded_above_of_compact_support (h.hasCompactSupport hA)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- The map as an element of `W^{1,p}(Ω)`. -/
def toW1p (h : ZeroMap p A ζ g) (hA : Bornology.IsBounded A) (Ω : Set (Sp 3)) :
    W1p 3 3 (ENNReal.ofReal p) Ω where
  toFun := ζ
  grad := g
  memLp := (h.cont.memLp_of_hasCompactSupport (h.hasCompactSupport hA)).mono_measure
    Measure.restrict_le_self
  memLp_grad := h.memLp.mono_measure Measure.restrict_le_self
  weak := h.weak.mono (subset_univ _)

/-- **The map belongs to `W^{1,p}_0(Ω)`.** -/
theorem isW1p0 (hp : 3 < p) (h : ZeroMap p A ζ g) (hA : Bornology.IsBounded A) (hAΩ : A ⊆ Ω)
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) : IsW1p0 (h.toW1p hA Ω) := by
  have h' := h.mono hAΩ
  obtain ⟨-, Z, h1, h2, h3⟩ := exists_isW1p0_of_open hp hΩ hb Subset.rfl hΩ hb.measure_lt_top.ne
    h'.cont h'.zero (h'.wloc.mono (subset_univ _)) (h'.memLp.mono_measure Measure.restrict_le_self)
  have h4 : Ω.indicator g = g := indicator_eq_self.2 fun x hx => by
    by_contra hne; exact hx (h'.gzero x hne)
  rw [h4] at h3
  have : Z = h.toW1p hA Ω := by
    cases Z; subst h2; subst h3; rfl
  rwa [← this]

end ZeroMap

/-- The inverse of `scale x₀ s`. -/
noncomputable def unscale (x₀ : Sp 3) (s : ℝ) (z : Sp 3) : Sp 3 := cQ + s⁻¹ • (z - x₀)

theorem unscale_scale (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) (y : Sp 3) :
    unscale x₀ s (scale x₀ s y) = y := by
  rw [unscale, scale_eq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
    add_sub_cancel]

theorem scale_unscale (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) (z : Sp 3) :
    scale x₀ s (unscale x₀ s z) = z := by
  rw [unscale, scale_eq, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
    add_sub_cancel]

theorem unscale_eq (x₀ : Sp 3) (s : ℝ) (z : Sp 3) :
    unscale x₀ s z = scale (cQ + s⁻¹ • (cQ - x₀)) s⁻¹ z := by
  rw [unscale, scale_eq, add_assoc, ← smul_add]
  congr 2; abel

/-- **Change of scale.** -/
theorem ZeroMap.scaled {p : ℝ} {A : Set (Sp 3)} {ζ : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}
    (hp : 1 < p) (h : ZeroMap p A ζ g) (x₀ : Sp 3) {s : ℝ} (hs : 0 < s) :
    ZeroMap p (unscale x₀ s ⁻¹' A) (fun z => s • ζ (unscale x₀ s z))
      fun z => g (unscale x₀ s z) := by
  have hc : Continuous (unscale x₀ s) := by unfold unscale; fun_prop
  set x₁ := cQ + s⁻¹ • (cQ - x₀) with hx₁
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have e : unscale x₀ s = scale x₁ s⁻¹ := funext (unscale_eq x₀ s)
  have hm : MemLp (fun z => g (unscale x₀ s z)) (ENNReal.ofReal p) volume := by
    have h1 := (scaleH x₁ hs').measurableEmbedding.memLp_map_measure_iff (μ := volume)
      (p := ENNReal.ofReal p) (g := g)
    have h2 : Measure.map (scaleH x₁ hs') volume = ENNReal.ofReal (s⁻¹ ^ 3)⁻¹ • volume :=
      map_scale x₁ hs'
    rw [h2] at h1
    have h3 := h1.1 (h.memLp.smul_measure ENNReal.ofReal_ne_top)
    rw [e]; exact h3
  refine ⟨(h.cont.comp hc).const_smul s, fun x hx => by rw [h.zero _ hx, smul_zero],
    fun x hx => h.gzero _ hx, hm, ?_⟩
  have h1 := h.weak.comp_scale x₁ hs'
  rw [preimage_univ, ← e] at h1
  have h2 : WLoc (ENNReal.ofReal p) univ (fun y => ζ (unscale x₀ s y))
      fun y => s⁻¹ • g (unscale x₀ s y) :=
    ⟨(h.cont.comp hc).continuousOn, fun _ _ _ =>
      (hm.const_smul s⁻¹).mono_measure Measure.restrict_le_self, h1⟩
  refine (WLoc.comp_clm (fact_one_lt hp).out.le h2
    (s • ContinuousLinearMap.id ℝ (Tgt 3))).weak.congr (fun x _ => rfl) fun x _ => ?_
  ext v : 1
  change s • s⁻¹ • g (unscale x₀ s x) v = _
  rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-! ## The representative of an element of `W^{1,p}_0` -/

/-- **Every element of `W^{1,p}_0(Ω)` has a continuous representative**, zero outside `Ω`. -/
theorem exists_zeroMap {p : ℝ} (hp : 3 < p) {Ω : Set (Sp 3)} (hΩ : MeasurableSet Ω)
    {Z : W1p 3 3 (ENNReal.ofReal p) Ω} (hZ : IsW1p0 Z) :
    ∃ ζ, ZeroMap p Ω ζ (Ω.indicator Z.grad) ∧ ∀ᵐ x, x ∈ Ω → ζ x = Z.toFun x := by
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have f2 := fact_ne_top (p := p)
  obtain ⟨φ, hφ, h1, h2⟩ := hZ
  set U : Sp 3 → Sp 3 := Ω.indicator Z.toFun with hU
  set G : Sp 3 → Mat 3 3 := Ω.indicator Z.grad with hG
  have hUm : MemLp U (ENNReal.ofReal p) volume := memLp_indicator_volume hΩ Z.memLp
  have hGm : MemLp G (ENNReal.ofReal p) volume := memLp_indicator_volume hΩ Z.memLp_grad
  have hφ0 : ∀ n, ∀ x ∉ Ω, φ n x = 0 := fun n x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ((hφ n).2.2 h)
  have hφ1 : ∀ n, ∀ x ∉ Ω, fderiv ℝ (φ n) x = 0 := fun n x hx => by
    by_contra hne
    exact hx ((hφ n).2.2 (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
  have hφc : ∀ n, Continuous (φ n) := fun n => (hφ n).1.continuous
  have hφd : ∀ n, Continuous (fderiv ℝ (φ n)) := fun n => (hφ n).1.continuous_fderiv (by simp)
  have k1 : ∀ n, eLpNorm (φ n - U) (ENNReal.ofReal p) volume =
      eLpNorm (φ n - Z.toFun) (ENNReal.ofReal p) (volume.restrict Ω) := fun n => by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ]
    congr 1; funext x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, Pi.sub_apply, Pi.sub_apply, hU, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, Pi.sub_apply, hU, indicator_of_notMem hx, hφ0 n x hx, sub_zero]
  have k2 : ∀ n, eLpNorm (fderiv ℝ (φ n) - G) (ENNReal.ofReal p) volume =
      eLpNorm (fderiv ℝ (φ n) - Z.grad) (ENNReal.ofReal p) (volume.restrict Ω) := fun n => by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ]
    congr 1; funext x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, Pi.sub_apply, Pi.sub_apply, hG, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, Pi.sub_apply, hG, indicator_of_notMem hx, hφ1 n x hx, sub_zero]
  simp_rw [← k1] at h1
  simp_rw [← k2] at h2
  -- the uniform Cauchy estimate
  set C : ℝ≥0∞ := ENNReal.ofReal (morreyC 3 p 1) with hC
  set e : ℕ → ℝ≥0∞ := fun n => C * eLpNorm (fderiv ℝ (φ n) - G) (ENNReal.ofReal p) volume +
    eLpNorm (φ n - U) (ENNReal.ofReal p) volume with he
  have het : Tendsto e atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)).add h1
  have key : ∀ n m x, ‖φ n x - φ m x‖ₑ ≤ e n + e m := by
    intro n m x
    have hd : ContDiff ℝ 1 fun y => φ n y - φ m y := ((hφ n).1.sub (hφ m).1).of_le (by simp)
    have h3 := enorm_le_sobolev (N := 3) (by exact_mod_cast hp) hd x
    have e1 : fderiv ℝ (fun y => φ n y - φ m y) =
        fun y => (fderiv ℝ (φ n) y - G y) - (fderiv ℝ (φ m) y - G y) := by
      funext y
      rw [fderiv_fun_sub ((hφ n).1.differentiable (by simp) y)
        ((hφ m).1.differentiable (by simp) y)]
      abel
    have e2 : (fun y => φ n y - φ m y) = fun y => (φ n y - U y) - (φ m y - U y) := by
      funext y; abel
    have a1 : eLpNorm (fderiv ℝ fun y => φ n y - φ m y) (ENNReal.ofReal p) volume ≤
        eLpNorm (fderiv ℝ (φ n) - G) (ENNReal.ofReal p) volume +
          eLpNorm (fderiv ℝ (φ m) - G) (ENNReal.ofReal p) volume := by
      rw [e1]
      exact eLpNorm_sub_le_group ((hφd n).aestronglyMeasurable.sub hGm.1)
        ((hφd m).aestronglyMeasurable.sub hGm.1) f1.out.le
    have a2 : eLpNorm (fun y => φ n y - φ m y) (ENNReal.ofReal p) volume ≤
        eLpNorm (φ n - U) (ENNReal.ofReal p) volume +
          eLpNorm (φ m - U) (ENNReal.ofReal p) volume := by
      rw [e2]
      exact eLpNorm_sub_le_group ((hφc n).aestronglyMeasurable.sub hUm.1)
        ((hφc m).aestronglyMeasurable.sub hUm.1) f1.out.le
    calc _ ≤ _ := h3
      _ ≤ C * (eLpNorm (fderiv ℝ (φ n) - G) (ENNReal.ofReal p) volume +
          eLpNorm (fderiv ℝ (φ m) - G) (ENNReal.ofReal p) volume) +
        (eLpNorm (φ n - U) (ENNReal.ofReal p) volume +
          eLpNorm (φ m - U) (ENNReal.ofReal p) volume) := by gcongr
      _ = _ := by simp only [he]; ring
  -- the limit
  have hcau : ∀ x, CauchySeq fun n => φ n x := by
    intro x
    rw [EMetric.cauchySeq_iff']
    intro ε hε
    have h3 : ∀ᶠ n in atTop, e n < ε / 2 := het.eventually_lt_const (ENNReal.half_pos hε.ne')
    obtain ⟨N, hN⟩ := eventually_atTop.1 h3
    refine ⟨N, fun n hn => ?_⟩
    rw [edist_eq_enorm_sub]
    calc _ ≤ _ := key n N x
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hN n hn) (hN N le_rfl)
      _ = ε := ENNReal.add_halves ε
  choose ζ hζ using fun x => cauchySeq_tendsto_of_complete (hcau x)
  have hunif : ∀ n x, ‖φ n x - ζ x‖ₑ ≤ e n := by
    intro n x
    have h3 : Tendsto (fun m => ‖φ n x - φ m x‖ₑ) atTop (𝓝 ‖φ n x - ζ x‖ₑ) :=
      (continuous_enorm.tendsto _).comp (tendsto_const_nhds.sub (hζ x))
    have h4 : Tendsto (fun m => e n + e m) atTop (𝓝 (e n + 0)) := tendsto_const_nhds.add het
    rw [add_zero] at h4
    exact le_of_tendsto_of_tendsto' h3 h4 (key n · x)
  have hTU : TendstoUniformly φ ζ atTop := by
    rw [EMetric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [het.eventually_lt_const hε] with n hn x
    rw [edist_comm, edist_eq_enorm_sub]
    exact (hunif n x).trans_lt hn
  have hc : Continuous ζ := hTU.continuous (Frequently.of_forall hφc)
  have h0 : ∀ x ∉ Ω, ζ x = 0 := fun x hx =>
    tendsto_nhds_unique (hζ x) (tendsto_const_nhds.congr fun n => (hφ0 n x hx).symm)
  refine ⟨ζ, ⟨hc, h0, fun x hx => indicator_of_notMem hx _, hGm, fun ψ hψ hψc _ v => ?_⟩, ?_⟩
  · have hK : IsCompact (tsupport ψ) := hψc.isCompact
    have fK := isFiniteMeasure_compact hK
    refine weak_identity_limit hψ hψc v (w := φ) (G := fun n => fderiv ℝ (φ n))
      (Eventually.of_forall fun n => hasWeakGrad_of_contDiff (hφ n).1 univ ψ hψ hψc
        (subset_univ _) v)
      (Eventually.of_forall fun n => (hφc n).continuousOn.integrableOn_compact hK)
      (hc.continuousOn.integrableOn_compact hK)
      (Eventually.of_forall fun n => (hφd n).continuousOn.integrableOn_compact hK)
      ((hGm.mono_measure Measure.restrict_le_self).integrable f1.out.le)
      (tendsto_L1_of_uniform hK hTU.tendstoUniformlyOn) ?_
    refine tendsto_L1_of_Lr f1.out.le hK (fun n => ((hφd n).aestronglyMeasurable.sub
      hGm.1).mono_measure Measure.restrict_le_self) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
  · have h3 : TendstoInMeasure volume φ atTop U :=
      tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le f1.out.le).ne'
        (fun n => (hφc n).aestronglyMeasurable) hUm.1 h1
    obtain ⟨ns, hns, h4⟩ := h3.exists_seq_tendsto_ae
    filter_upwards [h4] with x hx hxΩ
    have h5 := tendsto_nhds_unique ((hζ x).comp hns.tendsto_atTop) hx
    rw [h5, hU, indicator_of_mem hxΩ]

end DetCofPos.Paper
