import DetCofPos.Weak.WeakInverse

/-!
# Chain rule for a locally Lipschitz outer map

`wloc_comp_locLip`: if `u ∈ W^{1,r}_loc(Ω)` is continuous and if the preimage of every null set is
null, then `Θ ∘ u` belongs to `W^{1,r}_loc` for every locally Lipschitz `Θ`, with the gradient
`DΘ(u) Du`. No injectivity is used. The map `Θ` is mollified, and the limit follows from dominated
convergence.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

variable {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)] {Ω : Set (Sp 3)}
  {u : Sp 3 → Tgt 3} {g : Sp 3 → Mat 3 3}

omit hr hrt in
theorem norm_moll_le (η : ContDiffBump (0 : Sp 3)) {G : Sp 3 → Mat 3 3} {C : ℝ}
    (hb : ∀ y, ‖G y‖ ≤ C) (x : Sp 3) : ‖moll η G x‖ ≤ C := by
  rw [moll_apply]
  simpa using norm_integral_le_of_norm_le_const (μ := bumpMeasure η)
    (Eventually.of_forall fun y => hb (x - y))

/-- The case of an outer map with compact support and bounded gradient. -/
theorem wloc_comp_bdd (hΩ : IsOpen Ω) (h : WLoc r Ω u g)
    (hnull : ∀ Z : Set (Sp 3), volume Z = 0 → volume (Ω ∩ u ⁻¹' Z) = 0)
    {Θ : Sp 3 → Tgt 3} {G : Sp 3 → Mat 3 3} (hc : Continuous Θ) (hcs : HasCompactSupport Θ)
    (m1 : MemLp Θ r volume) (m2 : MemLp G r volume) (hw : HasWeakGrad univ Θ G) {C : ℝ}
    (hb : ∀ y, ‖G y‖ ≤ C) :
    WLoc r Ω (fun x => Θ (u x)) fun x => (G (u x)).comp (g x) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  have huc : UniformContinuous Θ := hcs.uniformContinuous_of_continuous hc
  have key : ∀ n : ℕ, ∃ η : ContDiffBump (0 : Sp 3),
      (∀ x, ‖moll η Θ x - Θ x‖ ≤ 1 / ((n : ℝ) + 1)) ∧
      eLpNorm (G - moll η G) r volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨δ₁, d1, H1⟩ := Metric.uniformContinuous_iff.1 huc _ hn
    obtain ⟨δ₂, d2, H2⟩ := exists_moll_le m2 hn
    obtain ⟨η, hη⟩ := exists_bump (N := 3) (lt_min (half_pos d1) d2)
    refine ⟨η, fun x => norm_moll_sub_le hc (δ := δ₁ / 2) (fun x y hy => ?_) η
      (hη.trans (min_le_left _ _)) x, H2 η (hη.trans (min_le_right _ _))⟩
    rw [← dist_eq_norm]
    exact (H1 (by rw [dist_eq_norm]; simp; linarith)).le
  choose η hη1 hη2 using key
  have h6 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have h7 : Tendsto (fun n => eLpNorm (moll (η n) G - G) r volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => zero_le)
      fun n => ?_
    simp only
    rw [eLpNorm_sub_comm]
    exact hη2 n
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (zero_lt_one.trans hr.out).ne'
    (fun n => (contDiff_moll (η n) m2).continuous.aestronglyMeasurable) m2.1
    h7).exists_seq_tendsto_ae
  -- convergence almost everywhere after composition
  have hlim : ∀ᵐ x : Sp 3, x ∈ Ω →
      Tendsto (fun n => moll (η (ns n)) G (u x)) atTop (𝓝 (G (u x))) := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (hnull _ (ae_iff.1 hae))
    simp only [mem_ofPred_eq, Classical.not_imp] at hx
    exact hx
  have hlim' : ∀ᵐ x : Sp 3, x ∈ Ω →
      Tendsto (fun n => (moll (η (ns n)) G (u x)).comp (g x)) atTop
        (𝓝 ((G (u x)).comp (g x))) := by
    filter_upwards [hlim] with x hx hxΩ
    have hcc : Continuous fun A : Mat 3 3 => A.comp (g x) :=
      continuous_id.clm_comp continuous_const
    exact (hcc.tendsto (G (u x))).comp (hx hxΩ)
  have hcomp : ∀ n, WLoc r Ω (fun x => moll (η (ns n)) Θ (u x))
      fun x => (moll (η (ns n)) G (u x)).comp (g x) := by
    intro n
    have h1 := h.comp_contDiff hΩ (contDiff_moll (η (ns n)) m1)
    simpa only [fderiv_moll m1 m2 hw] using h1
  have hm : ∀ K ⊆ Ω, IsCompact K →
      MemLp (fun x => (G (u x)).comp (g x)) r (volume.restrict K) := by
    intro K hK hKc
    have hl : ∀ᵐ x ∂volume.restrict K,
        Tendsto (fun n => (moll (η (ns n)) G (u x)).comp (g x)) atTop
          (𝓝 ((G (u x)).comp (g x))) := by
      filter_upwards [ae_restrict_of_ae hlim', ae_restrict_mem hKc.measurableSet] with x hx hxK
      exact hx (hK hxK)
    refine memLp_of_le_mul (C := C) (h.memLp K hK hKc)
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n => ((hcomp n).memLp K hK hKc).1) hl)
      (Eventually.of_forall fun x => ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
  refine ⟨hc.comp_continuousOn h.cont, hm, fun ψ hψ hψc hs v => ?_⟩
  set K := tsupport ψ with hKdef
  have hK : IsCompact K := hψc.isCompact
  have fK := isFiniteMeasure_compact hK
  refine weak_identity_limit hψ hψc v (w := fun n x => moll (η (ns n)) Θ (u x))
    (G := fun n x => (moll (η (ns n)) G (u x)).comp (g x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n => (hcomp n).weak ψ hψ hψc hs v
  · exact Eventually.of_forall fun n => ((hcomp n).cont.mono hs).integrableOn_compact hK
  · exact ((hc.comp_continuousOn h.cont).mono hs).integrableOn_compact hK
  · exact Eventually.of_forall fun n => ((hcomp n).memLp K hs hK).integrable hr.out.le
  · exact (hm K hs hK).integrable hr.out.le
  · refine tendsto_L1_of_uniform hK (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    filter_upwards [hns.tendsto_atTop.eventually
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε)] with n hn x _
    rw [dist_comm, dist_eq_norm]
    exact (hη1 (ns n) (u x)).trans_lt hn
  · have hgi : Integrable g (volume.restrict K) := (h.memLp K hs hK).integrable hr.out.le
    have hdom := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict K)
      (F := fun n x => ‖(moll (η (ns n)) G (u x)).comp (g x) - (G (u x)).comp (g x)‖ₑ)
      (f := fun _ => 0) (fun x => ENNReal.ofReal (2 * C) * ‖g x‖ₑ)
      (fun n => (((hcomp n).memLp K hs hK).1.sub (hm K hs hK).1).enorm)
      (fun n => Eventually.of_forall fun x => ?_) ?_ ?_
    · simp only [lintegral_zero] at hdom
      refine hdom.congr fun n => ?_
      rw [eLpNorm_one_eq_lintegral_enorm]
    · simp only
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
      have a1 := (ContinuousLinearMap.opNorm_comp_le (moll (η (ns n)) G (u x)) (g x)).trans
        (mul_le_mul_of_nonneg_right (norm_moll_le (η (ns n)) hb (u x)) (norm_nonneg _))
      have a2 := (ContinuousLinearMap.opNorm_comp_le (G (u x)) (g x)).trans
        (mul_le_mul_of_nonneg_right (hb (u x)) (norm_nonneg _))
      linarith
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgi.2.ne
    · filter_upwards [ae_restrict_of_ae hlim', ae_restrict_mem hK.measurableSet] with x hx hxK
      have h1 := ((hx (hs hxK)).sub_const ((G (u x)).comp (g x))).enorm
      rw [sub_self] at h1
      convert h1 using 2
      exact (enorm_zero (E := Mat 3 3)).symm

/-- **Chain rule** for a locally Lipschitz outer map. -/
theorem wloc_comp_locLip (hΩ : IsOpen Ω) (h : WLoc r Ω u g)
    (hnull : ∀ Z : Set (Sp 3), volume Z = 0 → volume (Ω ∩ u ⁻¹' Z) = 0)
    {V : Set (Sp 3)} (hV : IsOpen V) {Θ : Sp 3 → Tgt 3} (hΘ : LocLip V Θ) :
    WLoc r (Ω ∩ u ⁻¹' V) (fun x => Θ (u x)) fun x => (fderiv ℝ Θ (u x)).comp (g x) := by
  refine wloc_of_locally hr.out.le fun x hx => ?_
  obtain ⟨L, hL, hxL, hLV⟩ := exists_compact_subset hV hx.2
  obtain ⟨χ, χ1, χ2, χ3, -, χ5⟩ := exists_cutoff hL hV hLV
  obtain ⟨h1, h2, h3, h4, h5⟩ := (hΘ.wloc r).cutoff hV χ1 χ2 χ3
  have hdc : Continuous (fderiv ℝ χ) := χ1.continuous_fderiv (by simp)
  obtain ⟨C₁, hC₁⟩ := χ1.continuous.bounded_above_of_compact_support χ2
  obtain ⟨C₂, hC₂⟩ := hΘ.exists_bound χ2.isCompact χ3
  obtain ⟨C₃, hC₃⟩ := hdc.bounded_above_of_compact_support (χ2.fderiv ℝ)
  obtain ⟨C₄, hC₄⟩ := χ2.isCompact.exists_bound_of_continuousOn (hΘ.continuousOn.mono χ3)
  have hb : ∀ y, ‖χ y • fderiv ℝ Θ y + (fderiv ℝ χ y).smulRight (Θ y)‖ ≤
      |C₁| * |C₂| + |C₃| * |C₄| := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul ((hC₁ y).trans (le_abs_self _)) ((hC₂ y hy).trans (le_abs_self _))
          (norm_nonneg _) (abs_nonneg _)
      · rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul ((hC₃ y).trans (le_abs_self _)) ((hC₄ y hy).trans (le_abs_self _))
          (norm_nonneg _) (abs_nonneg _)
    · have h0 : χ y • fderiv ℝ Θ y + (fderiv ℝ χ y).smulRight (Θ y) = 0 := by
        by_contra hne
        exact hy (support_cutoff_grad (u := Θ) (g := fderiv ℝ Θ) χ hne)
      rw [h0, norm_zero]
      positivity
  have hw := wloc_comp_bdd hΩ h hnull h1 h2 h3 h4 h5 hb
  have hU : IsOpen (Ω ∩ u ⁻¹' interior L) := h.cont.isOpen_inter_preimage hΩ isOpen_interior
  refine ⟨_, hU, ⟨hx.1, hxL⟩, (hw.mono inter_subset_left).congr ?_ ?_⟩
  · intro y hy
    have : χ (u y) = 1 := χ5.self_of_nhdsSet _ (interior_subset hy.2)
    simp only [this, one_smul]
  · intro y hy
    have e1 : χ (u y) = 1 := χ5.self_of_nhdsSet _ (interior_subset hy.2)
    have e2 : fderiv ℝ χ (u y) = 0 := by
      have : χ =ᶠ[𝓝 (u y)] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_interior.mem_nhds hy.2] with z hz
        exact χ5.self_of_nhdsSet _ (interior_subset hz)
      rw [this.fderiv_eq]; simp
    have e3 : χ (u y) • fderiv ℝ Θ (u y) + (fderiv ℝ χ (u y)).smulRight (Θ (u y)) =
        fderiv ℝ Θ (u y) := by
      rw [e1, e2, one_smul]
      ext v k
      simp
    simp only [e3]

end DetCofPos.ReverseFilling
