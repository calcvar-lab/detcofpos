import DetCofPos.Weak.WeakInverse

/-!
# Smooth approximation without continuity

`exists_ae_approx`: a map of `W^{1,r}(Ω)` is, almost everywhere on a compact subset of `Ω`, the limit
of smooth maps whose gradients converge in `L^r`. No continuous representative is assumed, unlike in
`WLoc.exists_approx`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

variable {N m : ℕ} {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)] {Ω : Set (Sp N)}
  {u : Sp N → Tgt m} {g : Sp N → Mat m N}

omit hrt in
/-- The product of a Sobolev map and a cutoff function, without continuity. -/
theorem cutoff_ae (hΩ : IsOpen Ω) (hu : MemLp u r (volume.restrict Ω))
    (hg : MemLp g r (volume.restrict Ω)) (hw : HasWeakGrad Ω u g) {χ : Sp N → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    HasCompactSupport (fun y => χ y • u y) ∧ MemLp (fun y => χ y • u y) r volume ∧
    MemLp (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) r volume ∧
    HasWeakGrad univ (fun y => χ y • u y)
      (fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y)) := by
  have hp : 1 ≤ r := hr.out.le
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hc hΩ hs
  have hsupp : tsupport (fun y => χ y • u y) ⊆ tsupport χ := tsupport_smul_subset_left χ u
  have m1 : MemLp u r (volume.restrict L) := hu.mono_measure (Measure.restrict_mono hLΩ le_rfl)
  have m2 : MemLp g r (volume.restrict L) := hg.mono_measure (Measure.restrict_mono hLΩ le_rfl)
  have hint : volume.restrict (interior L) ≤ volume.restrict L :=
    Measure.restrict_mono interior_subset le_rfl
  obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hc
  have m3 : MemLp (fun y => χ y • u y) r (volume.restrict L) :=
    m1.of_le_mul (c := C) (hχ.continuous.aestronglyMeasurable.smul m1.1)
      (Eventually.of_forall fun y => by rw [norm_smul]; gcongr; exact hC y)
  exact ⟨hc.of_isClosed_subset (isClosed_tsupport _) hsupp,
    memLp_of_support hL.measurableSet
      (((subset_tsupport _).trans hsupp).trans (hKL.trans interior_subset)) m3,
    memLp_cutoff_grad hχ hc hL (hKL.trans interior_subset) m1 m2,
    HasWeakGrad.smul_cutoff hp (m1.mono_measure hint) (m2.mono_measure hint)
      (hw.mono (interior_subset.trans hLΩ)) hχ hKL⟩

/-- **Smooth approximation with convergence almost everywhere.** -/
theorem exists_ae_approx (hΩ : IsOpen Ω) (hu : MemLp u r (volume.restrict Ω))
    (hg : MemLp g r (volume.restrict Ω)) (hw : HasWeakGrad Ω u g) {K : Set (Sp N)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) : ∃ v : ℕ → Sp N → Tgt m,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n)) ∧
      (∀ᵐ x, x ∈ K → Tendsto (fun n => v n x) atTop (𝓝 (u x))) ∧
      Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (v n) x - g x) r (volume.restrict K))
        atTop (𝓝 0) := by
  obtain ⟨χ, hχ, hχc, hχs, -, hχ1⟩ := exists_cutoff hK hΩ hKΩ
  obtain ⟨h2, h3, h4, h5⟩ := cutoff_ae hΩ hu hg hw hχ hχc hχs
  set φ : Sp N → Tgt m := fun y => χ y • u y with hφ
  set G : Sp N → Mat m N := fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y) with hG
  have hn : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose V hV1 hV2 hV3 hV4 using fun n : ℕ => exists_smooth_approx h3 h4 h5 h2 (hn n)
  have h6 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have h7 : Tendsto (fun n => eLpNorm (V n - φ) r volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => zero_le)
      fun n => ?_
    simp only
    rw [eLpNorm_sub_comm]
    exact hV3 n
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (zero_lt_one.trans hr.out).ne' (fun n => (hV1 n).continuous.aestronglyMeasurable) h3.1
    h7).exists_seq_tendsto_ae
  have hone : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := eventually_nhdsSet_iff_forall.1 hχ1
  refine ⟨fun n => V (ns n), fun n => hV1 _, ?_, ?_⟩
  · filter_upwards [hae] with x hx hxK
    have e : φ x = u x := by rw [hφ]; simp [(hone x hxK).self_of_nhds]
    rwa [e] at hx
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h6.comp hns.tendsto_atTop) (fun _ => zero_le) fun n => ?_
    have e : (fun x => fderiv ℝ (V (ns n)) x - g x) =ᵐ[volume.restrict K]
        fun x => (fderiv ℝ (V (ns n)) - G) x := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hd : fderiv ℝ χ x = 0 := by
        have : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hone x hx
        rw [this.fderiv_eq]; simp
      have hGx : G x = g x := by rw [hG]; simp [(hone x hx).self_of_nhds, hd]
      rw [Pi.sub_apply, hGx]
    simp only [Function.comp_apply]
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [eLpNorm_sub_comm]
    exact hV4 (ns n)

end DetCofPos.ReverseFilling
