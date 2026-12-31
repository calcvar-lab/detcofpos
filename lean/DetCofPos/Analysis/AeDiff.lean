import DetCofPos.Analysis.WLoc
import DetCofPos.External.Morrey
import DetCofPos.Poincare

/-!
# Consequences of Morrey's inequality

Let `p > N`.

* `WLoc.morrey`: Morrey's inequality on a cube, with an affine correction.
* `WLoc.ae_hasFDerivAt`: a continuous map with a weak gradient in `Lᵖ_loc` is differentiable almost
  everywhere, and its derivative is the weak gradient.
* `exists_continuous_ae_eq`: a map of `Lᵖ_loc` with a weak gradient in `Lᵖ_loc` coincides almost
  everywhere, on every compact subset, with a continuous map.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

variable {N m : ℕ} [NeZero N] {p : ℝ}

omit [NeZero N] in
theorem cube_eq_ball {ρ : ℝ} (hρ : 0 < ρ) (x : Sp N) : cube (2 * ρ) x = ball x ρ := by
  ext y
  rw [mem_ball, dist_pi_lt_iff hρ]
  simp only [cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo, Real.dist_eq, abs_lt]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem one_le_natCast_of_neZero : (1 : ℝ) ≤ N := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)

/-- The constant of Morrey's inequality on a cube of side `s`. -/
noncomputable def morreyC (N : ℕ) (p s : ℝ) : ℝ := 2 / (1 - N / p) * s ^ (1 - (N : ℝ) / p)

omit [NeZero N] in
/-- The norm of a sum of two matrix-valued functions, as a separate lemma: Lean does not find the
instances of `eLpNorm_add_le` in reasonable time for `Mat m N`. -/
theorem eLpNorm_sub_sub_le {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {q : ℝ≥0∞} (hq : 1 ≤ q) {a b : X → E} (ha : AEStronglyMeasurable a μ)
    (hb : AEStronglyMeasurable b μ) (c : E) :
    eLpNorm (fun x => a x - c) q μ ≤ eLpNorm (fun x => a x - b x) q μ
      + eLpNorm (fun x => b x - c) q μ := by
  have e : (fun x => a x - c) = (fun x => a x - b x) + fun x => b x - c := by
    funext x; simp
  rw [e]
  exact eLpNorm_add_le (ha.sub hb) (hb.sub aestronglyMeasurable_const) hq

/-- **Morrey's inequality on a cube.** -/
theorem WLoc.morrey (hNp : (N : ℝ) < p) {Ω : Set (Sp N)} (hΩ : IsOpen Ω) {φ : Sp N → Tgt m}
    {g : Sp N → Mat m N} (h : WLoc (ENNReal.ofReal p) Ω φ g) {c : Sp N} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : closedBall c ρ ⊆ Ω) (ξ : Mat m N) {y z : Sp N} (hy : y ∈ ball c ρ) (hz : z ∈ ball c ρ) :
    ‖(φ y - ξ y) - (φ z - ξ z)‖ₑ ≤ ENNReal.ofReal (morreyC N p (2 * ρ)) *
      eLpNorm (fun w => g w - ξ) (ENNReal.ofReal p) (volume.restrict (ball c ρ)) := by
  have hN1 := one_le_natCast_of_neZero (N := N)
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have f2 := fact_ne_top (p := p)
  have hK : IsCompact (closedBall c ρ) := isCompact_closedBall c ρ
  obtain ⟨v, v1, -, v3, v4⟩ := h.exists_approx hΩ hK hB
  set μ := volume.restrict (ball c ρ) with hμ
  have hle : μ ≤ volume.restrict (closedBall c ρ) := Measure.restrict_mono ball_subset_closedBall
    le_rfl
  have hgm : AEStronglyMeasurable g μ := (h.memLp _ hB hK).1.mono_measure hle
  have hdv : ∀ n, Continuous (fderiv ℝ (v n)) := fun n => (v1 n).continuous_fderiv (by simp)
  set B : ℝ≥0∞ := eLpNorm (fun w => g w - ξ) (ENNReal.ofReal p) μ
  set C : ℝ≥0∞ := ENNReal.ofReal (morreyC N p (2 * ρ))
  -- Morrey for the approximations
  have h1 : ∀ n, ‖(v n y - ξ y) - (v n z - ξ z)‖ₑ ≤
      C * (eLpNorm (fun x => fderiv ℝ (v n) x - g x) (ENNReal.ofReal p)
        (volume.restrict (closedBall c ρ)) + B) := by
    intro n
    have hf : ContDiff ℝ 1 fun x => v n x - ξ x :=
      ((v1 n).of_le (by exact_mod_cast le_top)).sub ξ.contDiff
    have hd : fderiv ℝ (fun x => v n x - ξ x) = fun x => fderiv ℝ (v n) x - ξ := by
      funext x
      rw [fderiv_fun_sub ((v1 n).differentiable (by simp) x) ξ.differentiableAt, ξ.fderiv]
    have h2 := morrey_C1_cube hp1.le hNp hf (show 0 < 2 * ρ by positivity) (c := c)
      (y := y) (z := z) (by rwa [cube_eq_ball hρ]) (by rwa [cube_eq_ball hρ])
    rw [hd, cube_eq_ball hρ] at h2
    refine h2.trans (mul_le_mul_right ?_ _)
    refine (eLpNorm_sub_sub_le f1.out.le (hdv n).aestronglyMeasurable hgm ξ).trans ?_
    gcongr
  have h3 : Tendsto (fun n => C * (eLpNorm (fun x => fderiv ℝ (v n) x - g x) (ENNReal.ofReal p)
      (volume.restrict (closedBall c ρ)) + B)) atTop (𝓝 (C * B)) := by
    have := ENNReal.Tendsto.const_mul (a := C) (v4.add (tendsto_const_nhds (x := B)))
      (Or.inr ENNReal.ofReal_ne_top)
    rwa [zero_add] at this
  have h4 : Tendsto (fun n => ‖(v n y - ξ y) - (v n z - ξ z)‖ₑ) atTop
      (𝓝 ‖(φ y - ξ y) - (φ z - ξ z)‖ₑ) :=
    (((v3.tendsto_at (ball_subset_closedBall hy)).sub_const _).sub
      ((v3.tendsto_at (ball_subset_closedBall hz)).sub_const _)).enorm
  exact le_of_tendsto_of_tendsto' h4 h3 h1

/-- **Differentiability almost everywhere**, for `p > N`. -/
theorem WLoc.ae_hasFDerivAt (hNp : (N : ℝ) < p) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {φ : Sp N → Tgt m} {g : Sp N → Mat m N} (h : WLoc (ENNReal.ofReal p) Ω φ g) :
    ∀ᵐ x ∂volume.restrict Ω, HasFDerivAt φ (g x) x := by
  have hN1 := one_le_natCast_of_neZero (N := N)
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have f2 := fact_ne_top (p := p)
  refine ae_restrict_of_locally hΩ fun K hK hKΩ => ?_
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  have hvL : volume (interior L) ≠ ⊤ :=
    ((measure_mono interior_subset).trans_lt hL.measure_lt_top).ne
  have hgL : MemLp g (ENNReal.ofReal p) (volume.restrict (interior L)) :=
    (h.memLp L hLΩ hL).mono_measure (Measure.restrict_mono interior_subset le_rfl)
  have hleb := ae_restrict_of_ae_restrict_of_subset hKL
    (ae_lebesgue_point isOpen_interior hvL hgL)
  filter_upwards [hleb, ae_restrict_mem hK.measurableSet] with x hx hxK
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  -- choice of the precision at the Lebesgue point
  have hNp1 : 0 < 1 - (N : ℝ) / p := by
    rw [sub_pos, div_lt_one (by linarith)]; exact hNp
  set A : ℝ := 2 / (1 - (N : ℝ) / p) with hA
  have hA0 : 0 < A := by positivity
  set ε : ℝ≥0 := (c / (4 * A)).toNNReal with hε
  have hε0 : 0 < ε := Real.toNNReal_pos.2 (by positivity)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hΩ x (hKΩ hxK)
  have hev := (hx ε hε0).and (nhdsWithin_le_nhds (eventually_lt_nhds hR))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, H⟩ := hev
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ / 2, by positivity, fun y hy => ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp
  have hd0 : 0 < dist y x := dist_pos.2 hyx
  set ρ : ℝ := 2 * dist y x with hρdef
  have hρ : 0 < ρ := by positivity
  obtain ⟨H1, H2⟩ := H (y := ρ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hρ]; linarith) hρ
  have hB : closedBall x ρ ⊆ Ω := (closedBall_subset_ball H2).trans hball
  have h1 := h.morrey hNp hΩ hρ hB (g x) (y := y) (z := x)
    (by rw [mem_ball, hρdef]; linarith) (mem_ball_self hρ)
  have h2 : eLpNorm (fun w => g w - g x) (ENNReal.ofReal p) (volume.restrict (ball x ρ))
      ≤ ENNReal.ofReal (ε * (2 * ρ) ^ ((N : ℝ) / p)) := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)).trans
      (H1.trans (le_of_eq ?_))
    rw [Real.volume_pi_closedBall _ hρ.le, ENNReal.toReal_ofReal (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.ofReal_mul (by simp),
      ENNReal.ofReal_coe_nnreal, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul
      (by positivity), mul_one_div]
  have h3 := h1.trans (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_mul (by rw [morreyC]; positivity), ← ofReal_norm] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by rw [morreyC]; positivity)).1 h3
  have e1 : φ y - φ x - g x (y - x) = (φ y - g x y) - (φ x - g x x) := by
    rw [map_sub]; abel
  have e2 : morreyC N p (2 * ρ) * (ε * (2 * ρ) ^ ((N : ℝ) / p)) = A * ε * (2 * ρ) := by
    have h5 : (2 * ρ) ^ (1 - (N : ℝ) / p) * (2 * ρ) ^ ((N : ℝ) / p) = 2 * ρ := by
      rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    calc _ = A * ε * ((2 * ρ) ^ (1 - (N : ℝ) / p) * (2 * ρ) ^ ((N : ℝ) / p)) := by
          rw [morreyC]; ring
      _ = _ := by rw [h5]
  rw [e1, ← dist_eq_norm y x]
  refine h4.trans (le_of_eq ?_)
  rw [e2, hε, Real.coe_toNNReal _ (by positivity), hρdef]
  field_simp
  ring

/-! ### Continuous representatives -/

/-- Sobolev's inequality for `C¹` maps, `p > N`. -/
theorem enorm_le_sobolev (hNp : (N : ℝ) < p) {f : Sp N → Tgt m} (hf : ContDiff ℝ 1 f) (x : Sp N) :
    ‖f x‖ₑ ≤ ENNReal.ofReal (morreyC N p 1) * eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume
      + eLpNorm f (ENNReal.ofReal p) volume := by
  have hN1 := one_le_natCast_of_neZero (N := N)
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have hx : x ∈ cube 1 x := by
    simp only [cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo]
    intro i; constructor <;> linarith
  have hv : volume (cube 1 x) = 1 := by rw [volume_cube]; simp
  set μ := volume.restrict (cube 1 x) with hμ
  have hprob : IsProbabilityMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ, hv]⟩
  set C : ℝ≥0∞ := ENNReal.ofReal (morreyC N p 1)
  set A : ℝ≥0∞ := eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) volume
  have hc : Continuous f := hf.continuous
  have h1 : ∀ z ∈ cube 1 x, ‖f x‖ₑ ≤ C * A + ‖f z‖ₑ := by
    intro z hz
    calc ‖f x‖ₑ = ‖(f x - f z) + f z‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖f x - f z‖ₑ + ‖f z‖ₑ := enorm_add_le _ _
      _ ≤ C * A + ‖f z‖ₑ := by
          gcongr
          refine (morrey_C1_cube hp1.le hNp hf one_pos hx hz).trans ?_
          exact mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _
  calc ‖f x‖ₑ = ∫⁻ _, ‖f x‖ₑ ∂μ := by simp
    _ ≤ ∫⁻ z, (C * A + ‖f z‖ₑ) ∂μ :=
        setLIntegral_mono' (isOpen_cube 1 x).measurableSet h1
    _ = C * A + ∫⁻ z, ‖f z‖ₑ ∂μ := by rw [lintegral_add_left measurable_const]; simp
    _ ≤ C * A + eLpNorm f (ENNReal.ofReal p) volume := by
        gcongr
        rw [← eLpNorm_one_eq_lintegral_enorm]
        exact (eLpNorm_le_eLpNorm_of_exponent_le f1.out.le hc.aestronglyMeasurable).trans
          (eLpNorm_mono_measure _ Measure.restrict_le_self)

omit [NeZero N] in
/-- The norm of a difference of two approximations. -/
theorem eLpNorm_sub_le_of_approx {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞} (hq : 1 ≤ q)
    {μ : Measure (Sp N)} {f a b : Sp N → E} (hf : AEStronglyMeasurable f μ)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) {ε η : ℝ≥0∞}
    (h1 : eLpNorm (f - a) q μ ≤ ε) (h2 : eLpNorm (f - b) q μ ≤ η) :
    eLpNorm (fun x => a x - b x) q μ ≤ ε + η := by
  have e : (fun x => a x - b x) = (f - b) - (f - a) := by
    funext x; simp only [Pi.sub_apply]; abel
  rw [e, add_comm ε]
  exact (eLpNorm_sub_le (hf.sub hb) (hf.sub ha) hq).trans (add_le_add h2 h1)

/-- **Continuous representative.** -/
theorem exists_continuous_ae_eq (hNp : (N : ℝ) < p) {Ω : Set (Sp N)} (hΩ : IsOpen Ω)
    {v : Sp N → Tgt m} {g : Sp N → Mat m N}
    (hv : ∀ K ⊆ Ω, IsCompact K → MemLp v (ENNReal.ofReal p) (volume.restrict K))
    (hg : ∀ K ⊆ Ω, IsCompact K → MemLp g (ENNReal.ofReal p) (volume.restrict K))
    (hw : HasWeakGrad Ω v g) {K : Set (Sp N)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ w : Sp N → Tgt m, Continuous w ∧ ∀ᵐ x ∂volume.restrict K, w x = v x := by
  have hN1 := one_le_natCast_of_neZero (N := N)
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have f2 := fact_ne_top (p := p)
  -- cut-off
  obtain ⟨χ, hχ, hχc, hχs, -, hχ1⟩ := exists_cutoff hK hΩ hKΩ
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hχc hΩ hχs
  have m1 := hv L hLΩ hL
  have m2 := hg L hLΩ hL
  have hint : volume.restrict (interior L) ≤ volume.restrict L :=
    Measure.restrict_mono interior_subset le_rfl
  have hsupp : tsupport (fun y => χ y • v y) ⊆ tsupport χ := tsupport_smul_subset_left χ v
  have hφc : HasCompactSupport (fun y => χ y • v y) :=
    hχc.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hφ : MemLp (fun y => χ y • v y) (ENNReal.ofReal p) volume := by
    obtain ⟨C, hC⟩ := hχ.continuous.bounded_above_of_compact_support hχc
    refine memLp_of_support hL.measurableSet ((subset_tsupport _).trans
      (hsupp.trans (hKL.trans interior_subset))) ?_
    exact m1.of_le_mul (c := C) (hχ.continuous.aestronglyMeasurable.smul m1.1)
      (Eventually.of_forall fun y => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))
  have hG := memLp_cutoff_grad hχ hχc hL (hKL.trans interior_subset) m1 m2
  have hwG := HasWeakGrad.smul_cutoff f1.out.le (m1.mono_measure hint) (m2.mono_measure hint)
    (hw.mono (interior_subset.trans hLΩ)) hχ hKL
  set φ : Sp N → Tgt m := fun y => χ y • v y with hφdef
  set G : Sp N → Mat m N := fun y => χ y • g y + (fderiv ℝ χ y).smulRight (v y)
  -- smooth approximations
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose ψ h1 _ h3 h4 using fun n : ℕ => exists_smooth_approx hφ hG hwG hφc (hpos n)
  have h1' : ∀ n, ContDiff ℝ 1 (ψ n) := fun n => (h1 n).of_le (by exact_mod_cast le_top)
  have hdψ : ∀ n, Continuous (fderiv ℝ (ψ n)) := fun n => (h1 n).continuous_fderiv (by simp)
  set M : ℝ := max (morreyC N p 1) 0 + 1 with hM
  have hM0 : 0 < M := by positivity
  have hdiff : ∀ n k x, ‖ψ n x - ψ k x‖ ≤ M * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by
    intro n k x
    have hf : ContDiff ℝ 1 fun x => ψ n x - ψ k x := (h1' n).sub (h1' k)
    have hd : fderiv ℝ (fun x => ψ n x - ψ k x) = fun x => fderiv ℝ (ψ n) x - fderiv ℝ (ψ k) x := by
      funext y
      exact fderiv_fun_sub ((h1 n).differentiable (by simp) y) ((h1 k).differentiable (by simp) y)
    have s1 := enorm_le_sobolev hNp hf x
    rw [hd] at s1
    have b1 := eLpNorm_sub_le_of_approx f1.out.le hG.1 (hdψ n).aestronglyMeasurable
      (hdψ k).aestronglyMeasurable (h4 n) (h4 k)
    have b2 := eLpNorm_sub_le_of_approx f1.out.le hφ.1 (h1 n).continuous.aestronglyMeasurable
      (h1 k).continuous.aestronglyMeasurable (h3 n) (h3 k)
    rw [← ENNReal.ofReal_add (hpos n).le (hpos k).le] at b1 b2
    have s2 : ‖ψ n x - ψ k x‖ₑ ≤ ENNReal.ofReal
        (M * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1))) := by
      refine s1.trans ((add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ 0)) b1)
        b2).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_mul (le_max_right _ _), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      congr 1; rw [hM]; ring
    rw [← ofReal_norm] at s2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 s2
  -- uniform convergence
  have hcau : UniformCauchySeqOn ψ atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * M) by positivity)
    refine ⟨n₀, fun n hn k hk x _ => ?_⟩
    have mono : ∀ j : ℕ, n₀ ≤ j → 1 / ((j : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 1) := fun j hj =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
    rw [dist_eq_norm]
    calc ‖ψ n x - ψ k x‖ ≤ M * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := hdiff n k x
      _ ≤ M * (1 / ((n₀ : ℝ) + 1) + 1 / ((n₀ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mono n hn) (mono k hk)) hM0.le
      _ < M * (ε / (2 * M) + ε / (2 * M)) := by gcongr
      _ = ε := by field_simp; ring
  choose w hw' using fun x => cauchySeq_tendsto_of_complete (hcau.cauchySeq (mem_univ x))
  have hunif : TendstoUniformlyOn ψ w atTop univ :=
    hcau.tendstoUniformlyOn_of_tendsto fun x _ => hw' x
  have hwc : Continuous w := (tendstoUniformlyOn_univ.1 hunif).continuous
    (Frequently.of_forall fun n => (h1 n).continuous)
  refine ⟨w, hwc, ?_⟩
  -- almost everywhere limit
  have hlim : Tendsto (fun n => eLpNorm (ψ n - φ) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
    have h6 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => zero_le)
      fun n => ?_
    rw [eLpNorm_sub_comm]; exact h3 n
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans f1.out).ne'
    (fun n => (h1 n).continuous.aestronglyMeasurable) hφ.1 hlim).exists_seq_tendsto_ae
  filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hae] with x hxK hx
  have e1 : w x = φ x := tendsto_nhds_unique ((hw' x).comp hns.tendsto_atTop) hx
  rw [e1, hφdef]
  simp [hχ1.self_of_nhdsSet x hxK]

end DetCofPos
