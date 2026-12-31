import DetCofPos.RT.Competitor
import DetCofPos.Lsc

/-!
# Convergence of a sequence that tends weakly to the identity

Let `u_j ⇀ id` in `W^{1,p}` of the cube, with `p > 3`.

`exists_uniform`: the continuous representatives converge uniformly to the identity on `cub`. The
proof uses the strong convergence in `Lᵖ` on compact sets and Morrey's inequality.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

variable {p q : ℝ}

theorem isOpen_unitQ : IsOpen unitQ := by rw [unitQ_eq_ball]; exact isOpen_ball

theorem isBounded_unitQ : Bornology.IsBounded unitQ := by
  rw [unitQ_eq_ball]; exact isBounded_ball

/-- The constant in Morrey's inequality tends to zero with the radius. -/
theorem exists_morrey_small (hp : 3 < p) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ s > 0, s ≤ 1 / 80 ∧ 0 ≤ morreyC 3 p (2 * s) ∧ morreyC 3 p (2 * s) * A ≤ η := by
  have ha : 0 < 1 - ((3 : ℕ) : ℝ) / p := by
    have : (3 : ℝ) / p < 1 := (div_lt_one (by linarith)).2 hp
    push_cast; linarith
  have h1 : Continuous fun s : ℝ => morreyC 3 p (2 * s) * A := by
    simp only [morreyC]
    exact (continuous_const.mul ((Real.continuous_rpow_const ha.le).comp
      (continuous_const.mul continuous_id))).mul continuous_const
  have h2 := h1.tendsto 0
  rw [show morreyC 3 p (2 * 0) * A = 0 by
    rw [morreyC, mul_zero, Real.zero_rpow ha.ne', mul_zero, zero_mul]] at h2
  have h3 := (h2.eventually (gt_mem_nhds hη)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1 / 80 :=
    (gt_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨h5, h6⟩, h7⟩ := ((h3.and h4).and self_mem_nhdsWithin).exists
  have h8 : (0 : ℝ) < s := h7
  refine ⟨s, h8, h6.le, ?_, h5.le⟩
  rw [morreyC]; positivity

/-- **Uniform convergence.** The maps `w j` are the continuous representatives of the `u j`. -/
theorem exists_uniform_ae (hp : 3 < p) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ} (hu : TendsToId u)
    {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hgA : ∀ j, eLpNorm (u j).grad (ENNReal.ofReal p) (volume.restrict unitQ) ≤ A) :
    ∃ w : ℕ → Sp 3 → Sp 3, (∀ j, WLoc (ENNReal.ofReal p) cub (w j) (u j).grad) ∧
      (∀ j, ∀ᵐ x, x ∈ cub → w j x = (u j).toFun x) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ y ∈ cub, ‖w j y - y‖ ≤ ε := by
  have hp1 : 1 < p := by linarith
  have hp3 : ((3 : ℕ) : ℝ) < p := by exact_mod_cast hp
  have f1 := fact_one_lt hp1
  have f2 := fact_ne_top (p := p)
  set K : Set (Sp 3) := closedBall cQ (39 / 80) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKQ : K ⊆ unitQ := by rw [unitQ_eq_ball]; exact closedBall_subset_ball (by norm_num)
  have hKo : ball cQ (39 / 80) ⊆ K := ball_subset_closedBall
  have hr : ∀ {S : Set (Sp 3)}, S ⊆ unitQ → volume.restrict S ≤ volume.restrict unitQ := fun hS =>
    Measure.restrict_mono hS le_rfl
  choose w hw hwe using fun j => exists_continuous_ae_eq hp3 isOpen_unitQ
    (fun L hL _ => (u j).memLp.mono_measure (hr hL))
    (fun L hL _ => (u j).memLp_grad.mono_measure (hr hL)) (u j).weak hKc hKQ
  have hwe' : ∀ j, ∀ᵐ x, x ∈ K → w j x = (u j).toFun x := fun j =>
    (ae_restrict_iff' hKc.measurableSet).1 (hwe j)
  have hW : ∀ j, WLoc (ENNReal.ofReal p) (ball cQ (39 / 80)) (w j) (u j).grad := by
    intro j
    refine ⟨(hw j).continuousOn, fun L hL _ => (u j).memLp_grad.mono_measure
      (hr (hL.trans (hKo.trans hKQ))), ((u j).weak.mono (hKo.trans hKQ)).congr_ae ?_⟩
    filter_upwards [hwe' j] with x hx hxK using (hx (hKo hxK)).symm
  have hcK : cub ⊆ K := (ball_subset_ball (by norm_num)).trans hKo
  refine ⟨w, fun j => (hW j).mono (ball_subset_ball (by norm_num)),
    fun j => (hwe' j).mono fun x hx hxc => hx (hcK hxc), fun ε hε => ?_⟩
  -- the constants
  set A' : ℝ≥0∞ := A + eLpNorm (fun _ : Sp 3 => ContinuousLinearMap.id ℝ (Sp 3))
    (ENNReal.ofReal p) (volume.restrict unitQ) with hA'
  have hA't : A' ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨hA, ?_⟩
    exact ((idW (ENNReal.ofReal p)).memLp_grad).eLpNorm_ne_top
  obtain ⟨s, hs0, hs1, hs2, hs3⟩ := exists_morrey_small hp A'.toReal (half_pos hε)
  have hloc := tendsto_eLpNorm_local (φ := idW (ENNReal.ofReal p)) hp1 isOpen_unitQ hu hKc hKQ
  set κ : ℝ≥0∞ := (ENNReal.ofReal (ε / 2)) ^ p * ENNReal.ofReal ((2 * s) ^ 3) with hκ
  have hκ0 : 0 < κ := by
    refine ENNReal.mul_pos ?_ ?_
    · exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (half_pos hε)) ENNReal.ofReal_ne_top).ne'
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hloc' : Tendsto (fun j => eLpNorm (fun x => (u j).toFun x - x) (ENNReal.ofReal p)
      (volume.restrict K) ^ p) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp hloc
    rwa [ENNReal.zero_rpow_of_pos (by linarith)] at h1
  filter_upwards [hloc'.eventually (gt_mem_nhds hκ0)] with j hj x hx
  have hxs : closedBall x s ⊆ ball cQ (39 / 80) := by
    refine closedBall_subset_ball' ?_
    have := mem_ball.1 hx
    linarith
  -- a point where the difference is small
  obtain ⟨z, hz, hz2⟩ : ∃ z ∈ ball x s, ‖w j z - z‖ ≤ ε / 2 := by
    by_contra! hcon
    refine absurd hj (not_lt.2 ?_)
    rw [eLpNorm_ofReal_rpow hp1]
    calc κ = ∫⁻ _ in ball x s, (ENNReal.ofReal (ε / 2)) ^ p := by
          rw [setLIntegral_const, volume_ball_three _ hs0]
      _ ≤ ∫⁻ y in ball x s, ‖(u j).toFun y - y‖ₑ ^ p := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_ball]
          filter_upwards [hwe' j] with y hy hyb
          rw [← hy (hKo (hxs (ball_subset_closedBall hyb)))]
          refine ENNReal.rpow_le_rpow ?_ (by linarith)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hcon y hyb).le
      _ ≤ _ := lintegral_mono_set (ball_subset_closedBall.trans (hxs.trans hKo))
  have h1 := (hW j).morrey hp3 isOpen_ball hs0 hxs (ContinuousLinearMap.id ℝ (Sp 3))
    (mem_ball_self hs0) hz
  have h2 : eLpNorm (fun y => (u j).grad y - ContinuousLinearMap.id ℝ (Sp 3)) (ENNReal.ofReal p)
      (volume.restrict (ball x s)) ≤ A' := by
    have hbQ : ball x s ⊆ unitQ := ball_subset_closedBall.trans (hxs.trans (hKo.trans hKQ))
    refine (eLpNorm_mono_measure _ (hr hbQ)).trans ?_
    exact (eLpNorm_sub_le_group (u j).memLp_grad.1 (idW (ENNReal.ofReal p)).memLp_grad.1
      f1.out.le).trans (add_le_add (hgA j) le_rfl)
  have h3 : ‖(w j x - x) - (w j z - z)‖ₑ ≤ ENNReal.ofReal (morreyC 3 p (2 * s) * A'.toReal) := by
    rw [ENNReal.ofReal_mul hs2, ENNReal.ofReal_toReal hA't]
    exact h1.trans (by gcongr)
  rw [← ofReal_norm] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  calc ‖w j x - x‖ = ‖((w j x - x) - (w j z - z)) + (w j z - z)‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (h4.trans hs3) hz2
    _ = ε := by ring

/-- **Uniform convergence.** -/
theorem exists_uniform (hp : 3 < p) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ} (hu : TendsToId u)
    {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hgA : ∀ j, eLpNorm (u j).grad (ENNReal.ofReal p) (volume.restrict unitQ) ≤ A) :
    ∃ w : ℕ → Sp 3 → Sp 3, (∀ j, WLoc (ENNReal.ofReal p) cub (w j) (u j).grad) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ y ∈ cub, ‖w j y - y‖ ≤ ε := by
  obtain ⟨w, h1, _, h2⟩ := exists_uniform_ae hp hu hA hgA
  exact ⟨w, h1, h2⟩

end DetCofPos
