import DetCofPos.Paper.Reflect

/-!
# Gluing with the identity from the outside

`exists_reverse_one` treats one map `v` which is close to the identity. It gives a map equal to `v`
at depth at most `-2 C₀ h`, equal to the identity in the solid torus, and whose energy between these
two regions is at most `M₃ h`. The lemma `exists_local` is applied to `θ ∘ v ∘ θ`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

/-- The distance `|a - b|` in `[0, ∞]`. -/
noncomputable def gap (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) + (b - a)

theorem le_add_gap (a b : ℝ≥0∞) : a ≤ b + gap a b :=
  (le_tsub_add (a := b) (b := a)).trans (by rw [gap, add_comm]; gcongr; exact le_self_add)

theorem gap_top {b : ℝ≥0∞} (hb : b ≠ ⊤) : gap ⊤ b = ⊤ := by
  rw [gap, ENNReal.top_sub hb, top_add]

/-- The product with a smooth function. -/
theorem wloc_smul {p : ℝ} (hp : 1 < p) {Ω : Set (Sp 3)} (hΩ : IsOpen Ω) {u : Sp 3 → Sp 3}
    {g : Sp 3 → Mat 3 3} (h : WLoc (ENNReal.ofReal p) Ω u g) {χ : Sp 3 → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) : WLoc (ENNReal.ofReal p) Ω (fun y => χ y • u y)
      fun y => χ y • g y + (fderiv ℝ χ y).smulRight (u y) := by
  have f1 := fact_one_lt hp
  refine wloc_of_locally f1.out.le fun x hx => ?_
  obtain ⟨L, hL, hxL, hLΩ⟩ := exists_compact_subset hΩ hx
  obtain ⟨φ, hφ, hφc, hφs, -, hφ1⟩ := exists_cutoff hL hΩ hLΩ
  obtain ⟨h1, -, -, h4, h5⟩ := h.cutoff hΩ (hχ.mul hφ) (hφc.mul_left)
    ((tsupport_mul_subset_right (f := χ) (g := φ)).trans hφs)
  have h6 : WLoc (ENNReal.ofReal p) (interior L) _ _ :=
    ⟨h1.continuousOn, fun _ _ _ => h4.mono_measure Measure.restrict_le_self,
      h5.mono (subset_univ _)⟩
  have h7 : ∀ y ∈ interior L, φ =ᶠ[𝓝 y] fun _ => 1 := fun y hy =>
    (eventually_nhdsSet_iff_forall.1 hφ1) y (interior_subset hy)
  refine ⟨interior L, isOpen_interior, hxL, h6.congr (fun y hy => ?_) fun y hy => ?_⟩
  · simp only [(h7 y hy).self_of_nhds, mul_one]
  · have h8 : (fun z => χ z * φ z) =ᶠ[𝓝 y] χ := by
      filter_upwards [h7 y hy] with z hz
      rw [hz, mul_one]
    simp only [h8.fderiv_eq, (h7 y hy).self_of_nhds, mul_one]

theorem norm_smulRight_le (l : Sp 3 →L[ℝ] ℝ) (v : Sp 3) : ‖l.smulRight v‖ ≤ ‖l‖ * ‖v‖ :=
  (ContinuousLinearMap.norm_smulRight_apply l v).le

set_option maxHeartbeats 1000000 in
-- The construction and its verification are in one proof.
/-- **The construction for one map.** -/
theorem exists_reverse_one {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : WeakRegime p sc q) {C₀ c₀ r₀ B : ℝ} {n₀ : ℕ} (hC : 1 ≤ C₀)
    (hc : 0 < c₀) (hc' : c₀ ≤ 1 / 40) (hr : 0 < r₀) (hr' : r₀ ≤ 1 / 60) (hB : 4 ≤ B)
    (hgam : ∀ n : ℕ, n₀ ≤ n → C₀ * (1 / n) ≤ 1 / 2 ∧ ∃ γ P, Gam C₀ c₀ r₀ B (1 / n) γ P) :
    ∃ (M₃ : ℝ) (n₂ : ℕ), 1 ≤ M₃ ∧ 320 * C₀ ≤ n₂ ∧ ∀ n : ℕ, n₂ ≤ n → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ v : W1p 3 3 (ENNReal.ofReal p) unitQ, ContinuousOn v.toFun cub →
        (∀ x ∈ cub, ‖v.toFun x - x‖ ≤ ε₀) →
        ∫⁻ x in unitQ, gap (H p sc q (gradM v x)) (H p sc q 1) ≤ ENNReal.ofReal ε₀ →
        ∃ ζ g, ZeroMap p {x | -(2 * C₀ * (1 / n)) ≤ dep x} ζ g ∧
          (∀ x, dep x ≤ -(2 * C₀ * (1 / n)) → ζ x = 0) ∧
          (∀ x, 0 ≤ dep x → v.toFun x + ζ x = x) ∧
          (∀ x, 0 < dep x → v.grad x + g x = ContinuousLinearMap.id ℝ (Sp 3)) ∧
          (∀ x, ‖ζ x‖ ≤ M₃ * (1 / n)) ∧
          ∫⁻ x in {x | -(2 * C₀ * (1 / n)) < dep x ∧ dep x ≤ 0},
            1 + H p sc q (mt (v.grad x + g x)) ≤ ENNReal.ofReal (M₃ * (1 / n)) := by
  have hp : 3 < p := hpq.three_lt
  have hq : 0 < q := hpq.2.1
  have hp1 : 1 < p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have f1 := fact_one_lt hp1
  have hC0 : 0 < C₀ := by linarith
  obtain ⟨Cv, hCv⟩ := volume_collar
  obtain ⟨Λ, hΛ⟩ := exists_theta_bounds hp0 sc q
  have hΛ : ThetaBound p sc q Λ := hΛ
  have hΛ0 := hΛ.pos
  have hd1 : (0 : ℝ) < (1 : M3).det := by rw [Matrix.det_one]; exact one_pos
  set H1 := Hr p sc q 1 with hH1
  have hH10 : 0 ≤ H1 := Hr_nonneg p sc q hd1
  have hH1e : H p sc q 1 = ENNReal.ofReal H1 := H_of_pos hd1
  set T := 16 * Λ ^ 4 * (1 + H1) with hT
  obtain ⟨M₂, n₁, hM₂, -, hn₁, hloc⟩ := exists_local hpq hC hc hc' hr hr' hB hgam
    (show 0 < T by positivity)
  refine ⟨1 + Λ * M₂ + Λ ^ 3 * (Cv * (2 * C₀) + M₂), max n₁ ⌈240 * M₂⌉₊, ?_,
    hn₁.trans (Nat.cast_le.2 (le_max_left _ _)), fun n hn => ?_⟩
  · have : 0 ≤ Λ * M₂ + Λ ^ 3 * (Cv * (2 * C₀) + M₂) := by positivity
    linarith
  have hnC : 320 * C₀ ≤ n := hn₁.trans (Nat.cast_le.2 ((le_max_left _ _).trans hn))
  have hnM : 240 * M₂ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨ε, ρ, hε, hρ, hρ1, hloc⟩ := hloc n ((le_max_left _ _).trans hn)
  set h : ℝ := 1 / n with hh
  have hh0 : 0 < h := by positivity
  have hCh : 320 * (C₀ * h) ≤ 1 := by
    rw [hh, ← mul_assoc, mul_one_div, div_le_one hn0]; exact hnC
  have hMh : 240 * (M₂ * h) ≤ 1 := by
    rw [hh, ← mul_assoc, mul_one_div, div_le_one hn0]; exact hnM
  have hs0 : 0 < C₀ * h := by positivity
  have hh1 : h ≤ 1 := by nlinarith
  set ε₀ := min (min (ε / Λ) (h / 240)) (ρ ^ 3) with hε₀
  have hε0 : 0 < ε₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hε1 : Λ * ε₀ ≤ ε := by
    have : ε₀ ≤ ε / Λ := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hΛ0] at this; linarith
  have hε2 : ε₀ ≤ h / 240 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε₀ ≤ ρ ^ 3 := min_le_right _ _
  refine ⟨ε₀, hε0, fun v hvc hvn hvE => ?_⟩
  -- the neighbourhood of the boundary
  set N := nbd (40 * C₀ * h) with hN
  have hNo : IsOpen N := isOpen_nbd _
  have hN8 : ∀ x ∈ N, |dep x| ≤ 1 / 8 := fun x hx => by
    have : |dep x| < 40 * C₀ * h := hx
    linarith
  have hN1 : N ⊆ nbd 1 := fun x hx => (hN8 x hx).trans_lt (by norm_num)
  have hNc : N ⊆ closedBall cQ (9 / 20) := fun x hx => nbd_half_sub
    (show |dep x| ≤ 1 / 2 from (hN8 x hx).trans (by norm_num))
  have hNcub : N ⊆ cub := hNc.trans (closedBall_subset_ball (by norm_num))
  have hcQ : cub ⊆ unitQ := by rw [unitQ_eq_ball]; exact ball_subset_ball (by norm_num)
  have hNQ : N ⊆ unitQ := hNcub.trans hcQ
  have hNθ : MapsTo theta N N := maps_theta (by linarith)
  have hNfin : IsFiniteMeasure (volume.restrict N) := isFiniteMeasure_restrict.2
    ((measure_mono hNc).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have hvd : ∀ x ∈ N, |dep (v.toFun x)| ≤ 1 / 4 := fun x hx => by
    have h1 := hvn x (hNcub hx)
    have h2 := dep_lip (v.toFun x) x
    have h3 := abs_sub_abs_le_abs_sub (dep (v.toFun x)) (dep x)
    linarith [hN8 x hx]
  -- the determinant of `v`
  have hvm : AEMeasurable (fun x => H p sc q (gradM v x)) (volume.restrict unitQ) :=
    (measurable_H_mt p sc q).comp_aemeasurable v.memLp_grad.1.aemeasurable
  have hdet : ∀ᵐ x, x ∈ unitQ → 0 < (v.grad x).det := by
    have h1 := ae_lt_top' ((hvm.sub_const (H p sc q 1)).add (hvm.const_sub (H p sc q 1)))
      (hvE.trans_lt ENNReal.ofReal_lt_top).ne
    rw [ae_restrict_iff' isOpen_unitQ.measurableSet] at h1
    filter_upwards [h1] with x hx hxQ
    by_contra hd
    have h2 : gap (H p sc q (gradM v x)) (H p sc q 1) < ⊤ := hx hxQ
    rw [H_of_nonpos (by rw [gradM_eq_mt, det_mt]; exact hd),
      gap_top (by rw [hH1e]; exact ENNReal.ofReal_ne_top)] at h2
    exact lt_irrefl _ h2
  -- the energy of `v` on a set
  have hvS : ∀ S ⊆ unitQ, ∫⁻ x in S, 1 + H p sc q (mt (v.grad x)) ≤
      ENNReal.ofReal (1 + H1) * volume S + ENNReal.ofReal ε₀ := fun S hS => by
    calc _ ≤ ∫⁻ x in S, ENNReal.ofReal (1 + H1) + gap (H p sc q (gradM v x)) (H p sc q 1) := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.ofReal_add zero_le_one hH10, ENNReal.ofReal_one, ← hH1e, add_assoc,
            ← gradM_eq_mt]
          gcongr
          exact le_add_gap _ _
      _ = _ := by rw [lintegral_add_left measurable_const, setLIntegral_const]
      _ ≤ _ := by gcongr; exact (lintegral_mono_set hS).trans hvE
  -- the conjugate map
  have hvw : WLoc (ENNReal.ofReal p) cub v.toFun v.grad :=
    ⟨hvc, fun L hL _ => v.memLp_grad.mono_measure (Measure.restrict_mono (hL.trans hcQ) le_rfl),
      v.weak.mono hcQ⟩
  have hvN := hvw.mono hNcub
  have hw1 := ThetaBound.cj_wloc hp1 hNo hNo hN1 hNθ hvN fun x hx =>
    (hvd x hx).trans_lt (by norm_num)
  have hnear1 : ∀ x ∈ N, ‖cj v.toFun x - x‖ ≤ ε := fun x hx => by
    have h1 := hvn _ (hNcub (hNθ hx))
    have h2 := hΛ.norm_sub_le (x := theta x) (y := v.toFun (theta x)) (hN8 _ (hNθ hx))
      (by rw [norm_sub_rev]; linarith)
    rw [theta_theta (hN1 hx), norm_sub_rev, norm_sub_rev (theta x)] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left h1 hΛ0.le).trans hε1)
  let v₁ : W1p 3 3 (ENNReal.ofReal p) N :=
    { toFun := cj v.toFun
      grad := Dcj v.toFun v.grad
      memLp := by
        refine MemLp.of_bound (hw1.cont.aestronglyMeasurable hNo.measurableSet)
          (ε + (‖cQ‖ + 9 / 20)) ((ae_restrict_mem hNo.measurableSet).mono fun x hx => ?_)
        have h2 : ‖x - cQ‖ ≤ 9 / 20 := by rw [← dist_eq_norm]; exact mem_closedBall.1 (hNc hx)
        calc _ = ‖(cj v.toFun x - x) + (cQ + (x - cQ))‖ := by congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hnear1 x hx)
            ((norm_add_le _ _).trans (by gcongr)))
      memLp_grad := hΛ.cj_memLp hp1 hNo (fun x hx => (hN8 x hx).trans (by norm_num))
        (fun x hx => hvd _ (hNθ hx)) hNθ hw1
        (v.memLp_grad.mono_measure (Measure.restrict_mono hNQ le_rfl))
      weak := hw1.weak }
  set V := col (4 * C₀ * h) with hV
  obtain ⟨G, hGc, hGf, hGn, -, hGE⟩ := hloc v₁ hw1.cont (by
      rw [ae_restrict_iff' hNo.measurableSet]
      filter_upwards [ThetaBound.ae_comp hdet] with x hx hxN
      rw [gradM_eq_mt, det_mt]
      exact ThetaBound.Dcj_det (hN1 hxN) ((hvd _ (hNθ hxN)).trans_lt (by norm_num))
        (hx (hN1 hxN) (hNQ (hNθ hxN)))) hnear1 fun y hy => by
      have h1 : ∀ x ∈ ball y ρ, |dep x| ≤ 1 / 4 := fun x hx =>
        (hN8 x (hy hx)).trans (by norm_num)
      have h2 : theta '' ball y ρ ⊆ unitQ := (hNθ.mono_left hy).image_subset.trans hNQ
      have h3 : volume (theta '' ball y ρ) ≤ ENNReal.ofReal (Λ * (8 * ρ ^ 3)) := by
        refine (hΛ.volume_image_le measurableSet_ball h1).trans (le_of_eq ?_)
        rw [Real.volume_pi_ball _ hρ, ← ENNReal.ofReal_mul hΛ0.le]
        congr 2; simp only [Fintype.card_fin]; ring
      calc ∫⁻ z in ball y ρ, H p sc q (gradM v₁ z)
          ≤ ∫⁻ z in ball y ρ, 1 + H p sc q (mt (Dcj v.toFun v.grad z)) :=
            lintegral_mono fun z => by rw [gradM_eq_mt]; exact le_add_self
        _ ≤ ENNReal.ofReal (Λ ^ 3) * ∫⁻ y in theta '' ball y ρ, 1 + H p sc q (mt (v.grad y)) :=
            hΛ.cj_energy hp0 measurableSet_ball h1 fun x hx => hvd _ (hNθ (hy hx))
        _ ≤ ENNReal.ofReal (Λ ^ 3) * (ENNReal.ofReal (1 + H1) * ENNReal.ofReal (Λ * (8 * ρ ^ 3)) +
              ENNReal.ofReal (ρ ^ 3)) := by
            gcongr
            refine (hvS _ h2).trans ?_
            gcongr
        _ = ENNReal.ofReal (Λ ^ 3 * ((1 + H1) * (Λ * (8 * ρ ^ 3)) + ρ ^ 3)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h4 : Λ ^ 3 ≤ Λ ^ 4 * (1 + H1) := by
              calc Λ ^ 3 = Λ ^ 3 * 1 := (mul_one _).symm
                _ ≤ Λ ^ 3 * (Λ * (1 + H1)) := by
                    gcongr; nlinarith [hΛ.1]
                _ = _ := by ring
            have h5 : Λ ^ 3 * ρ ^ 3 ≤ Λ ^ 4 * (1 + H1) * ρ ^ 3 := by gcongr
            have h6 : 0 ≤ Λ ^ 4 * (1 + H1) * ρ ^ 3 := by positivity
            rw [hT]; nlinarith
  -- the map in the outer collar
  have hVo : IsOpen V := isOpen_col _
  have hVN : V ⊆ N := fun x hx => col_sub_nbd _
    (show x ∈ col (40 * C₀ * h) from ⟨hx.1, hx.2.trans (by linarith)⟩)
  set R := {x : Sp 3 | -(4 * C₀ * h) < dep x ∧ dep x < 0} with hR
  have hRo : IsOpen R := (isOpen_lt continuous_const continuous_dep).inter
    (isOpen_lt continuous_dep continuous_const)
  have hRN : R ⊆ N := fun x hx => by
    change |dep x| < _
    rw [abs_of_neg hx.2]; linarith [hx.1]
  have hRb : Bornology.IsBounded R := isBounded_closedBall.subset (hRN.trans hNc)
  have hRV : MapsTo theta R V := fun x hx => by
    have h1 := dep_theta (hN1 (hRN hx))
    exact ⟨by rw [h1]; linarith [hx.2], by rw [h1]; linarith [hx.1]⟩
  have hGd : ∀ x ∈ V, |dep (G.toFun x)| ≤ 1 / 4 := fun x hx => by
    have h1 := (hGn x hx).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
    have h2 := dep_lip (G.toFun x) x
    have h3 := abs_sub_abs_le_abs_sub (dep (G.toFun x)) (dep x)
    linarith [hN8 x (hVN hx)]
  set k := cj G.toFun with hk
  set Dk := Dcj G.toFun G.grad with hDk
  have hwk : WLoc (ENNReal.ofReal p) R k Dk := ThetaBound.cj_wloc hp1 hVo hRo (hRN.trans hN1) hRV
    (G.wloc hGc) fun x hx => (hGd x hx).trans_lt (by norm_num)
  have hDkm : MemLp Dk (ENNReal.ofReal p) (volume.restrict R) := hΛ.cj_memLp hp1 hRo
    (fun x hx => (hN8 x (hRN hx)).trans (by norm_num)) (fun x hx => hGd _ (hRV hx)) hRV hwk
    G.memLp_grad
  have hkn : ∀ x ∈ R, ‖k x - x‖ ≤ Λ * (M₂ * min h (-dep x)) := fun x hx => by
    have hxN := hRN hx
    have h1 := hGn _ (hRV hx)
    have h1' := h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith))
    have h2 := hΛ.norm_sub_le (x := theta x) (y := G.toFun (theta x)) (hN8 _ (hNθ hxN))
      (by rw [norm_sub_rev]; linarith)
    rw [theta_theta (hN1 hxN), norm_sub_rev, norm_sub_rev (theta x)] at h2
    rw [dep_theta (hN1 hxN)] at h1
    exact h2.trans (mul_le_mul_of_nonneg_left h1 hΛ0.le)
  have hkf : ∀ x ∈ R, dep x ≤ -(2 * C₀ * h) → k x = v.toFun x := fun x hx hx2 => by
    have hxN := hRN hx
    have h1 : G.toFun (theta x) = v₁.toFun (theta x) := hGf _ (hRV hx)
      (by rw [dep_theta (hN1 hxN)]; linarith)
    change theta (G.toFun (theta x)) = _
    rw [h1]
    change theta (theta (v.toFun (theta (theta x)))) = _
    rw [theta_theta (hN1 hxN), theta_theta ((hvd x hxN).trans_lt (by norm_num))]
  -- the cut-off function
  set K := {x : Sp 3 | -(2 * C₀ * h) ≤ dep x} with hK
  set U := {x : Sp 3 | -(4 * C₀ * h) < dep x} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_dep
  have hU9 : U ⊆ closedBall cQ (9 / 20) := fun x hx => by
    have h1 : -(4 * C₀ * h) < dep x := hx
    by_cases h2 : dep x ≤ 1 / 2
    · exact nbd_half_sub (abs_le.2 ⟨by linarith, h2⟩)
    · exact closedBall_subset_closedBall (by norm_num) (tors_sub
        (show 0 < dep x by linarith [not_le.1 h2]))
  have hUQ : U ⊆ cub := hU9.trans (closedBall_subset_ball (by norm_num))
  have hKU : K ⊆ U := fun x hx => by
    have h1 : -(2 * C₀ * h) ≤ dep x := hx
    change -(4 * C₀ * h) < dep x; linarith
  have hKc : IsCompact K := (isCompact_closedBall cQ (9 / 20)).of_isClosed_subset
    (isClosed_le continuous_const continuous_dep) (hKU.trans hU9)
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχ1⟩ := exists_cutoff hKc hUo hKU
  have hχ1' : ∀ x ∈ K, χ x = 1 ∧ fderiv ℝ χ x = 0 := fun x hx => by
    have h1 : χ =ᶠ[𝓝 x] fun _ => 1 := (eventually_nhdsSet_iff_forall.1 hχ1) x hx
    exact ⟨h1.self_of_nhds, by rw [h1.fderiv_eq]; simp⟩
  have hχ0 : ∀ x ∉ U, χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hχs h')
  obtain ⟨a, ha⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχc.fderiv ℝ)
  -- the first piece
  set w : Sp 3 → Sp 3 := R.indicator fun x => χ x • (k x - x) with hw
  set Dw : Sp 3 → Mat 3 3 := fun x => χ x • (Dk x - ContinuousLinearMap.id ℝ (Sp 3)) +
    (fderiv ℝ χ x).smulRight (k x - x) with hDw
  have hwin : ∀ x ∈ R, w x = χ x • (k x - x) := fun x hx => indicator_of_mem hx _
  have hwout : ∀ x ∉ R, w x = 0 := fun x hx => indicator_of_notMem hx _
  have hwkid := hwk.sub_id f1.out.le
  have hww : WLoc (ENNReal.ofReal p) R w Dw := (wloc_smul hp1 hRo hwkid hχ).congr
    (fun x hx => (hwin x hx).symm) fun _ _ => rfl
  have hwb : ∀ y, ‖w y‖ ≤ Λ * M₂ * max (-dep y) 0 := fun y => by
    by_cases hy : y ∈ R
    · rw [hwin y hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 y).1]
      calc _ ≤ 1 * (Λ * (M₂ * min h (-dep y))) := by
            gcongr
            · exact (hχ01 y).2
            · exact hkn y hy
        _ ≤ 1 * (Λ * (M₂ * max (-dep y) 0)) := by
            gcongr; exact (min_le_right _ _).trans (le_max_left _ _)
        _ = _ := by ring
    · rw [hwout y hy, norm_zero]; positivity
  have hwc : Continuous w := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ R
    · exact hww.cont.continuousAt (hRo.mem_nhds hx)
    by_cases hx0 : 0 ≤ dep x
    · have h2 : Tendsto (fun y => Λ * M₂ * max (-dep y) 0) (𝓝 x) (𝓝 0) := by
        have h3 : Continuous fun y => Λ * M₂ * max (-dep y) 0 :=
          continuous_const.mul (continuous_dep.neg.max continuous_const)
        have h4 := h3.tendsto x
        rwa [max_eq_right (by linarith), mul_zero] at h4
      rw [ContinuousAt, hwout x hx]
      exact squeeze_zero_norm hwb h2
    · have hxU : x ∉ U := fun h' => hx ⟨h', not_le.1 hx0⟩
      have h1 : w =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => hxU (hχs h')]
          with y hy
        by_cases hyR : y ∈ R
        · rw [hwin y hyR, image_eq_zero_of_notMem_tsupport hy, zero_smul]
        · exact hwout y hyR
      exact continuousAt_const.congr h1.symm
  have hRfin : IsFiniteMeasure (volume.restrict R) :=
    isFiniteMeasure_restrict.2 hRb.measure_lt_top.ne
  have hDwm : MemLp Dw (ENNReal.ofReal p) (volume.restrict R) := by
    have m0 : MemLp (fun _ : Sp 3 => ContinuousLinearMap.id ℝ (Sp 3)) (ENNReal.ofReal p)
      (volume.restrict R) := memLp_const _
    have m1 := memLp_sub' hDkm m0
    have m2 : MemLp (fun _ : Sp 3 => a * (Λ * (M₂ * h))) (ENNReal.ofReal p)
      (volume.restrict R) := memLp_const _
    have m3 := m1.norm.add m2
    refine m3.mono (hww.aesm f1.out.le hRo)
      ((ae_restrict_mem hRo.measurableSet).mono fun x hx => ?_)
    have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha x)
    have h1 := (hkn x hx).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (min_le_left _ _) (by linarith : (0 : ℝ) ≤ M₂)) hΛ0.le)
    have h2 : ‖Dw x‖ ≤ ‖Dk x - ContinuousLinearMap.id ℝ (Sp 3)‖ + a * (Λ * (M₂ * h)) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 x).2
      · exact (norm_smulRight_le _ _).trans (mul_le_mul (ha x) h1 (norm_nonneg _) ha0)
    refine h2.trans (le_abs_self _)
  have Z1 := ZeroMap.of_wloc hp hRo hRb hwc hwout hww hDwm
  -- the second piece
  have hidv : WLoc (ENNReal.ofReal p) cub (fun x => x - v.toFun x)
      fun x => ContinuousLinearMap.id ℝ (Sp 3) - v.grad x := by
    have h1 := (WLoc.comp_clm f1.out.le (hvw.sub_id f1.out.le)
      (-ContinuousLinearMap.id ℝ (Tgt 3)))
    refine h1.congr (fun x _ => ?_) fun x _ => ?_
    · change -(v.toFun x - x) = _; abel
    · ext y : 1
      change -(v.grad x y - y) = y - v.grad x y
      abel
  obtain ⟨b1, -, -, b4, b5⟩ := hidv.cutoff isOpen_ball hχ hχc (hχs.trans hUQ)
  set Dz : Sp 3 → Mat 3 3 := fun x => χ x • (ContinuousLinearMap.id ℝ (Sp 3) - v.grad x) +
    (fderiv ℝ χ x).smulRight (x - v.toFun x) with hDz
  have Z2 : ZeroMap p U (fun x => χ x • (x - v.toFun x)) Dz :=
    ⟨b1, fun x hx => by rw [hχ0 x hx, zero_smul], fun x hx => by
      by_contra hne
      exact hx (hχs (support_cutoff_grad (u := fun x => x - v.toFun x)
        (g := fun x => ContinuousLinearMap.id ℝ (Sp 3) - v.grad x) χ hne)), b4, b5⟩
  have Z := (Z1.mono fun x hx => hx.1).add hp1 Z2
  set ζ : Sp 3 → Sp 3 := fun x => w x + χ x • (x - v.toFun x) with hζ
  -- the values
  have hζ0 : ∀ x ∉ K, ζ x = 0 := fun x hx => by
    have hx1 : dep x < -(2 * C₀ * h) := not_le.1 hx
    by_cases hxU : x ∈ U
    · have hxR : x ∈ R := ⟨hxU, by linarith⟩
      simp only [hζ]
      rw [hwin x hxR, hkf x hxR hx1.le, ← smul_add]
      simp
    · exact Z.zero x hxU
  have hζin : ∀ x, 0 ≤ dep x → ζ x = x - v.toFun x := fun x hx => by
    have hxK : x ∈ K := by change -(2 * C₀ * h) ≤ dep x; linarith
    simp only [hζ]
    rw [hwout x fun h' => absurd h'.2 (not_lt.2 hx), (hχ1' x hxK).1, zero_add, one_smul]
  have hζmid : ∀ x ∈ K, dep x < 0 → ζ x = k x - v.toFun x := fun x hxK hx0 => by
    simp only [hζ]
    rw [hwin x ⟨hKU hxK, hx0⟩, (hχ1' x hxK).1, one_smul, one_smul]
    abel
  -- the gradient
  set g₀ : Sp 3 → Mat 3 3 := fun x => R.indicator Dw x + Dz x with hg₀
  have hg0 : ∀ᵐ x, x ∉ K → g₀ x = 0 := by
    have hKo : IsOpen Kᶜ := hKc.isClosed.isOpen_compl
    have h1 := WLoc.ae_eq_grad hp hKo (Z.wloc.mono (subset_univ _))
      ((ZeroMap.empty p).wloc.mono (subset_univ Kᶜ)) fun x hx => hζ0 x hx
    exact h1
  have hgae : ∀ᵐ x, g₀ x = K.indicator g₀ x := by
    filter_upwards [hg0] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK, hx hxK]
  have hgin : ∀ x, 0 < dep x → v.grad x + K.indicator g₀ x = ContinuousLinearMap.id ℝ (Sp 3) :=
    fun x hx => by
      have hxK : x ∈ K := by change -(2 * C₀ * h) ≤ dep x; linarith
      rw [indicator_of_mem hxK]
      simp only [hg₀, hDz]
      rw [indicator_of_notMem (fun h' => absurd h'.2 (not_lt.2 hx.le)), (hχ1' x hxK).1,
        (hχ1' x hxK).2, one_smul, zero_add]
      ext y : 1
      simp
  have hgmid : ∀ x ∈ K, dep x < 0 → v.grad x + K.indicator g₀ x = Dk x := fun x hxK hx0 => by
    rw [indicator_of_mem hxK]
    simp only [hg₀, hDz]
    rw [indicator_of_mem (show x ∈ R from ⟨hKU hxK, hx0⟩), hDw]
    simp only [(hχ1' x hxK).1, (hχ1' x hxK).2, one_smul]
    ext y : 1
    simp
  have hM0 : 0 ≤ Λ ^ 3 * (Cv * (2 * C₀) + M₂) := by positivity
  refine ⟨ζ, K.indicator g₀, ⟨Z.cont, hζ0, fun x hx => indicator_of_notMem hx _,
    Z.memLp.ae_eq hgae, Z.weak.congr_ae_grad (hgae.mono fun _ hx _ => hx)⟩,
    fun x hx => ?_, fun x hx => by rw [hζin x hx, add_sub_cancel], hgin, fun x => ?_, ?_⟩
  · by_cases hxK : x ∈ K
    · have hx0 : dep x < 0 := by linarith
      rw [hζmid x hxK hx0, hkf x ⟨hKU hxK, hx0⟩ hx, sub_self]
    · exact hζ0 x hxK
  · have hle : (1 + Λ * M₂) * h ≤ (1 + Λ * M₂ + Λ ^ 3 * (Cv * (2 * C₀) + M₂)) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh0.le
    have hΛM : 0 ≤ Λ * M₂ * h := by positivity
    refine le_trans ?_ hle
    by_cases hxK : x ∈ K
    · have hxc : x ∈ cub := closedBall_subset_ball (by norm_num) (hU9 (hKU hxK))
      have h1 := hvn x hxc
      by_cases hx0 : 0 ≤ dep x
      · rw [hζin x hx0, norm_sub_rev]; linarith
      · have hx0 := not_le.1 hx0
        have h2 := (hkn x ⟨hKU hxK, hx0⟩).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith : (0 : ℝ) ≤ M₂)) hΛ0.le)
        rw [hζmid x hxK hx0]
        calc ‖k x - v.toFun x‖ = ‖(k x - x) - (v.toFun x - x)‖ := by congr 1; abel
          _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h2 h1)
          _ ≤ _ := by linarith
    · rw [hζ0 x hxK, norm_zero]; positivity
  · set R₂ := {x : Sp 3 | -(2 * C₀ * h) < dep x ∧ dep x < 0} with hR₂
    have hR₂m : MeasurableSet R₂ := ((isOpen_lt continuous_const continuous_dep).inter
      (isOpen_lt continuous_dep continuous_const)).measurableSet
    have hR₂R : R₂ ⊆ R := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have hsub : {x : Sp 3 | -(2 * C₀ * h) < dep x ∧ dep x ≤ 0} ⊆ R₂ ∪ {x | dep x = 0} :=
      fun x hx => by
        rcases hx.2.lt_or_eq with h1 | h1
        · exact Or.inl ⟨hx.1, h1⟩
        · exact Or.inr h1
    have him : theta '' R₂ ⊆ col (2 * C₀ * h) := by
      rintro _ ⟨x, hx, rfl⟩
      have h1 := dep_theta (hN1 (hRN (hR₂R hx)))
      exact ⟨by rw [h1]; linarith [hx.2], by rw [h1]; linarith [hx.1]⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
    rw [setLIntegral_measure_zero _ _ volume_dep_zero, add_zero,
      setLIntegral_congr_fun hR₂m fun x hx => by rw [hgmid x hx.1.le hx.2]]
    calc _ ≤ ENNReal.ofReal (Λ ^ 3) * ∫⁻ y in theta '' R₂, 1 + H p sc q (mt (G.grad y)) :=
          hΛ.cj_energy hp0 hR₂m (fun x hx => (hN8 x (hRN (hR₂R hx))).trans (by norm_num))
            fun x hx => hGd _ (hRV (hR₂R hx))
      _ ≤ ENNReal.ofReal (Λ ^ 3) * ∫⁻ y in col (2 * C₀ * h), 1 + H p sc q (gradM G y) := by
          simp_rw [gradM_eq_mt]
          gcongr
      _ ≤ ENNReal.ofReal (Λ ^ 3) * (Cv * ENNReal.ofReal (2 * C₀ * h) +
            ENNReal.ofReal (M₂ * h)) := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
          gcongr
          exact volume_col_le hCv (by positivity) (by linarith)
      _ = ENNReal.ofReal (Λ ^ 3 * (Cv * (2 * C₀ * h) + M₂ * h)) := by
          rw [ENNReal.ofReal_mul (p := Λ ^ 3) (by positivity), ENNReal.ofReal_add (by positivity)
            (by positivity), ENNReal.ofReal_mul (p := (Cv : ℝ)) (by positivity),
            ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ (1 + Λ * M₂) * h := by positivity
          nlinarith

/-! ## The statement for sequences -/

/-- The properties of the glued map `v + ζ` in `lem:reverse`, with `L = C₀` and `h = 1 / n`. -/
structure Glued (p : ℝ) (sc : CofExp) (q C₀ M₃ h : ℝ) (v : W1p 3 3 (ENNReal.ofReal p) unitQ) (ζ : Sp 3 → Sp 3)
    (g : Sp 3 → Mat 3 3) : Prop where
  map : ZeroMap p {x | -(2 * C₀ * h) ≤ dep x} ζ g
  outside : ∀ x, dep x ≤ -(2 * C₀ * h) → ζ x = 0
  inside : ∀ᵐ x, 0 ≤ dep x → v.toFun x + ζ x = x
  grad_inside : ∀ x, 0 < dep x → v.grad x + g x = ContinuousLinearMap.id ℝ (Sp 3)
  bound : ∀ x, ‖ζ x‖ ≤ M₃ * h
  energy : ∫⁻ x in {x | -(2 * C₀ * h) < dep x ∧ dep x ≤ 0},
    1 + H p sc q (mt (v.grad x + g x)) ≤ ENNReal.ofReal (M₃ * h)

/-- A map close to the identity in `W^{1,p}` has a continuous representative which is uniformly
close to the identity on `cub`. -/
theorem exists_close {p : ℝ} (hp : 3 < p) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ v : W1p 3 3 (ENNReal.ofReal p) unitQ,
      eLpNorm (fun y => v.toFun y - y) (ENNReal.ofReal p) (volume.restrict unitQ) ≤
        ENNReal.ofReal δ →
      eLpNorm (fun y => v.grad y - ContinuousLinearMap.id ℝ (Sp 3)) (ENNReal.ofReal p)
        (volume.restrict unitQ) ≤ ENNReal.ofReal δ →
      ∃ w : Sp 3 → Sp 3, ContinuousOn w cub ∧ (∀ᵐ x, x ∈ cub → w x = v.toFun x) ∧
        ∀ y ∈ cub, ‖w y - y‖ ≤ ε := by
  have hp1 : 1 < p := by linarith
  by_contra! hcon
  choose v h1 h2 h3 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  set I := idW (ENNReal.ofReal p)
  set B : ℝ≥0∞ := 1 + eLpNorm I.grad (ENNReal.ofReal p) (volume.restrict unitQ) with hB
  have hBt : B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, I.memLp_grad.2.ne⟩
  have hb : ∀ j, eLpNorm (v j).grad (ENNReal.ofReal p) (volume.restrict unitQ) ≤ B := fun j => by
    have e : (v j).grad = (fun y => (v j).grad y - ContinuousLinearMap.id ℝ (Sp 3)) + I.grad := by
      funext y; exact (sub_add_cancel _ _).symm
    rw [e]
    refine (eLpNorm_add_le ((v j).memLp_grad.1.sub I.memLp_grad.1) I.memLp_grad.1
      (fact_one_lt hp1).out.le).trans ?_
    rw [hB]
    gcongr
    refine (h2 j).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have ht : TendsToId v := tendsToId_of_tendsto hp1
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) h1) hBt hb
  obtain ⟨w, hw, hwe, hwu⟩ := exists_uniform_ae hp ht hBt hb
  obtain ⟨j, hj⟩ := (hwu ε hε).exists
  obtain ⟨y, hy, hy2⟩ := h3 j (w j) (hw j).cont (hwe j)
  exact absurd (hj y hy) (not_le.2 hy2)

/-- The construction for a map close to the identity in `W^{1,p}`. The constants `C₀`, `c₀`, `r₀`,
`B`, `n₀` are the constants of `lem:gam`. -/
theorem exists_reverse_near_of {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : WeakRegime p sc q) {C₀ c₀ r₀ B : ℝ} {n₀ : ℕ} (h1 : 1 ≤ C₀)
    (h2 : 0 < c₀) (h3 : c₀ ≤ 1 / 40) (h4 : 0 < r₀) (h5 : r₀ ≤ 1 / 60) (h6 : 4 ≤ B)
    (hgam : ∀ n : ℕ, n₀ ≤ n → C₀ * (1 / n) ≤ 1 / 2 ∧ ∃ γ P, Gam C₀ c₀ r₀ B (1 / n) γ P) :
    ∃ (M₃ : ℝ) (n₂ : ℕ), 1 ≤ M₃ ∧ 320 * C₀ ≤ n₂ ∧ ∀ n : ℕ, n₂ ≤ n → ∃ δ : ℝ, 0 < δ ∧
      ∀ v : W1p 3 3 (ENNReal.ofReal p) unitQ,
        eLpNorm (fun y => v.toFun y - y) (ENNReal.ofReal p) (volume.restrict unitQ) ≤
          ENNReal.ofReal δ →
        eLpNorm (fun y => v.grad y - ContinuousLinearMap.id ℝ (Sp 3)) (ENNReal.ofReal p)
          (volume.restrict unitQ) ≤ ENNReal.ofReal δ →
        ∫⁻ x in unitQ, gap (H p sc q (gradM v x)) (H p sc q 1) ≤ ENNReal.ofReal δ →
        ∃ ζ g, Glued p sc q C₀ M₃ (1 / n) v ζ g ∧
          (ContinuousOn v.toFun unitQ → ∀ x, 0 ≤ dep x → v.toFun x + ζ x = x) := by
  obtain ⟨M₃, n₂, hM, hn₂, key⟩ := exists_reverse_one hpq h1 h2 h3 h4 h5 h6 hgam
  refine ⟨M₃, n₂, hM, hn₂, fun n hn => ?_⟩
  obtain ⟨ε₀, hε₀, key⟩ := key n hn
  obtain ⟨δ, hδ, hcl⟩ := exists_close hpq.three_lt hε₀
  refine ⟨min δ ε₀, lt_min hδ hε₀, fun v e1 e2 e3 => ?_⟩
  have m1 := ENNReal.ofReal_le_ofReal (min_le_left δ ε₀)
  obtain ⟨w, hwc, hwe, hwn⟩ := hcl v (e1.trans m1) (e2.trans m1)
  classical
  set w' : Sp 3 → Sp 3 := cub.piecewise w v.toFun with hw'
  have hwin : ∀ x ∈ cub, w' x = w x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hae : ∀ᵐ x, v.toFun x = w' x := by
    filter_upwards [hwe] with x hx
    by_cases hxc : x ∈ cub
    · rw [hwin x hxc, hx hxc]
    · rw [hw', piecewise_eq_of_notMem _ _ _ hxc]
  let v' : W1p 3 3 (ENNReal.ofReal p) unitQ :=
    { toFun := w'
      grad := v.grad
      memLp := v.memLp.ae_eq (ae_restrict_of_ae hae)
      memLp_grad := v.memLp_grad
      weak := v.weak.congr_ae (hae.mono fun x hx _ => hx) }
  obtain ⟨ζ, g, k1, k0, k2, k3, k4, k5⟩ := key v' (hwc.congr hwin)
    (fun x hx => by change ‖w' x - x‖ ≤ ε₀; rw [hwin x hx]; exact hwn x hx)
    (e3.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  refine ⟨ζ, g, ⟨k1, k0, ?_, k3, k4, k5⟩, fun hvc x h0 => ?_⟩
  · filter_upwards [hae] with x hx h0
    rw [hx]; exact k2 x h0
  · have hcQ : cub ⊆ unitQ := by rw [unitQ_eq_ball]; exact ball_subset_ball (by norm_num)
    have he : EqOn w v.toFun cub := Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' measurableSet_ball).2 hwe) isOpen_ball hwc (hvc.mono hcQ)
    have hxc : x ∈ cub := by
      refine closedBall_subset_ball (by norm_num) (?_ : x ∈ closedBall cQ (9 / 20))
      by_cases h : dep x ≤ 1 / 2
      · exact nbd_half_sub (abs_le.2 ⟨by linarith, h⟩)
      · exact closedBall_subset_closedBall (by norm_num) (tors_sub
          (show 0 < dep x by linarith [not_le.1 h]))
    have h7 : w' x + ζ x = x := k2 x h0
    rwa [hwin x hxc, he hxc] at h7

/-- The same statement with constants given by `lem:gam`. -/
theorem exists_reverse_near {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : WeakRegime p sc q) :
    ∃ (C₀ M₃ : ℝ) (n₂ : ℕ), 1 ≤ C₀ ∧ 1 ≤ M₃ ∧ 320 * C₀ ≤ n₂ ∧ ∀ n : ℕ, n₂ ≤ n → ∃ δ : ℝ, 0 < δ ∧
      ∀ v : W1p 3 3 (ENNReal.ofReal p) unitQ,
        eLpNorm (fun y => v.toFun y - y) (ENNReal.ofReal p) (volume.restrict unitQ) ≤
          ENNReal.ofReal δ →
        eLpNorm (fun y => v.grad y - ContinuousLinearMap.id ℝ (Sp 3)) (ENNReal.ofReal p)
          (volume.restrict unitQ) ≤ ENNReal.ofReal δ →
        ∫⁻ x in unitQ, gap (H p sc q (gradM v x)) (H p sc q 1) ≤ ENNReal.ofReal δ →
        ∃ ζ g, Glued p sc q C₀ M₃ (1 / n) v ζ g := by
  obtain ⟨C₀, c₀, r₀, B, n₀, h1, h2, h3, h4, h5, h6, -, hgam⟩ := exists_gam
  obtain ⟨M₃, n₂, hM, hn₂, key⟩ := exists_reverse_near_of hpq h1 h2 h3 h4 h5 h6 hgam
  refine ⟨C₀, M₃, n₂, h1, hM, hn₂, fun n hn => ?_⟩
  obtain ⟨δ, hδ, key⟩ := key n hn
  refine ⟨δ, hδ, fun v e1 e2 e3 => ?_⟩
  obtain ⟨ζ, g, hG, -⟩ := key v e1 e2 e3
  exact ⟨ζ, g, hG⟩

/-- The set where the glued map differs from the original map is contained in `Q`. -/
theorem outer_sub {C₀ : ℝ} {n₂ n : ℕ} (h1 : 1 ≤ C₀) (h3 : 320 * C₀ ≤ n₂) (hn : n₂ ≤ n) :
    {x : Sp 3 | -(2 * C₀ * (1 / (n : ℝ))) ≤ dep x} ⊆ unitQ := by
  have hnC : 320 * C₀ ≤ n := h3.trans (Nat.cast_le.2 hn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 320 * (C₀ * (1 / (n : ℝ))) ≤ 1 := by
    rw [← mul_assoc, mul_one_div, div_le_one hn0]; exact hnC
  intro x hx
  have hx : -(2 * C₀ * (1 / (n : ℝ))) ≤ dep x := hx
  rw [unitQ_eq_ball]
  refine closedBall_subset_ball (by norm_num) (?_ : x ∈ closedBall cQ (9 / 20))
  by_cases h2 : dep x ≤ 1 / 2
  · exact nbd_half_sub (abs_le.2 ⟨by linarith, h2⟩)
  · exact closedBall_subset_closedBall (by norm_num) (tors_sub
      (show 0 < dep x by linarith [not_le.1 h2]))

/-- **`lem:reverse`.** The constants `C₀`, `c₀`, `r₀`, `B`, `n₀` are the constants `L`, `α`, `λ`,
`β`, `n₀` of `lem:gam`, and `h = 1 / n`. The map `g_j` of the article is `v_j + ζ`. It is equal to
the identity at every point of the closed solid torus if `v_j` is the continuous representative. -/
theorem exists_reverse {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : WeakRegime p sc q) {C₀ c₀ r₀ B : ℝ} {n₀ : ℕ} (hC : 1 ≤ C₀)
    (hc : 0 < c₀) (hc' : c₀ ≤ 1 / 40) (hr : 0 < r₀) (hr' : r₀ ≤ 1 / 60) (hB : 4 ≤ B)
    (hgam : ∀ n : ℕ, n₀ ≤ n → C₀ * (1 / n) ≤ 1 / 2 ∧ ∃ γ P, Gam C₀ c₀ r₀ B (1 / n) γ P) :
    ∃ (M₃ : ℝ) (n₂ : ℕ), 1 ≤ M₃ ∧ 320 * C₀ ≤ n₂ ∧
      ∀ v : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ,
        Tendsto (fun j => eLpNorm (fun y => (v j).toFun y - y) (ENNReal.ofReal p)
          (volume.restrict unitQ)) atTop (𝓝 0) →
        Tendsto (fun j => eLpNorm (fun y => (v j).grad y - ContinuousLinearMap.id ℝ (Sp 3))
          (ENNReal.ofReal p) (volume.restrict unitQ)) atTop (𝓝 0) →
        Tendsto (fun j => ∫⁻ x in unitQ, gap (H p sc q (gradM (v j) x)) (H p sc q 1)) atTop (𝓝 0) →
        ∀ n : ℕ, n₂ ≤ n → ∃ j₀, ∀ j ≥ j₀, ∃ ζ g, Glued p sc q C₀ M₃ (1 / n) (v j) ζ g ∧
          (ContinuousOn (v j).toFun unitQ → ∀ x, 0 ≤ dep x → (v j).toFun x + ζ x = x) ∧
          ∃ Z : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 Z ∧ Z.toFun = ζ ∧ Z.grad = g := by
  obtain ⟨M₃, n₂, h2, h3, key⟩ := exists_reverse_near_of hpq hC hc hc' hr hr' hB hgam
  refine ⟨M₃, n₂, h2, h3, fun v e1 e2 e3 n hn => ?_⟩
  obtain ⟨δ, hδ, key⟩ := key n hn
  have hδ' : 0 < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (((e1.eventually_le_const hδ').and
    (e2.eventually_le_const hδ')).and (e3.eventually_le_const hδ'))
  refine ⟨j₀, fun j hj => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hj₀ j hj
  obtain ⟨ζ, g, hG, hin⟩ := key (v j) a1 a2 a3
  have hsub := outer_sub hC h3 hn
  exact ⟨ζ, g, hG, hin, _, hG.map.isW1p0 hpq.three_lt (isBounded_unitQ.subset hsub) hsub
      isOpen_unitQ
    isBounded_unitQ, rfl, rfl⟩

end DetCofPos.Paper
