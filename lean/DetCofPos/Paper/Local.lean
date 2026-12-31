import DetCofPos.Final
import DetCofPos.Paper.Trace

/-!
# Gluing near the boundary of the torus

`exists_local` is the lemma `lem:local` of the article. The map `v` is given only in the
neighbourhood `nbd (40 C₀ h)` of the boundary of the solid torus. It is glued with the fillings near
the boundary. The result is a map of the collar `col (4 C₀ h)`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

/-- The set `𝒩_s` of the points where the depth is less than `s` in absolute value. -/
def nbd (s : ℝ) : Set (Sp 3) := {x | |dep x| < s}

theorem isOpen_nbd (s : ℝ) : IsOpen (nbd s) := isOpen_lt continuous_dep.abs continuous_const

theorem col_sub_nbd (s : ℝ) : col s ⊆ nbd s := fun x hx => by
  change |dep x| < s; rw [abs_of_pos hx.1]; exact hx.2

theorem volume_col_le {Cv : ℝ≥0} (hCv : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 →
    volume {x : Sp 3 | 0 ≤ dep x ∧ dep x < s} ≤ Cv * ENNReal.ofReal s) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1 / 2) : volume (col s) ≤ Cv * ENNReal.ofReal s :=
  (measure_mono fun x (hx : x ∈ col s) =>
    (⟨hx.1.le, hx.2⟩ : 0 ≤ dep x ∧ dep x < s)).trans (hCv s h0 h1)

theorem kV_pos (p : ℝ) (sc : CofExp) (q : ℝ) {C₀ : ℝ} (hC : 1 ≤ C₀) : 0 < kV p sc q C₀ := by
  have h0 : (0 : ℝ) ≤ (27 * (4 * C₀ ^ 2)) ^ p := Real.rpow_nonneg (by positivity) _
  have h1 : (0 : ℝ) < (1 / 48) ^ (-q) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : (0 : ℝ) ≤ ((27 * (4 * C₀ ^ 2)) ^ 2) ^ (sc : ℝ) := Real.rpow_nonneg (by positivity) _
  have h2 : 0 < kH p sc q C₀ := by rw [kH]; linarith
  rw [kV, kT]; positivity

/-- The map `v` near the boundary, and the identity elsewhere. -/
theorem udata_of_local {p : ℝ} {sc : CofExp} {q s s₁ ρ ε T : ℝ} (hsρ : s + 60 * ρ ≤ s₁) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    {v : W1p 3 3 (ENNReal.ofReal p) (nbd s₁)} (hc : ContinuousOn v.toFun (nbd s₁))
    (hd : ∀ᵐ x ∂volume.restrict (nbd s₁), 0 < (gradM v x).det)
    (hn : ∀ x ∈ nbd s₁, ‖v.toFun x - x‖ ≤ ε)
    (hE : ∀ y, ball y ρ ⊆ nbd s₁ →
      ∫⁻ z in ball y ρ, H p sc q (gradM v z) ≤ ENNReal.ofReal (T * ρ ^ 3)) (hT : 0 ≤ T) :
    ∃ u g, UDataOn s p sc q ε ρ (ENNReal.ofReal T + 8 * H p sc q 1) u g ∧
      ∀ x ∈ nbd s, u x = v.toFun x ∧ g x = v.grad x := by
  classical
  have hss : nbd s ⊆ nbd s₁ := fun x hx => lt_of_lt_of_le (show |dep x| < s from hx) (by linarith)
  set u : Sp 3 → Sp 3 := fun x => if x ∈ nbd s then v.toFun x else x with hu
  set g : Sp 3 → Mat 3 3 := fun x =>
    if x ∈ nbd s then v.grad x else ContinuousLinearMap.id ℝ (Sp 3) with hg
  have hu1 : ∀ x ∈ nbd s, u x = v.toFun x := fun x hx => if_pos hx
  have hg1 : ∀ x ∈ nbd s, g x = v.grad x := fun x hx => if_pos hx
  have hu2 : ∀ x ∉ nbd s, u x = x := fun x hx => if_neg hx
  have hg2 : ∀ x ∉ nbd s, g x = ContinuousLinearMap.id ℝ (Sp 3) := fun x hx => if_neg hx
  have hvol : ∀ y : Sp 3, volume (ball y ρ) = 8 * ENNReal.ofReal (ρ ^ 3) := fun y => by
    rw [Real.volume_pi_ball _ hρ, show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; simp only [Fintype.card_fin]; ring
  refine ⟨u, g, ⟨?_, fun y _ => ?_, ?_, fun y _ => ?_⟩, fun x hx => ⟨hu1 x hx, hg1 x hx⟩⟩
  · exact ((v.wloc hc).mono (inter_subset_right.trans hss)).congr
      (fun x hx => (hu1 x hx.2).symm) fun x hx => (hg1 x hx.2).symm
  · by_cases h : y ∈ nbd s
    · rw [hu1 y h]; exact hn y (hss h)
    · rw [hu2 y h, sub_self, norm_zero]; exact hε
  · rw [ae_restrict_iff' (isOpen_nbd _).measurableSet] at hd
    filter_upwards [hd] with y hy _
    by_cases h : y ∈ nbd s
    · have h1 := hy (hss h)
      rw [gradM_eq_mt, det_mt] at h1
      rwa [hg1 y h]
    · rw [hg2 y h]; exact lt_of_lt_of_eq one_pos LinearMap.det_id.symm
  · have hH : ∀ z, H p sc q (mt (g z)) ≤ (nbd s).indicator (fun z => H p sc q (gradM v z)) z +
        H p sc q 1 := fun z => by
      by_cases h : z ∈ nbd s
      · rw [hg1 z h, indicator_of_mem h, gradM_eq_mt]; exact le_self_add
      · rw [hg2 z h, indicator_of_notMem h, zero_add]
        exact le_of_eq (congrArg _ LinearMap.toMatrix'_id)
    have h1 : ∫⁻ z in ball y ρ, (nbd s).indicator (fun z => H p sc q (gradM v z)) z ≤
        ENNReal.ofReal (T * ρ ^ 3) := by
      by_cases hne : (ball y ρ ∩ nbd s).Nonempty
      · obtain ⟨z₀, hz₀, hz₀s⟩ := hne
        refine (lintegral_mono fun z => indicator_le_self _ _ z).trans (hE y fun z hz => ?_)
        have h2 := dep_lip z z₀
        have h3 : ‖z - z₀‖ ≤ 2 * ρ := by
          rw [← dist_eq_norm]
          have := dist_triangle_right z z₀ y
          linarith [mem_ball.1 hz, mem_ball.1 hz₀]
        have h4 : |dep z₀| < s := hz₀s
        change |dep z| < s₁
        have h5 := abs_sub_abs_le_abs_sub (dep z) (dep z₀)
        linarith
      · rw [setLIntegral_congr_fun measurableSet_ball (g := fun _ => 0) fun z hz =>
          indicator_of_notMem (fun h => hne ⟨z, hz, h⟩) _]
        simp
    calc _ ≤ ∫⁻ z in ball y ρ, (nbd s).indicator (fun z => H p sc q (gradM v z)) z + H p sc q 1 :=
          lintegral_mono fun z => hH z
      _ = (∫⁻ z in ball y ρ, (nbd s).indicator (fun z => H p sc q (gradM v z)) z) +
            H p sc q 1 * volume (ball y ρ) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ ≤ ENNReal.ofReal (T * ρ ^ 3) + H p sc q 1 * (8 * ENNReal.ofReal (ρ ^ 3)) := by
          rw [hvol]; gcongr
      _ = _ := by rw [ENNReal.ofReal_mul hT]; ring

/-- **`lem:local`.** The constants `C₀`, `c₀`, `r₀`, `B`, `n₀` are the constants `L`, `α`, `λ`, `β`,
`n₀` of `lem:gam`. The scale is `h = 1 / n`. -/
theorem exists_local {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : WeakRegime p sc q) {C₀ c₀ r₀ B : ℝ} {n₀ : ℕ} (hC : 1 ≤ C₀)
    (hc : 0 < c₀) (hc' : c₀ ≤ 1 / 40) (hr : 0 < r₀) (hr' : r₀ ≤ 1 / 60) (hB : 4 ≤ B)
    (hgam : ∀ n : ℕ, n₀ ≤ n → C₀ * (1 / n) ≤ 1 / 2 ∧ ∃ γ P, Gam C₀ c₀ r₀ B (1 / n) γ P)
    {T : ℝ} (hT : 0 < T) :
    ∃ (M₂ : ℝ) (n₁ : ℕ), 1 ≤ M₂ ∧ n₀ ≤ n₁ ∧ 320 * C₀ ≤ n₁ ∧ ∀ n : ℕ, n₁ ≤ n →
      ∃ ε ρ : ℝ, 0 < ε ∧ 0 < ρ ∧ ρ ≤ C₀ * (1 / n) / 20 ∧
        ∀ v : W1p 3 3 (ENNReal.ofReal p) (nbd (40 * C₀ * (1 / n))),
          ContinuousOn v.toFun (nbd (40 * C₀ * (1 / n))) →
          (∀ᵐ x ∂volume.restrict (nbd (40 * C₀ * (1 / n))), 0 < (gradM v x).det) →
          (∀ x ∈ nbd (40 * C₀ * (1 / n)), ‖v.toFun x - x‖ ≤ ε) →
          (∀ y, ball y ρ ⊆ nbd (40 * C₀ * (1 / n)) →
            ∫⁻ z in ball y ρ, H p sc q (gradM v z) ≤ ENNReal.ofReal (T * ρ ^ 3)) →
          ∃ G : W1p 3 3 (ENNReal.ofReal p) (col (4 * C₀ * (1 / n))),
            ContinuousOn G.toFun (col (4 * C₀ * (1 / n))) ∧
            (∀ x ∈ col (4 * C₀ * (1 / n)), 2 * C₀ * (1 / n) ≤ dep x → G.toFun x = v.toFun x) ∧
            (∀ x ∈ col (4 * C₀ * (1 / n)), ‖G.toFun x - x‖ ≤ M₂ * min (1 / (n : ℝ)) (dep x)) ∧
            (∀ᵐ x ∂volume.restrict (col (4 * C₀ * (1 / n))), 0 < (gradM G x).det) ∧
            ∫⁻ x in col (2 * C₀ * (1 / n)), H p sc q (gradM G x) ≤ ENNReal.ofReal (M₂ * (1 / n)) := by
  have hp : 3 < p := hpq.three_lt
  have hq : 0 < q := hpq.2.1
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have hC0 : 0 < C₀ := by linarith
  obtain ⟨Cv, hCv⟩ := volume_collar
  -- the constants
  have hH1 : H p sc q 1 < ⊤ := by
    rw [H_of_pos (by rw [Matrix.det_one]; exact one_pos)]; exact ENNReal.ofReal_lt_top
  set T' : ℝ≥0∞ := ENNReal.ofReal T + 8 * H p sc q 1 with hT'
  have hTt : T' < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top (by simp) hH1⟩
  have hT0 : 0 < T' := (ENNReal.ofReal_pos.2 hT).trans_le le_self_add
  have hk := kV_pos p sc q hC
  have hΦ : PhiN p sc q 1 (ENNReal.ofReal (kV p sc q C₀) * T') (1 / 1000) < ⊤ := by
    have h1 : ENNReal.ofReal (kV p sc q C₀) * T' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTt.ne
    have h2 : 0 < (ENNReal.ofReal (kV p sc q C₀) * T').toNNReal :=
      ENNReal.toNNReal_pos (mul_ne_zero (ENNReal.ofReal_pos.2 hk).ne' hT0.ne') h1
    have h3 := corollary_iSup hpq h2
    rw [ENNReal.coe_toNNReal h1] at h3
    exact lt_of_le_of_lt (biSup_mono fun _ hh => hh.1) h3
  set E := PhiN p sc q 1 (ENNReal.ofReal (kV p sc q C₀) * T') (1 / 1000) + 1 with hE
  have hEt : E < ⊤ := ENNReal.add_lt_top.2 ⟨hΦ, ENNReal.one_lt_top⟩
  obtain ⟨M, hM⟩ := fill_bound hp sc q hEt.ne
  set K : ℝ≥0∞ := (E + 64 * (ENNReal.ofReal (kT p sc q C₀) * T')) * (Cv * ENNReal.ofReal (3 * C₀))
    with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_lt_top.2 ⟨hEt, ENNReal.mul_lt_top (by simp)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTt)⟩).ne
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
  refine ⟨1 + (|M| + 1) + K.toReal, max (max n₀ 1) ⌈320 * C₀⌉₊, ?_,
    (le_max_left _ _).trans (le_max_left _ _), (Nat.le_ceil _).trans
      (Nat.cast_le.2 (le_max_right _ _)), fun n hn => ?_⟩
  · linarith [abs_nonneg M, (ENNReal.toReal_nonneg : 0 ≤ K.toReal)]
  obtain ⟨-, γ, P, hγ⟩ := hgam n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn1 : 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn2 : 320 * C₀ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hn))
  set h : ℝ := 1 / n with hh
  have hh0 : 0 < h := by positivity
  have hCh : 320 * (C₀ * h) ≤ 1 := by
    rw [hh, ← mul_assoc, mul_one_div, div_le_one hn0]; exact hn2
  have hCh0 : 0 < C₀ * h := by positivity
  have Sr : RTSet C₀ c₀ r₀ B h γ P := ⟨hγ, hC, hc, hc', hr, hr', hB, hh0, by linarith⟩
  -- the scales
  set t := min c₀ r₀ with ht
  have ht0 : 0 < t := lt_min hc hr
  have htc : t ≤ c₀ := min_le_left _ _
  have htr : t ≤ r₀ := min_le_right _ _
  set ρ := 2 * C₀ * t * h with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ C₀ * h / 20 := by
    have h1 : ρ = 2 * t * (C₀ * h) := by rw [hρ]; ring
    have h2 : t ≤ 1 / 40 := htc.trans hc'
    rw [h1]
    calc 2 * t * (C₀ * h) ≤ 2 * (1 / 40) * (C₀ * h) := by gcongr
      _ = _ := by ring
  set ε := min (c₀ * h / (16 * C₀)) (1 / 1000 * (r₀ * h) / (7 * C₀)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : 16 * C₀ * ε ≤ c₀ * h := by
    have : ε ≤ c₀ * h / (16 * C₀) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hε2 : 7 * C₀ * ε ≤ 1 / 1000 * (r₀ * h) := by
    have : ε ≤ 1 / 1000 * (r₀ * h) / (7 * C₀) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨ε, ρ, hε0, hρ0, hρ1, fun v hvc hvd hvn hvE => ?_⟩
  obtain ⟨u, g, hu, hug⟩ := udata_of_local (s := 36 * C₀ * h) (by linarith) hρ0 hε0.le hvc hvd hvn
    hvE hT.le
  have hs₀ : 32 * C₀ * h ≤ 36 * C₀ * h := by linarith
  obtain ⟨Gf, σ, hG⟩ := Sr.exists_hfill_of_bound hp hq hTt.ne hu hs₀ hε1 (by norm_num) hε2 hε0.le
    ht0 htc htr hρ le_rfl (by simpa using htr) hΦ hM
  set w := glu c₀ r₀ B h γ u P Gf with hw
  set Dw := Dglu c₀ r₀ B h γ u g P Gf with hDw
  set V := col (4 * C₀ * h) with hV
  have hVo : IsOpen V := isOpen_col _
  have hVs : V ⊆ nbd (36 * C₀ * h) := fun x hx => col_sub_nbd _
    (show x ∈ col (36 * C₀ * h) from ⟨hx.1, hx.2.trans (by linarith)⟩)
  have hVs' : V ⊆ nbd (40 * C₀ * h) := fun x hx => col_sub_nbd _
    (show x ∈ col (40 * C₀ * h) from ⟨hx.1, hx.2.trans (by linarith)⟩)
  have hwl : WLoc (ENNReal.ofReal p) V w Dw := (Sr.wloc_glu hp hu hs₀ hε1 hG).mono fun x hx =>
    ⟨hx.1, hx.2.trans (by linarith)⟩
  have hnear : ∀ x ∈ V, ‖w x - x‖ ≤ (|M| + 1) * min h (dep x) := fun x hx => by
    refine (Sr.glu_near hu hε1 hG hx.1).trans ?_
    gcongr
    refine le_min (msc_le B h x) ?_
    have h1 := msc_le_dep (h := h) hB hx.1
    have h2 := Sr.mpos hx.1
    linarith
  have hfar : ∀ x ∈ V, 2 * C₀ * h ≤ dep x → w x = v.toFun x ∧ Dw x = v.grad x := fun x hx hx2 => by
    obtain ⟨h1, h2⟩ := Sr.glu_far (P := P) (G := Gf) hu hε1 hx2
    obtain ⟨h3, h4⟩ := hug x (hVs hx)
    exact ⟨h1.trans h3, h2.trans h4⟩
  have hen : ∫⁻ x in col (2 * C₀ * h), H p sc q (mt (Dw x)) ≤ K * ENNReal.ofReal h := by
    refine (Sr.glu_energy hp1 hq hu hs₀ hε1 hG ht0 htc hρ).trans ?_
    have h1 : volume (col (3 * C₀ * h)) ≤ Cv * ENNReal.ofReal (3 * C₀) * ENNReal.ofReal h := by
      have h2 := volume_col_le hCv (s := 3 * C₀ * h) (by positivity) (by linarith)
      rwa [ENNReal.ofReal_mul (by positivity), ← mul_assoc] at h2
    calc _ ≤ (E + 64 * (ENNReal.ofReal (kT p sc q C₀) * T')) *
          (Cv * ENNReal.ofReal (3 * C₀) * ENNReal.ofReal h) := mul_le_mul_right h1 _
      _ = _ := by rw [hK]; ring
  have hKh : K * ENNReal.ofReal h < ⊤ := ENNReal.mul_lt_top hKt.lt_top ENNReal.ofReal_lt_top
  have hsub : V ⊆ col (2 * C₀ * h) ∪ {x ∈ V | 2 * C₀ * h ≤ dep x} := fun x hx => by
    by_cases h1 : dep x < 2 * C₀ * h
    · exact Or.inl ⟨hx.1, h1⟩
    · exact Or.inr ⟨hx, not_lt.1 h1⟩
  have hfm : MeasurableSet {x ∈ V | 2 * C₀ * h ≤ dep x} :=
    hVo.measurableSet.inter (isClosed_le continuous_const continuous_dep).measurableSet
  have hVb : volume V < ⊤ :=
    (measure_mono fun x hx => tors_sub hx.1).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hfin : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hVb.ne
  have hM0 : 0 ≤ |M| + 1 := by positivity
  let G : W1p 3 3 (ENNReal.ofReal p) V :=
    { toFun := w
      grad := Dw
      memLp := by
        refine MemLp.of_bound (hwl.cont.aestronglyMeasurable hVo.measurableSet)
          ((|M| + 1) * h + (‖cQ‖ + 2 / 5)) ((ae_restrict_mem hVo.measurableSet).mono fun x hx => ?_)
        have h1 := (hnear x hx).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM0)
        have h2 : ‖x - cQ‖ ≤ 2 / 5 := by
          rw [← dist_eq_norm]; exact mem_closedBall.1 (tors_sub hx.1)
        calc ‖w x‖ = ‖(w x - x) + (cQ + (x - cQ))‖ := by congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (by gcongr)))
      memLp_grad := by
        refine memLp_of_lintegral hp1 (hwl.aesm f1.out.le hVo) ?_
        refine (lintegral_mono_set hsub).trans_lt ((lintegral_union_le _ _ _).trans_lt
          (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
        · calc _ ≤ ∫⁻ x in col (2 * C₀ * h), ENNReal.ofReal (9 ^ p) * H p sc q (mt (Dw x)) :=
                lintegral_mono fun x => enorm_rpow_le_H_mt (by linarith) _
            _ = ENNReal.ofReal (9 ^ p) * ∫⁻ x in col (2 * C₀ * h), H p sc q (mt (Dw x)) :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hen.trans_lt hKh)
        · rw [setLIntegral_congr_fun hfm fun x hx => by rw [(hfar x hx.1 hx.2).2]]
          exact (lintegral_mono_set fun x hx => hVs' hx.1).trans_lt
            (lintegral_lt_top_of_memLp hp1 v.memLp_grad)
      weak := hwl.weak }
  have hgG : ∀ x, gradM G x = mt (Dw x) := fun x => gradM_eq_mt G x
  refine ⟨G, hwl.cont, fun x hx hx2 => (hfar x hx hx2).1, fun x hx => (hnear x hx).trans ?_, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (le_min hh0.le hx.1.le)
    linarith [(ENNReal.toReal_nonneg : 0 ≤ K.toReal)]
  · rw [ae_restrict_iff' hVo.measurableSet]
    rw [ae_restrict_iff' (isOpen_nbd _).measurableSet] at hvd
    have h1 : ∀ᵐ x ∂volume.restrict (col (2 * C₀ * h)), H p sc q (mt (Dw x)) < ⊤ := by
      refine ae_lt_top' ((measurable_H_mt p sc q).comp_aemeasurable ?_) (hen.trans_lt hKh).ne
      exact ((hwl.aesm f1.out.le hVo).mono_measure (Measure.restrict_mono
        (fun x (hx : x ∈ col (2 * C₀ * h)) => (⟨hx.1, hx.2.trans (by linarith)⟩ : x ∈ V))
          le_rfl)).aemeasurable
    rw [ae_restrict_iff' (isOpen_col _).measurableSet] at h1
    filter_upwards [hvd, h1] with x hx1 hx2 hxV
    rw [hgG]
    by_cases h2 : dep x < 2 * C₀ * h
    · by_contra h3
      have h4 := hx2 ⟨hxV.1, h2⟩
      rw [H_of_nonpos h3] at h4
      exact lt_irrefl _ h4
    · rw [(hfar x hxV (not_lt.1 h2)).2, ← gradM_eq_mt]
      exact hx1 (hVs' hxV)
  · simp_rw [hgG]
    refine hen.trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [ENNReal.le_ofReal_iff_toReal_le hKt (by positivity)]
    linarith

end DetCofPos.Paper
