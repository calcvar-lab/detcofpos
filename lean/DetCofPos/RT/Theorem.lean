import DetCofPos.RT.Limit
import DetCofPos.Statements

/-!
# The reduction to the extension estimate

`rtFilling` (`th:rt` in the article): if `Φ_N (C (2 + B W (F)), δ) < ∞` for one `N ≥ 1` and one
`δ ∈ ]0, 1[`, and if `W` is `W^{1,p}`-quasiconvex at `F`, then `B W (F) = W (F)`.

The domain is a solid torus. The immersion with holes comes from a finite chain of surfaces and from
the h-principle proved in the library `sphere-eversion`. The energies are estimated by averaging.

The constant `C` depends only on `p` and `q`. It comes from arguments by compactness, so it has no
known expression.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

/-- `Φ_N (T, δ)` increases with `T`. -/
theorem PhiN_mono (p : ℝ) (sc : CofExp) (q : ℝ) (N : ℕ) {T T' : ℝ≥0∞} (hT : T ≤ T') (δ : ℝ) :
    PhiN p sc q N T δ ≤ PhiN p sc q N T' δ :=
  biSup_mono fun _ hh => ⟨VClass_mono hT δ hh.1, fun D hD =>
    (hh.2 D hD).trans (ENNReal.div_le_div_right hT _)⟩

/-- The boundary of the solid torus is a null set. -/
theorem volume_dep_zero : volume {x : Sp 3 | dep x = 0} = 0 := by
  obtain ⟨C, hC⟩ := volume_collar
  have h1 : ∀ n : ℕ, volume {x : Sp 3 | dep x = 0} ≤ C * ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
    intro n
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    refine (measure_mono fun x hx => ?_).trans (hC _ h2.le ?_)
    · have h3 : dep x = 0 := hx
      exact ⟨h3.ge, h3.trans_lt h2⟩
    · exact one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h3 : Tendsto (fun n : ℕ => (C : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 2))) atTop
      (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h5 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))
      refine h5.inv_tendsto_atTop.congr fun n => ?_
      rw [one_div]; rfl
    have h6 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (ENNReal.tendsto_ofReal h4)
      (Or.inr ENNReal.coe_ne_top)
    rwa [ENNReal.ofReal_zero, mul_zero] at h6
  exact le_antisymm (ge_of_tendsto' h3 h1) zero_le

/-- The closure of the solid torus. -/
theorem volume_closure_tors : volume (closure tors) = volume tors := by
  refine le_antisymm ?_ (measure_mono subset_closure)
  have h1 : closure tors ⊆ tors ∪ {x : Sp 3 | dep x = 0} := by
    intro x hx
    have h2 : closure tors ⊆ {x | 0 ≤ dep x} :=
      closure_minimal (fun y (hy : 0 < dep y) => hy.le)
        (isClosed_le continuous_const continuous_dep)
    have h3 : 0 ≤ dep x := h2 hx
    rcases h3.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h.symm
  calc _ ≤ volume (tors ∪ {x : Sp 3 | dep x = 0}) := measure_mono h1
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [volume_dep_zero, add_zero]

theorem volume_tors_lt : volume tors < ⊤ :=
  (measure_mono tors_sub).trans_lt (isCompact_closedBall _ _).measure_lt_top

theorem tors_sub_unitQ : tors ⊆ unitQ := tors_sub.trans closedBall_sub_unitQ

/-- A sequence with almost minimal energy. -/
theorem exists_sequence {p : ℝ} {W : M3 → ℝ≥0∞} {F : M3} (hbt : relB p W F ≠ ⊤) {η : ℝ≥0∞}
    (hη : η ≠ 0) : ∃ u : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ, TendsToId u ∧
      ∀ j, energyAt W F (u j) ≤ relB p W F + η := by
  have h1 : relB p W F < relB p W F + η := ENNReal.lt_add_right hbt hη
  conv_lhs at h1 => rw [relB]
  rw [iInf_lt_iff] at h1
  obtain ⟨u, hu⟩ := h1
  rw [iInf_lt_iff] at hu
  obtain ⟨hu, hlt⟩ := hu
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt)
  refine ⟨fun j => u (φ j), ⟨fun r ℓ hr hℓ => (hu.1 r ℓ hr hℓ).comp hφ.tendsto_atTop,
    fun r ℓ hr hℓ => (hu.2 r ℓ hr hℓ).comp hφ.tendsto_atTop⟩, fun j => (hφ' j).le⟩

/-- The quasiconvexity inequality for a competitor equal to the identity outside the solid torus. -/
theorem qc_tors {p : ℝ} {W : M3 → ℝ≥0∞} {F : M3} (hWF : W F ≠ ⊤)
    {Z : W1p 3 3 (ENNReal.ofReal p) unitQ} (hZ : W F ≤ cellEnergy W F Z)
    (hZ' : ∀ x ∉ tors, 1 + gradM Z x = 1) :
    W F * volume tors ≤ ∫⁻ x in tors, W (F * (1 + gradM Z x)) := by
  have hm : MeasurableSet (unitQ \ tors) :=
    isOpen_unitQ.measurableSet.diff isOpen_tors.measurableSet
  have hv : volume (unitQ \ tors) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt isBounded_unitQ.measure_lt_top).ne
  have h1 : W F = W F * volume tors + W F * volume (unitQ \ tors) := by
    rw [← mul_add, ← measure_union disjoint_sdiff_right hm, union_sdiff_cancel tors_sub_unitQ,
      volume_unitQ, mul_one]
  have h2 : cellEnergy W F Z ≤ (∫⁻ x in tors, W (F * (1 + gradM Z x))) +
      W F * volume (unitQ \ tors) := by
    have h3 : ∫⁻ x in unitQ \ tors, W (F * (1 + gradM Z x)) = W F * volume (unitQ \ tors) := by
      rw [setLIntegral_congr_fun hm fun x hx => by rw [hZ' x hx.2, mul_one], setLIntegral_const]
    rw [← h3]
    refine (lintegral_mono_set fun x hx => ?_).trans (lintegral_union_le _ _ _)
    by_cases h : x ∈ tors
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top hWF hv) ?_
  rw [← h1]
  exact hZ.trans h2

/-- **The inequality at a given scale.** The constant `K` does not depend on the scale `h`. -/
theorem scale_ineq {p : ℝ} {sc : CofExp} {q C₀ c₀ r₀ B h : ℝ} {γ : Sp 3 → Sp 3} {P : Set (Sp 3)}
    (S : RTSet C₀ c₀ r₀ B h γ P) (hp : 3 < p) (hq : 0 < q) {W : M3 → ℝ≥0∞} {F : M3} {CF Cv : ℝ≥0}
    (hWm : Measurable[borel M3] W) (hCF : 1 ≤ CF)
    (hbd : ∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G))
    (hqc : ∀ ζ : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 ζ → W F ≤ cellEnergy W F ζ)
    (hWF : W F ≠ ⊤) (hbt : relB p W F ≠ ⊤)
    (hCv : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 →
      volume {x : Sp 3 | 0 ≤ dep x ∧ dep x < s} ≤ Cv * ENNReal.ofReal s)
    {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {T Φ : ℝ≥0∞}
    (hTdef : T = 64 * CF * (2 + relB p W F))
    (hΦdef : Φ = PhiN p sc q N (ENNReal.ofReal (kV p sc q C₀) * T) δ) (hΦ : Φ < ⊤) :
    W F * volume tors ≤ relB p W F * volume tors +
      (2 + CF * (1 + (Φ + 1 + 64 * (ENNReal.ofReal (kT p sc q C₀) * T))) *
        (Cv * ENNReal.ofReal (3 * C₀))) * ENNReal.ofReal h := by
  have hC := S.C0pos
  have hc := S.hc
  have hr := S.hr
  have hh := S.hh
  have hp1 : 1 < p := by linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT : T ≠ ⊤ := by
    rw [hTdef]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
      (ENNReal.add_ne_top.2 ⟨by simp, hbt⟩)
  -- the scales
  set t := min c₀ (r₀ / N) with ht
  have ht0 : 0 < t := lt_min hc (by positivity)
  have htc : t ≤ c₀ := min_le_left _ _
  have htN : t * N ≤ r₀ := by
    have : t ≤ r₀ / N := min_le_right _ _
    rwa [le_div_iff₀ hN'] at this
  have htr : t ≤ r₀ := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  set ρ := 2 * C₀ * t * h with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 100 := by
    have h1 : ρ = 2 * t * (C₀ * h) := by rw [hρ]; ring
    have h2 : t ≤ 1 / 40 := htc.trans S.hc'
    rw [h1]
    calc 2 * t * (C₀ * h) ≤ 2 * (1 / 40) * (1 / 40) := by gcongr; exact S.hCh
      _ ≤ _ := by norm_num
  set ε := min (c₀ * h / (16 * C₀)) (δ * (r₀ * h) / (7 * C₀)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by have := hδ.1; positivity)
  have hε1 : 16 * C₀ * ε ≤ c₀ * h := by
    have : ε ≤ c₀ * h / (16 * C₀) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hε2 : 7 * C₀ * ε ≤ δ * (r₀ * h) := by
    have : ε ≤ δ * (r₀ * h) / (7 * C₀) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set η : ℝ≥0∞ := ENNReal.ofReal (min (32 * ρ ^ 3) h) with hη
  have hη0 : η ≠ 0 := (ENNReal.ofReal_pos.2 (lt_min (by positivity) hh)).ne'
  have hηt : η ≠ ⊤ := ENNReal.ofReal_ne_top
  have hηh : η ≤ ENNReal.ofReal h := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  have hηρ : 2 * η ≤ ENNReal.ofReal (64 * ρ ^ 3) := by
    calc 2 * η ≤ 2 * ENNReal.ofReal (32 * ρ ^ 3) := by
          gcongr; exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (32 * ρ ^ 3) := by norm_num
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  -- the map of the sequence
  obtain ⟨u, hu, hE⟩ := exists_sequence hbt hη0
  obtain ⟨w, hw⟩ := exists_udata hp hWm hCF hbd hu hbt hη0 hηt hE hε0 hρ0 hρ1 hηρ
  obtain ⟨j, hj, hj'⟩ := (hw.and (eventually_energy_le hp1 (bounds_comp hWm hCF hbd) hu hbt hη0
    hηt hE tors_sub_unitQ)).exists
  rw [← hTdef] at hj
  rw [volume_closure_tors] at hj'
  -- the glued map
  rw [hΦdef] at hΦ
  obtain ⟨M, G, σ, hG⟩ := S.exists_hfill hp hq hT (hj.on 2) (by linarith [S.hCh]) hε1 hδ.2.le
    hε2 hε0.le ht0 htc htr hρ hN htN hΦ
  rw [← hΦdef] at hG hΦ
  have hEt : Φ + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hΦ.ne, ENNReal.one_ne_top⟩
  obtain ⟨Z, hZ, hZ1, hZ2⟩ := S.exists_competitor hp hq hj hε1 hG ht0 htc hρ hEt hT
  have h1 := qc_tors hWF (hqc Z hZ) hZ2
  -- the energy of the competitor
  set far : Set (Sp 3) := {x | 2 * C₀ * h ≤ dep x} with hfar
  have hfm : MeasurableSet far := (isClosed_le continuous_const continuous_dep).measurableSet
  have hCh : 0 < 2 * C₀ * h := by positivity
  have hft : far ⊆ tors := fun x hx => lt_of_lt_of_le hCh hx
  have hsub : tors ⊆ col (2 * C₀ * h) ∪ far := fun x hx => by
    by_cases h1 : dep x < 2 * C₀ * h
    · exact Or.inl ⟨hx, h1⟩
    · exact Or.inr (not_lt.1 h1)
  have hCh' : C₀ * h ≤ 1 / 40 := S.hCh
  have s3 : col (3 * C₀ * h) ⊆ {x : Sp 3 | 0 ≤ dep x ∧ dep x < 3 * C₀ * h} := fun x hx =>
    ⟨hx.1.le, hx.2⟩
  have s2 : col (2 * C₀ * h) ⊆ col (3 * C₀ * h) := fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩
  have v3 : volume (col (3 * C₀ * h)) ≤ Cv * ENNReal.ofReal (3 * C₀ * h) :=
    (measure_mono s3).trans (hCv _ (by positivity) (by linarith))
  have v2 : volume (col (2 * C₀ * h)) ≤ Cv * ENNReal.ofReal (3 * C₀ * h) :=
    (measure_mono s2).trans v3
  have e1 : ∫⁻ x in far, W (F * (1 + gradM Z x)) ≤ relB p W F * volume tors + 2 * η := by
    rw [setLIntegral_congr_fun hfm fun x hx => by
      rw [hZ1 x (hft hx), (S.glu_far (hj.on 2) hε1 hx).2]]
    exact (lintegral_mono_set hft).trans hj'
  have e2 : ∫⁻ x in col (2 * C₀ * h), W (F * (1 + gradM Z x)) ≤
      CF * (1 + (Φ + 1 + 64 * (ENNReal.ofReal (kT p sc q C₀) * T))) *
        (Cv * ENNReal.ofReal (3 * C₀ * h)) := by
    rw [setLIntegral_congr_fun (isOpen_col _).measurableSet fun x hx => by rw [hZ1 x hx.1]]
    refine (setLIntegral_W_le hbd _ _).trans ?_
    calc _ ≤ CF * (Cv * ENNReal.ofReal (3 * C₀ * h) +
          (Φ + 1 + 64 * (ENNReal.ofReal (kT p sc q C₀) * T)) *
            (Cv * ENNReal.ofReal (3 * C₀ * h))) := by
          gcongr
          exact (S.glu_energy hp1 hq (hj.on 2) (by linarith [S.hCh]) hε1 hG ht0 htc hρ).trans
            (by gcongr)
      _ = _ := by ring
  calc _ ≤ _ := h1
    _ ≤ (∫⁻ x in col (2 * C₀ * h), W (F * (1 + gradM Z x))) +
        ∫⁻ x in far, W (F * (1 + gradM Z x)) :=
        (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ CF * (1 + (Φ + 1 + 64 * (ENNReal.ofReal (kT p sc q C₀) * T))) *
        (Cv * ENNReal.ofReal (3 * C₀ * h)) +
          (relB p W F * volume tors + 2 * ENNReal.ofReal h) :=
        add_le_add e2 (e1.trans (by gcongr))
    _ = _ := by
        rw [ENNReal.ofReal_mul (show 0 ≤ 3 * C₀ by positivity)]
        ring

/-- **Theorem 1.1 of [RT].** -/
theorem rtFilling : RTFillingStatement := by
  intro p sc q hp hq
  obtain ⟨C₀, c₀, r₀, B, n₀, hC, hc, hc', hr, hr', hB, hn₀, hγ⟩ := exists_gam
  obtain ⟨Cv, hCv⟩ := volume_collar
  set k : ℝ := 64 * kV p sc q C₀ with hk
  refine ⟨max 1 k.toNNReal, le_max_left _ _, fun W F CF hWm hF hCF hbd hqc hfin => ?_⟩
  obtain ⟨N, hN, δ, hδ, hΦ⟩ := hfin
  refine le_antisymm (relB_le p W F) ?_
  by_cases hbt : relB p W F = ⊤
  · rw [hbt]; exact le_top
  have hWF : W F ≠ ⊤ := by
    have h1 := (hbd 1).2
    rw [mul_one] at h1
    refine ((le_add_self.trans h1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩))).ne
    rw [H_of_pos (by rw [Matrix.det_one]; exact one_pos)]
    exact ENNReal.ofReal_lt_top
  set T : ℝ≥0∞ := 64 * CF * (2 + relB p W F) with hT
  have hTt : T ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.coe_ne_top)
    (ENNReal.add_ne_top.2 ⟨by simp, hbt⟩)
  set Φ := PhiN p sc q N (ENNReal.ofReal (kV p sc q C₀) * T) δ with hΦdef
  have hΦt : Φ < ⊤ := by
    refine (PhiN_mono p sc q N ?_ δ).trans_lt hΦ
    have hk0 : 0 ≤ kV p sc q C₀ := by
      have := kT_nonneg p sc q C₀
      rw [kV]; positivity
    have h1 : ENNReal.ofReal (kV p sc q C₀) * 64 = (k.toNNReal : ℝ≥0∞) := by
      change _ = ENNReal.ofReal k
      rw [hk, mul_comm (64 : ℝ), ENNReal.ofReal_mul hk0]; norm_num
    calc ENNReal.ofReal (kV p sc q C₀) * T =
          ENNReal.ofReal (kV p sc q C₀) * 64 * CF * (2 + relB p W F) := by rw [hT]; ring
      _ = (k.toNNReal : ℝ≥0∞) * CF * (2 + relB p W F) := by rw [h1]
      _ ≤ _ := by gcongr; exact_mod_cast le_max_right _ _
  -- the limit
  set K : ℝ≥0∞ := 2 + CF * (1 + (Φ + 1 + 64 * (ENNReal.ofReal (kT p sc q C₀) * T))) *
    (Cv * ENNReal.ofReal (3 * C₀)) with hK
  have hKt : K ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨by simp, ENNReal.add_ne_top.2
        ⟨ENNReal.add_ne_top.2 ⟨hΦt.ne, by simp⟩, ENNReal.mul_ne_top (by simp)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTt)⟩⟩))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)⟩
  have key : ∀ᶠ n : ℕ in atTop, W F * volume tors ≤
      relB p W F * volume tors + K * ENNReal.ofReal (1 / (n : ℝ)) := by
    have h1 : ∀ᶠ n : ℕ in atTop, 40 * C₀ ≤ n := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h1, eventually_ge_atTop n₀] with n hn hn'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn₀.trans hn'
    obtain ⟨-, γ, P, hG⟩ := hγ n hn'
    have S : RTSet C₀ c₀ r₀ B (1 / n) γ P := ⟨hG, hC, hc, hc', hr, hr', hB, by positivity, by
      rw [mul_one_div, div_le_iff₀ hn0]; linarith⟩
    exact scale_ineq S hp hq hWm hCF hbd hqc hWF hbt hCv hN hδ hT hΦdef hΦt
  have hlim : Tendsto (fun n : ℕ => relB p W F * volume tors + K * ENNReal.ofReal (1 / (n : ℝ)))
      atTop (𝓝 (relB p W F * volume tors)) := by
    have h1 := ENNReal.Tendsto.const_mul (a := K) (ENNReal.tendsto_ofReal
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) (Or.inr hKt)
    rw [ENNReal.ofReal_zero, mul_zero] at h1
    simpa using h1.const_add (relB p W F * volume tors)
  have hfinal := ge_of_tendsto hlim key
  exact (ENNReal.mul_le_mul_iff_left volume_tors_pos.ne' volume_tors_lt.ne).1 hfinal

end DetCofPos
