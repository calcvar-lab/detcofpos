import DetCofPos.Analysis.AeDiff
import DetCofPos.Analysis.Inverse
import DetCofPos.Analysis.LocLip

/-!
# Sobolev maps close to the identity: degree one and injectivity

Let `h` be a continuous map of class `W^{1,p}_loc` on an open set `Ω`, with `p > 3` and
`det Dh > 0` almost everywhere. Assume that `h` is homotopic to the identity over an open set
`Y ⊆ Ω` (`HomotopicId`).

* `exists_primitive`: a smooth function with compact support is the derivative of a smooth function
  in a given direction.
* `degree_integral`: `∫ f (h) det Dh = ∫ f` for every smooth `f` with compact support in `Y`.
* `exists_injOn_partition`: a differentiable map with an invertible derivative is injective on each
  set of a countable measurable partition.
* `exists_invData`: `h` is injective on a set of full measure of `Ω ∩ h⁻¹(Y)`, and its image covers
  almost all of `Y`.

The topological degree is not used: the first formula follows from the Piola identity.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal Convolution

namespace DetCofPos

/-! ### A primitive in one direction -/

/-- A smooth function with compact support is the partial derivative of a smooth function. -/
theorem exists_primitive {N : ℕ} {f : Sp N → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (i : Fin N) :
    ∃ F : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ y, fderiv ℝ F y (Pi.single i 1) = f y := by
  set e : Sp N := Pi.single i 1 with he
  have hen : ‖e‖ = 1 := by rw [he, Pi.norm_single, norm_one]
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 < R ∧ ∀ y, R < ‖y‖ → f y = 0 := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
    refine ⟨max R 1, by positivity, fun y hy => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    linarith [hR y h, le_max_left R 1]
  let H : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun _ => 1
  have hH : LocallyIntegrable H volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ioi
  let g : Sp N → ℝ → ℝ := fun y t => f (y + t • e)
  have hg : ContDiff ℝ (⊤ : ℕ∞) ↿g := by
    change ContDiff ℝ (⊤ : ℕ∞) fun q : Sp N × ℝ => f (q.1 + q.2 • e)
    exact hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))
  let Φ : Sp N × ℝ → ℝ := fun q => (H ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g q.1) q.2
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨y, t⟩
    have h1 := contDiffOn_convolution_right_with_param (n := ⊤) (f := H) (g := g) (μ := volume)
      (ContinuousLinearMap.mul ℝ ℝ) (s := ball (0 : Sp N) (‖y‖ + 1))
      (k := Icc (-(R + ‖y‖ + 1)) (R + ‖y‖ + 1)) isOpen_ball isCompact_Icc (fun z s hz hs => by
        refine hR _ ?_
        have hs' : R + ‖y‖ + 1 < |s| := by
          by_contra hle
          exact hs (abs_le.1 (not_lt.1 hle))
        have h2 : ‖s • e‖ = |s| := by rw [norm_smul, hen, mul_one, Real.norm_eq_abs]
        have h3 : ‖s • e‖ ≤ ‖z + s • e‖ + ‖z‖ := by
          calc ‖s • e‖ = ‖(z + s • e) - z‖ := by rw [add_sub_cancel_left]
            _ ≤ _ := norm_sub_le _ _
        rw [mem_ball_zero_iff] at hz
        linarith) hH hg.contDiffOn
    exact h1.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨by rw [mem_ball_zero_iff]; linarith, mem_univ t⟩)
  have hval : ∀ y τ, Φ (y, τ) = ∫ s in Iic τ, f (y + s • e) := by
    intro y τ
    change ∫ t, (ContinuousLinearMap.mul ℝ ℝ) (H t) (g y (τ - t)) = _
    rw [← integral_indicator measurableSet_Iic, ← integral_sub_left_eq_self _ volume τ]
    refine integral_congr_ae ?_
    have h0 : ∀ᵐ t : ℝ, t ≠ τ := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with t ht
    change H (τ - t) * f (y + (τ - (τ - t)) • e) = _
    rw [sub_sub_cancel]
    by_cases h : t < τ
    · rw [indicator_of_mem (show t ∈ Iic τ from h.le)]
      simp only [H, indicator_of_mem (mem_Ioi.2 (sub_pos.2 h)), one_mul]
    · have h' : τ < t := lt_of_le_of_ne (not_lt.1 h) ht.symm
      rw [indicator_of_notMem (show t ∉ Iic τ by rw [mem_Iic]; linarith)]
      simp only [H, indicator_of_notMem (show τ - t ∉ Ioi (0 : ℝ) by
        rw [mem_Ioi]; linarith), zero_mul]
  refine ⟨fun y => Φ (y, 0), hΦ.comp (contDiff_id.prodMk contDiff_const), fun y => ?_⟩
  set F : Sp N → ℝ := fun y => Φ (y, 0) with hF
  have hFd : HasFDerivAt F (fderiv ℝ F y) y :=
    ((hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) y).hasFDerivAt
  -- derivative along the line, computed in two ways
  have hl : HasDerivAt (fun τ : ℝ => y + τ • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have d1 : HasDerivAt (fun τ : ℝ => F (y + τ • e)) (fderiv ℝ F y e) 0 := by
    have hFd' : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • e) := by rwa [zero_smul, add_zero]
    exact hFd'.comp_hasDerivAt (0 : ℝ) hl
  have hgc : Continuous fun s : ℝ => f (y + s • e) := by
    have := hf.continuous; fun_prop
  have hgi : ∀ τ : ℝ, IntegrableOn (fun s : ℝ => f (y + s • e)) (Iic τ) := by
    intro τ
    refine (hgc.integrable_of_hasCompactSupport ?_).integrableOn
    refine HasCompactSupport.intro (K := Icc (-(R + ‖y‖)) (R + ‖y‖)) isCompact_Icc fun s hs => ?_
    refine hR _ ?_
    have hs' : R + ‖y‖ < |s| := by
      by_contra hle
      exact hs (abs_le.1 (not_lt.1 hle))
    have h2 : ‖s • e‖ = |s| := by rw [norm_smul, hen, mul_one, Real.norm_eq_abs]
    have h3 : ‖s • e‖ ≤ ‖y + s • e‖ + ‖y‖ := by
      calc ‖s • e‖ = ‖(y + s • e) - y‖ := by rw [add_sub_cancel_left]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hFτ : ∀ τ : ℝ, F (y + τ • e) = F y + ∫ s in (0 : ℝ)..τ, f (y + s • e) := by
    intro τ
    have h1 : F (y + τ • e) = ∫ s in Iic τ, f (y + s • e) := by
      rw [hF]; simp only [hval]
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
        ← integral_sub_right_eq_self _ τ]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases h : s ≤ τ
      · simp only [indicator_of_mem (show s ∈ Iic τ from h),
          indicator_of_mem (show s - τ ∈ Iic (0 : ℝ) by rw [mem_Iic]; linarith)]
        congr 1; rw [add_assoc, ← add_smul, add_sub_cancel]
      · simp only [indicator_of_notMem (show s ∉ Iic τ from h),
          indicator_of_notMem (show s - τ ∉ Iic (0 : ℝ) by
            rw [mem_Iic]; intro h'; exact h (by linarith))]
    rw [h1, ← intervalIntegral.integral_Iic_sub_Iic (hgi 0) (hgi τ), hF]
    simp only [hval]; ring
  have d2 : HasDerivAt (fun τ : ℝ => F (y + τ • e)) (f y) 0 := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable 0 0)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
    simp only [zero_smul, add_zero] at h1
    have h2 := h1.const_add (F y)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall hFτ)
  exact d1.unique d2

/-! ### Sums and smooth maps -/

theorem WLoc.add {N m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (Sp N)} {u u' : Sp N → Tgt m}
    {g g' : Sp N → Mat m N} (h : WLoc p Ω u g) (h' : WLoc p Ω u' g') :
    WLoc p Ω (fun y => u y + u' y) (fun y => g y + g' y) := by
  refine ⟨h.cont.add h'.cont, fun K hK hc => memLp_add (h.memLp K hK hc) (h'.memLp K hK hc),
    fun ψ h1 h2 h3 v => ?_⟩
  have hc := h2.isCompact
  have i1 : ∀ {w : Sp N → Tgt m}, ContinuousOn w Ω → Integrable fun y => fderiv ℝ ψ y v • w y :=
    fun hw => integrable_smul_of_tsupport hp (contDiff_fderiv_apply h1 v).continuous
      (h2.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset v))
      (tsupport_fderiv_apply_subset v) (memLp_of_continuousOn hc (hw.mono h3))
  have i2 : ∀ {G : Sp N → Mat m N}, MemLp G p (volume.restrict (tsupport ψ)) →
      Integrable fun y => ψ y • G y v := fun hG =>
    integrable_smul_of_tsupport hp h1.continuous h2 le_rfl
      (hG.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ (Tgt m) v))
  have e1 : (fun y => fderiv ℝ ψ y v • (u y + u' y))
      = fun y => fderiv ℝ ψ y v • u y + fderiv ℝ ψ y v • u' y := by
    funext y; rw [smul_add]
  have e2 : (fun y => ψ y • (g y + g' y) v) = fun y => ψ y • g y v + ψ y • g' y v := by
    funext y; rw [← smul_add]; rfl
  rw [e1, e2, integral_add (i1 h.cont) (i1 h'.cont), h.weak ψ h1 h2 h3 v, h'.weak ψ h1 h2 h3 v,
    integral_add (i2 (h.memLp _ h3 hc)) (i2 (h'.memLp _ h3 hc)), neg_add]

theorem wloc_of_contDiff {N m : ℕ} (p : ℝ≥0∞) (Ω : Set (Sp N)) {u : Sp N → Tgt m}
    (hu : ContDiff ℝ 1 u) : WLoc p Ω u (fderiv ℝ u) :=
  LocLip.wloc (fun x _ => hu.locallyLipschitz x) p

/-! ### The integral formula -/

/-- `h` is homotopic to the identity over `Y`: if a point of the segment from `x` to `h x` is in a
given compact subset of `Y`, then `x` is in a compact subset of `Ω`. -/
structure HomotopicId (Ω Y : Set (Sp 3)) (h : Sp 3 → Tgt 3) : Prop where
  isOpen_dom : IsOpen Ω
  isOpen_img : IsOpen Y
  sub : Y ⊆ Ω
  proper : ∀ K ⊆ Y, IsCompact K → ∃ L ⊆ Ω, IsCompact L ∧
    ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (h x - x) ∈ K → x ∈ L

section Degree

variable {r : ℝ≥0∞} {Ω Y : Set (Sp 3)} {h : Sp 3 → Tgt 3} {Dh : Sp 3 → Mat 3 3}

theorem mem_of_segment {K L : Set (Sp 3)}
    (hL : ∀ x ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (h x - x) ∈ K → x ∈ L) {x : Sp 3} (hx : x ∈ Ω)
    (hK : h x ∈ K) : x ∈ L :=
  hL x hx 1 ⟨zero_le_one, le_rfl⟩ (by rwa [one_smul, add_sub_cancel])

/-- **Integral formula of degree one.** -/
theorem degree_integral [Fact (1 < r)] [Fact (r ≠ ⊤)] (hr3 : 3 ≤ r) (hn : HomotopicId Ω Y h)
    (hw : WLoc r Ω h Dh) {f : Tgt 3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfY : tsupport f ⊆ Y) : ∫ x in Ω, f (h x) * (Dh x).det = ∫ y, f y := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr3
  obtain ⟨L, hLΩ, hL, hLK⟩ := hn.proper (tsupport f) hfY hfc.isCompact
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := exists_cutoff hL hn.isOpen_dom hLΩ
  have f0 : ∀ y ∉ tsupport f, f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  -- the modified map, equal to the identity outside a compact subset of `Ω`
  set s : Sp 3 → Tgt 3 := fun y => (1 - c y) • y with hs
  have hsC : ContDiff ℝ (⊤ : ℕ∞) s := (contDiff_const.sub c1).smul contDiff_id
  set u : Sp 3 → Tgt 3 := fun y => c y • h y + s y with hu
  set Du : Sp 3 → Mat 3 3 := fun y =>
    (c y • Dh y + (fderiv ℝ c y).smulRight (h y)) + fderiv ℝ s y with hDu
  have hcut := hw.cutoff hn.isOpen_dom c1 c2 c3
  have hw1 : WLoc r univ (fun y => c y • h y)
      (fun y => c y • Dh y + (fderiv ℝ c y).smulRight (h y)) :=
    ⟨hcut.1.continuousOn, fun K _ _ => hcut.2.2.2.1.mono_measure Measure.restrict_le_self,
      hcut.2.2.2.2⟩
  have hwu : WLoc r univ u Du :=
    hw1.add hr1 (wloc_of_contDiff r univ (hsC.of_le (by exact_mod_cast le_top)))
  have in1 : ∀ x ∈ L, c x = 1 ∧ u x = h x ∧ Du x = Dh x := by
    intro x hx
    have h1 : ∀ᶠ y in 𝓝 x, c y = 1 := eventually_nhdsSet_iff_forall.1 c5 x hx
    have h2 : fderiv ℝ c x = 0 := by
      have e : c =ᶠ[𝓝 x] fun _ => (1 : ℝ) := h1
      rw [e.fderiv_eq]; simp
    have h3 : fderiv ℝ s x = 0 := by
      have e : s =ᶠ[𝓝 x] fun _ => (0 : Tgt 3) := h1.mono fun y hy => by simp [hs, hy]
      rw [e.fderiv_eq]; simp
    have h4 := h1.self_of_nhds
    refine ⟨h4, by simp [hu, hs, h4], ?_⟩
    simp only [hDu, h2, h3, h4, one_smul, add_zero]
    ext v; simp
  have out1 : ∀ x ∉ tsupport c, u x = x ∧ Du x = ContinuousLinearMap.id ℝ (Sp 3) := by
    intro x hx
    have h1 : ∀ᶠ y in 𝓝 x, c y = 0 := by
      filter_upwards [(isClosed_tsupport c).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have h2 : fderiv ℝ c x = 0 := by
      have e : c =ᶠ[𝓝 x] fun _ => (0 : ℝ) := h1
      rw [e.fderiv_eq]; simp
    have h3 : fderiv ℝ s x = ContinuousLinearMap.id ℝ (Sp 3) := by
      have e : s =ᶠ[𝓝 x] fun y => y := h1.mono fun y hy => by simp [hs, hy]
      rw [e.fderiv_eq]; exact fderiv_id
    have h4 := h1.self_of_nhds
    refine ⟨by simp [hu, hs, h4], ?_⟩
    simp only [hDu, h2, h3, h4, zero_smul, zero_add]
    ext v; simp
  have hcL : L ⊆ tsupport c := fun x hx => subset_tsupport c (by
    rw [mem_support, (in1 x hx).1]; exact one_ne_zero)
  -- a point sent by `u` in the support of `f` is in `L`
  have key : ∀ x, u x ∈ tsupport f → x ∈ L := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · refine hLK x hxΩ (c x) (c4 x) ?_
      convert hx using 1
      simp only [hu, hs, smul_sub, sub_smul, one_smul]; abel
    · have h1 : x ∉ tsupport c := fun h' => hxΩ (c3 h')
      rw [(out1 x h1).1] at hx
      exact absurd (hn.sub (hfY hx)) hxΩ
  -- the two Piola identities
  obtain ⟨F, hF, hFd⟩ := exists_primitive hf hfc 0
  obtain ⟨χ, χ1, χ2, -, -, χ5⟩ := exists_cutoff (hfc.isCompact.union c2.isCompact) isOpen_univ
    (subset_univ _)
  have hχ : ∀ x ∈ tsupport f ∪ tsupport c, χ x = 1 ∧ fderiv ℝ χ x = 0 := by
    intro x hx
    have h1 : ∀ᶠ y in 𝓝 x, χ y = 1 := eventually_nhdsSet_iff_forall.1 χ5 x hx
    have e : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := h1
    exact ⟨h1.self_of_nhds, by rw [e.fderiv_eq]; simp⟩
  have hone : WLoc r (univ : Set (Sp 3)) (fun _ => (fun _ => 1 : Tgt 1)) fun _ => 0 := by
    have h0 : ContDiff ℝ 1 fun _ : Sp 3 => (fun _ => 1 : Tgt 1) := contDiff_const
    have h1 := wloc_of_contDiff r (univ : Set (Sp 3)) h0
    refine h1.congr (fun _ _ => rfl) fun x _ => ?_
    simp
  have hid : WLoc r (univ : Set (Sp 3)) (fun x => x) fun _ => ContinuousLinearMap.id ℝ (Sp 3) := by
    have h1 := wloc_of_contDiff r (univ : Set (Sp 3)) (contDiff_id (𝕜 := ℝ) (E := Sp 3) (n := 1))
    exact h1.congr (fun _ _ => rfl) fun x _ => fderiv_id
  have P1 := piola_identity hr3 isOpen_univ hwu hone hF χ1 χ2 (subset_univ _) 0
  have P2 := piola_identity hr3 isOpen_univ hid hone hF χ1 χ2 (subset_univ _) 0
  have e0 : (∫ x in tsupport χ, F (u x) * (1 : ℝ) * fderiv ℝ χ x (cofv 0 (Du x)))
      = ∫ x in tsupport χ, F x * (1 : ℝ) *
        fderiv ℝ χ x (cofv 0 (ContinuousLinearMap.id ℝ (Sp 3))) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport c
    · simp only [(hχ x (Or.inr hx)).2, FunLike.coe_zero, Pi.zero_apply, mul_zero]
    · simp only [(out1 x hx).1, (out1 x hx).2]
  simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero, integral_zero, zero_add, hFd]
    at P1 P2
  rw [e0] at P1
  have hSm : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have hsub : ∀ x ∈ tsupport f ∪ tsupport c, x ∈ tsupport χ := fun x hx => subset_tsupport χ (by
    rw [mem_support, (hχ x hx).1]; exact one_ne_zero)
  have e1 : ∫ x in tsupport χ, f (u x) * χ x * 1 * (Du x).det = ∫ x in Ω, f (h x) * (Dh x).det := by
    rw [← integral_indicator hSm, ← integral_indicator hn.isOpen_dom.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ L
    · simp only [indicator_of_mem (hsub x (Or.inr (hcL hx))), indicator_of_mem (hLΩ hx),
        (in1 x hx).2.1, (in1 x hx).2.2, (hχ x (Or.inr (hcL hx))).1, mul_one]
    · have h1 : f (u x) = 0 := f0 _ fun h' => hx (key x h')
      have h2 : x ∈ Ω → f (h x) = 0 := fun hxΩ => f0 _ fun h' => hx (mem_of_segment hLK hxΩ h')
      trans (0 : ℝ)
      · by_cases h3 : x ∈ tsupport χ
        · rw [indicator_of_mem h3, h1]; ring
        · rw [indicator_of_notMem h3]
      · by_cases h3 : x ∈ Ω
        · rw [indicator_of_mem h3, h2 h3, zero_mul]
        · rw [indicator_of_notMem h3]
  have e2 : ∫ x in tsupport χ, f x * χ x * 1 * (ContinuousLinearMap.id ℝ (Sp 3)).det
      = ∫ y, f y := by
    rw [← integral_indicator hSm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hdet : (ContinuousLinearMap.id ℝ (Sp 3)).det = 1 := LinearMap.det_id
    by_cases hx : x ∈ tsupport f
    · simp only [indicator_of_mem (hsub x (Or.inl hx)), (hχ x (Or.inl hx)).1, hdet, mul_one]
    · rw [f0 x hx]
      by_cases h3 : x ∈ tsupport χ
      · rw [indicator_of_mem h3, f0 x hx]; ring
      · rw [indicator_of_notMem h3]
  rw [e1] at P1
  rw [e2] at P2
  linarith

/-! ### Injectivity almost everywhere -/

/-- A differentiable map with an invertible derivative is injective on the sets of a countable
measurable partition. -/
theorem exists_injOn_partition {f : Sp 3 → Tgt 3} {f' : Sp 3 → Mat 3 3} {s : Set (Sp 3)}
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (hdet : ∀ x ∈ s, (f' x).det ≠ 0) :
    ∃ t : ℕ → Set (Sp 3), Pairwise (Disjoint on t) ∧ (∀ n, MeasurableSet (t n)) ∧
      s ⊆ ⋃ n, t n ∧ ∀ n, InjOn f (s ∩ t n) := by
  classical
  let ρ : (Sp 3 →L[ℝ] Sp 3) → ℝ≥0 := fun A =>
    if h : ∃ e : Sp 3 ≃L[ℝ] Sp 3, (e : Sp 3 →L[ℝ] Sp 3) = A then
      (‖((h.choose.symm : Sp 3 ≃L[ℝ] Sp 3) : Sp 3 →L[ℝ] Sp 3)‖₊)⁻¹ / 2 else 1
  have hρ : ∀ A, ρ A ≠ 0 := by
    intro A
    simp only [ρ]
    split_ifs with h
    · have h1 : 0 < ‖((h.choose.symm : Sp 3 ≃L[ℝ] Sp 3) : Sp 3 →L[ℝ] Sp 3)‖₊ :=
        h.choose.nnnorm_symm_pos
      positivity
    · exact one_ne_zero
  obtain ⟨t, A, h1, h2, h3, h4, h5⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' ρ hρ
  refine ⟨t, h1, h2, h3, fun n => ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨y, hy, hA⟩ := h5 hs n
  have he : ∃ e : Sp 3 ≃L[ℝ] Sp 3, (e : Sp 3 →L[ℝ] Sp 3) = A n := by
    rw [hA]
    exact ⟨ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (f' y) (hdet y hy), rfl⟩
  have h7 : ρ (A n) = _ := dif_pos he
  have h6 : ApproximatesLinearOn f (he.choose : Sp 3 →L[ℝ] Sp 3) (s ∩ t n)
      ((‖((he.choose.symm : Sp 3 ≃L[ℝ] Sp 3) : Sp 3 →L[ℝ] Sp 3)‖₊)⁻¹ / 2) := by
    rw [he.choose_spec, ← h7]; exact h4 n
  exact h6.injOn (Or.inr (NNReal.half_lt_self (inv_ne_zero he.choose.nnnorm_symm_pos.ne')))

theorem measurableSet_inter_preimage {f : Sp 3 → Tgt 3} {s : Set (Sp 3)} (hs : MeasurableSet s)
    (hf : ContinuousOn f s) {Z : Set (Tgt 3)} (hZ : MeasurableSet Z) :
    MeasurableSet (s ∩ f ⁻¹' Z) := by
  have h1 := (continuousOn_iff_continuous_domRestrict.1 hf).measurable hZ
  have h2 := hs.subtype_image h1
  convert h2 using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists, domRestrict_apply,
    exists_and_left, exists_prop, exists_eq_right_right]
  exact and_comm

/-- The preimage of a null set is null. -/
theorem volume_inter_preimage_null {f : Sp 3 → Tgt 3} {f' : Sp 3 → Mat 3 3} {s : Set (Sp 3)}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hdet : ∀ x ∈ s, (f' x).det ≠ 0) (hinj : InjOn f s) {Z : Set (Tgt 3)} (hZ : volume Z = 0) :
    volume (s ∩ f ⁻¹' Z) = 0 := by
  obtain ⟨Z', hZZ', hZ'm, hZ'0⟩ := exists_measurable_superset_of_null hZ
  refine measure_mono_null (inter_subset_inter_right s (preimage_mono hZZ')) ?_
  set E := s ∩ f ⁻¹' Z' with hE
  have hc : ContinuousOn f s := fun x hx => (hf' x hx).continuousWithinAt
  have hEm : MeasurableSet E := measurableSet_inter_preimage hs hc hZ'm
  have hE' : ∀ x ∈ E, HasFDerivWithinAt f (f' x) E x := fun x hx =>
    (hf' x hx.1).mono inter_subset_left
  have h1 := lintegral_abs_det_fderiv_eq_addHaar_image volume hEm hE' (hinj.mono inter_subset_left)
  have h2 : volume (f '' E) = 0 := measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx.2) hZ'0
  rw [h2, lintegral_eq_zero_iff' (aemeasurable_ofReal_abs_det_fderivWithin volume hEm hE')] at h1
  rw [← Measure.restrict_apply_self]
  refine measure_mono_null (fun x hx => ?_) h1
  simp only [mem_compl_iff, mem_ofPred_eq, Pi.zero_apply, ENNReal.ofReal_eq_zero, not_le]
  exact abs_pos.2 (hdet x hx.1)

/-- The number of sets `s n` whose image contains `y`. -/
noncomputable def mult (f : Sp 3 → Tgt 3) (s : ℕ → Set (Sp 3)) (y : Tgt 3) : ℝ≥0∞ :=
  ∑' n, (f '' s n).indicator 1 y

theorem mult_eq_one {f : Sp 3 → Tgt 3} {s : ℕ → Set (Sp 3)} {y : Tgt 3} (h : mult f s y = 1) :
    ∃ n, y ∈ f '' s n ∧ ∀ k, y ∈ f '' s k → k = n := by
  have h1 : ∃ n, y ∈ f '' s n := by
    by_contra! hne
    rw [mult, ENNReal.tsum_eq_zero.2 fun n => indicator_of_notMem (hne n) _] at h
    exact zero_ne_one h
  obtain ⟨n, hn⟩ := h1
  refine ⟨n, hn, fun k hk => ?_⟩
  by_contra hne
  have h2 := ENNReal.sum_le_tsum (f := fun n => (f '' s n).indicator (1 : Tgt 3 → ℝ≥0∞) y) {k, n}
  rw [Finset.sum_pair hne, indicator_of_mem hk, indicator_of_mem hn] at h2
  change (1 : ℝ≥0∞) + 1 ≤ mult f s y at h2
  rw [h] at h2
  norm_num at h2

theorem withDensity_mult {f : Sp 3 → Tgt 3} {s : ℕ → Set (Sp 3)}
    (hs : ∀ n, MeasurableSet (f '' s n)) :
    volume.withDensity (mult f s) = Measure.sum fun n => volume.restrict (f '' s n) := by
  have e : mult f s = ∑' n, (f '' s n).indicator 1 := by
    funext y
    exact (tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)).symm
  rw [e, withDensity_tsum fun n => measurable_one.indicator (hs n)]
  congr 1; funext n
  exact withDensity_indicator_one (hs n)

theorem measurable_mult {f : Sp 3 → Tgt 3} {s : ℕ → Set (Sp 3)}
    (hs : ∀ n, MeasurableSet (f '' s n)) : Measurable (mult f s) :=
  Measurable.tsum fun n => measurable_one.indicator (hs n)

theorem HomotopicId.isCompact_preimage (hn : HomotopicId Ω Y h) (hc : ContinuousOn h Ω)
    {K : Set (Sp 3)} (hKY : K ⊆ Y) (hK : IsCompact K) : IsCompact (Ω ∩ h ⁻¹' K) := by
  obtain ⟨L, hLΩ, hL, hLK⟩ := hn.proper K hKY hK
  have e : Ω ∩ h ⁻¹' K = L ∩ h ⁻¹' K := by
    ext x
    exact ⟨fun hx => ⟨mem_of_segment hLK hx.1 hx.2, hx.2⟩, fun hx => ⟨hLΩ hx.1, hx.2⟩⟩
  rw [e]
  exact hL.of_isClosed_subset
    ((hc.mono hLΩ).preimage_isClosed_of_isClosed hL.isClosed hK.isClosed) inter_subset_left

theorem integrableOn_det_of_memLp {S : Set (Sp 3)} (hS : IsCompact S) (hr3 : 3 ≤ r)
    (h2 : MemLp Dh r (volume.restrict S)) : IntegrableOn (fun x => (Dh x).det) S := by
  have := isFiniteMeasure_compact hS
  have m2 : MemLp Dh 3 (volume.restrict S) := h2.mono_exponent hr3
  have i2 : Integrable (fun x => ‖Dh x‖ ^ (3 : ℕ)) (volume.restrict S) := by
    simpa using m2.integrable_norm_pow (by norm_num)
  exact Integrable.mono' (i2.const_mul 6) (continuous_clmDet.comp_aestronglyMeasurable m2.1)
    (Eventually.of_forall fun x => abs_det_le (Dh x))

/-- **Injectivity almost everywhere.** -/
theorem exists_invData {p : ℝ} (hp : 3 < p) (hn : HomotopicId Ω Y h)
    (hw : WLoc (ENNReal.ofReal p) Ω h Dh) (hdet : ∀ᵐ x ∂volume.restrict Ω, 0 < (Dh x).det) :
    ∃ D v, InvData (ENNReal.ofReal p) (Ω ∩ h ⁻¹' Y) Y h Dh D v := by
  have f1 := fact_one_lt (show 1 < p by linarith)
  have f2 := fact_ne_top (p := p)
  have hr3 : 3 ≤ ENNReal.ofReal p := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]; exact ENNReal.ofReal_le_ofReal hp.le
  have hΩ := hn.isOpen_dom
  have hY := hn.isOpen_img
  -- a measurable set of full measure where `h` is differentiable
  obtain ⟨Z, hZs, hZm, hZ0⟩ := exists_measurable_superset_of_null
    ((ae_restrict_iff' hΩ.measurableSet).1
      ((hw.ae_hasFDerivAt (by exact_mod_cast hp) hΩ).and hdet))
  set O := Ω ∩ h ⁻¹' Y with hO
  have hOo : IsOpen O := hw.cont.isOpen_inter_preimage hΩ hY
  set D₀ := O \ Z with hD₀
  have hD₀m : MeasurableSet D₀ := hOo.measurableSet.diff hZm
  have hP : ∀ x ∈ D₀, HasFDerivAt h (Dh x) x ∧ 0 < (Dh x).det := by
    intro x hx
    by_contra hne
    exact hx.2 (hZs fun hcon => hne (hcon hx.1.1))
  have hcD : ContinuousOn h D₀ := hw.cont.mono fun x hx => hx.1.1
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_injOn_partition (s := D₀)
    (fun x hx => (hP x hx).1.hasFDerivWithinAt) fun x hx => (hP x hx).2.ne'
  set s : ℕ → Set (Sp 3) := fun n => D₀ ∩ t n with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n => hD₀m.inter (t2 n)
  have hsd : Pairwise (Disjoint on s) := fun i j hij =>
    (t1 hij).mono inter_subset_right inter_subset_right
  have hsU : ⋃ n, s n = D₀ := by
    rw [hs, ← inter_iUnion]; exact inter_eq_self_of_subset_left t3
  have hder : ∀ n, ∀ x ∈ s n, HasFDerivWithinAt h (Dh x) (s n) x := fun n x hx =>
    (hP x hx.1).1.hasFDerivWithinAt
  have him : ∀ n, MeasurableSet (h '' s n) := fun n =>
    measurable_image_of_fderivWithin (hsm n) (hder n) (t4 n)
  set μ : Measure (Tgt 3) := Measure.sum fun n => volume.restrict (h '' s n) with hμ
  have hμN : volume.withDensity (mult h s) = μ := withDensity_mult him
  have hNm : Measurable (mult h s) := measurable_mult him
  -- the measure `μ` is finite on the compact subsets of `Y`
  have hμK : ∀ K ⊆ Y, IsCompact K → μ K < ⊤ := by
    intro K hKY hK
    have hC := hn.isCompact_preimage hw.cont hKY hK
    have hi := integrableOn_det_of_memLp hC hr3 (hw.memLp _ inter_subset_left hC)
    have hEm : ∀ n, MeasurableSet (s n ∩ h ⁻¹' K) := fun n =>
      measurableSet_inter_preimage (hsm n) (hcD.mono inter_subset_left) hK.measurableSet
    have e1 : ∀ n, volume.restrict (h '' s n) K
        = ∫⁻ x in s n ∩ h ⁻¹' K, ENNReal.ofReal |(Dh x).det| := by
      intro n
      rw [Measure.restrict_apply hK.measurableSet, lintegral_abs_det_fderiv_eq_addHaar_image volume
        (hEm n) (fun x hx => (hder n x hx.1).mono inter_subset_left)
        ((t4 n).mono inter_subset_left)]
      congr 1
      ext y; constructor
      · rintro ⟨hy, x, hx, rfl⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨hy, x, hx, rfl⟩
    rw [hμ, Measure.sum_apply _ hK.measurableSet]
    simp only [e1]
    rw [← lintegral_iUnion hEm fun i j hij =>
      (hsd hij).mono inter_subset_left inter_subset_left]
    refine (lintegral_mono_set (t := Ω ∩ h ⁻¹' K) (iUnion_subset fun n x hx =>
      ⟨hx.1.1.1.1, hx.2⟩)).trans_lt ?_
    have := hi.2
    rw [hasFiniteIntegral_iff_norm] at this
    exact this
  have hNK : ∀ K ⊆ Y, IsCompact K → ∫⁻ y in K, mult h s y < ⊤ := by
    intro K hKY hK
    have := hμK K hKY hK
    rwa [← hμN, withDensity_apply _ hK.measurableSet] at this
  have hNfin : ∀ᵐ y : Tgt 3, mult h s y < ⊤ := by
    have h1 : ∀ᵐ y ∂volume.restrict Y, mult h s y < ⊤ :=
      ae_restrict_of_locally hY fun K hK hKY => ae_lt_top hNm (hNK K hKY hK).ne
    filter_upwards [(ae_restrict_iff' hY.measurableSet).1 h1] with y hy
    by_cases hyY : y ∈ Y
    · exact hy hyY
    · have : mult h s y = 0 := ENNReal.tsum_eq_zero.2 fun n => indicator_of_notMem (by
        rintro ⟨x, hx, rfl⟩; exact hyY hx.1.1.2) _
      rw [this]; exact ENNReal.zero_lt_top
  -- the multiplicity is one
  have hint : ∀ φ : Tgt 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Y →
      Integrable φ μ ∧ ∫ y, φ y ∂μ = ∫ y, φ y := by
    intro φ h1 h2 h3
    have hK := h2.isCompact
    obtain ⟨C, hC⟩ := h1.continuous.bounded_above_of_compact_support h2
    have φ0 : ∀ y ∉ tsupport φ, φ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
    have i1 : Integrable φ μ := by
      have : IntegrableOn φ (tsupport φ) μ := Measure.integrableOn_of_bounded (M := C)
        (hμK _ h3 hK).ne h1.continuous.aestronglyMeasurable (Eventually.of_forall hC)
      exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport φ)).1 this
    refine ⟨i1, ?_⟩
    have hCc := hn.isCompact_preimage hw.cont h3 hK
    have i2 : IntegrableOn (fun x => |(Dh x).det| • φ (h x)) D₀ := by
      have i3 : IntegrableOn (fun x => |(Dh x).det| • φ (h x)) (Ω ∩ h ⁻¹' tsupport φ) := by
        refine Integrable.smul_bdd (integrableOn_det_of_memLp hCc hr3
          (hw.memLp _ inter_subset_left hCc)).abs C ?_ (Eventually.of_forall fun x => hC _)
        have hφh : ContinuousOn (fun x => φ (h x)) (Ω ∩ h ⁻¹' tsupport φ) :=
          h1.continuous.comp_continuousOn (hw.cont.mono inter_subset_left)
        exact hφh.aestronglyMeasurable hCc.measurableSet
      exact i3.of_forall_sdiff_eq_zero hD₀m fun x hx => by
        rw [φ0 (h x) fun h' => hx.2 ⟨hx.1.1.1, h'⟩, smul_zero]
    calc ∫ y, φ y ∂μ = ∑' n, ∫ y in h '' s n, φ y := integral_sum_measure i1
      _ = ∑' n, ∫ x in s n, |(Dh x).det| • φ (h x) := by
          congr 1; funext n
          exact integral_image_eq_integral_abs_det_fderiv_smul volume (hsm n) (hder n) (t4 n) _
      _ = ∫ x in D₀, |(Dh x).det| • φ (h x) := by
          rw [← integral_iUnion hsm hsd (by rwa [hsU]), hsU]
      _ = ∫ x in D₀, φ (h x) * (Dh x).det := setIntegral_congr_fun hD₀m fun x hx => by
          simp only [abs_of_pos (hP x hx).2, smul_eq_mul, mul_comm]
      _ = ∫ x in Ω, φ (h x) * (Dh x).det := by
          refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.measurableSet.nullMeasurableSet
            (fun x hx => hx.1.1) ?_).symm
          have hZ' : ∀ᵐ x : Sp 3, x ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ0
          filter_upwards [hZ'] with x hxZ hx
          rw [φ0 (h x) fun h' => hx.2 ⟨⟨hx.1, h3 h'⟩, hxZ⟩, zero_mul]
      _ = ∫ y, φ y := degree_integral hr3 hn hw h1 h2 h3
  have hone : ∀ᵐ y : Tgt 3, y ∈ Y → mult h s y = 1 := by
    have hli : LocallyIntegrableOn (fun y => (mult h s y).toReal - 1) Y := by
      rw [locallyIntegrableOn_iff hY.isLocallyClosed]
      intro K hKY hK
      have := isFiniteMeasure_compact hK
      exact (integrable_toReal_of_lintegral_ne_top hNm.aemeasurable (hNK K hKY hK).ne).sub
        (integrable_const _)
    have h1 := hY.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli fun φ h1 h2 h3 => by
      obtain ⟨j1, j2⟩ := hint φ h1 h2 h3
      have j3 : Integrable φ := h1.continuous.integrable_of_hasCompactSupport h2
      rw [← hμN, integrable_withDensity_iff_integrable_smul₀' hNm.aemeasurable hNfin] at j1
      rw [← hμN, integral_withDensity_eq_integral_toReal_smul₀ hNm.aemeasurable hNfin] at j2
      have e : (fun y => φ y • ((mult h s y).toReal - 1))
          = fun y => (mult h s y).toReal • φ y - φ y := by
        funext y; simp only [smul_eq_mul]; ring
      rw [e, integral_sub j1 j3, j2, sub_self]
    filter_upwards [h1] with y hy hyY
    have h2 : (mult h s y).toReal = 1 := by linarith [hy hyY]
    exact (ENNReal.toReal_eq_one_iff _).1 h2
  -- the final set
  obtain ⟨Z₁, hZ₁s, hZ₁m, hZ₁0⟩ := exists_measurable_superset_of_null hone
  have hN1 : ∀ y ∈ Y, y ∉ Z₁ → mult h s y = 1 := by
    intro y hy hyZ
    by_contra hne
    exact hyZ (hZ₁s fun hcon => hne (hcon hy))
  have hpre : volume (D₀ ∩ h ⁻¹' Z₁) = 0 := by
    have e : D₀ ∩ h ⁻¹' Z₁ = ⋃ n, s n ∩ h ⁻¹' Z₁ := by rw [← iUnion_inter, hsU]
    rw [e, measure_iUnion_null_iff]
    exact fun n => volume_inter_preimage_null (hsm n) (hder n) (fun x hx => (hP x hx.1).2.ne')
      (t4 n) hZ₁0
  set D := D₀ \ (D₀ ∩ h ⁻¹' Z₁) with hD
  have hinj : InjOn h D := by
    intro x hx x' hx' he
    have hy := hN1 (h x) hx.1.1.2 fun h' => hx.2 ⟨hx.1, h'⟩
    obtain ⟨n, -, hn'⟩ := mult_eq_one hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hsU.symm ▸ hx.1 : x ∈ ⋃ n, s n)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsU.symm ▸ hx'.1 : x' ∈ ⋃ n, s n)
    have h1 := hn' i ⟨x, hi, rfl⟩
    have h2 := hn' j ⟨x', hj, he.symm⟩
    subst h1; subst h2
    exact t4 _ hi hj he
  refine ⟨D, invFunOn h D, ⟨hw.mono inter_subset_left, fun x hx => hx.1.1,
    hD₀m.diff (measurableSet_inter_preimage hD₀m hcD hZ₁m), ?_, fun x hx => (hP x hx.1).1,
    fun x hx => (hP x hx.1).2, hinj, ?_, fun K hKY hK => ?_, hinj.leftInvOn_invFunOn⟩⟩
  · refine measure_mono_null (t := Z ∪ (D₀ ∩ h ⁻¹' Z₁)) (fun x hx => ?_)
      (measure_union_null hZ0 hpre)
    by_cases hxZ : x ∈ Z
    · exact Or.inl hxZ
    · by_contra hne
      exact hx.2 ⟨⟨hx.1, hxZ⟩, fun h' => hne (Or.inr h')⟩
  · refine measure_mono_null (fun y hy => ?_) hZ₁0
    by_contra hyZ
    obtain ⟨n, ⟨x, hx, rfl⟩, -⟩ := mult_eq_one (hN1 y hy.1 hyZ)
    exact hy.2 ⟨x, ⟨hx.1, fun h' => hyZ h'.2⟩, rfl⟩
  · have e : O ∩ h ⁻¹' K = Ω ∩ h ⁻¹' K := by
      ext x
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hKY hx.2⟩, hx.2⟩⟩
    rw [e]; exact hn.isCompact_preimage hw.cont hKY hK

end Degree

end DetCofPos
