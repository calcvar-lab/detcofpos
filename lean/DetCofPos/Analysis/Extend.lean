import DetCofPos.Analysis.LocLip

/-!
# Union of two open sets, and removal of a point

* `WLoc.union`: a map in `W^{1,p}_loc` of two open sets is in `W^{1,p}_loc` of the union.
* `hasWeakGrad_of_diff_zero`: in dimension three, a weak gradient on `Ω \ {0}` of a map continuous
  on `Ω`, integrable on the compact subsets of `Ω`, is a weak gradient on `Ω`. The cut-off
  functions `χ (y / ε)` have a gradient of size `1/ε` on a ball of volume `8 ε³`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

theorem memLp_union {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    {p : ℝ≥0∞} {f : X → E} {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h1 : MemLp f p (μ.restrict s)) (h2 : MemLp f p (μ.restrict t)) :
    MemLp f p (μ.restrict (s ∪ t)) := by
  have h3 : MemLp f p (μ.restrict (t \ s)) :=
    h2.mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
  rw [← memLp_indicator_iff_restrict (hs.union ht)]
  rw [← memLp_indicator_iff_restrict hs] at h1
  rw [← memLp_indicator_iff_restrict (ht.diff hs)] at h3
  rw [← union_sdiff_self, indicator_union_of_disjoint disjoint_sdiff_right]
  exact h1.add h3

/-- A Sobolev map on two open sets is a Sobolev map on the union. -/
theorem WLoc.union {N m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω₁ Ω₂ : Set (Sp N)} {u : Sp N → Tgt m}
    {g : Sp N → Mat m N} (h1 : IsOpen Ω₁) (h2 : IsOpen Ω₂) (hu1 : WLoc p Ω₁ u g)
    (hu2 : WLoc p Ω₂ u g) : WLoc p (Ω₁ ∪ Ω₂) u g := by
  have hc : ContinuousOn u (Ω₁ ∪ Ω₂) := by
    rintro x (hx | hx)
    · exact (hu1.cont.continuousAt (h1.mem_nhds hx)).continuousWithinAt
    · exact (hu2.cont.continuousAt (h2.mem_nhds hx)).continuousWithinAt
  have hm : ∀ K ⊆ Ω₁ ∪ Ω₂, IsCompact K → MemLp g p (volume.restrict K) := by
    intro K hK hKc
    obtain ⟨K₁, K₂, c1, c2, s1, s2, rfl⟩ := hKc.binary_compact_cover h1 h2 hK
    exact memLp_union c1.measurableSet c2.measurableSet (hu1.memLp _ s1 c1) (hu2.memLp _ s2 c2)
  refine ⟨hc, hm, hasWeakGrad_of_locally hc (fun K hK hKc => ?_) ?_⟩
  · have := isFiniteMeasure_compact hKc
    exact memLp_one_iff_integrable.1 ((hm K hK hKc).mono_exponent hp)
  · rintro x (hx | hx)
    · exact ⟨Ω₁, h1, hx, hu1.weak⟩
    · exact ⟨Ω₂, h2, hx, hu2.weak⟩

/-- The cut-off function `χ (y / ε)` and its derivative. -/
theorem fderiv_scaled {χ : Sp 3 → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (a : ℝ) (y v : Sp 3) :
    fderiv ℝ (fun y => χ (a • y)) y v = a * fderiv ℝ χ (a • y) v := by
  have h1 : HasFDerivAt (fun y : Sp 3 => a • y) (a • ContinuousLinearMap.id ℝ (Sp 3)) y :=
    (hasFDerivAt_id y).const_smul a
  have h2 := ((hχ.differentiable (by simp)) (a • y)).hasFDerivAt.comp y h1
  have h3 : fderiv ℝ (fun y => χ (a • y)) y
      = (fderiv ℝ χ (a • y)).comp (a • ContinuousLinearMap.id ℝ (Sp 3)) := h2.fderiv
  rw [h3]; simp

/-- **Removal of a point.** -/
theorem hasWeakGrad_of_diff_zero {m : ℕ} {Ω : Set (Sp 3)} {u : Sp 3 → Tgt m} {g : Sp 3 → Mat m 3}
    (hu : ContinuousOn u Ω) (hg : ∀ K ⊆ Ω, IsCompact K → IntegrableOn g K)
    (h : HasWeakGrad (Ω \ {0}) u g) : HasWeakGrad Ω u g := by
  intro ψ hψ hψc hψs v
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := exists_cutoff (N := 3) (K := {0}) (U := ball 0 1)
    isCompact_singleton isOpen_ball (singleton_subset_iff.2 (mem_ball_self one_pos))
  -- the scaled cut-off functions
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have e0 : ∀ n, 0 < e n := fun n => Nat.one_div_pos_of_nat
  have e1 : ∀ n, e n ≤ 1 := fun n => by
    rw [he]; simp only [one_div]
    exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have elim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set X : ℕ → Sp 3 → ℝ := fun n y => χ ((e n)⁻¹ • y) with hX
  have X1 : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (X n) := fun n => c1.comp (contDiff_const_smul _)
  have far : ∀ n, ∀ y : Sp 3, e n ≤ ‖y‖ → (e n)⁻¹ • y ∉ tsupport χ := by
    intro n y hy hcon
    have h1 := c3 hcon
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (e0 n)),
      inv_mul_lt_iff₀ (e0 n), mul_one] at h1
    linarith
  have X0 : ∀ n, ∀ y : Sp 3, e n ≤ ‖y‖ → X n y = 0 := fun n y hy =>
    image_eq_zero_of_notMem_tsupport (f := χ) (far n y hy)
  have DX0 : ∀ n, ∀ y : Sp 3, e n ≤ ‖y‖ → fderiv ℝ (X n) y v = 0 := fun n y hy => by
    have h1 : fderiv ℝ χ ((e n)⁻¹ • y) = 0 := by
      by_contra hne
      exact far n y hy (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
    rw [hX, fderiv_scaled c1, h1]; simp
  -- the bounds
  obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨Dψ, hDψ⟩ := (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψc.fderiv ℝ)
  obtain ⟨Dχ, hDχ⟩ := (c1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (c2.fderiv ℝ)
  obtain ⟨Cu, hCu⟩ := hψc.isCompact.exists_bound_of_continuousOn (hu.mono hψs)
  have Cψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  have Dψ0 : 0 ≤ Dψ := (norm_nonneg _).trans (hDψ 0)
  have Dχ0 : 0 ≤ Dχ := (norm_nonneg _).trans (hDχ 0)
  have hXle : ∀ n y, |X n y| ≤ 1 := fun n y => abs_le.2 ⟨by linarith [(c4 ((e n)⁻¹ • y)).1],
    (c4 _).2⟩
  -- the product with the cut-off function
  set P : ℕ → Sp 3 → ℝ := fun n y => X n y * ψ y with hP
  have P1 : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (P n) := fun n => (X1 n).mul hψ
  have P2 : ∀ n, tsupport (P n) ⊆ tsupport ψ := fun n => tsupport_mul_subset_right
  have dP : ∀ n y, fderiv ℝ (P n) y v = X n y * fderiv ℝ ψ y v + ψ y * fderiv ℝ (X n) y v := by
    intro n y
    have h1 := (((X1 n).differentiable (by simp)) y).hasFDerivAt.mul
      ((hψ.differentiable (by simp)) y).hasFDerivAt
    have h2 : fderiv ℝ (P n) y = X n y • fderiv ℝ ψ y + ψ y • fderiv ℝ (X n) y := h1.fderiv
    rw [h2]; simp
  have dPle : ∀ n y, |fderiv ℝ (P n) y v| ≤ (e n)⁻¹ * ((Dψ + Cψ * Dχ) * ‖v‖) := by
    intro n y
    have a0 : 1 ≤ (e n)⁻¹ := (one_le_inv₀ (e0 n)).2 (e1 n)
    have a1 : |fderiv ℝ ψ y v| ≤ Dψ * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hDψ y) (norm_nonneg v))
    have a2 : |fderiv ℝ (X n) y v| ≤ (e n)⁻¹ * (Dχ * ‖v‖) := by
      rw [hX, fderiv_scaled c1, abs_mul, abs_of_pos (inv_pos.2 (e0 n))]
      gcongr
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hDχ _) (norm_nonneg v))
    have a3 : |ψ y| ≤ Cψ := hCψ y
    rw [dP]
    calc |X n y * fderiv ℝ ψ y v + ψ y * fderiv ℝ (X n) y v|
        ≤ |X n y| * |fderiv ℝ ψ y v| + |ψ y| * |fderiv ℝ (X n) y v| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (Dψ * ‖v‖) + Cψ * ((e n)⁻¹ * (Dχ * ‖v‖)) := by
          gcongr
          exact hXle n y
      _ ≤ (e n)⁻¹ * (Dψ * ‖v‖) + Cψ * ((e n)⁻¹ * (Dχ * ‖v‖)) := by gcongr
      _ = _ := by ring
  -- integrability
  have m1 : MemLp u 1 (volume.restrict (tsupport ψ)) :=
    memLp_of_continuousOn hψc.isCompact (hu.mono hψs)
  have m2 : MemLp (fun y => g y v) 1 (volume.restrict (tsupport ψ)) :=
    (memLp_one_iff_integrable.2 (hg _ hψs hψc.isCompact)).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ (Tgt m) v)
  have P4 : ∀ n, HasCompactSupport (P n) := fun n =>
    hψc.of_isClosed_subset (isClosed_tsupport _) (P2 n)
  have int1 : ∀ φ : Sp 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ tsupport ψ → Integrable fun y => fderiv ℝ φ y v • u y := fun φ h1 h2 h3 =>
    integrable_smul_of_tsupport le_rfl (contDiff_fderiv_apply h1 v).continuous
      (h2.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset v))
      ((tsupport_fderiv_apply_subset v).trans h3) m1
  have int2 : ∀ φ : Sp 3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ tsupport ψ → Integrable fun y => φ y • g y v := fun φ h1 h2 h3 =>
    integrable_smul_of_tsupport le_rfl h1.continuous h2 h3 m2
  have i1 := int1 ψ hψ hψc le_rfl
  have i2 := int2 ψ hψ hψc le_rfl
  -- the identity for `ψ - P n`
  have key : ∀ n, (∫ y, fderiv ℝ ψ y v • u y) + ∫ y, ψ y • g y v
      = (∫ y, fderiv ℝ (P n) y v • u y) + ∫ y, P n y • g y v := by
    intro n
    have q1 : ContDiff ℝ (⊤ : ℕ∞) fun y => ψ y - P n y := hψ.sub (P1 n)
    have q2 : support (fun y => ψ y - P n y) ⊆ tsupport ψ := by
      intro y hy
      by_contra hne
      have h1 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hne
      exact hy (by simp [hP, h1])
    have q3 : tsupport (fun y => ψ y - P n y) ⊆ tsupport ψ :=
      closure_minimal q2 (isClosed_tsupport ψ)
    have q4 : HasCompactSupport fun y => ψ y - P n y :=
      hψc.of_isClosed_subset (isClosed_tsupport _) q3
    have q5 : tsupport (fun y => ψ y - P n y) ⊆ Ω \ {0} := by
      refine fun y hy => ⟨hψs (q3 hy), fun h0 => ?_⟩
      obtain rfl : y = 0 := h0
      have h1 : ∀ᶠ y : Sp 3 in 𝓝 0, X n y = 1 := by
        have h2 : ∀ᶠ y in 𝓝 (0 : Sp 3), χ y = 1 := by rwa [nhdsSet_singleton] at c5
        have h3 : Tendsto (fun y : Sp 3 => (e n)⁻¹ • y) (𝓝 0) (𝓝 0) := by
          have := (continuous_const_smul (e n)⁻¹ (T := Sp 3)).tendsto 0
          rwa [smul_zero] at this
        exact h3.eventually h2
      refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hy
      filter_upwards [h1] with y hy1
      simp [hP, hy1]
    have h1 := h _ q1 q4 q5 v
    have d1 : ∀ y, fderiv ℝ (fun y => ψ y - P n y) y v = fderiv ℝ ψ y v - fderiv ℝ (P n) y v := by
      intro y
      have := (((hψ.differentiable (by simp)) y).hasFDerivAt.sub
        (((P1 n).differentiable (by simp)) y).hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun y => ψ y - P n y) y = fderiv ℝ ψ y - fderiv ℝ (P n) y := this
      rw [h2]; rfl
    simp only [d1, sub_smul] at h1
    rw [integral_sub i1 (int1 _ (P1 n) (P4 n) (P2 n)),
      integral_sub i2 (int2 _ (P1 n) (P4 n) (P2 n))] at h1
    have h2 : ∀ a b c d : Tgt m, a - b = -(c - d) → a + c = b + d := fun a b c d hh => by
      have : a = b + -(c - d) := by rw [← hh]; abel
      rw [this]; abel
    exact h2 _ _ _ _ h1
  -- the two limits
  have l1 : Tendsto (fun n => ∫ y, fderiv ℝ (P n) y v • u y) atTop (𝓝 0) := by
    set C := (Dψ + Cψ * Dχ) * ‖v‖ with hC
    have hC0 : 0 ≤ C := by positivity
    have b1 : ∀ n, ‖∫ y, fderiv ℝ (P n) y v • u y‖ ≤ 8 * C * |Cu| * e n ^ 2 := by
      intro n
      have h0 : ∀ y ∉ ball (0 : Sp 3) (e n), fderiv ℝ (P n) y v • u y = 0 := by
        intro y hy
        have h1 : e n ≤ ‖y‖ := by rw [mem_ball_zero_iff] at hy; exact not_lt.1 hy
        rw [dP, X0 n y h1, DX0 n y h1]; simp
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
      have hvol : volume (ball (0 : Sp 3) (e n)) = ENNReal.ofReal ((2 * e n) ^ 3) := by
        rw [Real.volume_pi_ball _ (e0 n)]; simp
      have h2 : ∀ y ∈ ball (0 : Sp 3) (e n), ‖fderiv ℝ (P n) y v • u y‖ ≤ (e n)⁻¹ * C * |Cu| := by
        intro y _
        rw [norm_smul]
        by_cases hy : y ∈ tsupport ψ
        · have h3 := (hCu y hy).trans (le_abs_self Cu)
          have h4 := dPle n y
          rw [Real.norm_eq_abs]
          have h5 : 0 ≤ (e n)⁻¹ := (inv_pos.2 (e0 n)).le
          gcongr
        · have h3 : fderiv ℝ (P n) y v = 0 := by
            by_contra hne
            exact hy (P2 n (tsupport_fderiv_apply_subset v (subset_tsupport _ hne)))
          have h5 : 0 ≤ (e n)⁻¹ := (inv_pos.2 (e0 n)).le
          rw [h3, norm_zero, zero_mul]; positivity
      refine (norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.ofReal_lt_top)
        h2).trans (le_of_eq ?_)
      have h6 := e0 n
      rw [measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity)]
      field_simp; ring
    refine squeeze_zero_norm b1 ?_
    have := (elim.pow 2).const_mul (8 * C * |Cu|)
    simpa using this
  have l2 : Tendsto (fun n => ∫ y, P n y • g y v) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫ y, P n y • g y v) atTop (𝓝 (∫ _ : Sp 3, (0 : Tgt m))) := by
      refine tendsto_integral_of_dominated_convergence (fun y => ‖ψ y • g y v‖)
        (fun n => (int2 _ (P1 n) (P4 n) (P2 n)).1) i2.norm
        (fun n => Eventually.of_forall fun y => ?_) ?_
      · rw [norm_smul, norm_smul]
        gcongr
        rw [hP, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hXle n y)
      · have h2 : ∀ᵐ y : Sp 3, y ≠ 0 := by
          rw [ae_iff]; simp
        filter_upwards [h2] with y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [elim.eventually (gt_mem_nhds (norm_pos_iff.2 hy))] with n hn
        have : P n y = 0 := by rw [hP]; simp only [X0 n y (le_of_lt hn), zero_mul]
        rw [this, zero_smul]
    rwa [integral_zero] at h1
  have h3 : (∫ y, fderiv ℝ ψ y v • u y) + ∫ y, ψ y • g y v = 0 := by
    refine tendsto_nhds_unique (l := (atTop : Filter ℕ))
      (f := fun _ : ℕ => (∫ y, fderiv ℝ ψ y v • u y) + ∫ y, ψ y • g y v) tendsto_const_nhds ?_
    have h4 := l1.add l2
    rw [add_zero] at h4
    exact h4.congr fun n => (key n).symm
  exact eq_neg_of_add_eq_zero_left h3

end DetCofPos
