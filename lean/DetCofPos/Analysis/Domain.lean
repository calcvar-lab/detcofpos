import DetCofPos.Analysis.Degree

/-!
# Invariance of domain in dimensions two and three

An injective continuous map of an open subset of `ℝ³` into `ℝ³` is open, and so is an injective
continuous map of an open subset of the plane into the plane.

* `exists_near_of_smooth`: a smooth map at bounded distance from the identity has a dense image.
  This follows from the integral formula of degree one, `degree_integral`.
* `exists_zero`: a continuous map `g` of the closed ball of radius `r` with `|g x - x| ≤ r` has a
  zero. This is a form of Brouwer's fixed point theorem.
* `mem_interior_image`: invariance of domain in `ℝ³`. The proof is the one of Kulpa and Tao: the
  inverse map is approximated by a map without zeros.
* `isOpen_image_three`, `isOpen_image_two`: the two statements for open sets.

The norm of `Sp 3` is the maximum norm, so the balls of this file are cubes. No cited result is
used.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- The image of a smooth map at bounded distance from the identity meets every ball. -/
theorem exists_near_of_smooth {h : Sp 3 → Sp 3} (hs : ContDiff ℝ (⊤ : ℕ∞) h) {M : ℝ}
    (hM : ∀ x, ‖h x - x‖ ≤ M) (y₀ : Sp 3) {ε : ℝ} (hε : 0 < ε) : ∃ x, h x ∈ ball y₀ ε := by
  by_contra! hno
  have : Fact ((1 : ℝ≥0∞) < 3) := ⟨by norm_num⟩
  have : Fact ((3 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hn : HomotopicId univ univ h := by
    refine ⟨isOpen_univ, isOpen_univ, subset_rfl, fun K _ hK => ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨closedBall 0 (R + M), subset_univ _, isCompact_closedBall _ _, fun x _ t ht hx => ?_⟩
    have h1 := hR hx
    rw [mem_closedBall_zero_iff] at h1 ⊢
    have h2 : ‖t • (h x - x)‖ ≤ M := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖h x - x‖ ≤ 1 * M := mul_le_mul ht.2 (hM x) (norm_nonneg _) zero_le_one
        _ = M := one_mul _
    calc ‖x‖ = ‖(x + t • (h x - x)) - t • (h x - x)‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + t • (h x - x)‖ + ‖t • (h x - x)‖ := norm_sub_le _ _
      _ ≤ R + M := add_le_add h1 h2
  let f : ContDiffBump y₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have h1 := degree_integral (r := 3) le_rfl hn
    (wloc_of_contDiff 3 univ (hs.of_le (by exact_mod_cast le_top))) f.contDiff f.hasCompactSupport
    (subset_univ _)
  have h2 : ∫ x in univ, f (h x) * (fderiv ℝ h x).det = 0 := by
    have h3 : ∀ x, f (h x) = 0 := fun x => f.zero_of_le_dist (not_lt.1 (hno x))
    simp [h3]
  rw [h2] at h1
  exact f.integral_pos.ne h1

/-! ### The retraction on a cube -/

/-- The retraction of `ℝ³` on the cube `[-r, r]³`. -/
def clamp (r : ℝ) (x : Sp 3) : Sp 3 := fun i => max (-r) (min (x i) r)

theorem clamp_mem {r : ℝ} (hr : 0 < r) (x : Sp 3) : clamp r x ∈ closedBall (0 : Sp 3) r := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clamp_of_mem {r : ℝ} {x : Sp 3} (hx : x ∈ closedBall (0 : Sp 3) r) : clamp r x = x := by
  have hr : 0 ≤ r := (norm_nonneg x).trans (mem_closedBall_zero_iff.1 hx)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr] at hx
  funext i
  have h := abs_le.1 (hx i)
  simp only [clamp]
  rw [min_eq_left h.2, max_eq_right h.1]

theorem uniformContinuous_clamp (r : ℝ) : UniformContinuous (clamp r) := by
  have h : LipschitzWith 1 (clamp r) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    refine le_trans ?_ (dist_le_pi_dist x y i)
    simp only [clamp, Real.dist_eq]
    have h1 := abs_max_sub_max_le_max (-r) (min (x i) r) (-r) (min (y i) r)
    have h2 := abs_min_sub_min_le_max (x i) r (y i) r
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min (x i) r - min (y i) r))] at h1
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg (x i - y i))] at h2
    exact h1.trans h2
  exact h.uniformContinuous

/-- A map continuous on a cube is uniformly continuous after composition with the retraction. -/
theorem uniformContinuous_comp_clamp {r : ℝ} (hr : 0 < r) {k : Sp 3 → Sp 3}
    (hk : ContinuousOn k (closedBall 0 r)) : UniformContinuous fun x => k (clamp r x) := by
  have : CompactSpace (closedBall (0 : Sp 3) r) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have h1 : UniformContinuous ((closedBall (0 : Sp 3) r).domRestrict k) :=
    CompactSpace.uniformContinuous_of_continuous (continuousOn_iff_continuous_domRestrict.1 hk)
  have h2 : UniformContinuous fun x => (⟨clamp r x, clamp_mem hr x⟩ : closedBall (0 : Sp 3) r) :=
    (uniformContinuous_clamp r).subtype_mk _
  exact h1.comp h2

/-! ### Brouwer's theorem -/

/-- **A form of Brouwer's fixed point theorem.** A continuous map `g` of the closed ball of radius
`r` with `|g x - x| ≤ r` has a zero. -/
theorem exists_zero {r : ℝ} (hr : 0 < r) {g : Sp 3 → Sp 3} (hg : ContinuousOn g (closedBall 0 r))
    (h : ∀ x ∈ closedBall (0 : Sp 3) r, ‖g x - x‖ ≤ r) :
    ∃ x ∈ closedBall (0 : Sp 3) r, g x = 0 := by
  by_contra! hno
  set k : Sp 3 → Sp 3 := fun x => g (clamp r x) - clamp r x with hk
  have hku : UniformContinuous k :=
    uniformContinuous_comp_clamp (k := fun x => g x - x) hr (hg.sub continuousOn_id)
  have hkr : ∀ x, ‖k x‖ ≤ r := fun x => h _ (clamp_mem hr x)
  -- `x + k x` never vanishes
  have hne : ∀ x, x + k x ≠ 0 := by
    intro x hx
    have h1 : k x = -x := (neg_eq_of_add_eq_zero_right hx).symm
    have h2 : x ∈ closedBall (0 : Sp 3) r := by
      rw [mem_closedBall_zero_iff, ← norm_neg, ← h1]; exact hkr x
    have h3 : g x = 0 := by
      have h4 : k x = g x - x := by simp only [hk]; rw [clamp_of_mem h2]
      have h5 : x + (g x - x) = 0 := by rw [← h4]; exact hx
      simpa using h5
    exact hno x h2 h3
  have hHc : Continuous fun x => x + k x := continuous_id.add hku.continuous
  obtain ⟨η, hη, hηr, hlow⟩ : ∃ η > 0, η ≤ r ∧ ∀ x, η ≤ ‖x + k x‖ := by
    obtain ⟨x₀, -, h0⟩ := (isCompact_closedBall (0 : Sp 3) (2 * r)).exists_isMinOn
      ⟨0, mem_closedBall_self (by linarith)⟩ hHc.norm.continuousOn
    refine ⟨min ‖x₀ + k x₀‖ r, lt_min (norm_pos_iff.2 (hne x₀)) hr, min_le_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ closedBall (0 : Sp 3) (2 * r)
    · exact (min_le_left _ _).trans (h0 hx)
    · rw [mem_closedBall_zero_iff, not_le] at hx
      refine (min_le_right _ _).trans ?_
      have h1 := norm_sub_le (x + k x) (k x)
      rw [add_sub_cancel_right] at h1
      linarith [hkr x]
  obtain ⟨k', hk's, hk'⟩ := hku.exists_contDiff_dist_le (half_pos hη)
  obtain ⟨x, hx⟩ := exists_near_of_smooth (h := fun x => x + k' x) (contDiff_id.add hk's)
    (M := r + η / 2) (fun x => by
      rw [add_sub_cancel_left]
      have h1 := norm_sub_norm_le (k' x) (k x)
      have h2 := hk' x
      rw [dist_eq_norm] at h2
      linarith [hkr x]) 0 (half_pos hη)
  rw [mem_ball_zero_iff] at hx
  have h1 := hlow x
  have h2 := hk' x
  rw [dist_eq_norm] at h2
  have h3 : ‖x + k x‖ ≤ ‖x + k' x‖ + ‖k' x - k x‖ := by
    calc ‖x + k x‖ = ‖(x + k' x) - (k' x - k x)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  linarith

/-! ### Invariance of domain -/

/-- Invariance of domain, for a ball centred at the origin. -/
theorem mem_interior_image_zero {f : Sp 3 → Sp 3} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall 0 r)) (hi : InjOn f (closedBall 0 r)) :
    f 0 ∈ interior (f '' closedBall 0 r) := by
  by_contra hno
  have h0 : (0 : Sp 3) ∈ closedBall (0 : Sp 3) r := mem_closedBall_self hr.le
  have hcomp : CompactSpace (closedBall (0 : Sp 3) r) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hK : IsCompact (f '' closedBall 0 r) := (isCompact_closedBall _ _).image_of_continuousOn hc
  -- a continuous extension of the inverse map
  obtain ⟨G, hG⟩ : ∃ G : C(Sp 3, Sp 3), ∀ x ∈ closedBall (0 : Sp 3) r, G (f x) = x := by
    have he : IsClosedEmbedding ((closedBall (0 : Sp 3) r).domRestrict f) :=
      (continuousOn_iff_continuous_domRestrict.1 hc).isClosedEmbedding
        (injOn_iff_injective.1 hi)
    obtain ⟨G, hG⟩ := ContinuousMap.exists_extension he
      (⟨Subtype.val, continuous_subtype_val⟩ : C(closedBall (0 : Sp 3) r, Sp 3))
    exact ⟨G, fun x hx => congrArg (fun φ => φ ⟨x, hx⟩) hG⟩
  have hG0 : G (f 0) = 0 := hG 0 h0
  obtain ⟨ε, hε, hεG⟩ : ∃ ε > 0, ∀ y, dist y (f 0) < 3 * ε → ‖G y‖ < r / 10 := by
    obtain ⟨ε, hε, h1⟩ := Metric.continuousAt_iff.1 G.continuous.continuousAt (r / 10)
      (by positivity : 0 < r / 10)
    refine ⟨ε / 3, by positivity, fun y hy => ?_⟩
    have := h1 (show dist y (f 0) < ε by linarith)
    rwa [hG0, dist_zero_right] at this
  -- a point `c` near `f 0`, outside the image
  obtain ⟨c, hcK, hc0⟩ : ∃ c ∉ f '' closedBall 0 r, dist c (f 0) < ε := by
    by_contra! h1
    refine hno (mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ⟨ε, hε, fun y hy => ?_⟩))
    by_contra h2
    exact absurd hy (not_lt.2 (h1 y h2))
  have hcne : ∀ y ∈ f '' closedBall 0 r, ‖y - c‖ ≠ 0 := fun y hy h1 =>
    hcK (sub_eq_zero.1 (norm_eq_zero.1 h1) ▸ hy)
  -- the inverse map is bounded below away from `c`
  obtain ⟨δ, hδ, hδr, hlow⟩ : ∃ δ > 0, δ ≤ r / 10 ∧
      ∀ y ∈ f '' closedBall 0 r, ε ≤ ‖y - c‖ → δ ≤ ‖G y‖ := by
    have hS : IsCompact (f '' closedBall 0 r ∩ {y | ε ≤ ‖y - c‖}) :=
      hK.inter_right (isClosed_le continuous_const (by fun_prop))
    have hpos : ∀ y ∈ f '' closedBall 0 r ∩ {y | ε ≤ ‖y - c‖}, 0 < ‖G y‖ := by
      rintro _ ⟨⟨x, hx, rfl⟩, h1⟩
      rw [hG x hx, norm_pos_iff]
      rintro rfl
      rw [mem_ofPred_eq, ← dist_eq_norm, dist_comm] at h1
      exact absurd hc0 (not_lt.2 h1)
    rcases (f '' closedBall 0 r ∩ {y | ε ≤ ‖y - c‖}).eq_empty_or_nonempty with h1 | h1
    · exact ⟨r / 10, by positivity, le_rfl, fun y hy h2 =>
        absurd h1 (Nonempty.ne_empty ⟨y, hy, h2⟩)⟩
    · obtain ⟨y₀, hy₀, h2⟩ := hS.exists_isMinOn h1 G.continuous.norm.continuousOn
      exact ⟨min ‖G y₀‖ (r / 10), lt_min (hpos y₀ hy₀) (by positivity), min_le_right _ _,
        fun y hy h3 => (min_le_left _ _).trans (h2 ⟨hy, h3⟩)⟩
  -- a smooth approximation of `G` on a large ball
  obtain ⟨R, hR, hKR, hcR⟩ : ∃ R > 0, f '' closedBall 0 r ⊆ closedBall 0 R ∧
      closedBall c ε ⊆ closedBall 0 R := by
    obtain ⟨R₁, h1⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨R₂, h2⟩ := (isBounded_closedBall (x := c) (r := ε)).subset_closedBall 0
    exact ⟨max (max R₁ R₂) 1, lt_max_of_lt_right one_pos,
      h1.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _))),
      h2.trans (closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_left _ _)))⟩
  obtain ⟨P, hPs, hP⟩ := (uniformContinuous_comp_clamp hR
    G.continuous.continuousOn).exists_contDiff_dist_le (by positivity : 0 < δ / 4)
  have hP' : ∀ y ∈ closedBall (0 : Sp 3) R, ‖P y - G y‖ < δ / 4 := fun y hy => by
    have h1 := hP y
    rwa [clamp_of_mem hy, dist_eq_norm] at h1
  -- a small vector that is not a value of `P` on the sphere
  obtain ⟨v, hv, hvS⟩ : ∃ v ∈ ball (0 : Sp 3) (δ / 4), v ∉ P '' sphere c ε := by
    by_contra! h1
    have h2 : volume (P '' sphere c ε) = 0 :=
      LocLip.volume_image_null (Ω := univ) (fun x _ => (hPs.of_le (by exact_mod_cast le_top :
        (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).locallyLipschitz x) (subset_univ _)
        (Measure.addHaar_sphere volume c ε)
    exact (measure_ball_pos volume (0 : Sp 3) (by positivity : 0 < δ / 4)).ne'
      (measure_mono_null h1 h2)
  rw [mem_ball_zero_iff] at hv
  -- the map without zeros
  set Φ : Sp 3 → Sp 3 := fun y => c + max (ε / ‖y - c‖) 1 • (y - c) with hΦ
  have hΦc : ContinuousOn Φ (f '' closedBall 0 r) := by
    have h1 : ContinuousOn (fun y : Sp 3 => ε / ‖y - c‖) (f '' closedBall 0 r) :=
      continuousOn_const.div (by fun_prop) hcne
    have h2 : ContinuousOn (fun y : Sp 3 => y - c) (f '' closedBall 0 r) := by fun_prop
    exact continuousOn_const.add ((h1.sup continuousOn_const).smul h2)
  have hfar : ∀ y ∈ f '' closedBall 0 r, ε ≤ ‖y - c‖ → Φ y = y := by
    intro y hy h1
    have h2 : 0 < ‖y - c‖ := hε.trans_le h1
    simp only [hΦ]
    rw [max_eq_right ((div_le_one h2).2 h1), one_smul, add_sub_cancel]
  have hnear : ∀ y ∈ f '' closedBall 0 r, ‖y - c‖ < ε → ‖Φ y - c‖ = ε := by
    intro y hy h1
    have h2 : 0 < ‖y - c‖ := (norm_nonneg _).lt_of_ne' (hcne y hy)
    simp only [hΦ]
    rw [max_eq_left ((one_le_div h2).2 h1.le), add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h2.ne']
  have key : ∀ x ∈ closedBall (0 : Sp 3) r, P (Φ (f x)) - v ≠ 0 ∧ ‖P (Φ (f x)) - v - x‖ ≤ r := by
    intro x hx
    have hy : f x ∈ f '' closedBall 0 r := mem_image_of_mem f hx
    rcases le_or_gt ε ‖f x - c‖ with h1 | h1
    · rw [hfar _ hy h1]
      have h2 := hP' _ (hKR hy)
      have h3 := hlow _ hy h1
      rw [hG x hx] at h2 h3
      have h4 : ‖P (f x) - v - x‖ < δ / 2 := by
        calc ‖P (f x) - v - x‖ = ‖(P (f x) - x) - v‖ := by congr 1; abel
          _ ≤ ‖P (f x) - x‖ + ‖v‖ := norm_sub_le _ _
          _ < δ / 2 := by linarith
      refine ⟨fun h5 => ?_, by linarith⟩
      rw [h5, zero_sub, norm_neg] at h4
      linarith
    · have h2 := hnear _ hy h1
      have h3 : Φ (f x) ∈ sphere c ε := by rw [mem_sphere_iff_norm]; exact h2
      have h4 := hP' _ (hcR (sphere_subset_closedBall h3))
      have h5 : ‖G (Φ (f x))‖ < r / 10 := by
        refine hεG _ ((dist_triangle _ c _).trans_lt ?_)
        rw [mem_sphere.1 h3]; linarith
      have h6 : ‖G (f x)‖ < r / 10 := by
        refine hεG _ ((dist_triangle _ c _).trans_lt ?_)
        rw [dist_eq_norm]; linarith
      rw [hG x hx] at h6
      refine ⟨fun h7 => hvS ⟨_, h3, sub_eq_zero.1 h7⟩, ?_⟩
      calc ‖P (Φ (f x)) - v - x‖ = ‖(P (Φ (f x)) - G (Φ (f x))) + G (Φ (f x)) - (v + x)‖ := by
            congr 1; abel
        _ ≤ ‖(P (Φ (f x)) - G (Φ (f x))) + G (Φ (f x))‖ + ‖v + x‖ := norm_sub_le _ _
        _ ≤ (‖P (Φ (f x)) - G (Φ (f x))‖ + ‖G (Φ (f x))‖) + (‖v‖ + ‖x‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ ≤ r := by linarith
  obtain ⟨x, hx, h1⟩ := exists_zero hr (g := fun x => P (Φ (f x)) - v)
    ((hPs.continuous.comp_continuousOn (hΦc.comp hc (mapsTo_image _ _))).sub continuousOn_const)
    fun x hx => (key x hx).2
  exact (key x hx).1 h1

/-- **Invariance of domain in dimension three.** -/
theorem mem_interior_image {f : Sp 3 → Sp 3} {a : Sp 3} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall a r)) (hi : InjOn f (closedBall a r)) :
    f a ∈ interior (f '' closedBall a r) := by
  have h1 : MapsTo (fun x => a + x) (closedBall (0 : Sp 3) r) (closedBall a r) := fun x hx => by
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_closedBall_iff_norm, add_sub_cancel_left]; exact hx
  have h2 := mem_interior_image_zero (f := fun x => f (a + x)) hr
    (hc.comp (by fun_prop) h1) fun x hx y hy h => add_left_cancel (hi (h1 hx) (h1 hy) h)
  rw [add_zero] at h2
  refine interior_mono ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, h1 hx, rfl⟩

/-- An injective continuous map of an open subset of `ℝ³` into `ℝ³` is open. -/
theorem isOpen_image_three {f : Sp 3 → Sp 3} {U : Set (Sp 3)} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨r, hr, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ha)
  exact mem_of_superset (mem_interior_iff_mem_nhds.1 (mem_interior_image hr (hc.mono h1)
    (hi.mono h1))) (image_mono h1)

/-- An injective continuous map of an open subset of the plane into the plane is open. -/
theorem isOpen_image_two {f : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  set π : Sp 3 → ℝ × ℝ := fun x => (x 0, x 1) with hπ
  have hπc : Continuous π := by fun_prop
  set F : Sp 3 → Sp 3 := fun x => ![(f (π x)).1, (f (π x)).2, x 2] with hF
  have hFc : ContinuousOn F (π ⁻¹' U) := by
    have h1 : ContinuousOn (fun x => f (π x)) (π ⁻¹' U) :=
      hc.comp hπc.continuousOn (mapsTo_preimage _ _)
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact h1.fst
    · exact h1.snd
    · exact (continuous_apply 2).continuousOn
  have hFi : InjOn F (π ⁻¹' U) := by
    intro x hx y hy h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 : x 2 = y 2 := congrFun h 2
    have h1 := hi hx hy (Prod.ext e0 e1)
    funext i
    fin_cases i
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1
    · exact e2
  have h1 := isOpen_image_three (hU.preimage hπc) hFc hFi
  have h2 : Continuous fun y : ℝ × ℝ => (![y.1, y.2, 0] : Sp 3) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  convert h1.preimage h2 using 1
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨![u.1, u.2, 0], hu, rfl⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨π x, hx, Prod.ext (congrFun h 0) (congrFun h 1)⟩

end DetCofPos
