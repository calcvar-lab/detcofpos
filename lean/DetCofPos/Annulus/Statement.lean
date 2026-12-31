import DetCofPos.Annulus.Theorem
import DetCofPos.Growth
import DetCofPos.Checks

/-!
# Proposition 5.1 of [v2]

`annulusStatement`: the regions between the spheres `Σ_k` and `Σ_{k+1}` have charts onto the annulus
`{1 ≤ |z| ≤ 2}` with `log D_k ≤ C (1 + N_k + N_{k+1})²`, and the exterior region
`{|y| ≤ 0.93} \ inner Σ₀` has a chart onto `{1/2 ≤ |z| ≤ 0.93}` with `log D_* ≤ C (1 + N_0)²`.

The hypotheses are the spheres, triangulations and bicollars of a `Selection`, and the charts of the
balls `S_k ∪ inner S_k` of cost `exp (C N_k²)`, which are the conclusion of Proposition 4.1.

The proof differs from the one of the note: gauges of convex bodies replace the radial functions,
and a grid replaces the comparison of volumes. The exterior chart uses the round ball directly,
without a polyhedron. The constants are explicit powers of the costs of the charts, and no
compactness argument is used. No cited result is used.
-/

open Set Filter Topology Geometry
open scoped ENNReal NNReal

namespace DetCofPos

/-! ## Monotonicity in the constant -/

theorem UnitComparable.mono {s : Finset (Sp 3)} {Λ Λ' : ℝ} (hΛ : 1 ≤ Λ) (h : UnitComparable s Λ)
    (hh : Λ ≤ Λ') : UnitComparable s Λ' := by
  intro w w' x x' h1 h2
  have h3 := h w w' x x' h1 h2
  have h0 : 0 ≤ simplexDist s w w' := Real.sqrt_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hh) h0).trans h3.1,
    h3.2.trans (mul_le_mul_of_nonneg_right hh h0)⟩

theorem IsBicollar.mono {S K : Set (Sp 3)} {J : Sp 3 × ℝ → Sp 3} {Λ Λ' : ℝ} (hΛ : 1 ≤ Λ)
    (h : IsBicollar S K J Λ) (hh : Λ ≤ Λ') : IsBicollar S K J Λ' where
  zero := h.zero
  mem := h.mem
  pos := h.pos
  neg := h.neg
  lip x hx y hy s hs t ht := by
    have h3 := h.lip x hx y hy s hs t ht
    have h0 : 0 ≤ eN (x - y) + |s - t| := add_nonneg (eN_nonneg _) (abs_nonneg _)
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hh) h0).trans h3.1,
      h3.2.trans (mul_le_mul_of_nonneg_right hh h0)⟩
  pieces := by
    obtain ⟨𝒬, h1, h2⟩ := h.pieces
    exact ⟨𝒬, h1.trans hh, h2⟩

theorem IsBallChart.mono {L L' : ℝ} {S G : Set (Sp 3)} {f : Sp 3 → Sp 3} (hL : 1 ≤ L)
    (h : IsBallChart L S G f) (hh : L ≤ L') : IsBallChart L' S G f where
  compact := h.compact
  biLip := h.biLip.mono hL hh
  image := h.image
  sub := h.sub
  sphere := h.sphere
  inside := h.inside
  pieces := by
    obtain ⟨I, h1, h2⟩ := h.pieces
    exact ⟨I, h1.trans hh, h2⟩

/-! ## The constants -/

/-- The cost of the chart of a ball with `N_k ≤ M`. -/
noncomputable def ballCost (C₁ C₂ M : ℝ) : ℝ :=
  2080 * (C₁ * M ^ 14 * Real.exp (C₂ * M ^ 2)) ^ 5

/-- The constant of Proposition 5.1. -/
noncomputable def annulusConst (C₁ C₂ : ℝ) : ℝ :=
  Real.log (6 * 10 ^ 12 * 2080 ^ 25) + 125 * Real.log C₁ + 1750 + 125 * C₂

section Constants

variable {C₁ C₂ M : ℝ}

theorem one_le_cost_aux (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hM : 1 ≤ M) :
    1 ≤ C₁ * M ^ 14 ∧ 1 ≤ Real.exp (C₂ * M ^ 2) ∧ 1 ≤ C₁ * M ^ 14 * Real.exp (C₂ * M ^ 2) := by
  have h1 : 1 ≤ C₁ * M ^ 14 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hM)
  have h2 : 1 ≤ Real.exp (C₂ * M ^ 2) := Real.one_le_exp (by positivity)
  exact ⟨h1, h2, one_le_mul_of_one_le_of_one_le h1 h2⟩

theorem one_le_ballCost (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hM : 1 ≤ M) : 1 ≤ ballCost C₁ C₂ M := by
  have h := one_le_pow₀ (n := 5) (one_le_cost_aux hC₁ hC₂ hM).2.2
  rw [ballCost]; linarith

theorem one_le_annulusConst (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) : 1 ≤ annulusConst C₁ C₂ := by
  have h1 : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have h2 : 0 ≤ Real.log (6 * 10 ^ 12 * 2080 ^ 25) := Real.log_nonneg (by norm_num)
  rw [annulusConst]; linarith

/-- The logarithm of the cost of the chart of a region. -/
theorem log_cost_le (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (hM : 1 ≤ M) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ 6 * 10 ^ 12) :
    Real.log (c * ballCost C₁ C₂ M ^ 25) ≤ annulusConst C₁ C₂ * M ^ 2 := by
  have hC0 : 0 < C₁ := by linarith
  have hM0 : 0 < M := by linarith
  have hb := one_le_ballCost hC₁ hC₂ hM
  set U := C₁ * M ^ 14 * Real.exp (C₂ * M ^ 2) with hU
  have hU0 : 0 < U := by positivity
  have h1 : c * ballCost C₁ C₂ M ^ 25 ≤ 6 * 10 ^ 12 * 2080 ^ 25 * U ^ 125 := by
    calc _ ≤ 6 * 10 ^ 12 * ballCost C₁ C₂ M ^ 25 := by gcongr
      _ = _ := by rw [ballCost, ← hU, mul_pow, ← pow_mul, ← mul_assoc]
  have h2 : Real.log U = Real.log C₁ + 14 * Real.log M + C₂ * M ^ 2 := by
    rw [hU, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hC0.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have h3 : Real.log M ≤ M ^ 2 := by
    have := Real.log_le_sub_one_of_pos hM0
    nlinarith
  have h4 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have h5 : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have h6 : 0 ≤ Real.log (6 * 10 ^ 12 * 2080 ^ 25) := Real.log_nonneg (by norm_num)
  calc _ ≤ Real.log (6 * 10 ^ 12 * 2080 ^ 25 * U ^ 125) := Real.log_le_log (by positivity) h1
    _ = Real.log (6 * 10 ^ 12 * 2080 ^ 25) + 125 * Real.log U := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ _ := by
        rw [h2, annulusConst]
        generalize Real.log (6 * 10 ^ 12 * 2080 ^ 25) = l at h6 ⊢
        nlinarith [mul_le_mul_of_nonneg_left h4 h5, mul_le_mul_of_nonneg_left h4 h6]

end Constants

/-! ## The charts of the balls of a selection -/

theorem convex_bigCube : Convex ℝ bigCube := by
  intro x hx y hy a b ha hb hab i
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 2 + b * 2 := by gcongr <;> [exact hx i; exact hy i]
    _ = 2 := by rw [← add_mul, hab, one_mul]

namespace Selection

variable {p : ℝ} {sc : CofExp} {q C₁ C₂ : ℝ} {h : Sp 3 → Sp 3}

/-- The ball `S_k ∪ inner S_k` with its outer collar. -/
def region (Z : Selection p sc q C₁ h) (k : ℕ) : Set (Sp 3) :=
  Z.S k ∪ inner (Z.S k) ∪ Z.J k '' (Z.S k ×ˢ Icc (0 : ℝ) 1)

theorem exists_ballChart (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (Z : Selection p sc q C₁ h) (k : ℕ)
    (hg : HasUnitChart (Z.ball k) (Real.exp (C₂ * Z.N k ^ 2))) {M : ℝ} (hM : Z.N k ≤ M) :
    ∃ f, IsBallChart (ballCost C₁ C₂ M) (Z.S k) (Z.region k) f := by
  have hN := Z.one_le_N k
  have hN0 : 0 < Z.N k := by linarith
  have hM1 := hN.trans hM
  obtain ⟨h1, h2, h3⟩ := one_le_cost_aux hC₁ hC₂ hM1
  have hc1 : 1 ≤ C₁ * Z.N k ^ 14 := (one_le_cost_aux hC₁ hC₂ hN).1
  set U := C₁ * M ^ 14 * Real.exp (C₂ * M ^ 2) with hU
  have hc2 : C₁ * Z.N k ^ 14 ≤ U := by
    calc _ ≤ C₁ * M ^ 14 := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (by linarith) h2
  have hc3 : Real.exp (C₂ * Z.N k ^ 2) ≤ U := by
    calc _ ≤ Real.exp (C₂ * M ^ 2) := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by linarith) h1
  exact DetCofPos.exists_ballChart (Z.tri_finite k) (by rw [Z.tri_space k]; exact convex_bigCube) h3
    (fun s hs => UnitComparable.mono hc1 (Z.tri_metric k s hs) hc2) (Z.S_isClosed k)
    (IsBicollar.mono hc1 (Z.bicollar k) hc2) (Z.tri_ball k) (Z.tri_pos k) (hg.mono hc3)

theorem region_succ_subset (Z : Selection p sc q C₁ h) (k : ℕ) :
    Z.region (k + 1) ⊆ inner (Z.S k) := by
  rintro x ((hx | hx) | ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩)
  · exact Z.S_succ_subset_inner k hx
  · have h1 : x ∉ Z.S k := fun h => (Z.S_subset_gap k h).2 hx
    by_contra h2
    refine not_mem_inner_of_outer (Z.S_succ_subset_inner k) (y := x) ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩ hx
  · have h1 := (Z.bicollar (k + 1)).mem y hy s ⟨by linarith [hs.1], hs.2⟩
    exact Z.separates k (Z.nested k (Or.inr (interior_subset h1)))

theorem K_zero_lt (Z : Selection p sc q C₁ h) (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) :
    ∀ y ∈ Z.K 0, eN y < 93 / 100 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Z.K_subset 0 hy
  have hx' : |eN x - rr 0| < ww 0 := hx
  rw [rr, ww] at hx'
  norm_num at hx'
  rw [abs_lt] at hx'
  have h1 := hh x ⟨by linarith, by linarith⟩
  have h2 := eN_add_le (h x - x) x
  rw [sub_add_cancel] at h2
  linarith

theorem region_zero_lt (Z : Selection p sc q C₁ h) (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) :
    ∀ x ∈ Z.region 0, eN x < 93 / 100 := by
  rintro x ((hx | hx) | ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩)
  · exact Z.S_zero_lt hh x hx
  · exact not_le.1 fun h => not_mem_inner_of_far (by norm_num) (Z.S_zero_lt hh) h hx
  · have h1 := (Z.bicollar 0).mem y hy s ⟨by linarith [hs.1], hs.2⟩
    exact Z.K_zero_lt hh _ (interior_subset h1)

/-- The chart of the region between `Σ_k` and `Σ_{k+1}`, from charts of the two balls. -/
theorem exists_gapChart_of (Z : Selection p sc q C₁ h) (k : ℕ) {L : ℝ} (hL : 1 ≤ L)
    {f₀ f : Sp 3 → Sp 3} (hf₀ : IsBallChart L (Z.S k) (Z.region k) f₀)
    (hf : IsBallChart L (Z.S (k + 1)) (Z.region (k + 1)) f) :
    ∃ φ, BiLip (2 * 10 ^ 12 * L ^ 25) φ (gap (Z.S k) (Z.S (k + 1))) ∧
      φ '' gap (Z.S k) (Z.S (k + 1)) = annulus 1 2 ∧ φ '' Z.S (k + 1) = sph 1 ∧
      φ '' Z.S k = sph 2 := by
  have hle : ∀ x ∈ Z.region k, (tetN (f₀ x) ≤ 1 ↔ x ∈ Z.S k ∪ inner (Z.S k)) := by
    intro x hx
    rw [le_iff_eq_or_lt, hf₀.sphere x hx, hf₀.inside x hx, mem_union]
  have him : f₀ '' (Z.S k ∪ inner (Z.S k)) = {y | tetN y ≤ 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hle x (hf₀.sub hx)).2 hx
    · intro hy
      have hy' : tetN y ≤ 1 := hy
      obtain ⟨x, hx, rfl⟩ := hf₀.image.symm.subset (show tetN y ≤ 2 by linarith)
      exact ⟨x, (hle x hx).1 hy', rfl⟩
  have hsub := Z.region_succ_subset k
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_annulusChart hL hf (hf₀.biLip.subset hf₀.sub) him
    (isGauge_tetN.convex_le 1) (isGauge_tetN.isClosed_le 1) (fun y hy y' hy' => by
      have e1 := isGauge_tetN.lower y
      have e2 := isGauge_tetN.lower y'
      have e3 := eN_sub_le y 0 y'
      rw [sub_zero, zero_sub, eN_neg] at e3
      have e4 : tetN y ≤ 1 := hy
      have e5 : tetN y' ≤ 1 := hy'
      linarith) (fun x hx => ⟨Or.inr (hsub hx), by
      rw [isGauge_tetN.interior_le one_pos]
      exact (hf₀.inside x (hf₀.sub (Or.inr (hsub hx)))).2 (hsub hx)⟩) (by
      obtain ⟨I, i1, i2, i3, i4⟩ := hf₀.pieces
      exact ⟨I, i1, i2, fun x hx => i3 (hsub (Or.inl (Or.inr hx))), i4⟩)
  have hgap : (Z.S k ∪ inner (Z.S k)) \ inner (Z.S (k + 1)) = gap (Z.S k) (Z.S (k + 1)) := by
    rw [gap, union_comm]
  have hfr : {x | x ∈ Z.S k ∪ inner (Z.S k) ∧ f₀ x ∈ frontier {y | tetN y ≤ 1}} = Z.S k := by
    rw [isGauge_tetN.frontier_le one_pos]
    ext x
    exact ⟨fun hx => (hf₀.sphere x (hf₀.sub hx.1)).1 hx.2, fun hx =>
      ⟨Or.inl hx, (hf₀.sphere x (hf₀.sub (Or.inl hx))).2 hx⟩⟩
  rw [hgap] at h1 h2
  rw [hfr] at h4
  exact ⟨φ, h1, h2, h3, h4⟩

/-- The chart of the region between `Σ_k` and `Σ_{k+1}`. -/
theorem exists_gapChart (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (Z : Selection p sc q C₁ h)
    (hg : ∀ k, HasUnitChart (Z.ball k) (Real.exp (C₂ * Z.N k ^ 2))) (k : ℕ) :
    ∃ φ, BiLip (2 * 10 ^ 12 * ballCost C₁ C₂ (1 + Z.N k + Z.N (k + 1)) ^ 25) φ
        (gap (Z.S k) (Z.S (k + 1))) ∧
      φ '' gap (Z.S k) (Z.S (k + 1)) = annulus 1 2 ∧ φ '' Z.S (k + 1) = sph 1 ∧
      φ '' Z.S k = sph 2 := by
  have hN := Z.one_le_N k
  have hN' := Z.one_le_N (k + 1)
  set M := 1 + Z.N k + Z.N (k + 1) with hM
  obtain ⟨f₀, hf₀⟩ := Z.exists_ballChart hC₁ hC₂ k (hg k) (M := M) (by linarith)
  obtain ⟨f, hf⟩ := Z.exists_ballChart hC₁ hC₂ (k + 1) (hg (k + 1)) (M := M) (by linarith)
  exact Z.exists_gapChart_of k (one_le_ballCost hC₁ hC₂ (by linarith)) hf₀ hf

theorem isGauge_eN : IsGauge eN 1 1 where
  smul t ht x := by rw [eN_smul, abs_of_nonneg ht]
  add := eN_add_le
  lower x := (one_mul _).le
  upper x := (one_mul _).ge

/-- The chart of the exterior region, from a chart of the first ball. -/
theorem exists_exteriorChart_of (Z : Selection p sc q C₁ h)
    (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) {L : ℝ} (hL : 1 ≤ L) {f : Sp 3 → Sp 3}
    (hf : IsBallChart L (Z.S 0) (Z.region 0) f) :
    ∃ φ, BiLip (6 * 10 ^ 12 * L ^ 25) φ ({y | eN y ≤ 93 / 100} \ inner (Z.S 0)) ∧
      φ '' ({y | eN y ≤ 93 / 100} \ inner (Z.S 0)) = annulus (1 / 2) (93 / 100) ∧
      φ '' Z.S 0 = sph (1 / 2) ∧ φ '' sph (93 / 100) = sph (93 / 100) := by
  have hint : interior {y : Sp 3 | eN y ≤ 93 / 100} = {y | eN y < 93 / 100} :=
    isGauge_eN.interior_le (by norm_num)
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_annulusChart (h₀ := id) (E₀ := {y | eN y ≤ 93 / 100}) hL hf
    (fun x _ y _ => by
      have h0 := eN_nonneg (x - y)
      exact ⟨mul_le_of_le_one_left h0 (inv_le_one_of_one_le₀ hL), le_mul_of_one_le_left h0 hL⟩)
    (image_id _) (isGauge_eN.convex_le _) (isGauge_eN.isClosed_le _) (fun y hy y' hy' => by
      have e3 := eN_sub_le y 0 y'
      rw [sub_zero, zero_sub, eN_neg] at e3
      have e4 : eN y ≤ 93 / 100 := hy
      have e5 : eN y' ≤ 93 / 100 := hy'
      linarith) (fun x hx => by
      have h5 := Z.region_zero_lt hh x hx
      exact ⟨h5.le, hint.symm.subset h5⟩)
    ⟨{univ}, by rw [Finset.card_singleton, Nat.cast_one]; exact hL,
      fun C hC => by rw [Finset.mem_singleton.1 hC]; exact convex_univ,
      fun x _ => mem_iUnion₂.2 ⟨univ, Finset.mem_singleton_self _, mem_univ x⟩,
      fun C _ => ⟨AffineMap.id ℝ (Sp 3), fun _ _ => rfl⟩⟩
  have hfr : {x : Sp 3 | x ∈ {y : Sp 3 | eN y ≤ 93 / 100} ∧
      id x ∈ frontier {y : Sp 3 | eN y ≤ 93 / 100}} = sph (93 / 100) := by
    rw [isGauge_eN.frontier_le (by norm_num)]
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨le_of_eq hx, hx⟩⟩
  rw [hfr] at h4
  -- the radial change of scale
  set g : ℝ → ℝ := fun t => 1 / 2 + 43 / 100 * (t - 1) with hgdef
  have hA : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le one_pos ht.1
  have hg0 : ∀ t ∈ Icc (1 : ℝ) 2, 0 < g t := fun t ht => by
    simp only [hgdef]; linarith [ht.1]
  have hr1 : BiLip 3 (radial g) (annulus 1 2) := by
    refine radial_biLip hA (by norm_num) (fun s hs t ht => ?_) fun s hs => ?_
    · have e1 : g s - g t = 43 / 100 * (s - t) := by simp only [hgdef]; ring
      rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 43 / 100)]
      have := abs_nonneg (s - t)
      constructor <;> nlinarith
    · simp only [hgdef]
      constructor <;> linarith [hs.1, hs.2]
  have hr2 : radial g '' annulus 1 2 = annulus (1 / 2) (93 / 100) := by
    have e1 : g '' Icc 1 2 = Icc (1 / 2) (93 / 100) := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        simp only [hgdef]
        constructor <;> linarith [hs.1, hs.2]
      · rintro ⟨h5, h6⟩
        exact ⟨1 + (t - 1 / 2) * (100 / 43), ⟨by linarith, by linarith⟩, by
          simp only [hgdef]; ring⟩
    refine (radial_image hA hg0).trans ?_
    rw [e1]; rfl
  have hr3 : radial g '' sph 1 = sph (1 / 2) := by
    refine (radial_image (A := {1}) (by simp) (by
      rintro _ rfl; exact hg0 1 ⟨le_rfl, by norm_num⟩)).trans ?_
    rw [image_singleton, show g 1 = 1 / 2 by simp only [hgdef]; norm_num]; rfl
  have hr4 : radial g '' sph 2 = sph (93 / 100) := by
    refine (radial_image (A := {2}) (by simp) (by
      rintro _ rfl; exact hg0 2 ⟨by norm_num, le_rfl⟩)).trans ?_
    rw [image_singleton, show g 2 = 93 / 100 by simp only [hgdef]; norm_num]; rfl
  refine ⟨radial g ∘ φ, ?_, ?_, ?_, ?_⟩
  · have h5 := hr1.comp (by norm_num) h1 fun x hx => h2.subset (mem_image_of_mem φ hx)
    convert h5 using 1; ring
  · rw [image_comp, h2, hr2]
  · rw [image_comp, h3, hr3]
  · rw [image_comp, h4, hr4]

/-- The chart of the exterior region. -/
theorem exists_exteriorChart (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) (Z : Selection p sc q C₁ h)
    (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000)
    (hg : HasUnitChart (Z.ball 0) (Real.exp (C₂ * Z.N 0 ^ 2))) :
    ∃ φ, BiLip (6 * 10 ^ 12 * ballCost C₁ C₂ (1 + Z.N 0) ^ 25) φ
        ({y | eN y ≤ 93 / 100} \ inner (Z.S 0)) ∧
      φ '' ({y | eN y ≤ 93 / 100} \ inner (Z.S 0)) = annulus (1 / 2) (93 / 100) ∧
      φ '' Z.S 0 = sph (1 / 2) ∧ φ '' sph (93 / 100) = sph (93 / 100) := by
  have hN := Z.one_le_N 0
  obtain ⟨f, hf⟩ := Z.exists_ballChart hC₁ hC₂ 0 hg (M := 1 + Z.N 0) (by linarith)
  exact Z.exists_exteriorChart_of hh (one_le_ballCost hC₁ hC₂ (by linarith)) hf

end Selection

/-- **Proposition 5.1 of [v2]**: the charts of the regions between the spheres of a selection, with
logarithms of costs quadratic in the numbers of cubes. -/
theorem annulusStatement : AnnulusStatement := by
  intro p sc q _ T _ C₁ C₂ hC₁ hC₂
  refine ⟨annulusConst C₁ C₂, one_le_annulusConst hC₁ hC₂, fun h hh Z hg => ?_⟩
  choose φ h1 h2 h3 h4 using Z.exists_gapChart hC₁ hC₂ hg
  obtain ⟨φs, k1, k2, k3, k4⟩ := Z.exists_exteriorChart hC₁ hC₂ hh.2.1 (hg 0)
  have hM : ∀ k, 1 ≤ 1 + Z.N k + Z.N (k + 1) := fun k => by
    linarith [Z.one_le_N k, Z.one_le_N (k + 1)]
  have hM0 : 1 ≤ 1 + Z.N 0 := by linarith [Z.one_le_N 0]
  exact ⟨{ φ := φ
           φs := φs
           D := fun k => 2 * 10 ^ 12 * ballCost C₁ C₂ (1 + Z.N k + Z.N (k + 1)) ^ 25
           Ds := 6 * 10 ^ 12 * ballCost C₁ C₂ (1 + Z.N 0) ^ 25
           D_one := fun k => one_le_mul_of_one_le_of_one_le (by norm_num)
             (one_le_pow₀ (one_le_ballCost hC₁ hC₂ (hM k)))
           φ_lip := h1
           φ_image := h2
           φ_in := h3
           φ_out := h4
           Ds_one := one_le_mul_of_one_le_of_one_le (by norm_num)
             (one_le_pow₀ (one_le_ballCost hC₁ hC₂ hM0))
           φs_lip := k1
           φs_image := k2
           φs_in := k3
           φs_out := k4 },
    fun k => log_cost_le hC₁ hC₂ (hM k) (by norm_num) (by norm_num),
    log_cost_le hC₁ hC₂ hM0 (by norm_num) le_rfl⟩

end DetCofPos
