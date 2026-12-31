import DetCofPos.Sel.OuterCol
import DetCofPos.Assembly

/-!
# The hypothesis `(G)` from charts of balls

`ChartSel C e h` is a sequence of nested spheres `S k`, in shells `K k` contained in the images of
the bands. Each ball, with an outer collar, has a chart of cost at most `exp (C (k + 1) ^ e)`.
The spheres are finite unions of triangles.

* `exists_gapChart_ball`, `exists_exteriorChart_ball`: the charts of the regions between the
  spheres, as in Proposition 5.1 of [v2].
* `growth_of_pow`: the condition (S4) for bounds that are powers of `k`.
* `hypG_of_chartSel`: the hypothesis `(G)` of [CT] from such data for each map `h`.

The data are not built here.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DetCofPos

/-- The chart of the region between two spheres, from charts of the two balls. -/
theorem exists_gapChart_ball {L : ℝ} (hL : 1 ≤ L) {S S' G G' : Set (Sp 3)}
    {f₀ f : Sp 3 → Sp 3} (hf₀ : IsBallChart L S G f₀) (hf : IsBallChart L S' G' f)
    (hsub : G' ⊆ inner S) :
    ∃ φ, BiLip (2 * 10 ^ 12 * L ^ 25) φ (gap S S') ∧
      φ '' gap S S' = annulus 1 2 ∧ φ '' S' = sph 1 ∧
      φ '' S = sph 2 := by
  have hle : ∀ x ∈ G, (tetN (f₀ x) ≤ 1 ↔ x ∈ S ∪ inner S) := by
    intro x hx
    rw [le_iff_eq_or_lt, hf₀.sphere x hx, hf₀.inside x hx, mem_union]
  have him : f₀ '' (S ∪ inner S) = {y | tetN y ≤ 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hle x (hf₀.sub hx)).2 hx
    · intro hy
      have hy' : tetN y ≤ 1 := hy
      obtain ⟨x, hx, rfl⟩ := hf₀.image.symm.subset (show tetN y ≤ 2 by linarith)
      exact ⟨x, (hle x hx).1 hy', rfl⟩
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
      exact ⟨I, i1, i2, fun x hx => i3 (hsub (hf.sub (Or.inr hx))), i4⟩)
  have hgap : (S ∪ inner S) \ inner S' = gap S S' := by
    rw [gap, union_comm]
  have hfr : {x | x ∈ S ∪ inner S ∧ f₀ x ∈ frontier {y | tetN y ≤ 1}} = S := by
    rw [isGauge_tetN.frontier_le one_pos]
    ext x
    exact ⟨fun hx => (hf₀.sphere x (hf₀.sub hx.1)).1 hx.2, fun hx =>
      ⟨Or.inl hx, (hf₀.sphere x (hf₀.sub (Or.inl hx))).2 hx⟩⟩
  rw [hgap] at h1 h2
  rw [hfr] at h4
  exact ⟨φ, h1, h2, h3, h4⟩

/-- The chart of the exterior region, from a chart of the first ball. -/
theorem exists_exteriorChart_ball {L : ℝ} (hL : 1 ≤ L) {S G : Set (Sp 3)} {f : Sp 3 → Sp 3}
    (hf : IsBallChart L S G f) (hG : ∀ x ∈ G, eN x < 93 / 100) :
    ∃ φ, BiLip (6 * 10 ^ 12 * L ^ 25) φ ({y | eN y ≤ 93 / 100} \ inner S) ∧
      φ '' ({y | eN y ≤ 93 / 100} \ inner S) = annulus (1 / 2) (93 / 100) ∧
      φ '' S = sph (1 / 2) ∧ φ '' sph (93 / 100) = sph (93 / 100) := by
  have hint : interior {y : Sp 3 | eN y ≤ 93 / 100} = {y | eN y < 93 / 100} :=
    Selection.isGauge_eN.interior_le (by norm_num)
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_annulusChart (h₀ := id) (E₀ := {y | eN y ≤ 93 / 100}) hL hf
    (fun x _ y _ => by
      have h0 := eN_nonneg (x - y)
      exact ⟨mul_le_of_le_one_left h0 (inv_le_one_of_one_le₀ hL), le_mul_of_one_le_left h0 hL⟩)
    (image_id _) (Selection.isGauge_eN.convex_le _) (Selection.isGauge_eN.isClosed_le _)
    (fun y hy y' hy' => by
      have e3 := eN_sub_le y 0 y'
      rw [sub_zero, zero_sub, eN_neg] at e3
      have e4 : eN y ≤ 93 / 100 := hy
      have e5 : eN y' ≤ 93 / 100 := hy'
      linarith) (fun x hx => by
      have h5 := hG x hx
      exact ⟨h5.le, hint.symm.subset h5⟩)
    ⟨{univ}, by rw [Finset.card_singleton, Nat.cast_one]; exact hL,
      fun C hC => by rw [Finset.mem_singleton.1 hC]; exact convex_univ,
      fun x _ => mem_iUnion₂.2 ⟨univ, Finset.mem_singleton_self _, mem_univ x⟩,
      fun C _ => ⟨AffineMap.id ℝ (Sp 3), fun _ _ => rfl⟩⟩
  have hfr : {x : Sp 3 | x ∈ {y : Sp 3 | eN y ≤ 93 / 100} ∧
      id x ∈ frontier {y : Sp 3 | eN y ≤ 93 / 100}} = sph (93 / 100) := by
    rw [Selection.isGauge_eN.frontier_le (by norm_num)]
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

/-- **The condition (S4)**, for charts whose logarithms of costs are at most `c (k + 2) ^ e`. -/
theorem growth_of_pow {c b : ℝ} (e : ℕ) (hc1 : 0 < c) (hb : 1 < b) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ (AD : ℕ → ℝ) (ADs : ℝ) (D : ℕ → ℝ) (Ds : ℝ), (∀ k, 1 ≤ AD k) →
      (∀ k, Real.log (AD k) ≤ c * ((k : ℝ) + 2) ^ e) → Real.log ADs ≤ c → 1 ≤ Ds →
      (∀ k, 1 ≤ D k) → Ds ≤ ADs ^ 2 →
      (∀ k, D k ≤ 4 ^ (k + 1) * Ds * ∏ j ∈ Finset.range (k + 1), AD j ^ 2) →
      Real.log Ds ≤ M ∧
        ∀ k, Real.log (D k) + Real.log (1 / (rr k - rr (k + 1))) ≤ M * b ^ k := by
  obtain ⟨M₀, hM₀, hpow⟩ := exists_pow_le (e + 2) hb
  refine ⟨1 + 2 * c + (16 + 2 * c) * M₀, by
    have : 0 ≤ (16 + 2 * c) * M₀ := by positivity
    linarith, fun AD ADs D Ds hA1 hAD hADs hDs1 hD1 hDs hD => ?_⟩
  have hDsA : Real.log Ds ≤ 2 * c := by
    have h1 : Real.log Ds ≤ 2 * Real.log ADs := by
      calc Real.log Ds ≤ Real.log (ADs ^ 2) := Real.log_le_log (by linarith) hDs
        _ = _ := by rw [Real.log_pow]; norm_num
    linarith
  refine ⟨by
    have : 0 ≤ (16 + 2 * c) * M₀ := by positivity
    linarith, fun k => ?_⟩
  -- everything is bounded by a power of `x = k + 2`
  set x : ℝ := (k : ℝ) + 2 with hx
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx1 : 1 ≤ x := by linarith
  have hADx : ∀ j ∈ Finset.range (k + 1), Real.log (AD j ^ 2) ≤ 2 * c * x ^ e := by
    intro j hj
    have hjk : (j : ℝ) + 2 ≤ x := by
      have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      linarith
    have h7 : c * ((j : ℝ) + 2) ^ e ≤ c * x ^ e := by gcongr
    rw [Real.log_pow]
    have := hAD j
    push_cast
    linarith
  have hprod : Real.log (∏ j ∈ Finset.range (k + 1), AD j ^ 2) ≤
      (k + 1) * (2 * c * x ^ e) := by
    rw [Real.log_prod fun j _ => by have := hA1 j; positivity]
    refine (Finset.sum_le_sum hADx).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_rfl
  have hprod1 : 1 ≤ ∏ j ∈ Finset.range (k + 1), AD j ^ 2 :=
    Finset.prod_induction _ (fun t : ℝ => 1 ≤ t) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      fun j _ => one_le_pow₀ (hA1 j)
  have hlogD : Real.log (D k) ≤ 2 * (k + 1) + 2 * c + (k + 1) * (2 * c * x ^ e) := by
    have h1 : Real.log (D k) ≤
        Real.log (4 ^ (k + 1) * Ds * ∏ j ∈ Finset.range (k + 1), AD j ^ 2) :=
      Real.log_le_log (by linarith [hD1 k]) (hD k)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h1
    have h2 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have h3 : ((k + 1 : ℕ) : ℝ) * Real.log 4 ≤ ((k + 1 : ℕ) : ℝ) * 2 := by gcongr
    push_cast at h1 h3
    linarith
  have hlogt : Real.log (1 / (rr k - rr (k + 1))) ≤ 14 * x ^ 2 := by
    rw [rr_sub, one_div_div]
    refine (Real.log_le_self (by positivity)).trans ?_
    rw [hx]; nlinarith
  have hx2e : 1 ≤ x ^ e := one_le_pow₀ hx1
  have hfinal : 2 * ((k : ℝ) + 1) + 2 * c + (k + 1) * (2 * c * x ^ e) + 14 * x ^ 2 ≤
      (16 + 2 * c) * x ^ (e + 2) := by
    have e1 : (k : ℝ) + 1 = x - 1 := by rw [hx]; ring
    have e2 : x ^ (e + 2) = x ^ e * x ^ 2 := pow_add _ _ _
    have hxx : x ≤ x ^ 2 := by nlinarith
    have f1 : 2 * (x - 1) + 14 * x ^ 2 ≤ 16 * (x ^ e * x ^ 2) := by
      have : x ^ 2 ≤ x ^ e * x ^ 2 := le_mul_of_one_le_left (by positivity) hx2e
      nlinarith
    have f2 : 2 * c + (x - 1) * (2 * c * x ^ e) ≤ 2 * c * (x ^ e * x ^ 2) := by
      have g1 : 2 * c ≤ 2 * c * x ^ e := le_mul_of_one_le_right (by positivity) hx2e
      have g2 : x * (2 * c * x ^ e) ≤ x ^ 2 * (2 * c * x ^ e) := by gcongr
      nlinarith
    rw [e1, e2]
    linarith
  calc Real.log (D k) + Real.log (1 / (rr k - rr (k + 1)))
      ≤ (16 + 2 * c) * x ^ (e + 2) := by linarith
    _ ≤ (16 + 2 * c) * (M₀ * b ^ k) := by
        have := hpow k
        gcongr
    _ ≤ (1 + 2 * c + (16 + 2 * c) * M₀) * b ^ k := by
        have : 0 ≤ (1 + 2 * c) * b ^ k := by positivity
        nlinarith

/-- A point of `S` is a limit of points on the outer side. -/
theorem IsBallChart.exists_outer {L : ℝ} {S G : Set (Sp 3)} {f : Sp 3 → Sp 3}
    (hL : 0 < L) (hf : IsBallChart L S G f) {x : Sp 3} (hx : x ∈ S) {V : Set (Sp 3)}
    (hV : V ∈ 𝓝 x) :
    ∃ y ∈ outer S, y ∈ V := by
  obtain ⟨δ, hδ, h1⟩ := exists_eN_ball hV
  have hxG := hf.sub (Or.inl hx)
  have n1 : tetN (f x) = 1 := (hf.sphere x hxG).2 hx
  have e1 : eN (f x) ≤ 1 := by have := isGauge_tetN.lower (f x); rwa [one_mul, n1] at this
  obtain ⟨t, t0, t1, t2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ max L 1 * t < δ := by
    have hL : (0 : ℝ) < max L 1 := lt_max_of_lt_right one_pos
    refine ⟨min 1 (δ / (2 * max L 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc _ ≤ max L 1 * (δ / (2 * max L 1)) := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  have n2 : tetN ((1 + t) • f x) = 1 + t := by
    rw [isGauge_tetN.smul _ (by linarith), n1, mul_one]
  obtain ⟨y, hy, hyf⟩ := hf.image.symm.subset (show (1 + t) • f x ∈ {y | tetN y ≤ 2} by
    change tetN _ ≤ 2; rw [n2]; linarith)
  have nS : y ∉ S := fun h => by
    have := (hf.sphere y hy).2 h; rw [hyf, n2] at this; linarith
  have nI : y ∉ inner S := fun h => by
    have := (hf.inside y hy).2 h; rw [hyf, n2] at this; linarith
  refine ⟨y, ⟨nS, fun h => nI ⟨nS, h⟩⟩, h1 y ?_⟩
  have h2 := (hf.biLip y hy x hxG).1
  have e2 : f y - f x = t • f x := by rw [hyf]; module
  rw [e2, eN_smul, abs_of_pos t0] at h2
  rw [inv_mul_le_iff₀ hL] at h2
  calc eN (y - x) ≤ L * (t * eN (f x)) := h2
    _ ≤ max L 1 * (t * 1) :=
        mul_le_mul (le_max_left L 1) (mul_le_mul_of_nonneg_left e1 t0.le)
          (mul_nonneg t0.le (eN_nonneg _)) (hL.le.trans (le_max_left L 1))
    _ < δ := by rwa [mul_one]

/-- **Nested spheres with charts of the balls and of outer collars.** -/
structure ChartSel (C : ℝ) (e : ℕ) (h : Sp 3 → Sp 3) where
  /-- the shells -/
  K : ℕ → Set (Sp 3)
  /-- the spheres -/
  S : ℕ → Set (Sp 3)
  /-- the balls with their outer collars -/
  G : ℕ → Set (Sp 3)
  /-- the charts -/
  f : ℕ → Sp 3 → Sp 3
  K_subset : ∀ k, K k ⊆ h '' band (rr k) (ww k)
  nested : ∀ k, h '' sph (4 / 5) ∪ K (k + 1) ⊆ inner (K k)
  closed : ∀ k, IsClosed (S k)
  S_subset : ∀ k, S k ⊆ K k
  separates : ∀ k, inner (K k) ⊆ inner (S k)
  G_subset : ∀ k, G k ⊆ S k ∪ inner (S k) ∪ K k
  chart : ∀ k : ℕ, IsBallChart (Real.exp (C * ((k : ℝ) + 1) ^ e)) (S k) (G k) (f k)
  poly : ∀ k, ∃ R : Geometry.SimplicialComplex ℝ (Sp 3), R.faces.Finite ∧ R.space = S k ∧
    ∀ s ∈ R.faces, ∃ t ∈ R.faces, t.card = 3 ∧ s ⊆ t

namespace ChartSel

variable {C : ℝ} {e : ℕ} {h : Sp 3 → Sp 3} (Z : ChartSel C e h)

theorem K_succ (k : ℕ) : Z.K (k + 1) ⊆ inner (Z.S k) :=
  (subset_union_right.trans (Z.nested k)).trans (Z.separates k)

theorem G_succ (k : ℕ) : Z.G (k + 1) ⊆ inner (Z.S k) := by
  have hS := (Z.S_subset (k + 1)).trans (Z.K_succ k)
  rintro x hx
  rcases Z.G_subset _ hx with (hx | hx) | hx
  · exact hS hx
  · by_contra h2
    by_cases h1 : x ∈ Z.S k
    · -- a point of `S k` is a limit of points on the outer side
      obtain ⟨y, hy, hyx⟩ := IsBallChart.exists_outer (Real.exp_pos _) (Z.chart k) h1
        ((isOpen_inner (Z.closed (k + 1))).mem_nhds hx)
      exact not_mem_inner_of_outer hS hy hyx
    · exact not_mem_inner_of_outer hS (y := x) ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩ hx
  · exact Z.K_succ k hx

theorem K_zero_lt (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) :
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

theorem G_zero_lt (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) :
    ∀ x ∈ Z.G 0, eN x < 93 / 100 := by
  have hS : ∀ y ∈ Z.S 0, eN y < 93 / 100 := fun y hy => Z.K_zero_lt hh y (Z.S_subset 0 hy)
  rintro x hx
  rcases Z.G_subset _ hx with (hx | hx) | hx
  · exact hS x hx
  · exact not_le.1 fun h => not_mem_inner_of_far (by norm_num) hS h hx
  · exact Z.K_zero_lt hh _ hx

/-- The charts of the regions between the spheres. -/
theorem exists_annulusCharts (hC : 0 ≤ C) (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) :
    ∃ A : AnnulusCharts Z.S,
      (∀ k : ℕ, Real.log (A.D k) ≤ (Real.log (6 * 10 ^ 12) + 25 * C) * ((k : ℝ) + 2) ^ e) ∧
        Real.log A.Ds ≤ Real.log (6 * 10 ^ 12) + 25 * C := by
  have hl : 0 ≤ Real.log (6 * 10 ^ 12) := Real.log_nonneg (by norm_num)
  have one : ∀ m : ℕ, 1 ≤ Real.exp (C * ((m : ℝ) + 1) ^ e) := fun m =>
    Real.one_le_exp (by positivity)
  -- the logarithm of a cost
  have cost : ∀ {c : ℝ} (m : ℕ), 0 < c → c ≤ 6 * 10 ^ 12 →
      Real.log (c * Real.exp (C * ((m : ℝ) + 1) ^ e) ^ 25) ≤
        (Real.log (6 * 10 ^ 12) + 25 * C) * ((m : ℝ) + 1) ^ e := by
    intro c m hc0 hc
    rw [Real.log_mul hc0.ne' (by positivity), Real.log_pow, Real.log_exp]
    have h1 := Real.log_le_log hc0 hc
    have h2 := mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 1) (n := e)) hl
    push_cast
    linarith
  have key : ∀ k : ℕ, ∃ φ, BiLip (2 * 10 ^ 12 * Real.exp (C * (((k + 1 : ℕ) : ℝ) + 1) ^ e) ^ 25) φ
      (gap (Z.S k) (Z.S (k + 1))) ∧ φ '' gap (Z.S k) (Z.S (k + 1)) = annulus 1 2 ∧
      φ '' Z.S (k + 1) = sph 1 ∧ φ '' Z.S k = sph 2 := fun k =>
    exists_gapChart_ball (one (k + 1)) (IsBallChart.mono (one k) (Z.chart k) (by
      push_cast; gcongr; linarith)) (Z.chart (k + 1)) (Z.G_succ k)
  choose φ h1 h2 h3 h4 using key
  obtain ⟨φs, k1, k2, k3, k4⟩ :=
    exists_exteriorChart_ball (one 0) (Z.chart 0) (Z.G_zero_lt hh)
  refine ⟨{
      φ := φ
      φs := φs
      D := fun k : ℕ => 2 * 10 ^ 12 * Real.exp (C * (((k + 1 : ℕ) : ℝ) + 1) ^ e) ^ 25
      Ds := 6 * 10 ^ 12 * Real.exp (C * (((0 : ℕ) : ℝ) + 1) ^ e) ^ 25
      D_one := fun k => one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one (k + 1)))
      φ_lip := h1
      φ_image := h2
      φ_in := h3
      φ_out := h4
      Ds_one := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one 0))
      φs_lip := k1
      φs_image := k2
      φs_in := k3
      φs_out := k4 }, fun k => ?_, ?_⟩
  · refine (cost (k + 1) (by norm_num) (by norm_num)).trans_eq ?_
    push_cast; ring_nf
  · refine (cost 0 (by norm_num) le_rfl).trans_eq ?_
    simp

theorem S_subset_gap (k : ℕ) : Z.S k ⊆ gap (Z.S k) (Z.S (k + 1)) := fun _ hx =>
  ⟨Or.inr hx, fun hi => (Z.G_succ k ((Z.chart (k + 1)).sub (Or.inr hi))).1 hx⟩

theorem S_succ_subset_gap (k : ℕ) : Z.S (k + 1) ⊆ gap (Z.S k) (Z.S (k + 1)) := fun _ hx =>
  ⟨Or.inl (Z.K_succ k (Z.S_subset _ hx)), fun hi => hi.1 hx⟩

end ChartSel

/-- A compact set with a bi-Lipschitz map onto a round sphere is homeomorphic to `S₁`. -/
theorem nonempty_homeomorph_of_biLip {D : ℝ} (hD : 1 ≤ D) {S : Set (Sp 3)} (hS : IsCompact S)
    {φ : Sp 3 → Sp 3} (hφ : BiLip D φ S) (hi : φ '' S = sph 2) : Nonempty (S ≃ₜ sph 1) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let g : Sp 3 → Sp 3 := fun x => (2⁻¹ : ℝ) • φ x
  have hb : BijOn g S (sph 1) := by
    refine ⟨fun x hx => ?_, fun x hx y hy e => hφ.injOn hD hx hy ?_, fun y hy => ?_⟩
    · have h1 : eN (φ x) = 2 := hi.subset (mem_image_of_mem φ hx)
      change eN _ = 1
      rw [eN_smul, h1]; norm_num
    · exact smul_right_injective _ (by norm_num : (2⁻¹ : ℝ) ≠ 0) e
    · have h1 : eN y = 1 := hy
      obtain ⟨x, hx, e⟩ := hi.symm.subset (show (2 : ℝ) • y ∈ sph 2 by
        change eN _ = 2; rw [eN_smul, h1]; norm_num)
      exact ⟨x, hx, by simp only [g]; rw [e, smul_smul]; norm_num⟩
  have hc : ContinuousOn g S := hφ.continuousOn.const_smul (2⁻¹ : ℝ)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hb.equiv g)
    (ContinuousOn.mapsToRestrict hc hb.mapsTo)⟩

/-- **The hypothesis `(G)` of [CT], from charts of balls.** -/
theorem hypG_of_chartSel {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : Regime p sc q)
    (H : ∀ T : ℝ≥0, 1 ≤ T → ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧
      ∀ h ∈ VClass p sc q T (1 / 1000), Nonempty (ChartSel C e h.toFun)) : HypG p sc q := by
  intro T _
  obtain ⟨b, hb⟩ := exists_mem_Ioo_bStar hreg.p_pos hreg.2.1
  obtain ⟨C, e, hC, H⟩ := H (max T 1) (le_max_right _ _)
  have hl : 0 ≤ Real.log (6 * 10 ^ 12) := Real.log_nonneg (by norm_num)
  obtain ⟨M, hM, hgrowth⟩ := growth_of_pow e
    (by linarith : 0 < Real.log (6 * 10 ^ 12) + 25 * C) hb.1
  refine ⟨b, hb, M, hM, fun h hh => ?_⟩
  obtain ⟨Z⟩ := H h (VClass_mono (ENNReal.coe_le_coe.2 (le_max_left _ _)) _ hh)
  obtain ⟨A, hA, hAs⟩ := Z.exists_annulusCharts (by linarith) hh.2.1
  have hS0 : ∀ y ∈ Z.S 0, eN y < 93 / 100 := fun y hy =>
    Z.K_zero_lt hh.2.1 y (Z.S_subset 0 hy)
  obtain ⟨ψ, ψs, D, Ds, hD, hψ, hψi, hψin, hψout, hDs, hψs, hψsi, hψsid, hψ0, hψk, hDsA, hDA⟩ :=
    exists_compatible_charts A Z.S_subset_gap Z.S_succ_subset_gap (fun y hy => (hS0 y hy).le)
      (fun y hy hy' => hy'.1 hy) (fun y hy => not_mem_inner_of_far (by norm_num) hS0 hy)
  obtain ⟨hlogs, hlog⟩ := hgrowth A.D A.Ds D Ds A.D_one hA hAs hDs hD hDsA hDA
  exact ⟨{
    r := rr
    w := ww
    S := Z.S
    ψ := ψ
    ψs := ψs
    D := D
    Ds := Ds
    r_anti := rr_strictAnti
    r_lim := tendsto_rr
    r_zero := rr_zero
    w_pos := ww_pos
    w_zero := ww_zero_le
    w_add := ww_add_le
    S_subset := fun k => (Z.S_subset k).trans (Z.K_subset k)
    S_sphere := fun k => nonempty_homeomorph_of_biLip (hD k)
      ((Z.chart k).compact.of_isClosed_subset (Z.closed k)
        (subset_union_left.trans (Z.chart k).sub)) ((hψ k).subset (Z.S_subset_gap k)) (hψout k)
    h_inner := fun k => (subset_union_left.trans (Z.nested k)).trans (Z.separates k)
    D_one := hD
    ψ_lip := hψ
    ψ_image := hψi
    ψ_in := hψin
    ψ_out := hψout
    Ds_one := hDs
    ψs_lip := hψs
    ψs_image := hψsi
    ψs_id := hψsid
    ψ_zero := hψ0
    ψ_succ := hψk
    log_Ds := hlogs
    log_D := hlog }⟩

end DetCofPos
