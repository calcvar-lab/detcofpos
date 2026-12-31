import DetCofPos.Weak.SourceAtlas
import DetCofPos.Paper.Chart
import DetCofPos.Paper.Select

/-!
# The choice of the spheres and the systems of spheres, in the source

`exists_source_select` is `lem:select` and `exists_source_system` is `prop:system` of the article, for
`2/s + 1/q < 1`. The number `δ₀` is `1 / 1000`, and `sourceBand v k` is the set of the points `x` of the shell with
`r_k - w_k < |v x| < r_k + w_k`.
-/

open Set Function Metric Topology
open scoped ENNReal NNReal

namespace DetCofPos.Paper

open DetCofPos DetCofPos.ReverseFilling

/-- **`lem:select`.** The topological sphere `F` is the image of a Euclidean sphere under a continuous injective
map. -/
theorem exists_source_select {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : WeakRegime p sc q) (T : ℝ≥0) :
    ∃ C : ℝ, 100 ≤ C ∧ ∀ v ∈ VClass p sc q T (1 / 1000), ∀ k n : ℕ,
      n = ⌈C * ww k ^ (-(1 / (1 - 3 / p)))⌉₊ → ∃ F : Set (Sp 3),
        (∃ (ρ : ℝ) (f : Sp 3 → Sp 3), 0 < ρ ∧ ContinuousOn f (sph ρ) ∧ InjOn f (sph ρ) ∧
          F = f '' sph ρ) ∧
        ((∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ) / n) ∉ F) ∧ (F ∩ edgeSet n).Finite ∧
          ((F ∩ edgeSet n).ncard : ℝ) ≤ C * n ^ 3) ∧
        (0 : Sp 3) ∈ inner F ∧ (∀ y ∈ F, 0.78 < eN y ∧ eN y < 0.9) ∧
        ∀ y ∈ F, ball y (2 / n) ⊆ sourceBand v.toFun k := by
  have hp := hpq.three_lt
  obtain ⟨C, hC, H⟩ := grid_of_sections hp
    (sectionBound_of_two_lt hp hpq.q_pos hpq.two_lt_sigma T)
  refine ⟨max C 100, le_max_right _ _, fun v hv k n hn => ?_⟩
  have hw := ww_pos k
  have hle : C * ww k ^ (-(1 / (1 - 3 / p))) ≤ n := by
    refine le_trans ?_ (hn ▸ Nat.le_ceil _)
    gcongr
    exact le_max_left _ _
  obtain ⟨g, ρ, f, hρ, hf, hi, he, hz, hnb, hfin, hcard⟩ := H v hv k n hle
  have hedge : edgeSet n ⊆ latLines n axes := by
    rintro x ⟨z, i, t, -, rfl⟩
    refine ⟨Pi.single i 1, Finset.mem_image_of_mem _ (Finset.mem_univ i), z, t / n, fun l => ?_⟩
    by_cases h : l = i
    · subst h; simp; ring
    · simp [h]
  have hsub : g.F ∩ edgeSet n ⊆ g.F ∩ latLines n axes := inter_subset_inter_right _ hedge
  have n0 : (0 : ℝ) < n := by exact_mod_cast g.hn
  refine ⟨g.F, ⟨ρ, f, hρ, hf, hi, he⟩, ⟨g.vert, hfin.subset hsub, ?_⟩, hz, fun y hy => ?_, hnb⟩
  · calc ((g.F ∩ edgeSet n).ncard : ℝ) ≤ (g.F ∩ latLines n axes).ncard := by
          exact_mod_cast ncard_le_ncard hsub hfin
      _ ≤ C * n ^ 3 := hcard
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have := band_near hv (hnb y hy (mem_ball_self (by positivity)))
    norm_num at this ⊢
    exact this

/-- The conclusion of `prop:system` for the map `v`, with `D (P) = P ∪ inner P`. The regions are
`E_{-1} = (inner (P 0))ᶜ` and `E_k = (P k ∪ inner (P k)) \ inner (P (k + 1))`. -/
structure IsSourceSystem (M : ℝ) (d : ℕ) (v : Sp 3 → Sp 3) (P : ℕ → Set (Sp 3)) : Prop where
  sphere : ∀ k, IsPolySphere (P k)
  place : ∀ k, P k ⊆ sourceBand v k
  nested : ∀ k, {x | eN x ≤ 0.78} ∪ (P (k + 1) ∪ inner (P (k + 1))) ⊆ inner (P k)
  bounded : ∀ k, ∀ x ∈ P k ∪ inner (P k), eN x < 0.9
  inside : ∀ k, ∀ x ∈ shellC, eN (v x) < rr k - ww k → x ∈ inner (P k)
  outside : ∀ k, ∀ x ∈ shellC, rr k + ww k < eN (v x) → x ∉ P k ∪ inner (P k)
  charts : ∃ (ψs : Sp 3 → Sp 3) (ψ : ℕ → Sp 3 → Sp 3) (Ls : ℝ) (L : ℕ → ℝ),
    1 ≤ Ls ∧ (∀ k, 1 ≤ L k) ∧ BiLip Ls ψs (inner (P 0))ᶜ ∧
    ψs '' (inner (P 0))ᶜ = {z | 1 / 2 ≤ eN z} ∧
    (∀ k, BiLip (L k) (ψ k) ((P k ∪ inner (P k)) \ inner (P (k + 1)))) ∧
    (∀ k, ψ k '' ((P k ∪ inner (P k)) \ inner (P (k + 1))) = annulus 1 2) ∧
    ψs '' P 0 = sph (1 / 2) ∧ (∀ y, 0.93 ≤ eN y → ψs y = y) ∧
    (∀ k, ψ k '' P k = sph 2 ∧ ψ k '' P (k + 1) = sph 1) ∧
    (∀ y ∈ P 0, ψ 0 y = (4 : ℝ) • ψs y) ∧
    (∀ k, ∀ y ∈ P (k + 1), ψ (k + 1) y = (2 : ℝ) • ψ k y) ∧
    Real.log Ls ≤ M ∧ ∀ k : ℕ, Real.log (L k) ≤ M * ((k : ℝ) + 1) ^ d

/-- **`prop:system`.** -/
theorem exists_source_system {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : WeakRegime p sc q) (T : ℝ≥0) :
    ∃ (M : ℝ) (d : ℕ), 1 ≤ M ∧ 1 ≤ d ∧ ∀ v ∈ VClass p sc q T (1 / 1000),
      ∃ P : ℕ → Set (Sp 3), IsSourceSystem M d v.toFun P := by
  have hp := hpq.three_lt
  obtain ⟨C, e, hC, H⟩ := charts_of_grid hp
    (grid_of_sections hp (sectionBound_of_two_lt hp hpq.q_pos hpq.two_lt_sigma T))
  set c : ℝ := Real.log (6 * 10 ^ 12) + 25 * C with hc
  have hl : 0 ≤ Real.log (6 * 10 ^ 12) := Real.log_nonneg (by norm_num)
  have hc0 : 0 < c := by linarith
  refine ⟨2 + 2 * c + 2 * c * 2 ^ e, e + 1, ?_, by omega, fun v hv => ?_⟩
  · have : 0 ≤ 2 * c * 2 ^ e := by positivity
    linarith
  obtain ⟨Z⟩ := H v hv
  have hK0 : ∀ y ∈ sourceBand v.toFun 0, eN y < 93 / 100 :=
    fun y hy => (band_near hv hy).2.trans (by norm_num)
  obtain ⟨A, hA, hAs⟩ := Z.exists_annulusCharts (by linarith) hK0
  have hS0 : ∀ y ∈ Z.S 0, eN y < 93 / 100 := fun y hy => hK0 y ((Z.placed 0).band hy)
  obtain ⟨ψ, ψs, D, Ds, hD, hψ, hψi, hψin, hψout, hDs, hψs, hψsi, hψsid, hψ0, hψk, hDsA, hDA⟩ :=
    exists_compatible_charts A Z.S_subset_gap Z.S_succ_subset_gap (fun y hy => (hS0 y hy).le)
      (fun y hy hy' => hy'.1 hy) (fun y hy => not_mem_inner_of_far (by norm_num) hS0 hy)
  have one : ∀ k : ℕ, 1 ≤ Real.exp (C * ((k : ℝ) + 1) ^ e) := fun k =>
    Real.one_le_exp (by positivity)
  have hDsl : Real.log Ds ≤ 2 * c := by
    have h1 : Real.log Ds ≤ 2 * Real.log A.Ds := by
      calc Real.log Ds ≤ Real.log (A.Ds ^ 2) := Real.log_le_log (by linarith) hDsA
        _ = _ := by rw [Real.log_pow]; norm_num
    linarith
  have hgap : ∀ k, gap (Z.S k) (Z.S (k + 1)) =
      (Z.S k ∪ inner (Z.S k)) \ inner (Z.S (k + 1)) := fun k => by rw [gap, union_comm]
  have hout : ∀ k, ∀ x ∈ outer (Z.S k), x ∉ Z.S k ∪ inner (Z.S k) := fun k x hx => by
    rw [← compl_inner_union, union_comm] at hx; exact hx
  refine ⟨Z.S, ⟨fun k => ⟨exists_triangles (Z.poly k), homeo_sph (one k)
      ((Z.chart k).compact.of_isClosed_subset (Z.closed k)
        (subset_union_left.trans (Z.chart k).sub))
      ((Z.chart k).biLip.subset (subset_union_left.trans (Z.chart k).sub))
      (Z.chart k).image_sphere⟩,
    fun k => (Z.placed k).band,
    fun k => union_subset
      (fun x hx => (Z.placed k).small hv (le_trans (show eN x ≤ 0.78 from hx) (by norm_num)))
      ((Z.chart (k + 1)).sub.trans (Z.G_succ k)),
    fun k x hx => ?_,
    fun k x hx h => (Z.placed k).inside hv hp hx h,
    fun k x hx h => hout k x ((Z.placed k).outside hv hp hx h),
    ψs, ψ, Ds, D, hDs, hD, hψs, hψsi, fun k => hgap k ▸ hψ k, fun k => hgap k ▸ hψi k, ?_,
    fun y hy => hψsid y (by norm_num at hy ⊢; exact hy), fun k => ⟨hψout k, hψin k⟩, hψ0, hψk, ?_,
    fun k => ?_⟩⟩
  · by_contra! h
    exact hout k x ((Z.placed k).far hv (le_trans (by norm_num) h)) hx
  · -- the image of the first sphere
    have h4 : ∀ y ∈ Z.S 0, ψs y = (4⁻¹ : ℝ) • ψ 0 y := fun y hy => by
      rw [hψ0 y hy, smul_smul]; norm_num
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h1 : eN (ψ 0 y) = 2 := (hψout 0).subset (mem_image_of_mem _ hy)
      change eN _ = _
      rw [h4 y hy, eN_smul, h1]; norm_num
    · intro hz
      have hz' : eN z = 1 / 2 := hz
      obtain ⟨y, hy, h1⟩ := (hψout 0).symm.subset (show (4 : ℝ) • z ∈ sph 2 by
        change eN _ = _; rw [eN_smul, hz']; norm_num)
      exact ⟨y, hy, by rw [h4 y hy, h1, smul_smul]; norm_num⟩
  · have : 0 ≤ 2 * c * 2 ^ e := by positivity
    linarith
  · -- the logarithms
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hADx : ∀ j ∈ Finset.range (k + 1), Real.log (A.D j ^ 2) ≤
        2 * c * (2 ^ e * ((k : ℝ) + 1) ^ e) := by
      intro j hj
      have hjk : (j : ℝ) + 2 ≤ 2 * ((k : ℝ) + 1) := by
        have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        linarith
      have h7 : c * ((j : ℝ) + 2) ^ e ≤ c * (2 * ((k : ℝ) + 1)) ^ e := by gcongr
      rw [mul_pow] at h7
      rw [Real.log_pow]
      have := hA j
      push_cast
      linarith
    have hprod : Real.log (∏ j ∈ Finset.range (k + 1), A.D j ^ 2) ≤
        (k + 1) * (2 * c * (2 ^ e * ((k : ℝ) + 1) ^ e)) := by
      rw [Real.log_prod fun j _ => by have := A.D_one j; positivity]
      refine (Finset.sum_le_sum hADx).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; exact le_rfl
    have hprod1 : 1 ≤ ∏ j ∈ Finset.range (k + 1), A.D j ^ 2 :=
      Finset.prod_induction _ (fun t : ℝ => 1 ≤ t) (fun _ _ => one_le_mul_of_one_le_of_one_le)
        le_rfl fun j _ => one_le_pow₀ (A.D_one j)
    have h1 : Real.log (D k) ≤
        Real.log (4 ^ (k + 1) * Ds * ∏ j ∈ Finset.range (k + 1), A.D j ^ 2) :=
      Real.log_le_log (by linarith [hD k]) (hDA k)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h1
    have h2 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have h3 : ((k + 1 : ℕ) : ℝ) * Real.log 4 ≤ ((k + 1 : ℕ) : ℝ) * 2 := by gcongr
    push_cast at h1 h3
    have p1 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ (e + 1) := le_self_pow₀ hk1 (by omega)
    have p2 : 1 ≤ ((k : ℝ) + 1) ^ (e + 1) := one_le_pow₀ hk1
    have p3 : ((k : ℝ) + 1) * (2 * c * (2 ^ e * ((k : ℝ) + 1) ^ e)) =
        2 * c * 2 ^ e * ((k : ℝ) + 1) ^ (e + 1) := by ring
    rw [p3] at hprod
    nlinarith

end DetCofPos.Paper
