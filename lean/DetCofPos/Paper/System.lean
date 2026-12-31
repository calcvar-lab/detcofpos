import DetCofPos.Sel.HypGFinal
import DetCofPos.Paper.Chart

/-!
# The systems of spheres

`exists_system` is `prop:system` for the condition `3/s + 2/q < 1` of an earlier version of the
article. The present
form is `exists_source_system` (`SourceSteps.lean`). The number `δ₀` is `1 / 1000`.
-/

open Set Function Metric Topology
open scoped ENNReal NNReal

namespace DetCofPos.Paper

open DetCofPos

/-- The conclusion of `prop:system` for the map `v`, with `D (P) = P ∪ inner P`. The regions are
`E_{-1} = (inner (P 0))ᶜ` and `E_k = (P k ∪ inner (P k)) \ inner (P (k + 1))`. -/
structure IsSystem (M : ℝ) (d : ℕ) (v : Sp 3 → Sp 3) (P : ℕ → Set (Sp 3)) : Prop where
  sphere : ∀ k, IsPolySphere (P k)
  place : ∀ k, P k ⊆ v '' band (rr k) (ww k)
  nested : ∀ k, v '' sph (4 / 5) ∪ (P (k + 1) ∪ inner (P (k + 1))) ⊆ inner (P k)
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

/-- `prop:system` for `3/s + 2/q < 1`. -/
theorem exists_system {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : Regime p sc q) (T : ℝ≥0) : ∃ (M : ℝ) (d : ℕ), 1 ≤ M ∧ 1 ≤ d ∧
    ∀ v ∈ VClass p sc q T (1 / 1000), ∃ P : ℕ → Set (Sp 3), IsSystem M d v.toFun P := by
  obtain ⟨C, e, hC, H⟩ := exists_chartSel hpq T
  set c : ℝ := Real.log (6 * 10 ^ 12) + 25 * C with hc
  have hl : 0 ≤ Real.log (6 * 10 ^ 12) := Real.log_nonneg (by norm_num)
  have hc0 : 0 < c := by linarith
  refine ⟨2 + 2 * c + 2 * c * 2 ^ e, e + 1, ?_, by omega, fun v hv => ?_⟩
  · have : 0 ≤ 2 * c * 2 ^ e := by positivity
    linarith
  obtain ⟨Z⟩ := H v hv
  obtain ⟨A, hA, hAs⟩ := Z.exists_annulusCharts (by linarith) hv.2.1
  have hS0 : ∀ y ∈ Z.S 0, eN y < 93 / 100 := fun y hy =>
    Z.K_zero_lt hv.2.1 y (Z.S_subset 0 hy)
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
  refine ⟨Z.S, ⟨fun k => ⟨exists_triangles (Z.poly k), homeo_sph (one k)
      ((Z.chart k).compact.of_isClosed_subset (Z.closed k)
        (subset_union_left.trans (Z.chart k).sub))
      ((Z.chart k).biLip.subset (subset_union_left.trans (Z.chart k).sub))
      (Z.chart k).image_sphere⟩,
    fun k => (Z.S_subset k).trans (Z.K_subset k),
    fun k => union_subset ((subset_union_left.trans (Z.nested k)).trans (Z.separates k))
      ((Z.chart (k + 1)).sub.trans (Z.G_succ k)),
    ψs, ψ, Ds, D, hDs, hD, hψs, hψsi, fun k => hgap k ▸ hψ k, fun k => hgap k ▸ hψi k, ?_,
    fun y hy => hψsid y (by norm_num at hy ⊢; exact hy), fun k => ⟨hψout k, hψin k⟩, hψ0, hψk, ?_,
    fun k => ?_⟩⟩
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
