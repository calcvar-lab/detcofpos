import DetCofPos.Sel.Weight
import DetCofPos.Sel.Stable
import DetCofPos.Checks

/-!
# The choice of the radius and of the translation

`exists_select` is `lem:select` for the condition `3/s + 2/q < 1` of an earlier version of the
article. The present
form is `exists_source_select` (`SourceSteps.lean`). The union of the edges of the grid of step `1/n` is
`edgeSet n`, and `N_ε (F) ⊆ E` is written as `ball y ε ⊆ E` for every `y ∈ F`.
-/

open Set Function Metric Topology
open scoped ENNReal NNReal

namespace DetCofPos.Paper

open DetCofPos

/-- The union of the edges of the cubes of the grid of step `1/n`. -/
def edgeSet (n : ℕ) : Set (Sp 3) :=
  {x | ∃ (z : Fin 3 → ℤ) (i : Fin 3), ∃ t ∈ Icc (0 : ℝ) 1,
    x = fun l => ((z l : ℝ) + if l = i then t else 0) / n}

/-- The translate `v (S_ρ) + u`. -/
def movedSphere (v : Sp 3 → Sp 3) (ρ : ℝ) (u : Sp 3) : Set (Sp 3) :=
  (fun y => y + u) '' (v '' sph ρ)

/-- `lem:select` for `3/s + 2/q < 1`. -/
theorem exists_select {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : Regime p sc q) (T : ℝ≥0) : ∃ C : ℝ, 100 ≤ C ∧
    ∀ v ∈ VClass p sc q T (1 / 1000), ∀ k n : ℕ, n = ⌈C * ww k ^ (-(1 / betaR p sc q))⌉₊ →
      ∃ (ρ : ℝ) (u : Sp 3), ρ ∈ Icc (rr k - ww k / 3) (rr k + ww k / 3) ∧
        (∀ i, u i ∈ Icc (0 : ℝ) (1 / n)) ∧
        ((∀ z : Fin 3 → ℤ, (fun i => (z i : ℝ) / n) ∉ movedSphere v.toFun ρ u) ∧
          (movedSphere v.toFun ρ u ∩ edgeSet n).Finite ∧
          ((movedSphere v.toFun ρ u ∩ edgeSet n).ncard : ℝ) ≤ C * n ^ 3) ∧
        (0 : Sp 3) ∈ inner (movedSphere v.toFun ρ u) ∧
        (∀ y ∈ movedSphere v.toFun ρ u, 0.78 < eN y ∧ eN y < 0.9) ∧
        ∀ y ∈ movedSphere v.toFun ρ u, ball y (2 / n) ⊆ v.toFun '' band (rr k) (ww k) := by
  classical
  obtain ⟨C, hC, H⟩ := exists_shell_weight hpq T
    (Finset.univ.image fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℤ)) (by
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      intro h
      have := congrFun h i
      simp at this)
  refine ⟨max C 200, le_trans (by norm_num) (le_max_right _ _), fun v hv k n hn => ?_⟩
  have hw := ww_pos k
  have hβ := hpq.beta_pos
  have hw1 : ww k ≤ 6 / 1000 := by
    rw [ww]
    refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
    nlinarith [sq_nonneg (k : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hone : 1 ≤ ww k ^ (-(1 / betaR p sc q)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw (by linarith) (by
      have : 0 < 1 / betaR p sc q := by positivity
      linarith)
  have hle : max C 200 * ww k ^ (-(1 / betaR p sc q)) ≤ n := hn ▸ Nat.le_ceil _
  have hn1 : C * ww k ^ (-(1 / betaR p sc q)) ≤ n := le_trans (by gcongr; exact le_max_left _ _) hle
  have hn2 : (200 : ℝ) ≤ n := by
    have h1 : (200 : ℝ) ≤ max C 200 := le_max_right _ _
    nlinarith
  have n0 : (0 : ℝ) < n := by linarith
  obtain ⟨K, ρ, u, -, hKb, -, -, hρ, hu, -, -, -, hball, hvert, hfin, hcard⟩ := H v hv k n hn1
  have hρ' := abs_le.1 hρ
  -- the size of the radii
  have hr1 : rr k ≤ 7 / 8 := by
    rw [rr]
    have : (3 : ℝ) / (40 * (k + 1)) ≤ 3 / 40 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    linarith
  have hr2 : 4 / 5 + ww k / 3 ≤ rr k := by
    rw [rr, ww]
    have hk : (0 : ℝ) < k + 1 := by positivity
    have h1 : (6 : ℝ) / (1000 * (k + 1) ^ 2) / 3 ≤ 3 / (40 * (k + 1)) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (k : ℝ), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have hρ1 : 4 / 5 ≤ ρ := by linarith
  have hρ2 : ρ ≤ 0.877 := by norm_num at hw1 ⊢; linarith
  have hS : sph ρ ⊆ shellC := fun x (hx : eN x = ρ) => by
    constructor <;> rw [hx] <;> norm_num at hρ2 ⊢ <;> linarith
  have hu2 : eN u ≤ 0.01 := by
    have h1 : ∀ i, |u i| ≤ 1 / n := fun i => by rw [abs_of_nonneg (hu i).1]; exact (hu i).2
    have h2 : (1 : ℝ) / n ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hn2
    have h3 := eN_le_two_mul_norm u
    have h4 : ‖u‖ ≤ 1 / n := (pi_norm_le_iff_of_nonneg (by positivity)).2 h1
    norm_num; linarith
  have hdisp : ∀ x ∈ sph ρ, eN (v.toFun x + u - x) ≤ 0.011 := fun x hx => by
    have h1 := hv.2.1 x (hS hx)
    have h2 := eN_add_le (v.toFun x - x) u
    rw [show v.toFun x + u - x = v.toFun x - x + u by abel]
    norm_num at h1 hu2 ⊢; linarith
  have hsize : ∀ x ∈ sph ρ, 0.78 < eN (v.toFun x + u) ∧ eN (v.toFun x + u) < 0.9 := fun x hx => by
    have h1 := hdisp x hx
    have h2 := eN_add_le (v.toFun x + u - x) x
    rw [sub_add_cancel] at h2
    have h3 := eN_sub_le x (v.toFun x + u) 0
    rw [sub_zero, sub_zero, eN_sub_comm] at h3
    have h4 : eN x = ρ := hx
    norm_num at h1 hρ2 ⊢
    constructor <;> linarith
  have hedge : edgeSet n ⊆
      latLines n (Finset.univ.image fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℤ)) := by
    rintro x ⟨z, i, t, -, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), z, t / n, fun l => ?_⟩
    by_cases h : l = i
    · subst h; simp; ring
    · simp [h]
  have hsub : movedSphere v.toFun ρ u ∩ edgeSet n ⊆ movedSphere v.toFun ρ u ∩ latLines n
      (Finset.univ.image fun i : Fin 3 => (Pi.single i 1 : Fin 3 → ℤ)) :=
    inter_subset_inter_right _ hedge
  have hcomp : movedSphere v.toFun ρ u = (fun x => v.toFun x + u) '' sph ρ := by
    rw [movedSphere, image_image]
  refine ⟨ρ, u, ⟨by linarith, by linarith⟩, hu, ⟨?_, hfin.subset hsub, ?_⟩, ?_, ?_, ?_⟩
  · rintro z ⟨y, hy, hz⟩; exact hvert y hy z hz
  · calc ((movedSphere v.toFun ρ u ∩ edgeSet n).ncard : ℝ) ≤ _ := by
          exact_mod_cast ncard_le_ncard hsub hfin
      _ ≤ C * n ^ 3 := hcard
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [hcomp]
    have hρ0 : 0 < ρ := by linarith
    have hc : IsCompact (sph ρ) := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_eN continuous_const)
        ((isBounded_eN_lt (ρ + 1)).subset fun x (hx : eN x = ρ) => ?_)
      change eN x < ρ + 1; linarith
    refine mem_inner_image hc ((hv.1.1.mono hS).add continuousOn_const) ?_ fun x hx t ht h0 => ?_
    · rw [inner_sph hρ0]
      change eN 0 < ρ
      rwa [eN_eq_zero.2 rfl]
    · have h1 : x = -(t • (v.toFun x + u - x)) := eq_neg_of_add_eq_zero_left h0
      have h2 : eN x = |t| * eN (v.toFun x + u - x) := by
        conv_lhs => rw [h1, eN_neg, eN_smul]
      rw [abs_of_nonneg ht.1, show eN x = ρ from hx] at h2
      have h3 := hdisp x hx
      have h4 := eN_nonneg (v.toFun x + u - x)
      norm_num at h3
      nlinarith [ht.1, ht.2]
  · rw [hcomp]; rintro _ ⟨x, hx, rfl⟩; exact hsize x hx
  · rintro _ ⟨y, hy, rfl⟩; exact (hball y hy).trans hKb

end DetCofPos.Paper
