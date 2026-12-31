import DetCofPos.Weak.WeakInverse
import DetCofPos.Sel.FineCover
import DetCofPos.Sel.Translate

/-!
# Fine covers of the image of a uniform limit

`fineCovers_of_limit` is the end of the proof of `exists_fine_covers`, for an exponent `s > 2` and a
uniform limit on the single sphere `S_ρ`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

theorem fineCovers_of_limit {s : ℝ} (hs : 2 < s) {v : ℕ → Sp 3 → Tgt 3}
    (hv : ∀ n, ContDiff ℝ 1 (v n)) {E ρ : ℝ} (hE : 0 ≤ E) (hρ : 0 < ρ)
    (hvE : ∀ n (i : Fin 3) (b : Bool), ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1},
      ‖fderiv ℝ (fun a => v n (sphChart i (sgnB b) ρ a)) a‖ₑ ^ s ≤ ENNReal.ofReal E)
    {f : Sp 3 → Sp 3} (hf : TendstoUniformlyOn v f atTop (sph ρ)) :
    FineCovers (f '' sph ρ) (12 * (4 * (2 / (1 - 2 / s)) ^ 2) * E ^ (2 / s) + 1) := by
  intro η hη
  have hs0 : 0 < s := by linarith
  have h2s : 2 / s < 1 := (div_lt_one hs0).2 hs
  have hq : 0 < 1 - 2 / s := by linarith
  set M : ℝ := 4 * (2 / (1 - 2 / s)) ^ 2 with hM
  obtain ⟨m, hm0, hmη⟩ : ∃ m : ℕ, 0 < m ∧
      2 / (1 - 2 / s) * (2 / m) ^ (1 - 2 / s) * E ^ (1 / s) ≤ η / 2 := by
    have t1 : Tendsto (fun m : ℕ => (2 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have t2 := ((t1.rpow_const (p := 1 - 2 / s) (Or.inr hq.le)).const_mul
      (2 / (1 - 2 / s))).mul_const (E ^ (1 / s))
    rw [Real.zero_rpow hq.ne', mul_zero, zero_mul] at t2
    obtain ⟨m, h1, h2⟩ := ((t2.eventually (ge_mem_nhds (half_pos hη))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨m, h2, h1⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set δ : ℝ := min (η / 4) (1 / (7 * m)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨n, hnu⟩ := (Metric.tendstoUniformlyOn_iff.1 hf δ hδ0).exists
  have hcov := fun z : Fin 3 × Bool => exists_square_cover hs
    ((hv n).comp (contDiff_sphChart (i := z.1) (abs_sgnB z.2) ρ)) hE (hvE n z.1 z.2) hm0
  choose d hd0 hd1 hd2 hd3 using hcov
  have hch : ∀ (z : Fin 3 × Bool) a, sphChart z.1 (sgnB z.2) ρ a ∈ sph ρ := fun z a =>
    eN_sphChart (i := z.1) (abs_sgnB z.2) hρ.le a
  refine ⟨(Fin 3 × Bool) × (Fin 2 → Fin m), inferInstance,
    fun j => f (sphChart j.1.1 (sgnB j.1.2) ρ (sqCtr m j.2)), fun j => d j.1 j.2 + 2 * δ,
    fun j => ⟨by linarith [hd0 j.1 j.2], ?_⟩, ?_, ?_⟩
  · have := (hd3 j.1 j.2).trans hmη
    linarith [min_le_left (η / 4) (1 / (7 * (m : ℝ)))]
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : eN x = ρ := hx
    obtain ⟨i, ε, a, hε, ha, hax⟩ := exists_chart_eq (x := x) (by rw [hx']; exact hρ)
    obtain ⟨b, rfl⟩ : ∃ b, ε = sgnB b := by
      rcases hε with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    rw [hx'] at hax
    obtain ⟨j, hj⟩ := exists_mem_square hm0 ha
    refine mem_iUnion.2 ⟨((i, b), j), ?_⟩
    rw [mem_closedBall, ← hax]
    have k1 := hd1 (i, b) j a hj
    have k2 := hnu _ (hch (i, b) a)
    have k3 := hnu _ (hch (i, b) (sqCtr m j))
    rw [← dist_eq_norm] at k1
    simp only [Function.comp_apply] at k1
    have k4 := dist_triangle4 (f (sphChart i (sgnB b) ρ a)) (v n (sphChart i (sgnB b) ρ a))
      (v n (sphChart i (sgnB b) ρ (sqCtr m j))) (f (sphChart i (sgnB b) ρ (sqCtr m j)))
    rw [dist_comm (v n (sphChart i (sgnB b) ρ (sqCtr m j)))] at k4
    simp only at k2 k3
    linarith
  · have hsq : ∀ z j, (d z j + 2 * δ) ^ 2 ≤ 2 * d z j ^ 2 + 8 * δ ^ 2 := fun z j => by
      nlinarith [sq_nonneg (d z j - 2 * δ)]
    have hδm : 48 * (m : ℝ) ^ 2 * δ ^ 2 ≤ 1 := by
      have h1 : δ * (7 * m) ≤ 1 := by
        rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      have h2 : 0 ≤ δ * (7 * m) := by positivity
      nlinarith
    rw [Fintype.sum_prod_type]
    calc ∑ z, ∑ j, (d z j + 2 * δ) ^ 2
        ≤ ∑ _z : Fin 3 × Bool, (2 * (M * E ^ (2 / s)) + (m : ℝ) ^ 2 * (8 * δ ^ 2)) := by
          refine Finset.sum_le_sum fun z _ => (Finset.sum_le_sum fun j _ => hsq z j).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          refine add_le_add (mul_le_mul_of_nonneg_left (hd2 z) zero_le_two) (le_of_eq ?_)
          simp
      _ = 12 * M * E ^ (2 / s) + 48 * (m : ℝ) ^ 2 * δ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
      _ ≤ _ := by linarith

end DetCofPos.ReverseFilling
