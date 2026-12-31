import DetCofPos.Alexander.TetChart
import DetCofPos.Annulus.Statement
import DetCofPos.Assembly

/-!
# Charts of the balls of a selection

* `exists_selection_chart`: the balls bounded by the spheres of a `Selection`, with their outer
  collars, have charts of cost at most `exp (C₂ N_k ^ a)`.

The exponent `a` is absolute, but it is very large. Its value has no effect on the final theorems,
because the numbers `N_k` grow polynomially and (S4) asks for a bound by `b ^ k`.
-/

open Set Metric Geometry
open scoped ENNReal NNReal

namespace DetCofPos

open Alexander

theorem bigCube_eq : bigCube = closedBall (0 : Sp 3) 2 := by
  ext x
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_two]
  rfl

/-- **The charts of the balls of a selection**, with a cost `exp (C₂ N_k ^ a)`. -/
theorem exists_selection_chart {C₁ : ℝ} (hC₁ : 1 ≤ C₁) : ∃ (C₂ : ℝ) (a : ℕ), 1 ≤ C₂ ∧
    ∀ (p : ℝ) (sc : CofExp) (q : ℝ) (h : Sp 3 → Sp 3) (Z : Selection p sc q C₁ h) (k : ℕ) (M : ℝ), Z.N k ≤ M →
      ∃ f, IsBallChart (Real.exp (C₂ * M ^ a)) (Z.S k) (Z.region k) f := by
  classical
  obtain ⟨C, a, hC, chart⟩ := exists_sphere_chart
  have hA : 0 ≤ C * C₁ ^ a := by positivity
  refine ⟨66560 + 10 * C₁ + 5 * (C * C₁ ^ a), 14 * (a + 1), by linarith, fun p sc q h Z k M hM => ?_⟩
  have hN := Z.one_le_N k
  have hN0 : 0 < Z.N k := by linarith
  set N := Z.N k with hNdef
  set X := C₁ * N ^ 14 with hX
  have hN14 : N ≤ N ^ 14 := le_self_pow₀ hN (by norm_num)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hN)
  have hSK : Z.S k ⊆ ball 0 2 := by
    refine (Z.S_subset k).trans (interior_subset.trans ((Z.shell k).subset.trans ?_))
    rw [bigCube_eq, interior_closedBall _ two_ne_zero]
  obtain ⟨g, hg⟩ := chart (Z.tri k) (Z.S k) X X hX1 hX1 le_rfl (Z.tri_finite k)
    ((Z.tri_space k).trans bigCube_eq)
    ((Z.tri_card k).trans (mul_le_mul_of_nonneg_left hN14 (by linarith)))
    (Z.tri_metric k) (Z.sphere k) hSK (Z.tri_sphere k)
  have hc : Convex ℝ (Z.tri k).space := by rw [Z.tri_space k]; exact convex_bigCube
  have b := biLip_of_dist (Z.tri_finite k) hc hX1 (Z.tri_metric k) (Z.tri_ball k) hg
  set R := Real.exp (C * X ^ a) with hR
  have hR1 : 1 ≤ R := hg.one_le
  -- one constant for all the bounds
  set L := 2 * X ^ 2 * R with hL
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX3 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have hXR : X ^ 2 ≤ X ^ 2 * R := le_mul_of_one_le_right (by positivity) hR1
  have hRX : R ≤ X ^ 2 * R := le_mul_of_one_le_left (by positivity) hX3
  have hXL : X ≤ L := by rw [hL]; linarith
  have hL1 : 1 ≤ L := hX1.trans hXL
  have b' : BiLip (32 * L ^ 2) g (Z.S k ∪ inner (Z.S k)) := by
    refine b.mono (one_le_mul_of_one_le_of_one_le (by linarith) hR1) ?_
    calc 64 * X ^ 2 * R = 32 * L := by rw [hL]; ring
      _ ≤ 32 * L ^ 2 := by nlinarith
  obtain ⟨ι, _, Q, hι, hQ, hp⟩ := hg.pieces
  obtain ⟨f, hf⟩ := exists_ballChart_of (Z.tri_finite k) hc hL1
    (fun s hs => UnitComparable.mono hX1 (Z.tri_metric k s hs) hXL) (Z.S_isClosed k)
    (IsBicollar.mono hX1 (Z.bicollar k) hXL) (Z.tri_ball k) (Z.tri_pos k) b' hg.image
    ⟨Finset.univ.image Q, by
      have h1 : ((Finset.univ.image Q).card : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Finset.card_image_le
      have : R ≤ L := by rw [hL]; linarith
      linarith, fun D hD => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
        exact (hp i).convex, by
        rw [← hQ]; ext x; simp, fun D hD => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
        obtain ⟨m, v, hm⟩ := (hp i).aff.exists_linear (hp i).convex
        exact ⟨m.toAffineMap + AffineMap.const ℝ (Sp 3) v, fun x hx => hm x hx⟩⟩
  refine ⟨f, IsBallChart.mono (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL1))
    hf ?_⟩
  -- the cost
  have e1 : (66560 : ℝ) ≤ Real.exp 66560 := by have := Real.add_one_le_exp (66560 : ℝ); linarith
  have e2 : X ≤ Real.exp X := by have := Real.add_one_le_exp X; linarith
  have n1 : 1 ≤ N ^ (14 * (a + 1)) := one_le_pow₀ hN
  have n2 : N ^ 14 ≤ N ^ (14 * (a + 1)) := pow_le_pow_right₀ hN (by omega)
  have n3 : X ^ a ≤ C₁ ^ a * N ^ (14 * (a + 1)) := by
    rw [hX, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by omega)) (by positivity)
  calc 2080 * L ^ 5 = 66560 * X ^ 10 * R ^ 5 := by rw [hL]; ring
    _ ≤ Real.exp 66560 * Real.exp X ^ 10 * R ^ 5 := by gcongr
    _ = Real.exp (66560 + 10 * X + 5 * (C * X ^ a)) := by
        rw [hR, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        norm_num
    _ ≤ Real.exp ((66560 + 10 * C₁ + 5 * (C * C₁ ^ a)) * N ^ (14 * (a + 1))) := by
        refine Real.exp_le_exp.2 ?_
        have k1 := mul_le_mul_of_nonneg_left n2 (by linarith : 0 ≤ C₁)
        have k2 := mul_le_mul_of_nonneg_left n3 (by linarith : 0 ≤ C)
        rw [hX]
        rw [hX] at k2
        nlinarith
    _ ≤ _ := by gcongr

end DetCofPos
