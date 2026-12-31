import DetCofPos.External.Morrey

/-!
# Fine covers of the image of a square

Let `f` be a `C¹` map on `[-1, 1]²` and let `p > 2`. Divide the square into `m²` equal squares.
By Morrey's inequality in dimension two, the images of the small squares have diameters `d` with
`∑ d² ≤ C (∫ |Df|^p)^(2/p)`, where `C` does not depend on `m`, and each `d` tends to zero when `m`
tends to infinity. This replaces the area of the image (Section 2.1 of [v2]).
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- The centers of the small squares. -/
noncomputable def sqCtr (m : ℕ) (j : Fin 2 → Fin m) : Sp 2 := fun i => -1 + (2 * (j i : ℝ) + 1) / m

theorem exists_mem_square {m : ℕ} (hm : 0 < m) {a : Sp 2} (ha : ∀ i, |a i| ≤ 1) :
    ∃ j : Fin 2 → Fin m, ∀ i, |a i - sqCtr m j i| ≤ 1 / m := by
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∀ t : ℝ, |t| ≤ 1 → ∃ j : Fin m, |t - (-1 + (2 * (j : ℝ) + 1) / m)| ≤ 1 / m := by
    intro t ht
    obtain ⟨t1, t2⟩ := abs_le.1 ht
    set s : ℝ := (t + 1) * m / 2 with hs
    have hs0 : 0 ≤ s := by have : 0 ≤ t + 1 := by linarith
                           positivity
    have hsm : s ≤ m := by rw [hs]; nlinarith
    have et : t = -1 + 2 * s / m := by rw [hs]; field_simp; ring
    -- the index is the integral part, except at the right end
    obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin m, (j : ℝ) ≤ s ∧ s ≤ j + 1 := by
      by_cases hlt : ⌊s⌋₊ < m
      · exact ⟨⟨_, hlt⟩, Nat.floor_le hs0, (Nat.lt_floor_add_one s).le⟩
      · have h1 : (m : ℝ) ≤ s := (Nat.cast_le.2 (not_lt.1 hlt)).trans (Nat.floor_le hs0)
        refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩ <;>
          simp only [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one, Nat.succ_eq_add_one,
            zero_add] <;> linarith
    refine ⟨j, ?_⟩
    have e : t - (-1 + (2 * (j : ℝ) + 1) / m) = (2 * (s - j) - 1) / m := by rw [et]; ring
    rw [e, abs_div, abs_of_pos h0]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) h0.le
  choose j hj using fun i => key (a i) (ha i)
  exact ⟨j, hj⟩

/-- **Fine covers.** The constant is `C = 4 (2 / (1 - 2 / p))²`. -/
theorem exists_square_cover {p : ℝ} (hp : 2 < p) {f : Sp 2 → Tgt 3} (hf : ContDiff ℝ 1 f)
    {E : ℝ} (hE : 0 ≤ E)
    (hfE : ∫⁻ a in {a : Sp 2 | ∀ i, |a i| ≤ 1}, ‖fderiv ℝ f a‖ₑ ^ p ≤ ENNReal.ofReal E)
    {m : ℕ} (hm : 0 < m) : ∃ d : (Fin 2 → Fin m) → ℝ, (∀ j, 0 ≤ d j) ∧
      (∀ j, ∀ a : Sp 2, (∀ i, |a i - sqCtr m j i| ≤ 1 / m) → ‖f a - f (sqCtr m j)‖ ≤ d j) ∧
      ∑ j, d j ^ 2 ≤ 4 * (2 / (1 - 2 / p)) ^ 2 * E ^ (2 / p) ∧
      ∀ j, d j ≤ 2 / (1 - 2 / p) * (2 / m) ^ (1 - 2 / p) * E ^ (1 / p) := by
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 < p := by linarith
  have h2p : 2 / p < 1 := (div_lt_one hp0).2 hp
  have hq : 0 < 1 - 2 / p := by linarith
  set M : ℝ := 2 / (1 - 2 / p) with hM
  have hM0 : 0 < M := by positivity
  set ℓ : ℝ := 2 / m with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set Q : (Fin 2 → Fin m) → Set (Sp 2) := fun j => cube ℓ (sqCtr m j) with hQ
  have hmem : ∀ j a, a ∈ Q j ↔ ∀ i, |a i - sqCtr m j i| < 1 / m := by
    intro j a
    have e : ℓ / 2 = 1 / m := by rw [hℓ]; ring
    simp only [hQ, cube, mem_univ_pi, mem_Ioo, e, abs_lt]
    exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hQbox : ∀ j, Q j ⊆ {a : Sp 2 | ∀ i, |a i| ≤ 1} := by
    intro j a ha i
    obtain ⟨h1, h2⟩ := abs_lt.1 ((hmem j a).1 ha i)
    have hj : (j i : ℝ) + 1 ≤ m := by exact_mod_cast (j i).2
    have h3 : (2 * (j i : ℝ) + 1) / m + 1 / m ≤ 2 := by
      rw [← add_div, div_le_iff₀ h0]; linarith
    have h4 : 1 / (m : ℝ) ≤ (2 * (j i : ℝ) + 1) / m :=
      div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg (j i : ℕ) : (0 : ℝ) ≤ _)]) h0.le
    simp only [sqCtr] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hQd : Pairwise (Function.onFun Disjoint Q) := by
    intro j j' hne
    refine Set.disjoint_left.2 fun a ha ha' => hne (funext fun i => ?_)
    obtain ⟨h1, h2⟩ := abs_lt.1 ((hmem j a).1 ha i)
    obtain ⟨h3, h4⟩ := abs_lt.1 ((hmem j' a).1 ha' i)
    simp only [sqCtr] at h1 h2 h3 h4
    have e : ∀ x : ℝ, (2 * x + 1) / m = 2 * (x / m) + 1 / m := fun x => by ring
    rw [e] at h1 h2 h3 h4
    have k1 : (j i : ℝ) / m < (j' i + 1) / m := by rw [add_div]; linarith
    have k2 : (j' i : ℝ) / m < (j i + 1) / m := by rw [add_div]; linarith
    have k3 := (div_lt_div_iff_of_pos_right h0).1 k1
    have k4 := (div_lt_div_iff_of_pos_right h0).1 k2
    have k5 : (j i : ℕ) < j' i + 1 := by exact_mod_cast k3
    have k6 : (j' i : ℕ) < j i + 1 := by exact_mod_cast k4
    exact Fin.ext (by omega)
  -- the energies of the small squares
  set A : (Fin 2 → Fin m) → ℝ≥0∞ := fun j => ∫⁻ a in Q j, ‖fderiv ℝ f a‖ₑ ^ p with hA
  have hAs : ∑ j, A j ≤ ENNReal.ofReal E := by
    rw [← tsum_fintype (L := .unconditional _),
      ← lintegral_iUnion (fun j => (isOpen_cube _ _).measurableSet) hQd]
    exact (lintegral_mono_set (iUnion_subset hQbox)).trans hfE
  have hAt : ∀ j, A j ≠ ⊤ := fun j => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Finset.single_le_sum (f := A) (fun _ _ => zero_le) (Finset.mem_univ j)).trans hAs)
  set α : (Fin 2 → Fin m) → ℝ := fun j => (A j).toReal with hα
  have hα0 : ∀ j, 0 ≤ α j := fun j => ENNReal.toReal_nonneg
  have hαs : ∑ j, α j ≤ E := by
    rw [hα, ← ENNReal.toReal_sum fun j _ => hAt j]
    exact ENNReal.toReal_le_of_le_ofReal hE hAs
  have hαE : ∀ j, α j ≤ E := fun j =>
    (Finset.single_le_sum (fun j _ => hα0 j) (Finset.mem_univ j)).trans hαs
  refine ⟨fun j => M * ℓ ^ (1 - 2 / p) * α j ^ (1 / p), fun j => ?_, fun j => ?_, ?_, fun j => ?_⟩
  · have := hα0 j; positivity
  · -- Morrey's inequality on the open square, then the closed square
    have hin : ∀ a ∈ Q j, ‖f a - f (sqCtr m j)‖ ≤ M * ℓ ^ (1 - 2 / p) * α j ^ (1 / p) := by
      intro a ha
      have hc : sqCtr m j ∈ Q j := (hmem j _).2 fun i => by simpa using h0
      have k := morrey_C1_cube (N := 2) (p := p) (by linarith) (by exact_mod_cast hp) hf hℓ0 ha hc
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le] at k
      have e : (∫⁻ x in cube ℓ (sqCtr m j), ‖fderiv ℝ f x‖ₑ ^ p) ^ (1 / p) =
          ENNReal.ofReal (α j ^ (1 / p)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (hα0 j) (by positivity), hα,
          ENNReal.ofReal_toReal (hAt j)]
      have := hα0 j
      rw [e, ← ENNReal.ofReal_mul (by push_cast; positivity), ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff (by push_cast; positivity)] at k
      push_cast at k
      exact k
    intro a ha
    have hcl : a ∈ closure (Q j) := by
      rw [hQ]; simp only [cube]
      rw [closure_pi_set]
      intro i _
      have e : ℓ / 2 = 1 / m := by rw [hℓ]; ring
      obtain ⟨h1, h2⟩ := abs_le.1 (ha i)
      have : (0 : ℝ) < 1 / m := by positivity
      change a i ∈ closure (Ioo _ _)
      rw [closure_Ioo (by linarith), e]
      exact ⟨by linarith, by linarith⟩
    have hcs : IsClosed {a | ‖f a - f (sqCtr m j)‖ ≤ M * ℓ ^ (1 - 2 / p) * α j ^ (1 / p)} :=
      isClosed_le (hf.continuous.sub continuous_const).norm continuous_const
    exact closure_minimal hin hcs hcl
  · -- the sum of the squares, by the power mean inequality
    have hr : (1 : ℝ) ≤ p / 2 := by linarith
    set B : ℝ := ∑ j, α j ^ (2 / p) with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => by have := hα0 j; positivity
    have k1 := Real.rpow_sum_le_const_mul_sum_rpow (s := (Finset.univ : Finset (Fin 2 → Fin m)))
      (fun j => α j ^ (2 / p)) hr
    have e1 : ∀ j, |α j ^ (2 / p)| = α j ^ (2 / p) := fun j =>
      abs_of_nonneg (Real.rpow_nonneg (hα0 j) _)
    have e2 : ∀ j, (α j ^ (2 / p)) ^ (p / 2) = α j := fun j => by
      rw [← Real.rpow_mul (hα0 j), show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]
    have e3 : ((Finset.univ : Finset (Fin 2 → Fin m)).card : ℝ) = (m : ℝ) ^ 2 := by
      simp
    simp only [e1, e2, e3] at k1
    have k2 : B ≤ ((m : ℝ) ^ 2) ^ (1 - 2 / p) * E ^ (2 / p) := by
      have h1 : B = (B ^ (p / 2)) ^ (2 / p) := by
        rw [← Real.rpow_mul hB0, show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
      rw [h1]
      calc (B ^ (p / 2)) ^ (2 / p) ≤ (((m : ℝ) ^ 2) ^ (p / 2 - 1) * E) ^ (2 / p) := by
            refine Real.rpow_le_rpow (by positivity) (k1.trans ?_) (by positivity)
            gcongr
        _ = _ := by
            rw [Real.mul_rpow (by positivity) hE, ← Real.rpow_mul (by positivity),
              show (p / 2 - 1) * (2 / p) = 1 - 2 / p by field_simp]
    have e4 : ∀ j, (M * ℓ ^ (1 - 2 / p) * α j ^ (1 / p)) ^ 2 =
        M ^ 2 * (ℓ ^ 2) ^ (1 - 2 / p) * α j ^ (2 / p) := fun j => by
      have h1 : (α j ^ (1 / p)) ^ 2 = α j ^ (2 / p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hα0 j)]; congr 1; push_cast; ring
      have h2 : (ℓ ^ (1 - 2 / p)) ^ 2 = (ℓ ^ 2) ^ (1 - 2 / p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le, ← Real.rpow_natCast ℓ 2,
          ← Real.rpow_mul hℓ0.le, mul_comm]
      rw [mul_pow, mul_pow, h1, h2]
    simp only [e4, ← Finset.mul_sum]
    have e5 : (ℓ ^ 2) ^ (1 - 2 / p) * ((m : ℝ) ^ 2) ^ (1 - 2 / p) ≤ 4 := by
      rw [← Real.mul_rpow (by positivity) (by positivity),
        show ℓ ^ 2 * (m : ℝ) ^ 2 = 4 by rw [hℓ]; field_simp; norm_num]
      calc (4 : ℝ) ^ (1 - 2 / p) ≤ 4 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [show 0 < 2 / p by positivity])
        _ = 4 := Real.rpow_one _
    calc M ^ 2 * (ℓ ^ 2) ^ (1 - 2 / p) * B
        ≤ M ^ 2 * (ℓ ^ 2) ^ (1 - 2 / p) * (((m : ℝ) ^ 2) ^ (1 - 2 / p) * E ^ (2 / p)) := by gcongr
      _ = M ^ 2 * ((ℓ ^ 2) ^ (1 - 2 / p) * ((m : ℝ) ^ 2) ^ (1 - 2 / p)) * E ^ (2 / p) := by ring
      _ ≤ M ^ 2 * 4 * E ^ (2 / p) := by gcongr
      _ = _ := by ring
  · have h1 : α j ^ (1 / p) ≤ E ^ (1 / p) :=
      Real.rpow_le_rpow (hα0 j) (hαE j) (by positivity)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

end DetCofPos
