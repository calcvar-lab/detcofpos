import DetCofPos.Compat

/-!
# A ball of controlled radius in one of finitely many convex pieces

In the proof of Proposition 5.1 of [v2], one looks for a small ball on which two piecewise affine
maps are both affine. The note compares volumes. Here we count the points of a grid.

* `exists_indep_of_card`: more than `n²` points of the grid `{0, …, n-1}³` are not contained in a
  plane.
* `exists_ball_of_cover`: if fewer than `n` convex sets cover the points of a grid of step `η` with
  `n³` points, then one of them contains a ball of radius `η / (72 n²)`.

No cited result is used.
-/

open Set

namespace DetCofPos

/-- More than `n²` points of a grid with `n³` points are not contained in a plane. -/
theorem exists_indep_of_card {n : ℕ} (T : Finset (Fin 3 → Fin n)) (hT : n ^ 2 < T.card)
    (a₀ : Fin 3 → Fin n) :
    ∃ a : Fin 3 → Fin 3 → Fin n, (∀ j, a j ∈ T) ∧
      (Matrix.of fun j i => ((a j i : ℕ) : ℤ) - ((a₀ i : ℕ) : ℤ)).det ≠ 0 := by
  classical
  set d : (Fin 3 → Fin n) → Fin 3 → ℝ := fun a i => ((a i : ℕ) : ℝ) - ((a₀ i : ℕ) : ℝ) with hd
  -- the differences span the space
  have hspan : Submodule.span ℝ (range fun a : T => d a.1) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨i, hi⟩ : ∃ i, f (Pi.single i 1) ≠ 0 := by
      by_contra! h
      exact hf0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring (h i))
    have hinj : Set.InjOn (fun (a : Fin 3 → Fin n) (j : {j // j ≠ i}) => a j.1) T := by
      intro a ha b hb hab
      have h1 : f (d a) = 0 := hf (Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
      have h2 : f (d b) = 0 := hf (Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩)
      have h3 : ∀ j, j ≠ i → a j = b j := fun j hj => congrFun hab ⟨j, hj⟩
      have h4 : d a - d b = (((a i : ℕ) : ℝ) - ((b i : ℕ) : ℝ)) • Pi.single i (1 : ℝ) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hd]
        · simp [hd, h3 j hj, hj]
      have h5 := congrArg f h4
      rw [map_sub, h1, h2, sub_zero, map_smul, smul_eq_mul] at h5
      have h6 := (mul_eq_zero.1 h5.symm).resolve_right hi
      funext j
      by_cases hj : j = i
      · subst hj; exact Fin.ext (by exact_mod_cast sub_eq_zero.1 h6)
      · exact h3 j hj
    have h7 := Finset.card_le_card_of_injOn (t := Finset.univ) _ (fun _ _ => Finset.mem_univ _)
      hinj
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq] at h7
    exact absurd h7 (not_le.2 hT)
  obtain ⟨κ, b, -, hb1, hb2⟩ := exists_linearIndependent' ℝ fun a : T => d a.1
  have := hb2.finite
  let _ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = 3 := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mk hb2 (by rw [hb1, hspan]))
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin 3 ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j => (b (e j)).1, fun j => (b (e j)).2, fun h0 => ?_⟩
  have h2 : LinearIndependent ℝ
      (Matrix.of fun j i => d (b (e j)).1 i : Matrix (Fin 3) (Fin 3) ℝ).row :=
    hb2.comp e e.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero] at h2
  apply h2
  have h3 := congrArg (Int.cast : ℤ → ℝ) h0
  rw [Int.cast_det, Int.cast_zero] at h3
  rw [← h3]
  congr 1
  ext j i
  simp [hd]

/-- Small vectors in terms of three integral vectors. -/
theorem exists_coeff {n : ℕ} (hn : 1 ≤ n) {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : B.det ≠ 0)
    (hle : ∀ j i, |((B j i : ℤ) : ℝ)| ≤ n) {v : Fin 3 → ℝ}
    (hv : ∀ i, |v i| ≤ 1 / (72 * (n : ℝ) ^ 2)) :
    ∃ μ : Fin 3 → ℝ, (∀ j, |μ j| ≤ 1 / 12) ∧ ∀ i, ∑ j, μ j * (B j i : ℝ) = v i := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set A : Matrix (Fin 3) (Fin 3) ℝ := B.map (Int.cast : ℤ → ℝ) with hA
  have hAB : ∀ j i, A j i = (B j i : ℝ) := fun _ _ => rfl
  have hdet : A.det = (B.det : ℝ) := (Int.cast_det B).symm
  have hdet1 : 1 ≤ |A.det| := by
    rw [hdet, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hB
  have hdet0 : A.det ≠ 0 := fun h => by rw [h, abs_zero] at hdet1; linarith
  have h2 : ∀ x y z w : ℝ, |x| ≤ n → |y| ≤ n → |z| ≤ n → |w| ≤ n →
      |x * y - z * w| ≤ 2 * (n : ℝ) ^ 2 := by
    intro x y z w hx hy hz hw
    calc |x * y - z * w| ≤ |x * y| + |z * w| := abs_sub _ _
      _ ≤ n * n + n * n := by rw [abs_mul, abs_mul]; gcongr
      _ = _ := by ring
  have h2' : ∀ x y z w : ℝ, |x| ≤ n → |y| ≤ n → |z| ≤ n → |w| ≤ n →
      |-(x * y) + z * w| ≤ 2 * (n : ℝ) ^ 2 := by
    intro x y z w hx hy hz hw
    rw [neg_add_eq_sub]
    exact h2 z w x y hz hw hx hy
  have hadj : ∀ i j, |A.adjugate i j| ≤ 2 * (n : ℝ) ^ 2 := by
    intro i j
    have h3 : ∀ j i, |A j i| ≤ n := hle
    rw [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;>
      first
        | exact h2 _ _ _ _ (h3 _ _) (h3 _ _) (h3 _ _) (h3 _ _)
        | exact h2' _ _ _ _ (h3 _ _) (h3 _ _) (h3 _ _) (h3 _ _)
  refine ⟨fun j => (∑ i, v i * A.adjugate i j) / A.det, fun j => ?_, fun i => ?_⟩
  · rw [abs_div, div_le_iff₀ (by linarith)]
    have h4 : |∑ i, v i * A.adjugate i j| ≤
        ∑ _i : Fin 3, 1 / (72 * (n : ℝ) ^ 2) * (2 * (n : ℝ) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hv i) (hadj i j) (abs_nonneg _) (by positivity)
    have h5 : ∑ _i : Fin 3, 1 / (72 * (n : ℝ) ^ 2) * (2 * (n : ℝ) ^ 2) = 1 / 12 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      norm_num
    rw [h5] at h4
    linarith
  · have h6 := congrFun (congrArg (fun M => Matrix.vecMul v M) (Matrix.adjugate_mul A)) i
    simp only [← Matrix.vecMul_vecMul, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply,
      smul_eq_mul] at h6
    have h7 : ∑ j, (∑ i, v i * A.adjugate i j) / A.det * (B j i : ℝ) =
        (∑ j, (∑ i, v i * A.adjugate i j) * A j i) / A.det := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [hAB]; ring
    rw [h7, div_eq_iff hdet0, mul_comm (v i)]
    exact h6

/-- **A ball in one of the pieces.** Fewer than `n` convex sets cover the `n³` points of a grid of
step `η`. One of them contains a ball of radius `η / (72 n²)` for the maximum norm, with its centre
in the cube of the grid. -/
theorem exists_ball_of_cover {ι : Type*} (I : Finset ι) {C : ι → Set (Sp 3)}
    (hC : ∀ i ∈ I, Convex ℝ (C i)) {n : ℕ} (hn : I.card < n) (x₀ : Sp 3) {η : ℝ} (hη : 0 < η)
    (hcov : ∀ a : Fin 3 → Fin n, ∃ i ∈ I, x₀ + η • (fun i => ((a i : ℕ) : ℝ)) ∈ C i) :
    ∃ i ∈ I, ∃ p : Sp 3, (∀ j, x₀ j ≤ p j ∧ p j ≤ x₀ j + η * n) ∧
      ∀ y : Sp 3, (∀ j, |y j - p j| ≤ η / (72 * (n : ℝ) ^ 2)) → y ∈ C i := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  choose F hF hFC using hcov
  obtain ⟨i, hi, hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin 3 → Fin n))) (t := I) (f := F) (n := n ^ 2)
    (fun a _ => hF a) (by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      calc I.card * n ^ 2 < n * n ^ 2 := by gcongr
        _ = n ^ 3 := by ring)
  set T := Finset.univ.filter fun a => F a = i with hT
  have memT : ∀ a ∈ T, x₀ + η • (fun i => ((a i : ℕ) : ℝ)) ∈ C i := fun a ha =>
    (Finset.mem_filter.1 ha).2 ▸ hFC a
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 ((Nat.zero_le _).trans_lt hcard)
  obtain ⟨a, haT, hdet⟩ := exists_indep_of_card T hcard a₀
  have hb : ∀ (a : Fin 3 → Fin n) i, (0 : ℝ) ≤ ((a i : ℕ) : ℝ) ∧ ((a i : ℕ) : ℝ) ≤ n :=
    fun a i => ⟨Nat.cast_nonneg _, by exact_mod_cast (a i).2.le⟩
  refine ⟨i, hi, fun k => x₀ k + η * ((((a₀ k : ℕ) : ℝ) + ((a 0 k : ℕ) : ℝ) + ((a 1 k : ℕ) : ℝ) +
    ((a 2 k : ℕ) : ℝ)) / 4), fun k => ?_, fun y hy => ?_⟩
  · have e0 := hb a₀ k
    have e1 := hb (a 0) k
    have e2 := hb (a 1) k
    have e3 := hb (a 2) k
    constructor
    · have : 0 ≤ η * ((((a₀ k : ℕ) : ℝ) + ((a 0 k : ℕ) : ℝ) + ((a 1 k : ℕ) : ℝ) +
        ((a 2 k : ℕ) : ℝ)) / 4) := mul_nonneg hη.le (by linarith [e0.1, e1.1, e2.1, e3.1])
      linarith
    · have : η * ((((a₀ k : ℕ) : ℝ) + ((a 0 k : ℕ) : ℝ) + ((a 1 k : ℕ) : ℝ) +
        ((a 2 k : ℕ) : ℝ)) / 4) ≤ η * n :=
        mul_le_mul_of_nonneg_left (by linarith [e0.2, e1.2, e2.2, e3.2]) hη.le
      linarith
  · set v : Fin 3 → ℝ := fun k => (y k - (x₀ k + η * ((((a₀ k : ℕ) : ℝ) + ((a 0 k : ℕ) : ℝ) +
      ((a 1 k : ℕ) : ℝ) + ((a 2 k : ℕ) : ℝ)) / 4))) / η with hv
    obtain ⟨μ, hμ, hμv⟩ := exists_coeff hn1 hdet (fun j k => by
      have e0 := hb a₀ k
      have e1 := hb (a j) k
      simp only [Matrix.of_apply]
      push_cast
      rw [abs_le]
      constructor <;> linarith [e0.1, e0.2, e1.1, e1.2]) (v := v) (fun k => by
      rw [hv, abs_div, abs_of_pos hη, div_le_iff₀ hη]
      calc _ ≤ _ := hy k
        _ = _ := by ring)
    have hμ' := fun j => abs_le.1 (hμ j)
    have key := (hC i hi).sum_mem (t := Finset.univ)
      (w := ![1 - (1 / 4 + μ 0) - (1 / 4 + μ 1) - (1 / 4 + μ 2), 1 / 4 + μ 0, 1 / 4 + μ 1,
        1 / 4 + μ 2])
      (z := ![x₀ + η • (fun i => ((a₀ i : ℕ) : ℝ)), x₀ + η • (fun i => ((a 0 i : ℕ) : ℝ)),
        x₀ + η • (fun i => ((a 1 i : ℕ) : ℝ)), x₀ + η • (fun i => ((a 2 i : ℕ) : ℝ))])
      (fun j _ => by
        have m0 := hμ' 0
        have m1 := hμ' 1
        have m2 := hμ' 2
        fin_cases j <;> simp <;> linarith [m0.1, m0.2, m1.1, m1.2, m2.1, m2.2])
      (by rw [Fin.sum_univ_four]; simp; ring)
      (fun j _ => by
        fin_cases j
        exacts [memT _ ha₀, memT _ (haT 0), memT _ (haT 1), memT _ (haT 2)])
    convert key using 1
    funext k
    have h1 := hμv k
    rw [Fin.sum_univ_three] at h1
    simp only [Matrix.of_apply] at h1
    push_cast at h1
    have h2 : y k = x₀ k + η * ((((a₀ k : ℕ) : ℝ) + ((a 0 k : ℕ) : ℝ) + ((a 1 k : ℕ) : ℝ) +
        ((a 2 k : ℕ) : ℝ)) / 4) + η * v k := by
      rw [hv]; field_simp; ring
    rw [h2, ← h1, Fin.sum_univ_four]
    simp
    ring

end DetCofPos
