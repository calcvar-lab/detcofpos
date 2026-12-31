import DetCofPos.Alexander.RatWt
import DetCofPos.Alexander.RatCtrl

/-!
# Barycentric coordinates of a complex with rational vertices

The assumption `RatCx` is proved for every simplicial complex of `ℝ³` whose vertices have rational
coordinates of bounded weight.

* `Wt.of_ratio`, `Wt.finset_prod`, `Wt.det`: the weight of a quotient of two integers, of a product
  and of a determinant of size at most four.
* `exists_dual_affFn`: for a simplex `s` and a vertex `v` of `s`, an affine function that is `1` at
  `v` and `0` at the other vertices of `s`, with rational coefficients. The simplex may have any
  dimension: the function is a combination of the rows `(w, 1)`, and the coefficients solve the
  system of the Gram matrix of these rows by Cramer's rule.
* `ratCx_of_vertices`: `RatCx Q (coordW k) T` if the vertices of `T` have weight `k`.
-/

open Set Metric Geometry
open scoped Matrix

namespace DetCofPos.Alexander

variable {Q : ℝ} {k : ℕ}

/-- A rational whose numerator and denominator are at most `Q` has weight one. -/
theorem Wt.of_ratio {x : ℝ} (p q : ℤ) (hq : 0 < q) (hq' : (q : ℝ) ≤ Q)
    (hp : |(p : ℝ)| ≤ Q) (e : (q : ℝ) * x = p) : Wt Q 1 x :=
  ⟨p, q, hq, by rw [pow_one]; linarith, by rw [pow_one]; linarith, e⟩

/-- The weight of a product. -/
theorem Wt.finset_prod {α : Type*} (hQ : 1 ≤ Q) {s : Finset α} {f : α → ℝ}
    (h : ∀ a ∈ s, Wt Q k (f a)) : Wt Q (s.card * k + 1) (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Wt.one hQ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := (h a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    exact this.mono hQ (by ring_nf; omega)

/-- The weight of a determinant of size at most four. -/
theorem Wt.det {ι : Type*} [Fintype ι] [DecidableEq ι] (hQ : 1 ≤ Q) (hι : Fintype.card ι ≤ 4)
    {M : Matrix ι ι ℝ} (hM : ∀ i j, Wt Q k (M i j)) : Wt Q (96 * k + 25) M.det := by
  rw [Matrix.det_apply]
  have h1 : ∀ σ : Equiv.Perm ι, Wt Q (4 * k + 1) (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := by
    intro σ
    have h2 : Wt Q (4 * k + 1) (∏ i, M (σ i) i) :=
      (Wt.finset_prod hQ fun i _ => hM (σ i) i).mono hQ (by
        rw [Finset.card_univ]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right k hι) 1)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
    · rw [e, one_smul]; exact h2
    · rw [e, Units.neg_smul, one_smul]; exact h2.neg
  refine (Wt.finset_sum hQ fun σ _ => h1 σ).mono hQ ?_
  have h3 : (Finset.univ : Finset (Equiv.Perm ι)).card ≤ 24 := by
    rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le hι).trans (by decide)
  calc (Finset.univ : Finset (Equiv.Perm ι)).card * (4 * k + 1) + 1 ≤ 24 * (4 * k + 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ h3) 1
    _ = 96 * k + 25 := by ring

/-- The weight of the coefficients of the barycentric coordinates, if the vertices have
weight `k`. -/
def coordW (k : ℕ) : ℕ := 6148 * k + 201

variable {T : SimplicialComplex ℝ (Sp 3)}

/-- **A rational dual function.** For a vertex `v` of a simplex `s` with rational vertices, an
affine function with rational coefficients is `1` at `v` and `0` at the other vertices of `s`. -/
theorem exists_dual_affFn {s : Finset (Sp 3)} (hs : s ∈ T.faces) (hQ : 1 ≤ Q)
    (hw : ∀ v ∈ s, ∀ l, Wt Q k (v l)) {v : Sp 3} (hv : v ∈ s) :
    ∃ c : Fin 4 → ℝ, (∀ l, Wt Q (coordW k) (c l)) ∧
      ∀ u ∈ s, affFn c u = if u = v then 1 else 0 := by
  classical
  have zero : ∀ w : Sp 3 → ℝ, ∑ v ∈ s, w v = 0 → ∑ v ∈ s, w v • v = 0 → ∀ v ∈ s, w v = 0 :=
    fun w h1 h2 => weights_unique (T.indep hs) (w' := fun _ => 0) (by simpa using h1)
      (by simpa using h2)
  have hc : Fintype.card s ≤ 4 := by
    have := (T.indep hs).card_le_finrank_succ
    refine this.trans (Nat.succ_le_succ ((Submodule.finrank_le _).trans ?_))
    rw [Module.finrank_fin_fun]
  have k1 : 1 ≤ k := (hw v hv 0).pos
  let r : s → Fin 4 → ℝ := fun w => ![w.1 0, w.1 1, w.1 2, 1]
  have wr : ∀ w l, Wt Q k (r w l) := by
    intro w l
    fin_cases l
    exacts [hw w w.2 0, hw w w.2 1, hw w w.2 2, (Wt.one hQ).mono hQ k1]
  let G : Matrix s s ℝ := fun w u =>
    r w 0 * r u 0 + r w 1 * r u 1 + r w 2 * r u 2 + r w 3 * r u 3
  have wG : ∀ w u, Wt Q (8 * k) (G w u) := fun w u =>
    ((((wr w 0).mul (wr u 0)).add ((wr w 1).mul (wr u 1))).add ((wr w 2).mul (wr u 2))).add
      ((wr w 3).mul (wr u 3)) |>.mono hQ (by omega)
  -- the Gram matrix is invertible
  have hdet : G.det ≠ 0 := by
    intro h0
    obtain ⟨μ, μ0, hμ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    set ρ : Fin 4 → ℝ := fun l => ∑ w : s, μ w * r w l with hρ
    have e1 : ∀ u, (G *ᵥ μ) u = r u 0 * ρ 0 + r u 1 * ρ 1 + r u 2 * ρ 2 + r u 3 * ρ 3 := by
      intro u
      change ∑ w : s, G u w * μ w = _
      simp only [hρ, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by
        change (r u 0 * r w 0 + r u 1 * r w 1 + r u 2 * r w 2 + r u 3 * r w 3) * μ w = _
        ring
    have e2 : ∑ u : s, μ u * (G *ᵥ μ) u = ρ 0 ^ 2 + ρ 1 ^ 2 + ρ 2 ^ 2 + ρ 3 ^ 2 := by
      have sq : ∀ l, ρ l ^ 2 = ∑ u : s, μ u * r u l * ρ l := fun l => by
        rw [← Finset.sum_mul, pow_two]
      rw [sq 0, sq 1, sq 2, sq 3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [e1]; ring
    have e3 : ρ 0 ^ 2 + ρ 1 ^ 2 + ρ 2 ^ 2 + ρ 3 ^ 2 = 0 := by rw [← e2, hμ]; simp
    have z0 : ρ 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg (ρ 0), sq_nonneg (ρ 1), sq_nonneg (ρ 2), sq_nonneg (ρ 3)])
    have z1 : ρ 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg (ρ 0), sq_nonneg (ρ 1), sq_nonneg (ρ 2), sq_nonneg (ρ 3)])
    have z2 : ρ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg (ρ 0), sq_nonneg (ρ 1), sq_nonneg (ρ 2), sq_nonneg (ρ 3)])
    have z3 : ρ 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg (ρ 0), sq_nonneg (ρ 1), sq_nonneg (ρ 2), sq_nonneg (ρ 3)])
    set C : Sp 3 → ℝ := fun x => if hx : x ∈ s then μ ⟨x, hx⟩ else 0 with hC
    have eC : ∀ w : s, C w = μ w := fun w => by simp only [hC, w.2, dif_pos, Subtype.coe_eta]
    have s3 : ∑ x ∈ s, C x = 0 := by
      have : ∑ x ∈ s, C x = ρ 3 := by
        rw [← Finset.sum_coe_sort s C]
        exact Finset.sum_congr rfl fun w _ => by rw [eC]; exact (mul_one _).symm
      rw [this, z3]
    have sl : ∀ (l : Fin 3) (l' : Fin 4), (∀ w : s, r w l' = w.1 l) → ρ l' = 0 →
        (∑ x ∈ s, C x • x) l = 0 := by
      intro l l' e z
      have : (∑ x ∈ s, C x • x) l = ρ l' := by
        rw [Finset.sum_apply, ← Finset.sum_coe_sort s (fun x => (C x • x) l)]
        exact Finset.sum_congr rfl fun w _ => by rw [Pi.smul_apply, smul_eq_mul, eC, e]
      rw [this, z]
    have sv : ∑ x ∈ s, C x • x = 0 := by
      ext l
      fin_cases l
      exacts [sl 0 0 (fun _ => rfl) z0, sl 1 1 (fun _ => rfl) z1, sl 2 2 (fun _ => rfl) z2]
    refine μ0 (funext fun w => ?_)
    rw [← eC]
    exact zero C s3 sv w w.2
  -- Cramer's rule
  let b : s → ℝ := Pi.single ⟨v, hv⟩ 1
  let μ : s → ℝ := fun w => G.det⁻¹ * Matrix.cramer G b w
  have hμ : ∀ u, (G *ᵥ μ) u = b u := by
    intro u
    have h1 : G *ᵥ μ = G.det⁻¹ • (G *ᵥ Matrix.cramer G b) := by
      rw [← Matrix.mulVec_smul]; rfl
    rw [h1, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have wb : ∀ u, Wt Q (8 * k) (b u) := by
    intro u
    simp only [b, Pi.single_apply]
    split_ifs
    · exact (Wt.one hQ).mono hQ (by omega)
    · exact (Wt.zero hQ).mono hQ (by omega)
  have wμ : ∀ w, Wt Q (1536 * k + 50) (μ w) := by
    intro w
    have h1 : Wt Q (96 * (8 * k) + 25) G.det := Wt.det hQ hc wG
    have h2 : Wt Q (96 * (8 * k) + 25) (Matrix.cramer G b w) := by
      rw [Matrix.cramer_apply]
      refine Wt.det hQ hc fun i j => ?_
      rw [Matrix.updateCol_apply]
      split_ifs
      · exact wb i
      · exact wG i j
    exact (h1.inv.mul h2).mono hQ (by omega)
  refine ⟨fun l => ∑ w : s, μ w * r w l, fun l => ?_, fun u hu => ?_⟩
  · refine (Wt.finset_sum hQ fun w _ => (wμ w).mul (wr w l)).mono hQ ?_
    have h4 : (Finset.univ : Finset s).card ≤ 4 := by rw [Finset.card_univ]; exact hc
    calc (Finset.univ : Finset s).card * (1536 * k + 50 + k) + 1
        ≤ 4 * (1536 * k + 50 + k) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h4) 1
      _ = coordW k := by unfold coordW; ring
  · have h2 : (G *ᵥ μ) ⟨u, hu⟩ = ∑ w : s,
        (μ w * r w 0 * u 0 + μ w * r w 1 * u 1 + μ w * r w 2 * u 2 + μ w * r w 3) := by
      change ∑ w : s, G ⟨u, hu⟩ w * μ w = _
      exact Finset.sum_congr rfl fun w _ => by
        change (u 0 * r w 0 + u 1 * r w 1 + u 2 * r w 2 + 1 * r w 3) * μ w = _
        ring
    have h3 : affFn (fun l => ∑ w : s, μ w * r w l) u = ∑ w : s,
        (μ w * r w 0 * u 0 + μ w * r w 1 * u 1 + μ w * r w 2 * u 2 + μ w * r w 3) := by
      unfold affFn
      simp only [Finset.sum_add_distrib, Finset.sum_mul]
    rw [h3, ← h2, hμ]
    simp only [b, Pi.single_apply, Subtype.mk.injEq]

/-- A dual function gives the barycentric coordinate on the simplex. -/
theorem affFn_dual_coord {s : Finset (Sp 3)} (hs : s ∈ T.faces) {v : Sp 3} (hv : v ∈ s)
    {c : Fin 4 → ℝ} (hc : ∀ u ∈ s, affFn c u = if u = v then 1 else 0) {y : Sp 3}
    (hy : y ∈ convexHull ℝ (s : Set (Sp 3))) : affFn c y = coord T y v := by
  classical
  have W := coord_weight hs hy
  have hy' : ∀ l, y l = ∑ w ∈ s, coord T y w * w l := fun l => by
    conv_lhs => rw [← W.bary]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun w _ => by rw [Pi.smul_apply, smul_eq_mul]
  have e : ∑ w ∈ s, coord T y w * affFn c w = c 0 * ∑ w ∈ s, coord T y w * w 0 +
      c 1 * ∑ w ∈ s, coord T y w * w 1 + c 2 * ∑ w ∈ s, coord T y w * w 2 +
      c 3 * ∑ w ∈ s, coord T y w := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by unfold affFn; ring
  have e' : affFn c y = ∑ w ∈ s, coord T y w * affFn c w := by
    rw [e, W.sum, ← hy' 0, ← hy' 1, ← hy' 2]
    unfold affFn; ring
  rw [e', Finset.sum_congr rfl fun w hw' => by rw [hc w hw']]
  simp [hv]

/-- **The assumption `RatCx` for rational vertices.** If the coordinates of the vertices of `T`
have weight `k`, the barycentric coordinates have coefficients of weight `coordW k`. -/
theorem ratCx_of_vertices (hQ : 1 ≤ Q) (hw : ∀ s ∈ T.faces, ∀ v ∈ s, ∀ l, Wt Q k (v l)) :
    RatCx Q (coordW k) T := by
  refine ⟨fun s hs v hv l => (hw s hs v hv l).mono hQ (by unfold coordW; omega),
    fun s hs v hv => ?_⟩
  obtain ⟨c, c1, c2⟩ := exists_dual_affFn hs hQ (hw s hs) hv
  exact ⟨c, c1, fun y hy => (affFn_dual_coord hs hv c2 hy).symm⟩

end DetCofPos.Alexander
