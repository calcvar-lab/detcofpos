import DetCofPos.Alexander.WindowVtx
import DetCofPos.Alexander.StraightenExt
import DetCofPos.Alexander.RatCoord

/-!
# Steps 3 and 4 for a stack of windows with rational data

* `IsRatPW.isRatMap`: a map whose coefficients have a bounded weight on finitely many closed pieces
  satisfies `IsRatMap`. The twelve coefficients of each piece are put on a common denominator.
* `towQ`: the bound obtained for the map of Step 3.
* `IsTower.remove_vertices`: Step 3 and Step 4 are chained for a stack of windows whose data
  satisfy `RatTower`. The assumption `IsRatMap` of `window_remove_vertices` is proved.

* `RatTower.of_vertices`: the assumption `RatTower` holds if the vertices of the triangulations and
  the parameters of the windows are rational (`ratCx_of_vertices`).

The integral planes of the sphere and of the boxes, and the star assumption, are still
assumptions.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- A map whose coefficients have weight `k` on at most `n` closed pieces of the closed set `A`
satisfies `IsRatMap`: the twelve coefficients of each piece are put on a common denominator. -/
theorem IsRatPW.isRatMap {Q Q' n : ℝ} {k : ℕ} {H : Sp 3 → Sp 3} {A : Set (Sp 3)}
    (h : IsRatPW Q k n H A) (hA : IsClosed A) (hn : n ≤ Q')
    (hQ' : ((2 * Q) ^ k / 2) ^ 12 ≤ Q') : IsRatMap Q' H A := by
  classical
  obtain ⟨κ, i, P, M, h1, h2, h3, h4, h5⟩ := h
  have h4' : ∀ j i l, ∃ p q : ℤ, 0 < q ∧ (q : ℝ) ≤ (2 * Q) ^ k / 2 ∧
      |(p : ℝ)| ≤ (2 * Q) ^ k / 2 ∧ (q : ℝ) * M j i l = p := h4
  choose p q q0 qW pW e using h4'
  let E : κ → Fin 3 → Fin 4 → ℤ := fun j i l =>
    ∏ c ∈ (Finset.univ.erase (i, l) : Finset (Fin 3 × Fin 4)), q j c.1 c.2
  let D : κ → ℤ := fun j => ∏ c : Fin 3 × Fin 4, q j c.1 c.2
  have DE : ∀ j i l, D j = q j i l * E j i l := fun j i l =>
    (Finset.mul_prod_erase Finset.univ (fun c : Fin 3 × Fin 4 => q j c.1 c.2)
      (Finset.mem_univ (i, l))).symm
  have D0 : ∀ j, 0 < D j := fun j =>
    Finset.prod_pos fun (c : Fin 3 × Fin 4) _ => q0 j c.1 c.2
  have E0 : ∀ j i l, (0 : ℝ) ≤ E j i l := fun j i l => by
    exact_mod_cast Finset.prod_nonneg fun (c : Fin 3 × Fin 4) _ => (q0 j c.1 c.2).le
  have DW : ∀ j, (D j : ℝ) ≤ ((2 * Q) ^ k / 2) ^ 12 := by
    intro j
    have e1 : (D j : ℝ) = ∏ c : Fin 3 × Fin 4, (q j c.1 c.2 : ℝ) := by
      simp only [D]; push_cast; rfl
    rw [e1]
    refine (Finset.prod_le_prod (fun c _ => by exact_mod_cast (q0 j c.1 c.2).le)
      fun c _ => qW j c.1 c.2).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have EW : ∀ j i l, (E j i l : ℝ) ≤ ((2 * Q) ^ k / 2) ^ 11 := by
    intro j i l
    have e1 : (E j i l : ℝ) = ∏ c ∈ (Finset.univ.erase (i, l) : Finset (Fin 3 × Fin 4)),
        (q j c.1 c.2 : ℝ) := by
      simp only [E]; push_cast; rfl
    rw [e1]
    refine (Finset.prod_le_prod (fun c _ => by exact_mod_cast (q0 j c.1 c.2).le)
      fun c _ => qW j c.1 c.2).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine ⟨κ, i, fun j => P j ∩ A, D, fun j i l => p j i l * E j i l, h1.trans hn, fun x hx => ?_,
    fun j => (h3 j).inter hA, D0, fun j => (DW j).trans hQ', fun j i l => ?_, fun j x hx => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h2 hx)
    exact mem_iUnion.2 ⟨j, hj, hx⟩
  · have W1 : (1 : ℝ) ≤ (2 * Q) ^ k / 2 := (h4 j 0 0).one_le
    push_cast
    rw [abs_mul, abs_of_nonneg (E0 j i l)]
    calc |(p j i l : ℝ)| * (E j i l : ℝ) ≤ (2 * Q) ^ k / 2 * ((2 * Q) ^ k / 2) ^ 11 :=
          mul_le_mul (pW j i l) (EW j i l) (E0 j i l) (by linarith)
      _ = ((2 * Q) ^ k / 2) ^ 12 := by ring
      _ ≤ Q' := hQ'
  · rw [h5 j x hx]
    have hM : ∀ i l, (D j : ℝ) * M j i l = ((p j i l * E j i l : ℤ) : ℝ) := by
      intro i l
      have := e j i l
      rw [DE j i l]; push_cast
      linear_combination (E j i l : ℝ) * this
    have D0' : (D j : ℝ) ≠ 0 := by exact_mod_cast (D0 j).ne'
    funext i
    have e2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
    simp only [affMap, affFn, ratAff, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, e2]
    rw [eq_div_iff D0']
    linear_combination x 0 * hM i 0 + x 1 * hM i 1 + x 2 * hM i 2 + hM i 3

/-- The distortion of the map of Step 3 for a stack of `n + 1` windows. -/
noncomputable def towR (N R₀ δ : ℝ) (n : ℕ) : ℝ :=
  1 + 2 * ((n + 1) * (winConst N R₀ δ + bandC' N R₀ δ))

/-- The bound for the number of pieces and for the coefficients of the map of Step 3, if the data
have weight `k` with respect to `Q`. -/
noncomputable def towQ (Q : ℝ) (k : ℕ) (N : ℝ) (n : ℕ) : ℝ :=
  max ((n + 1) * towN N + N * 15625 + 1) (((2 * Q) ^ towW k / 2) ^ 12)

theorem towN_nonneg {N : ℝ} (hN : 1 ≤ N) : 0 ≤ towN N := by
  unfold towN bandN; positivity

theorem one_le_towQ (Q : ℝ) (k : ℕ) {N : ℝ} (hN : 1 ≤ N) (n : ℕ) : 1 ≤ towQ Q k N n := by
  have h1 := towN_nonneg hN
  have h2 : 0 ≤ ((n : ℝ) + 1) * towN N := by positivity
  exact le_max_of_le_left (by linarith)

variable {T T' : ℕ → SimplicialComplex ℝ (Sp 3)} {N R₀ δ r : ℝ} {c : Sp 2}
  {v : ℕ → Sp 3} {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {n : ℕ}

/-- The data of a stack are rational if the vertices of its triangulations and its parameters
are rational. -/
theorem RatTower.of_vertices {Q : ℝ} {k : ℕ} (hQ : 1 ≤ Q)
    (hT : ∀ i ≤ n, ∀ s ∈ (T i).faces, ∀ w ∈ s, ∀ l, Wt Q k (w l))
    (hT' : ∀ i < n, ∀ s ∈ (T' i).faces, ∀ w ∈ s, ∀ l, Wt Q k (w l))
    (wc : ∀ i, Wt Q k (c i)) (wr : Wt Q k r) (wv : ∀ i ≤ n, ∀ l, Wt Q k (v i l))
    (wq : ∀ i ≤ n, ∀ j, Wt Q k (q i j)) (wr' : ∀ i ≤ n, Wt Q k (r' i))
    (wa : ∀ i ≤ n, Wt Q k (a i)) (wb : ∀ i ≤ n, Wt Q k (b i)) :
    RatTower Q (coordW k) T T' c r v q r' a b n := by
  have hk : k ≤ coordW k := by unfold coordW; omega
  exact ⟨fun i hi => ratCx_of_vertices hQ (hT i hi), fun i hi => ratCx_of_vertices hQ (hT' i hi),
    fun i => (wc i).mono hQ hk, wr.mono hQ hk, fun i hi l => (wv i hi l).mono hQ hk,
    fun i hi j => (wq i hi j).mono hQ hk, fun i hi => (wr' i hi).mono hQ hk,
    fun i hi => (wa i hi).mono hQ hk, fun i hi => (wb i hi).mono hQ hk⟩

/-- **Steps 3 and 4 of Section 4 of [Alex] for a stack of windows with rational data.** The map
`H` of Step 3 exists, and the vertices of the image of `P` are removed. The assumption `IsRatMap`
is proved from the rational data `RatTower`. For each window of `I`, the vertex `v i` is a vertex
of a triangulated sphere with the same space as `P`, as in `window_remove_vertices`. -/
theorem IsTower.remove_vertices {P T₀ : SimplicialComplex ℝ (Sp 3)}
    (h : IsTower P.space T T' N R₀ δ c r v q r' a b n) {lo hi : ℝ} (hlo : lo < a 0)
    (hhi : b n < hi) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ n) {Q₀ Q : ℝ} {k : ℕ}
    (hQ₀ : 1 ≤ Q₀) (rt : RatTower Q₀ k T T' c r v q r' a b n) (hQ : towQ Q₀ k N n ≤ Q)
    (hT₀ : T₀.faces.Finite) (sph : IsSphCx T₀ P)
    (hS : P.space ⊆ interior (wall (closedBall c r) lo hi)) {σ : Type} [Fintype σ]
    {C : σ → Fin 4 → ℤ} (hC : ∀ i l, |(C i l : ℝ)| ≤ Q) (hσ : (Fintype.card σ : ℝ) ≤ Q)
    (cA : CellClosed C (wall (closedBall c r) lo hi))
    (cP : ∀ s ∈ P.faces, CellClosed C (convexHull ℝ (s : Set (Sp 3))))
    (cB : ∀ i ≤ n, CellClosed C (wall (closedBall (q i) (r' i)) (a i) (b i)) ∧
      CellClosed C (side (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) 2 true) ∧
      CellClosed C (boxRest (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))))
    (hv : ∀ i ∈ I, ∃ T₀' P' : SimplicialComplex ℝ (Sp 3), T₀'.faces.Finite ∧ IsSphCx T₀' P' ∧
      P'.space = P.space ∧ {v i} ∈ P'.faces ∧
      ∀ s ∈ P'.faces, (convexHull ℝ (s : Set (Sp 3)) ∩
        wall (closedBall (q i) (r' i)) (a i) (b i)).Nonempty → v i ∈ s)
    (hδ : Real.exp (-imgN Q (towR N R₀ δ n)) ≤ δ)
    (hR₀ : R₀ ≤ Real.exp (imgN Q (towR N R₀ δ n))) :
    ∃ (H : Sp 3 → Sp 3) (T₁ S₁ S' : SimplicialComplex ℝ (Sp 3)),
      IsDist (towR N R₀ δ n) H (wall (closedBall c r) lo hi) (wall (closedBall c r) lo hi) ∧
      (∀ x ∈ wall (closedBall c r) lo hi, H x 2 = x 2) ∧
      (∀ i ≤ n, IsWinMap (T i) c r (v i) (q i) (r' i) (a i) (b i) H ∧
        IsDist (winConst N R₀ δ) H (wall (closedBall c r) (a i) (b i))
          (wall (closedBall c r) (a i) (b i))) ∧
      (∀ i < n, IsBand (closedBall c r)
        (H '' (P.space ∩ wall (closedBall c r) (b i) (a (i + 1)))) (b i) (a (i + 1))
        ((a (i + 1) - b i) / 4) (bandC' N R₀ δ)) ∧
      Good T₁ (imgN Q (towR N R₀ δ n)) (towR N R₀ δ n * (96 * (48 * Q ^ 6) ^ 5)) ∧
      T₁.space = wall (closedBall c r) lo hi ∧
      (∀ s ∈ T₁.faces, ∀ w ∈ s, IsRat (192 * Q ^ 7) w) ∧
      IsSphCx T₁ S₁ ∧ S₁.space = H '' P.space ∧ S₁.space ⊆ interior T₁.space ∧
      IsSides S₁.space (inside S₁.space) ∧ IsSphCx T₁ S' ∧ S'.space ⊆ interior T₁.space ∧
      S'.space = (S₁.space \ ⋃ i ∈ I,
          box (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) Finset.univ) ∪
        (inside S₁.space ∩ ⋃ i ∈ I,
          boxBd (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))) ∧
      ∀ L : ℝ, Filled (Dbl ℝ) (bdConst (imgN Q (towR N R₀ δ n))) L (inside S'.space) S'.space →
        Filled (Dbl ℝ) (bdConst (imgN Q (towR N R₀ δ n)))
          (Real.exp (40000200 * imgN Q (towR N R₀ δ n) ^ 2 * I.card) * L)
          (inside S₁.space) S₁.space := by
  obtain ⟨H, H1, H2, -, H4, H5, -, H7⟩ := h.straighten_ext hlo.le hhi.le
  have hN := (h.win 0 (Nat.zero_le n)).one_le
  have Q1 : 1 ≤ Q := (one_le_towQ Q₀ k hN n).trans hQ
  have hr : IsRatMap Q H (wall (closedBall c r) lo hi) :=
    (H7 Q₀ k hQ₀ rt).isRatMap (isCompact_wall (isCompact_closedBall c r) lo hi).isClosed
      ((le_max_left _ _).trans hQ) ((le_max_right _ _).trans hQ)
  have hsub : ∀ i ≤ n, lo < a i ∧ b i < hi := fun i hi =>
    ⟨hlo.trans_le (h.bottom_le i hi), (h.le_top n le_rfl i hi).trans_lt hhi⟩
  have hord : ∀ i j, i < j → j ≤ n → b i < a j := by
    intro i j hij hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    exact (h.le_top m (by omega) i (by omega)).trans_lt (h.reg m (by omega)).lt
  obtain ⟨T₁, S₁, S', g, t3, tr, s1, s2, s2a, s2b, s3, s4, s5, s6⟩ := window_remove_vertices h.win
    hsub hord I hI H1 H4 hT₀ sph hS Q1 hr hC hσ cA cP cB hv hδ hR₀
  exact ⟨H, T₁, S₁, S', H1, H2, H4, H5, g, t3, tr, s1, s2, s2a, s2b, s3, s4, s5, s6⟩

end DetCofPos.Alexander
