import DetCofPos.Alexander.Shear

/-!
# Steps 1 to 4 for a sphere with rational vertices

The planes of the simplices of a triangulated sphere with rational vertices have integral
coefficients (`exists_simplex_funs`, `exists_planes`). The family is completed by zero functions,
so that the number of planes is eight times the number of simplices. `exists_shear_tower` then
gives Steps 1 to 4 of Section 4 of [Alex] with explicit constants.

* `exists_sphere_planes`: the planes of the simplices.
* `exists_tower_remove_rat`: Steps 1 to 4.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

theorem IsQ.abs_le {A x : ℝ} (h : IsQ A x) : |x| ≤ A := by
  obtain ⟨p, q, q0, -, pA, e⟩ := h
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have h1 : |x| ≤ |(q : ℝ) * x| := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q)]
    exact le_mul_of_one_le_left (abs_nonneg _) q1
  rw [e] at h1
  exact h1.trans pA

/-- **The planes of the simplices of a complex with rational vertices.** There are exactly
`8 #P` functions: some of them are zero. -/
theorem exists_sphere_planes {Q : ℝ} {k : ℕ} (hQ : 1 ≤ Q) {P : SimplicialComplex ℝ (Sp 3)}
    (hP : P.faces.Finite) (wP : ∀ s ∈ P.faces, ∀ w ∈ s, ∀ l, Wt Q k (w l)) :
    ∃ (σ : Type) (_ : Fintype σ) (C : σ → Fin 4 → ℤ),
      (∀ i l, |(C i l : ℝ)| ≤ ((2 * Q) ^ simpW k / 2) ^ 4) ∧
      Fintype.card σ = 8 * P.faces.ncard ∧
      ∀ s ∈ P.faces, CellClosed C (convexHull ℝ (s : Set (Sp 3))) := by
  classical
  have := hP.fintype
  have h1 := fun s : P.faces => exists_simplex_funs s.2 hQ (wP s.1 s.2)
  choose F1 F1w F1e using h1
  let F : (Σ s : P.faces, (s.1 ⊕ Fin 4)) → Fin 4 → ℝ := fun p => F1 p.1 p.2
  have Fw : ∀ i l, Wt Q (simpW k) (F i l) := fun i l => F1w i.1 i.2 l
  obtain ⟨C, C1, C2⟩ := exists_planes Fw
  have e0 : Fintype.card P.faces = P.faces.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have e1 : Fintype.card (Σ s : P.faces, (s.1 ⊕ Fin 4)) ≤ 8 * P.faces.ncard := by
    rw [Fintype.card_sigma, ← e0]
    calc ∑ s : P.faces, Fintype.card (s.1 ⊕ Fin 4) ≤ ∑ _s : P.faces, 8 :=
          Finset.sum_le_sum fun s _ => by
            rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
            have := card_le_four s.2
            omega
      _ = 8 * Fintype.card P.faces := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  -- zero functions are added
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le e1
  refine ⟨(Σ s : P.faces, (s.1 ⊕ Fin 4)) ⊕ Fin d, inferInstance, Sum.elim C fun _ _ => 0, ?_, ?_,
    fun s hs => ?_⟩
  · rintro (i | i) l
    · exact C1 i l
    · change |((0 : ℤ) : ℝ)| ≤ _
      rw [Int.cast_zero, abs_zero]
      positivity
  · rw [Fintype.card_sum, Fintype.card_fin, hd]
  · have es : convexHull ℝ (s : Set (Sp 3)) =
        (⋂ v : s, {y | 0 ≤ affFn (F ⟨⟨s, hs⟩, Sum.inl v⟩) y}) ∩
        ⋂ j : Fin 4, {y | affFn (F ⟨⟨s, hs⟩, Sum.inr j⟩) y = 0} := by
      ext y
      rw [F1e ⟨s, hs⟩ y, mem_inter_iff, mem_iInter, mem_iInter]
      rfl
    have cc : CellClosed C (convexHull ℝ (s : Set (Sp 3))) := by
      rw [es]
      exact (CellClosed.iInter fun v => (C2 _).2.1).inter (CellClosed.iInter fun j => (C2 _).2.2)
    exact fun x hx y hy => cc x hx y (fc_of_sum hy)

/-- **Steps 1 to 4 of Section 4 of [Alex] for a sphere with rational vertices.** After a shear
with integral coefficients, there is a stack of windows for the sphere in a box, and the
conclusion of Steps 3 and 4 holds. All the constants are explicit functions of the number of
simplices, of a bound `M` on the coefficients of the planes and of a bound `B` on the sphere. -/
theorem exists_tower_remove_rat {Q₀ : ℝ} {k : ℕ} (hQ₀ : 1 ≤ Q₀)
    {P T₀ : SimplicialComplex ℝ (Sp 3)} (hT₀ : T₀.faces.Finite) (sph : IsSphCx T₀ P)
    (wP : ∀ s ∈ P.faces, ∀ w ∈ s, ∀ l, Wt Q₀ k (w l)) {M B : ℕ} (hM : 1 ≤ M)
    (hMq : ((2 * Q₀) ^ simpW k / 2) ^ 4 ≤ M) (hBq : (2 * Q₀) ^ k / 2 ≤ B) :
    ∃ α β : ℤ, |α| ≤ shJ (8 * P.faces.ncard) ∧ |β| ≤ shJ (8 * P.faces.ncard) ∧
      IsSphCx (mapCx (unsh α β) T₀) (mapCx (unsh α β) P) ∧
      (mapCx (unsh α β) P).space ⊆ interior (wall (closedBall (0 : Sp 2)
        (shR M (8 * P.faces.ncard) B)) (-(shZ (8 * P.faces.ncard) B : ℕ))
        (shZ (8 * P.faces.ncard) B)) ∧
      ∀ Q : ℝ,
        towQ (winG (shR M (8 * P.faces.ncard) B) (8 * P.faces.ncard + 2 + 6)) (coordW 2)
          (winN (8 * P.faces.ncard + 2 + 6)) ((8 * P.faces.ncard + 2 + 6) ^ 3) ≤ Q →
        8 * (P.faces.ncard : ℝ) + 6 * (((8 * P.faces.ncard + 2 + 6 : ℕ) : ℝ) ^ 3 + 2) ≤ Q →
        (winR (shR M (8 * P.faces.ncard) B) (8 * P.faces.ncard + 2 + 6) : ℝ) ≤ Q →
        TowerRemoved (mapCx (unsh α β) P) (shR M (8 * P.faces.ncard) B)
          (8 * P.faces.ncard + 2 + 6) (shR M (8 * P.faces.ncard) B)
          (shZ (8 * P.faces.ncard) B) Q := by
  obtain ⟨σ, _, C, C1, C2, C3⟩ := exists_sphere_planes hQ₀ (hT₀.subset sph.sub) wP
  have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hB : ∀ x ∈ P.space, ‖x‖ ≤ B := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    refine mem_closedBall_zero_iff.1 (convexHull_min (fun w hw => ?_) (convex_closedBall 0 _) hxs)
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg B0).2 fun l => ?_)
    rw [Real.norm_eq_abs]
    exact (IsQ.abs_le (wP s hs w hw l)).trans hBq
  have key := exists_shear_tower hM (fun i l => (C1 i l).trans hMq) hT₀ sph C3 hB
  rw [C2] at key
  exact key

end DetCofPos.Alexander
