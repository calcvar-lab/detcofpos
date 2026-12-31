import DetCofPos.Alexander.TowerFill
import DetCofPos.Alexander.ShearRat

/-!
# The bound for a sphere with rational vertices

`exists_shear_filled`: let `P` be a triangulated sphere with rational vertices, in the interior of
a finite complex whose complement is connected. Then `B(P)` has a chart onto the model ball with
an explicit bound. `shear_filled` is the same statement with a bound that depends only on the
number of simplices and on the bounds for the vertices.

This is the end of the proof of Section 4 of [Alex] for such a sphere:
Steps 1 to 5 (`exists_tower_remove_rat`, `TowerRemoved.filled`) give a bound for the image `H(P')`
of the sheared sphere `P'`, and the bound comes back to `P` by the inverse of `H` and by the
inverse of the shear.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- A linear isomorphism has a bounded distortion on a union of cells. -/
theorem IsCells.isDist_linear {n c : ℝ} {A : Set (Sp 3)} (h : IsCells n A) (hn : 1 ≤ n)
    (hc1 : 1 ≤ c) (U : Sp 3 ≃ₗ[ℝ] Sp 3) (hc : ∀ x, ‖U x‖ ≤ c * ‖x‖)
    (hc' : ∀ x, ‖U.symm x‖ ≤ c * ‖x‖) : IsDist (n * c) U A (U '' A) := by
  obtain ⟨ι, i, Q, hcard, hQ, hp⟩ := h
  have nc : n ≤ n * c := le_mul_of_one_le_right (by linarith) hc1
  have cn : c ≤ n * c := le_mul_of_one_le_left (by linarith) hn
  refine ⟨hn.trans nc, U.injective.injOn, rfl, ι, i, Q, hcard.trans nc, hQ, fun j =>
    ⟨(hp j).1, (hp j).2, ?_, ?_, ?_⟩⟩
  · intro x _ y _ a b _ _ _
    rw [map_add, map_smul, map_smul]
  · intro x _ y _
    rw [← map_sub]
    exact (hc _).trans (mul_le_mul_of_nonneg_right cn (norm_nonneg _))
  · intro x _ y _
    rw [← map_sub]
    have h := hc' (U (x - y))
    rw [U.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right cn (norm_nonneg _))

/-- The norm of the shear. -/
theorem norm_unsh_le (α β : ℝ) (x : Sp 3) : ‖unsh α β x‖ ≤ (1 + |α| + |β|) * ‖x‖ := by
  have h0 := norm_le_pi_norm x 0
  have h1 := norm_le_pi_norm x 1
  have h2 := norm_le_pi_norm x 2
  rw [Real.norm_eq_abs] at h0 h1 h2
  have n0 := norm_nonneg x
  have a0 := abs_nonneg α
  have b0 := abs_nonneg β
  have t0 : |α * x 0| ≤ |α| * ‖x‖ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 a0
  have t1 : |β * x 1| ≤ |β| * ‖x‖ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 b0
  have p0 := mul_nonneg a0 n0
  have p1 := mul_nonneg b0 n0
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |x 0| ≤ _
    linarith
  · change |x 1| ≤ _
    linarith
  · change |x 2 - α * x 0 - β * x 1| ≤ _
    rw [abs_le] at h2 t0 t1 ⊢
    constructor <;> linarith [h2.1, h2.2, t0.1, t0.2, t1.1, t1.2]

/-- The norm of the inverse of the shear. -/
theorem norm_unsh_symm_le (α β : ℝ) (x : Sp 3) :
    ‖(unsh α β).symm x‖ ≤ (1 + |α| + |β|) * ‖x‖ := by
  have h0 := norm_le_pi_norm x 0
  have h1 := norm_le_pi_norm x 1
  have h2 := norm_le_pi_norm x 2
  rw [Real.norm_eq_abs] at h0 h1 h2
  have n0 := norm_nonneg x
  have a0 := abs_nonneg α
  have b0 := abs_nonneg β
  have t0 : |α * x 0| ≤ |α| * ‖x‖ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h0 a0
  have t1 : |β * x 1| ≤ |β| * ‖x‖ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 b0
  have p0 := mul_nonneg a0 n0
  have p1 := mul_nonneg b0 n0
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |x 0| ≤ _
    linarith
  · change |x 1| ≤ _
    linarith
  · change |x 2 + α * x 0 + β * x 1| ≤ _
    rw [abs_le] at h2 t0 t1 ⊢
    constructor <;> linarith [h2.1, h2.2, t0.1, t0.2, t1.1, t1.2]

/-- The bound `Q` for the triangulation of the box, for a sphere with `p` simplices. -/
noncomputable def shQ (M B p : ℕ) : ℝ :=
  max (max (towQ (winG (shR M (8 * p) B) (8 * p + 2 + 6)) (coordW 2)
      (winN (8 * p + 2 + 6)) ((8 * p + 2 + 6) ^ 3))
    (8 * (p : ℝ) + 6 * (((8 * p + 2 + 6 : ℕ) : ℝ) ^ 3 + 2)))
    (winR (shR M (8 * p) B) (8 * p + 2 + 6) : ℝ)

/-- The bound of `exists_shear_filled`, for a sphere with `p` simplices, `n + 1` windows and `c`
windows with a cone. -/
noncomputable def shearConst (M B p n c : ℕ) : ℝ :=
  Real.exp (40000200 * imgN (shQ M B p) (towR (winN (8 * p + 2 + 6))
      (winR (shR M (8 * p) B) (8 * p + 2 + 6)) (1 / winG (shR M (8 * p) B) (8 * p + 2 + 6)) n) ^ 2 *
      c) *
    towerConst (shR M (8 * p) B) (8 * p + 2 + 6) (shR M (8 * p) B) (shZ (8 * p) B) (shQ M B p) n *
    (towR (winN (8 * p + 2 + 6)) (winR (shR M (8 * p) B) (8 * p + 2 + 6))
        (1 / winG (shR M (8 * p) B) (8 * p + 2 + 6)) n *
      imgN (shQ M B p) (towR (winN (8 * p + 2 + 6)) (winR (shR M (8 * p) B) (8 * p + 2 + 6))
        (1 / winG (shR M (8 * p) B) (8 * p + 2 + 6)) n) * (1 + 2 * (shJ (8 * p) : ℝ)) *
      (towR (winN (8 * p + 2 + 6)) (winR (shR M (8 * p) B) (8 * p + 2 + 6))
        (1 / winG (shR M (8 * p) B) (8 * p + 2 + 6)) n *
      imgN (shQ M B p) (towR (winN (8 * p + 2 + 6)) (winR (shR M (8 * p) B) (8 * p + 2 + 6))
        (1 / winG (shR M (8 * p) B) (8 * p + 2 + 6)) n)))

/-- **The bound for a triangulated sphere with rational vertices.** The sphere `P` is in the
interior of a finite complex `T₀` whose complement is connected. Its vertices have weight `k` with
respect to `Q₀`. Then `B(P)` has a chart onto the model ball whose distortion is at most
`shearConst M B p n c`, where `p` is the number of simplices of `P`, with `n + 1 ≤ (8 p + 8) ^ 3`
and `c ≤ n + 1`. -/
theorem exists_shear_filled {Q₀ : ℝ} {k : ℕ} (hQ₀ : 1 ≤ Q₀)
    {P T₀ : SimplicialComplex ℝ (Sp 3)} (hT₀ : T₀.faces.Finite)
    (hT₀c : IsPreconnected T₀.spaceᶜ) (sph : IsSphCx T₀ P) (hPi : P.space ⊆ interior T₀.space)
    (wP : ∀ s ∈ P.faces, ∀ w ∈ s, ∀ l, Wt Q₀ k (w l)) {M B : ℕ} (hM : 1 ≤ M)
    (hMq : ((2 * Q₀) ^ simpW k / 2) ^ 4 ≤ M) (hBq : (2 * Q₀) ^ k / 2 ≤ B) :
    ∃ n c : ℕ, n + 1 ≤ (8 * P.faces.ncard + 2 + 6) ^ 3 ∧ c ≤ n + 1 ∧
      Filled (Dbl ℝ) (shearConst M B P.faces.ncard n c * 8) (shearConst M B P.faces.ncard n c)
        (inside P.space) P.space := by
  classical
  obtain ⟨α, β, hα, hβ, -, hP', key⟩ := exists_tower_remove_rat hQ₀ hT₀ sph wP hM hMq hBq
  have tr := key (shQ M B P.faces.ncard) (le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)
  have r0 : 0 < shR M (8 * P.faces.ncard) B := Nat.succ_pos _
  have Q0 : 0 ≤ shQ M B P.faces.ncard := (Nat.cast_nonneg _).trans (le_max_right _ _)
  have P'w := hP'.trans interior_subset
  obtain ⟨n, c, H, T₁, S₁, h1, hc, dH, -, g₁, t1, σ₁, s1, s1i, fill⟩ := tr.filled r0 Q0 P'w
  refine ⟨n, c, h1, hc, ?_⟩
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = towR (winN (8 * P.faces.ncard + 2 + 6))
      (winR (shR M (8 * P.faces.ncard) B) (8 * P.faces.ncard + 2 + 6))
      (1 / winG (shR M (8 * P.faces.ncard) B) (8 * P.faces.ncard + 2 + 6)) n := ⟨_, rfl⟩
  rw [← hR₁] at dH g₁ fill
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℝ, N₁ = imgN (shQ M B P.faces.ncard) R₁ := ⟨_, rfl⟩
  rw [← hN₁] at g₁ fill
  -- the two balls
  obtain ⟨K₀, -, k02, k03⟩ := sph.exists_region hT₀ hT₀c hPi
  obtain ⟨K₁, l1, l2, l3⟩ := σ₁.exists_region g₁.fin g₁.compl s1i
  obtain ⟨G, hG, hGH, -⟩ := dH.symm
  have sub₁ : K₁.space ⊆ wall (closedBall (0 : Sp 2) (shR M (8 * P.faces.ncard) B))
      (-(shZ (8 * P.faces.ncard) B : ℕ)) (shZ (8 * P.faces.ncard) B) := by
    rw [← t1]; exact space_mono l1
  have eS : G '' S₁.space = (mapCx (unsh (α : ℝ) (β : ℝ)) P).space := by
    rw [s1]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hGH (P'w hx)]; exact hx
    · intro hy
      exact ⟨H y, ⟨y, hy, rfl⟩, hGH (P'w hy)⟩
  have eU : unsh (α : ℝ) (β : ℝ) '' (mapCx (unsh (α : ℝ) (β : ℝ)) P).space = P.space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mapCx_space _ P x).1 hx
    · intro hy
      exact ⟨(unsh (α : ℝ) (β : ℝ)).symm y,
        (mapCx_space _ P _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hy),
        LinearEquiv.apply_symm_apply _ y⟩
  -- the inverse of `H`, then the inverse of the shear
  have cells : IsCells N₁ K₁.space := by
    obtain ⟨ι, i, C, c1, c2, -⟩ := isCells_faces (g₁.fin.subset l1) (fun _ => True) id
      ((Nat.cast_le.2 (ncard_le_ncard l1 g₁.fin)).trans g₁.card)
    exact ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset (Sp 3)) : Set (Sp 3)), c1,
      c2.trans space_eq.symm,
      fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩
  have dG : IsDist (R₁ * N₁) G K₁.space (G '' K₁.space) := hG.restrict sub₁ cells g₁.one_le
  obtain ⟨G', hG', -, -⟩ := dG.symm
  have J0 : (0 : ℝ) ≤ shJ (8 * P.faces.ncard) := Nat.cast_nonneg _
  have bα : |(α : ℝ)| ≤ shJ (8 * P.faces.ncard) := by exact_mod_cast hα
  have bβ : |(β : ℝ)| ≤ shJ (8 * P.faces.ncard) := by exact_mod_cast hβ
  have dU := hG'.isCells.isDist_linear dG.one_le
    (by linarith : (1 : ℝ) ≤ 1 + 2 * (shJ (8 * P.faces.ncard) : ℝ)) (unsh (α : ℝ) (β : ℝ))
    (fun x => (norm_unsh_le _ _ x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
    (fun x => (norm_unsh_symm_le _ _ x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  have dΨ := dU.comp dG
  have hSΨ : (⇑(unsh (α : ℝ) (β : ℝ)) ∘ G) '' S₁.space = P.space := by
    rw [image_comp, eS, eU]
  have eV : (⇑(unsh (α : ℝ) (β : ℝ)) ∘ G) '' K₁.space = K₀.space :=
    l3.image_eq k03 dΨ.contOn dΨ.inj hSΨ
  have eA : unsh (α : ℝ) (β : ℝ) '' (G '' K₁.space) = inside P.space := by
    rw [← image_comp, eV, k02]
  have fill' : Filled (Dbl ℝ) (bdConst N₁)
      (Real.exp (40000200 * N₁ ^ 2 * c) * towerConst (shR M (8 * P.faces.ncard) B)
        (8 * P.faces.ncard + 2 + 6) (shR M (8 * P.faces.ncard) B) (shZ (8 * P.faces.ncard) B)
        (shQ M B P.faces.ncard) n) K₁.space S₁.space := by
    rw [l2]; exact fill
  have f' := fill'.image dΨ
  rw [eA, hSΨ] at f'
  subst hN₁ hR₁
  exact f'

/-- A bound for `shearConst` that does not depend on the number of windows: the sum of the
absolute values over all the possible numbers. -/
noncomputable def shearBound (M B p : ℕ) : ℝ :=
  ∑ n ∈ Finset.range ((8 * p + 2 + 6) ^ 3), ∑ c ∈ Finset.range ((8 * p + 2 + 6) ^ 3 + 1),
    |shearConst M B p n c|

/-- **The bound for a triangulated sphere with rational vertices**, with a constant that depends
only on the number of simplices of the sphere and on the bounds `M` and `B`. -/
theorem shear_filled {Q₀ : ℝ} {k : ℕ} (hQ₀ : 1 ≤ Q₀)
    {P T₀ : SimplicialComplex ℝ (Sp 3)} (hT₀ : T₀.faces.Finite)
    (hT₀c : IsPreconnected T₀.spaceᶜ) (sph : IsSphCx T₀ P) (hPi : P.space ⊆ interior T₀.space)
    (wP : ∀ s ∈ P.faces, ∀ w ∈ s, ∀ l, Wt Q₀ k (w l)) {M B : ℕ} (hM : 1 ≤ M)
    (hMq : ((2 * Q₀) ^ simpW k / 2) ^ 4 ≤ M) (hBq : (2 * Q₀) ^ k / 2 ≤ B) :
    Filled (Dbl ℝ) (shearBound M B P.faces.ncard * 8) (shearBound M B P.faces.ncard)
      (inside P.space) P.space := by
  obtain ⟨n, c, h1, hc, f⟩ := exists_shear_filled hQ₀ hT₀ hT₀c sph hPi wP hM hMq hBq
  have le : shearConst M B P.faces.ncard n c ≤ shearBound M B P.faces.ncard := by
    have a1 : |shearConst M B P.faces.ncard n c| ≤
        ∑ c' ∈ Finset.range ((8 * P.faces.ncard + 2 + 6) ^ 3 + 1),
          |shearConst M B P.faces.ncard n c'| :=
      Finset.single_le_sum (f := fun c' => |shearConst M B P.faces.ncard n c'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    have a2 : (∑ c' ∈ Finset.range ((8 * P.faces.ncard + 2 + 6) ^ 3 + 1),
        |shearConst M B P.faces.ncard n c'|) ≤ shearBound M B P.faces.ncard :=
      Finset.single_le_sum
        (f := fun n' => ∑ c' ∈ Finset.range ((8 * P.faces.ncard + 2 + 6) ^ 3 + 1),
          |shearConst M B P.faces.ncard n' c'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    exact (le_abs_self _).trans (a1.trans a2)
  exact f.mono (mul_le_mul_of_nonneg_right le (by norm_num)) le

end DetCofPos.Alexander
