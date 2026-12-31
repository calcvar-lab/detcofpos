import DetCofPos.Alexander.Ambient
import DetCofPos.Alexander.WindowTest

/-!
# The shear

Step 1 of Section 4 of [Alex]: the general position, by a shear `z ↦ z + α x + β y` with integral
`α` and `β`.

Let `A` be a finite family of planes with integral coefficients. After the shear, the heights of
the vertices of the arrangement are pairwise distinct, and no line of two planes is horizontal,
for all `(α, β)` outside finitely many lines of the plane. The two conditions have the same form:
a nonzero vector `e` must satisfy `e 2 + α e 0 + β e 1 ≠ 0`. Here `e` is the difference of two
vertices, or the direction of the line of two planes. The integer `α` is chosen first, then `β`.

* `exists_shear`: the choice of `α` and `β`.
* `unsh`: the inverse of the shear. `shPl`: the planes after the shear.
* `isSphCx_mapCx`: the image of a triangulated sphere by a linear isomorphism.
* `exists_shear_tower`: Steps 1 to 4 for a sphere whose simplices are unions of closed cells of
  a family of planes with integral coefficients.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-! ### The choice of the shear -/

/-- **The choice of the shear.** -/
theorem exists_shear {Λ : Type*} [Fintype Λ] (e : Λ → Fin 3 → ℝ) :
    ∃ α β : ℕ, α ≤ 2 * Fintype.card Λ ∧ β ≤ 2 * Fintype.card Λ ∧
      ∀ l, e l ≠ 0 → e l 2 + α * e l 0 + β * e l 1 ≠ 0 := by
  obtain ⟨α, hα, h1⟩ := exists_avoid (fun l => e l 0) (fun l => -e l 2) 0 one_ne_zero 0 le_rfl
  obtain ⟨β, hβ, h2⟩ := exists_avoid (fun l => e l 1) (fun l => -(e l 2 + α * e l 0)) 0
    one_ne_zero 0 le_rfl
  refine ⟨α, β, hα, hβ, fun l hl h => ?_⟩
  by_cases k1 : e l 1 = 0
  · by_cases k0 : e l 0 = 0
    · refine hl (funext fun j => ?_)
      rw [k0, k1] at h
      fin_cases j
      · exact k0
      · exact k1
      · simpa using h
    · exact h1 l k0 true (by linear_combination h - (β : ℝ) * k1)
  · exact h2 l k1 true (by linear_combination h)

/-! ### The shear and the planes -/

/-- The inverse of the shear: the height decreases by `α x 0 + β x 1`. -/
noncomputable def unsh (α β : ℝ) : Sp 3 ≃ₗ[ℝ] Sp 3 where
  toFun x := ![x 0, x 1, x 2 - α * x 0 - β * x 1]
  invFun x := ![x 0, x 1, x 2 + α * x 0 + β * x 1]
  map_add' x y := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change (x 2 + y 2) - α * (x 0 + y 0) - β * (x 1 + y 1) =
        (x 2 - α * x 0 - β * x 1) + (y 2 - α * y 0 - β * y 1)
      ring
  map_smul' t x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change t * x 2 - α * (t * x 0) - β * (t * x 1) = t * (x 2 - α * x 0 - β * x 1)
      ring
  left_inv x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change x 2 - α * x 0 - β * x 1 + α * x 0 + β * x 1 = x 2
      ring
  right_inv x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change x 2 + α * x 0 + β * x 1 - α * x 0 - β * x 1 = x 2
      ring

theorem unsh_zero (α β : ℝ) (x : Sp 3) : unsh α β x 0 = x 0 := rfl

theorem unsh_one (α β : ℝ) (x : Sp 3) : unsh α β x 1 = x 1 := rfl

theorem unsh_two (α β : ℝ) (x : Sp 3) : unsh α β x 2 = x 2 - α * x 0 - β * x 1 := rfl

/-- The coefficients of a plane after the shear. -/
def shPl (α β : ℤ) (a : Fin 4 → ℤ) : Fin 4 → ℤ := ![a 0 - a 2 * α, a 1 - a 2 * β, a 2, a 3]

theorem shPl_zero (α β : ℤ) (a : Fin 4 → ℤ) : shPl α β a 0 = a 0 - a 2 * α := rfl

theorem shPl_one (α β : ℤ) (a : Fin 4 → ℤ) : shPl α β a 1 = a 1 - a 2 * β := rfl

theorem shPl_two (α β : ℤ) (a : Fin 4 → ℤ) : shPl α β a 2 = a 2 := rfl

theorem shPl_three (α β : ℤ) (a : Fin 4 → ℤ) : shPl α β a 3 = a 3 := rfl

variable {ι : Type*}

theorem ff_shPl (A : ι → Fin 4 → ℤ) (α β : ℤ) (i : ι) (x : Sp 3) :
    ff (lin fun i => shPl α β (A i)) (con fun i => shPl α β (A i)) i x =
      ff (lin A) (con A) i (unsh α β x) := by
  rw [ff_int, ff_int, shPl_zero, shPl_one, shPl_two, shPl_three, unsh_zero, unsh_one, unsh_two]
  push_cast
  ring

theorem fc_shPl (A : ι → Fin 4 → ℤ) (α β : ℤ) (x y : Sp 3) :
    Fc (lin fun i => shPl α β (A i)) (con fun i => shPl α β (A i)) y x ↔
      Fc (lin A) (con A) (unsh α β y) (unsh α β x) :=
  forall_congr' fun i => by rw [ff_shPl, ff_shPl]

/-- The vertices of the planes after the shear are the images of the vertices. -/
theorem isVx_shPl (A : ι → Fin 4 → ℤ) (α β : ℤ) (x : Sp 3) :
    IsVx (lin fun i => shPl α β (A i)) (con fun i => shPl α β (A i)) x ↔
      IsVx (lin A) (con A) (unsh α β x) := by
  constructor
  · intro h y hy
    have k := h ((unsh α β).symm y)
      ((fc_shPl A α β x _).2 (by rwa [LinearEquiv.apply_symm_apply]))
    rw [← k, LinearEquiv.apply_symm_apply]
  · intro h y hy
    exact (unsh α β).injective (h _ ((fc_shPl A α β x y).1 hy))

theorem shPl_le {M J : ℝ} {a : Fin 4 → ℤ} (ha : ∀ k, |(a k : ℝ)| ≤ M) {α β : ℤ}
    (hα : |(α : ℝ)| ≤ J) (hβ : |(β : ℝ)| ≤ J) (k : Fin 4) :
    |(shPl α β a k : ℝ)| ≤ M * (J + 1) := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (ha 0)
  have J0 : 0 ≤ J := (abs_nonneg _).trans hα
  have key : ∀ (k : Fin 4) (γ : ℤ), |(γ : ℝ)| ≤ J → |((a k - a 2 * γ : ℤ) : ℝ)| ≤ M * (J + 1) :=
    fun k γ hγ => by
    push_cast
    calc |(a k : ℝ) - a 2 * γ| ≤ |(a k : ℝ)| + |(a 2 : ℝ) * γ| := abs_sub _ _
      _ = |(a k : ℝ)| + |(a 2 : ℝ)| * |(γ : ℝ)| := by rw [abs_mul]
      _ ≤ M + M * J := add_le_add (ha k) (mul_le_mul (ha 2) hγ (abs_nonneg _) M0)
      _ = M * (J + 1) := by ring
  have key' : ∀ k, |(a k : ℝ)| ≤ M * (J + 1) := fun k => (ha k).trans (by nlinarith)
  fin_cases k
  · exact key 0 α hα
  · exact key 1 β hβ
  · exact key' 2
  · exact key' 3

/-- The direction of the line of two planes after the shear. -/
theorem shPl_cross (A : ι → Fin 4 → ℤ) (α β : ℤ) (i j : ι) :
    ((shPl α β (A i) 1 : ℝ) * shPl α β (A j) 2 - shPl α β (A i) 2 * shPl α β (A j) 1 =
      A i 1 * A j 2 - A i 2 * A j 1) ∧
    ((shPl α β (A i) 2 : ℝ) * shPl α β (A j) 0 - shPl α β (A i) 0 * shPl α β (A j) 2 =
      A i 2 * A j 0 - A i 0 * A j 2) ∧
    horDet (fun i => shPl α β (A i)) i j = horDet A i j +
      α * ((A i 1 : ℝ) * A j 2 - A i 2 * A j 1) + β * ((A i 2 : ℝ) * A j 0 - A i 0 * A j 2) := by
  unfold horDet
  simp only [shPl_zero, shPl_one, shPl_two]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

/-! ### The image of a sphere by a linear isomorphism -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem map_map_symm (A : E ≃ₗ[ℝ] E) (s : Finset E) :
    (s.map A.symm.toEquiv.toEmbedding).map A.toEquiv.toEmbedding = s := by
  ext y; simp

theorem map_symm_map (A : E ≃ₗ[ℝ] E) (s : Finset E) :
    (s.map A.toEquiv.toEmbedding).map A.symm.toEquiv.toEmbedding = s := by
  ext y; simp

theorem mapCx_ncard (A : E ≃ₗ[ℝ] E) (K : SimplicialComplex ℝ E) :
    (mapCx A K).faces.ncard = K.faces.ncard := by
  have e : K.faces = (Finset.map A.toEquiv.toEmbedding) '' (mapCx A K).faces := by
    ext s
    constructor
    · intro hs
      refine ⟨s.map A.symm.toEquiv.toEmbedding, ?_, map_map_symm A s⟩
      change (s.map A.symm.toEquiv.toEmbedding).map A.toEquiv.toEmbedding ∈ K.faces
      rwa [map_map_symm]
    · rintro ⟨t, ht, rfl⟩
      exact ht
  conv_rhs => rw [e]
  rw [Set.ncard_image_of_injective _ (Finset.map_injective _)]

end

theorem isDiscCx_mapCx {T D B : SimplicialComplex ℝ (Sp 3)} (d : IsDiscCx T D B)
    (A : Sp 3 ≃ₗ[ℝ] Sp 3) : IsDiscCx (mapCx A T) (mapCx A D) (mapCx A B) := by
  classical
  have cA : Continuous A := A.toLinearMap.continuous_of_finiteDimensional
  have cA' : Continuous A.symm := A.symm.toLinearMap.continuous_of_finiteDimensional
  have sp : ∀ x, x ∈ (mapCx A D).space ↔ A x ∈ D.space := mapCx_space A D
  refine ⟨fun s hs => d.sub hs, ?_, fun s hs => d.bdSub hs, fun e he he2 => ?_, fun s hs => ?_⟩
  · obtain ⟨C⟩ := d.chart
    exact ⟨{ h := fun x => C.h (A x)
             g := fun z => A.symm (C.g z)
             h_cont := C.h_cont.comp cA.continuousOn fun x hx => (sp x).1 hx
             g_cont := cA'.comp_continuousOn C.g_cont
             h_maps := fun x hx => C.h_maps ((sp x).1 hx)
             g_maps := fun z hz => (sp _).2 (by
               rw [LinearEquiv.apply_symm_apply]; exact C.g_maps hz)
             gh := fun x hx => by rw [C.gh _ ((sp x).1 hx), LinearEquiv.symm_apply_apply]
             hg := fun z hz => by rw [LinearEquiv.apply_symm_apply]; exact C.hg z hz }⟩
  · have h := d.bd (e.map A.toEquiv.toEmbedding) he (by rw [Finset.card_map]; exact he2)
    have e1 : {t ∈ D.faces | t.card = 3 ∧ e.map A.toEquiv.toEmbedding ⊆ t} =
        (Finset.map A.toEquiv.toEmbedding) '' {t ∈ (mapCx A D).faces | t.card = 3 ∧ e ⊆ t} := by
      ext t
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨t.map A.symm.toEquiv.toEmbedding, ⟨?_, ?_, ?_⟩, map_map_symm A t⟩
        · change (t.map A.symm.toEquiv.toEmbedding).map A.toEquiv.toEmbedding ∈ D.faces
          rwa [map_map_symm]
        · rwa [Finset.card_map]
        · rw [← map_symm_map A e]
          exact Finset.map_subset_map.2 h3
      · rintro ⟨t, ⟨h1, h2, h3⟩, rfl⟩
        exact ⟨h1, by rwa [Finset.card_map], Finset.map_subset_map.2 h3⟩
    rw [e1, Set.ncard_image_of_injective _ (Finset.map_injective _)] at h
    exact h
  · obtain ⟨e, he, he2, hse⟩ := d.bdPure _ hs
    refine ⟨e.map A.symm.toEquiv.toEmbedding, ?_, by rwa [Finset.card_map], ?_⟩
    · change (e.map A.symm.toEquiv.toEmbedding).map A.toEquiv.toEmbedding ∈ B.faces
      rwa [map_map_symm]
    · rw [← map_symm_map A s]
      exact Finset.map_subset_map.2 hse

/-- **The image of a triangulated sphere by a linear isomorphism.** -/
theorem isSphCx_mapCx {T S : SimplicialComplex ℝ (Sp 3)} (σ : IsSphCx T S)
    (A : Sp 3 ≃ₗ[ℝ] Sp 3) : IsSphCx (mapCx A T) (mapCx A S) := by
  obtain ⟨F, D, B, dF, dD, hFD, hS⟩ := σ.discs
  exact ⟨fun s hs => σ.sub hs, mapCx A F, mapCx A D, mapCx A B, isDiscCx_mapCx dF A,
    isDiscCx_mapCx dD A, fun s hs hs' => hFD _ hs hs', fun s => hS _⟩

/-- A point with strict inequalities is in the interior of the box. -/
theorem mem_interior_box {r Z : ℝ} {x : Sp 3} (h0 : |x 0| < r) (h1 : |x 1| < r)
    (h2 : |x 2| < Z) : x ∈ interior (wall (closedBall (0 : Sp 2) r) (-Z) Z) := by
  have o : IsOpen {y : Sp 3 | |y 0| < r ∧ |y 1| < r ∧ |y 2| < Z} := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    all_goals exact isOpen_lt (continuous_abs.comp (continuous_apply _)) continuous_const
  refine interior_maximal (fun y hy => ?_) o ⟨h0, h1, h2⟩
  obtain ⟨y0, y1, y2⟩ := hy
  have r0 : 0 ≤ r := (abs_nonneg _).trans y0.le
  refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg r0).2 fun i => ?_),
    (abs_lt.1 y2).1.le, (abs_lt.1 y2).2.le⟩
  rw [hor_castSucc, Real.norm_eq_abs]
  by_cases hi : i = 0
  · subst hi
    exact y0.le
  · obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
    exact y1.le

/-! ### Steps 1 to 4 -/

/-- The bound on the coefficients of the shear, for `m` planes. -/
def shJ (m : ℕ) : ℕ := 2 * ((m + 2) ^ 6 + (m + 2) ^ 2)

/-- The half height of the box, for a sphere in the ball of radius `B`. -/
def shZ (m B : ℕ) : ℕ := B * (2 * shJ m + 1) + 1

/-- The half side of the base of the box. -/
def shR (M m B : ℕ) : ℕ := 2 * (M * (shJ m + 1)) ^ 2 * (shZ m B + 1) + 1

/-- The two diagonal planes. -/
def diagPl : Fin 2 → Fin 4 → ℤ := ![![1, -1, 0, 0], ![1, 1, 0, 0]]

theorem diagPl_le (p : Fin 2) (k : Fin 4) : |(diagPl p k : ℝ)| ≤ 1 := by
  fin_cases p <;> fin_cases k <;> simp [diagPl]

theorem shPl_diagPl (α β : ℤ) (p : Fin 2) : shPl α β (diagPl p) = diagPl p := by
  funext k
  fin_cases p <;> fin_cases k <;> simp [shPl, diagPl]

/-- **Steps 1 to 4 of Section 4 of [Alex].** Let `P` be a triangulated sphere whose simplices
are unions of closed cells of a family of planes with integral coefficients. After a shear with
integral coefficients, there is a stack of windows for `P` in a box, and the conclusion of
Steps 3 and 4 holds. The coefficients of the shear and the size of the box are explicit. The
sheared sphere is in the interior of the box. -/
theorem exists_shear_tower {ι : Type} [Fintype ι] {A : ι → Fin 4 → ℤ} {M : ℕ} (hM : 1 ≤ M)
    (hA : ∀ i k, |(A i k : ℝ)| ≤ M) {P T₀ : SimplicialComplex ℝ (Sp 3)}
    (hT₀ : T₀.faces.Finite) (sph : IsSphCx T₀ P)
    (cP : ∀ s ∈ P.faces, CellClosed A (convexHull ℝ (s : Set (Sp 3)))) {B : ℕ}
    (hB : ∀ x ∈ P.space, ‖x‖ ≤ B) :
    ∃ α β : ℤ, |α| ≤ shJ (Fintype.card ι) ∧ |β| ≤ shJ (Fintype.card ι) ∧
      IsSphCx (mapCx (unsh α β) T₀) (mapCx (unsh α β) P) ∧
      (mapCx (unsh α β) P).space ⊆ interior (wall (closedBall (0 : Sp 2)
        (shR M (Fintype.card ι) B)) (-(shZ (Fintype.card ι) B : ℕ)) (shZ (Fintype.card ι) B)) ∧
      ∀ Q : ℝ,
        towQ (winG (shR M (Fintype.card ι) B) (Fintype.card ι + 2 + 6)) (coordW 2)
          (winN (Fintype.card ι + 2 + 6)) ((Fintype.card ι + 2 + 6) ^ 3) ≤ Q →
        8 * (P.faces.ncard : ℝ) + 6 * (((Fintype.card ι + 2 + 6 : ℕ) : ℝ) ^ 3 + 2) ≤ Q →
        (winR (shR M (Fintype.card ι) B) (Fintype.card ι + 2 + 6) : ℝ) ≤ Q →
        TowerRemoved (mapCx (unsh α β) P) (shR M (Fintype.card ι) B) (Fintype.card ι + 2 + 6)
          (shR M (Fintype.card ι) B) (shZ (Fintype.card ι) B) Q := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m := ⟨_, rfl⟩
  rw [hm]
  -- the planes, with the two diagonal planes
  let A₁ : ι ⊕ Fin 2 → Fin 4 → ℤ := Sum.elim A diagPl
  have cI : Fintype.card (ι ⊕ Fin 2) = m + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, hm]
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hA₁ : ∀ i k, |(A₁ i k : ℝ)| ≤ M := fun i k => by
    rcases i with i | p
    · exact hA i k
    · exact (diagPl_le p k).trans M1
  -- the vertices
  have fV := (card_vx (A := A₁)).1
  have cV := (card_vx (A := A₁)).2
  rw [cI] at cV
  have : Fintype {v | IsVx (lin A₁) (con A₁) v} := fV.fintype
  have cV' : Fintype.card {v | IsVx (lin A₁) (con A₁) v} ≤ (m + 2) ^ 3 := by
    rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  -- the vectors
  let X : (ι ⊕ Fin 2) × (ι ⊕ Fin 2) → ℝ := fun q =>
    (A₁ q.1 1 : ℝ) * A₁ q.2 2 - A₁ q.1 2 * A₁ q.2 1
  let Y : (ι ⊕ Fin 2) × (ι ⊕ Fin 2) → ℝ := fun q =>
    (A₁ q.1 2 : ℝ) * A₁ q.2 0 - A₁ q.1 0 * A₁ q.2 2
  let e : ({v | IsVx (lin A₁) (con A₁) v} × {v | IsVx (lin A₁) (con A₁) v}) ⊕
      ((ι ⊕ Fin 2) × (ι ⊕ Fin 2)) → Fin 3 → ℝ :=
    Sum.elim (fun p => fun k => (p.1 : Sp 3) k - (p.2 : Sp 3) k)
      (fun q => ![X q, Y q, horDet A₁ q.1 q.2])
  obtain ⟨a, b, ha, hb, he⟩ := exists_shear e
  have cΛ : 2 * Fintype.card (({v | IsVx (lin A₁) (con A₁) v} ×
      {v | IsVx (lin A₁) (con A₁) v}) ⊕ ((ι ⊕ Fin 2) × (ι ⊕ Fin 2))) ≤ shJ m := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, cI]
    unfold shJ
    have h := Nat.mul_le_mul cV' cV'
    have e6 : (m + 2) ^ 3 * (m + 2) ^ 3 = (m + 2) ^ 6 := by ring
    have e2 : (m + 2) * (m + 2) = (m + 2) ^ 2 := by ring
    rw [e6] at h
    rw [e2]
    omega
  have ha' : a ≤ shJ m := ha.trans cΛ
  have hb' : b ≤ shJ m := hb.trans cΛ
  have haR : |((a : ℤ) : ℝ)| ≤ (shJ m : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast ha'
  have hbR : |((b : ℤ) : ℝ)| ≤ (shJ m : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hb'
  -- the planes after the shear
  set U : Sp 3 ≃ₗ[ℝ] Sp 3 := unsh ((a : ℤ) : ℝ) ((b : ℤ) : ℝ) with hU
  let A' : ι ⊕ Fin 2 → Fin 4 → ℤ := fun i => shPl a b (A₁ i)
  have hA' : ∀ i k, |(A' i k : ℝ)| ≤ ((M * (shJ m + 1) : ℕ) : ℝ) := fun i k => by
    push_cast
    exact shPl_le (hA₁ i) haR hbR k
  have gp1 : ∀ u w, IsVx (lin A') (con A') u → IsVx (lin A') (con A') w → u 2 = w 2 →
      u = w := by
    intro u w vu vw e2
    by_contra hne
    have vu' : IsVx (lin A₁) (con A₁) (U u) := (isVx_shPl A₁ a b u).1 vu
    have vw' : IsVx (lin A₁) (con A₁) (U w) := (isVx_shPl A₁ a b w).1 vw
    have h := he (Sum.inl (⟨U u, vu'⟩, ⟨U w, vw'⟩)) fun h0 =>
      hne (U.injective (funext fun k => sub_eq_zero.1 (congrFun h0 k)))
    apply h
    change (U u 2 - U w 2) + (a : ℝ) * (U u 0 - U w 0) + (b : ℝ) * (U u 1 - U w 1) = 0
    rw [hU, unsh_zero, unsh_zero, unsh_one, unsh_one, unsh_two, unsh_two, Int.cast_natCast,
      Int.cast_natCast]
    linear_combination e2
  have gp2 : ∀ i j, ((A' i 1 : ℝ) * A' j 2 - A' i 2 * A' j 1 ≠ 0 ∨
      (A' i 2 : ℝ) * A' j 0 - A' i 0 * A' j 2 ≠ 0) → horDet A' i j ≠ 0 := by
    intro i j hij
    obtain ⟨c1, c2, c3⟩ := shPl_cross A₁ a b i j
    rw [c1, c2] at hij
    rw [c3]
    have h := he (Sum.inr (i, j)) fun h0 => by
      have h00 : X (i, j) = 0 := congrFun h0 0
      have h01 : Y (i, j) = 0 := congrFun h0 1
      rcases hij with k | k
      · exact k h00
      · exact k h01
    have h' : horDet A₁ i j + (a : ℝ) * X (i, j) + (b : ℝ) * Y (i, j) ≠ 0 := h
    rw [Int.cast_natCast, Int.cast_natCast]
    exact h'
  have dg : ∃ i, A' i = ![1, -1, 0, 0] := ⟨Sum.inr 0, by
    change shPl a b (diagPl 0) = _
    rw [shPl_diagPl]
    rfl⟩
  have dg' : ∃ i, A' i = ![1, 1, 0, 0] := ⟨Sum.inr 1, by
    change shPl a b (diagPl 1) = _
    rw [shPl_diagPl]
    rfl⟩
  -- the sphere after the shear
  have sph' := isSphCx_mapCx sph U
  have hP : (mapCx U P).space ⊆
      interior (wall (closedBall (0 : Sp 2) (shR M m B)) (-(shZ m B : ℕ)) (shZ m B)) := by
    intro x hx
    have hx' := hB _ ((mapCx_space U P x).1 hx)
    have k0 : |x 0| ≤ B := (norm_le_pi_norm (U x) 0).trans hx'
    have k1 : |x 1| ≤ B := (norm_le_pi_norm (U x) 1).trans hx'
    have k2 : |x 2 - (a : ℝ) * x 0 - (b : ℝ) * x 1| ≤ B := by
      have := (norm_le_pi_norm (U x) 2).trans hx'
      rwa [hU, unsh_two, Int.cast_natCast, Int.cast_natCast, Real.norm_eq_abs] at this
    have B0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have aJ : (a : ℝ) ≤ shJ m := by exact_mod_cast ha'
    have bJ : (b : ℝ) ≤ shJ m := by exact_mod_cast hb'
    have J0 : (0 : ℝ) ≤ shJ m := Nat.cast_nonneg _
    have z2 : |x 2| ≤ B * (2 * shJ m + 1) := by
      have t0 : |(a : ℝ) * x 0| ≤ shJ m * B := by
        rw [abs_mul, abs_of_nonneg a0]
        exact mul_le_mul aJ k0 (abs_nonneg _) J0
      have t1 : |(b : ℝ) * x 1| ≤ shJ m * B := by
        rw [abs_mul, abs_of_nonneg b0]
        exact mul_le_mul bJ k1 (abs_nonneg _) J0
      rw [abs_le] at k2 t0 t1 ⊢
      constructor <;> linarith [k2.1, k2.2, t0.1, t0.2, t1.1, t1.2]
    have eZ : (shZ m B : ℝ) = B * (2 * shJ m + 1) + 1 := by
      unfold shZ
      push_cast
      ring
    have rZ : (shZ m B : ℝ) + 1 ≤ shR M m B := by
      have h1 : 1 ≤ M * (shJ m + 1) := Nat.mul_pos hM (Nat.succ_pos _)
      have h2 : 1 ≤ (M * (shJ m + 1)) ^ 2 := Nat.one_le_pow _ _ h1
      have h3 : shZ m B + 1 ≤ shR M m B := by
        unfold shR
        nlinarith
      exact_mod_cast h3
    have BZ : (B : ℝ) < shZ m B := by
      rw [eZ]
      nlinarith
    exact mem_interior_box (by linarith) (by linarith) (by linarith)
  have cP' : ∀ s ∈ (mapCx U P).faces, ∀ x ∈ convexHull ℝ (s : Set (Sp 3)), ∀ y,
      Fc (lin A') (con A') y x → y ∈ convexHull ℝ (s : Set (Sp 3)) := by
    intro s hs x hx y hy
    have h1 := (hull_map U s x).2 hx
    have h2 : Fc (lin A₁) (con A₁) (U y) (U x) := (fc_shPl A₁ a b x y).1 hy
    exact (hull_map U s y).1 (cP _ hs _ h1 _ (fc_of_sum h2))
  have hM' : 1 ≤ M * (shJ m + 1) := Nat.mul_pos hM (Nat.succ_pos _)
  refine ⟨a, b, by rw [Nat.abs_cast]; exact_mod_cast ha', by rw [Nat.abs_cast]; exact_mod_cast hb',
    sph', hP, fun Q hQ hQn hQR => ?_⟩
  have key := exists_tower_remove_gp (A := A') (M := M * (shJ m + 1)) (r := shR M m B)
    (Z := shZ m B) hM' hA' gp1 gp2 dg dg' le_rfl (mapCx_finite U hT₀) sph' hP cP' (Q := Q)
    (by rw [cI]; exact hQ) (by rw [cI, mapCx_ncard]; exact hQn) (by rw [cI]; exact hQR)
  rwa [cI] at key

end DetCofPos.Alexander
