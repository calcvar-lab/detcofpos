import DetCofPos.Alexander.TowerArr

/-!
# The ambient arrangement

Step 2 of Section 4 of [Alex]: the ambient triangulation. In [Alex], the triangulation of a small
cube is extended to a large cube by six truncated pyramids, so that no vertex is on a lateral face
of the large cube. Here the triangulation is the triangulation of an arrangement of planes, and
the planes meet the lateral faces. The vertices on the lateral faces are sent out of the heights
`]-Z, Z[` by a large base `[-r, r]²`.

Let `A` be a family of planes with integral coefficients at most `M`, such that no line of two
planes is horizontal, and which contains the two diagonal planes `x = y` and `x = -y`. The six
planes of the box `[-r, r]² × [-Z, Z]` are added. A vertex of height in `]-Z, Z[` is on a line of
two planes of `A`, and its horizontal coordinates are at most `2 M² (Z + 1)`. The diagonal planes
are used for the vertical edges of the box. If `r > 2 M² (Z + 1)`, the two assumptions of
`exists_tower` hold, provided the vertices of `A` have pairwise distinct heights.

The assumptions on `A` are the general position of Step 1 of [Alex]. They are not proved here.

* `boxPl`: the six planes of the box. `mem_box_iff`, `box_closed`: the box is a union of closed
  cells.
* `box_lateral`: the bound on the horizontal coordinates.
* `box_general_position`: the two assumptions of `exists_tower`.
* `exists_tower_remove_gp`: Steps 3 and 4 for such a family.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {ι : Type*}

/-- The six planes of the box `[-r, r]² × [-Z, Z]`. Each function is nonnegative on the box. -/
def boxPl (r Z : ℕ) : Fin 6 → Fin 4 → ℤ :=
  ![![-1, 0, 0, r], ![1, 0, 0, r], ![0, -1, 0, r], ![0, 1, 0, r], ![0, 0, -1, Z], ![0, 0, 1, Z]]

theorem boxPl_le (r Z : ℕ) {M : ℝ} (h1 : 1 ≤ M) (hr : (r : ℝ) ≤ M) (hZ : (Z : ℝ) ≤ M)
    (p : Fin 6) (k : Fin 4) : |(boxPl r Z p k : ℝ)| ≤ M := by
  have M0 : 0 ≤ M := by linarith
  fin_cases p <;> fin_cases k <;> simp [boxPl, M0, h1, hr, hZ]

theorem mem_box_iff (r Z : ℕ) (x : Sp 3) :
    x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z ↔
      ∀ p, 0 ≤ ff (lin (boxPl r Z)) (con (boxPl r Z)) p x := by
  have e : x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z ↔
      (|x 0| ≤ r ∧ |x 1| ≤ r) ∧ -(Z : ℝ) ≤ x 2 ∧ x 2 ≤ Z := by
    change hor x ∈ closedBall (0 : Sp 2) r ∧ _ ↔ _
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r),
      Fin.forall_fin_two]
    rfl
  rw [e]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩ p
    rw [abs_le] at a b
    rw [ff_int]
    fin_cases p <;> simp [boxPl] <;> linarith [a.1, a.2, b.1, b.2]
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    rw [ff_int] at h0 h1 h2 h3 h4 h5
    simp [boxPl] at h0 h1 h2 h3 h4 h5
    exact ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩,
      by linarith, by linarith⟩

/-- The box is a union of closed cells. -/
theorem box_closed (A : ι → Fin 4 → ℤ) (r Z : ℕ) :
    ∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, ∀ y,
      Fc (lin (Sum.elim A (boxPl r Z))) (con (Sum.elim A (boxPl r Z))) y x →
      y ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z := fun x hx y hy => by
  rw [mem_box_iff] at hx ⊢
  intro p
  exact cell_ineq (i := Sum.inr p) hy (hx p)

/-- A plane of the box through `u` contains each direction `d` that is parallel to the faces
of the box through `u`. -/
theorem boxPl_kill (r Z : ℕ) {u : Sp 3} (hz : |u 2| < Z) {d : Sp 3} (h0 : d 0 = 0 ∨ |u 0| < r)
    (h1 : d 1 = 0 ∨ |u 1| < r) (p : Fin 6)
    (hp : ff (lin (boxPl r Z)) (con (boxPl r Z)) p u = 0) : lin (boxPl r Z) p d = 0 := by
  rw [ff_int] at hp
  rw [lin_int]
  rw [abs_lt] at hz
  have k0 : u 0 = r ∨ u 0 = -r → d 0 = 0 := fun h => by
    rcases h0 with k | k
    · exact k
    · rw [abs_lt] at k
      rcases h with h | h <;> linarith [k.1, k.2]
  have k1 : u 1 = r ∨ u 1 = -r → d 1 = 0 := fun h => by
    rcases h1 with k | k
    · exact k
    · rw [abs_lt] at k
      rcases h with h | h <;> linarith [k.1, k.2]
  have k2 : u 2 = Z ∨ u 2 = -Z → d 2 = 0 := fun h => by
    rcases h with h | h <;> linarith [hz.1, hz.2]
  fin_cases p
  · have e : u 0 = r := by
      simp [boxPl] at hp
      linarith
    simpa [boxPl] using k0 (Or.inl e)
  · have e : u 0 = -r := by
      simp [boxPl] at hp
      linarith
    simpa [boxPl] using k0 (Or.inr e)
  · have e : u 1 = r := by
      simp [boxPl] at hp
      linarith
    simpa [boxPl] using k1 (Or.inl e)
  · have e : u 1 = -r := by
      simp [boxPl] at hp
      linarith
    simpa [boxPl] using k1 (Or.inr e)
  · have e : u 2 = Z := by
      simp [boxPl] at hp
      linarith
    simpa [boxPl] using k2 (Or.inl e)
  · have e : u 2 = -Z := by
      simp [boxPl] at hp
      linarith
    simpa [boxPl] using k2 (Or.inr e)

/-- No plane of the box contains a point of the interior of the box. -/
theorem boxPl_ne (r Z : ℕ) {u : Sp 3} (h0 : |u 0| < r) (h1 : |u 1| < r) (h2 : |u 2| < Z)
    (p : Fin 6) : ff (lin (boxPl r Z)) (con (boxPl r Z)) p u ≠ 0 := by
  intro hp
  have h := boxPl_kill r Z h2 (d := ![1, 1, 1]) (Or.inr h0) (Or.inr h1) p hp
  rw [lin_int] at h
  fin_cases p <;> simp [boxPl] at h

/-- **The vertices are far from the lateral faces.** -/
theorem box_lateral [Finite ι] {A : ι → Fin 4 → ℤ} {M : ℕ} (hA : ∀ i k, |(A i k : ℝ)| ≤ M)
    (gp2 : ∀ i j, ((A i 1 : ℝ) * A j 2 - A i 2 * A j 1 ≠ 0 ∨
      (A i 2 : ℝ) * A j 0 - A i 0 * A j 2 ≠ 0) → horDet A i j ≠ 0)
    (dg : ∃ i, A i = ![1, -1, 0, 0]) (dg' : ∃ i, A i = ![1, 1, 0, 0]) {r Z : ℕ} {u : Sp 3}
    (hu : u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z)
    (vu : IsVx (lin (Sum.elim A (boxPl r Z))) (con (Sum.elim A (boxPl r Z))) u)
    (hz : |u 2| < Z) :
    |u 0| ≤ 2 * (M : ℝ) ^ 2 * (Z + 1) ∧ |u 1| ≤ 2 * (M : ℝ) ^ 2 * (Z + 1) := by
  classical
  -- two planes through `u` whose line is not horizontal
  obtain ⟨i, j, i0, j0, hd⟩ : ∃ i j, ff (lin A) (con A) i u = 0 ∧ ff (lin A) (con A) j u = 0 ∧
      horDet A i j ≠ 0 := by
    by_contra hne
    have hne' : ∀ i j, ff (lin A) (con A) i u = 0 → ff (lin A) (con A) j u = 0 →
        horDet A i j = 0 := fun i j hi hj => by_contra fun k => hne ⟨i, j, hi, hj, k⟩
    -- a non vertical plane through `u`
    obtain ⟨i, i0, ic⟩ : ∃ i, ff (lin A) (con A) i u = 0 ∧ (A i 2 : ℝ) ≠ 0 := by
      by_contra hn
      have hn' : ∀ i, ff (lin A) (con A) i u = 0 → (A i 2 : ℝ) = 0 := fun i hi =>
        by_contra fun k => hn ⟨i, hi, k⟩
      have d0 := vu.ker (d := ![0, 0, 1]) fun l hl => by
        rcases l with i | p
        · change lin A i _ = 0
          rw [lin_int, hn' i hl]
          simp
        · exact boxPl_kill r Z hz (Or.inl rfl) (Or.inl rfl) p hl
      have := congrFun d0 2
      simp at this
    -- the planes through `u` are parallel
    have par : ∀ j, ff (lin A) (con A) j u = 0 →
        (A i 1 : ℝ) * A j 2 - A i 2 * A j 1 = 0 ∧ (A i 2 : ℝ) * A j 0 - A i 0 * A j 2 = 0 :=
      fun j hj => ⟨by_contra fun k => gp2 i j (Or.inl k) (hne' i j i0 hj),
        by_contra fun k => gp2 i j (Or.inr k) (hne' i j i0 hj)⟩
    -- hence `u` is on a vertical edge of the box
    have s0 : ¬|u 0| < r := fun k => by
      have d0 := vu.ker (d := ![(A i 2 : ℝ), 0, -(A i 0 : ℝ)]) fun l hl => by
        rcases l with j | p
        · change lin A j _ = 0
          rw [lin_int]
          change (A j 0 : ℝ) * (A i 2 : ℝ) + (A j 1 : ℝ) * 0 + (A j 2 : ℝ) * (-(A i 0 : ℝ)) = 0
          linear_combination (par j hl).2
        · exact boxPl_kill r Z hz (Or.inr k) (Or.inl rfl) p hl
      exact ic (congrFun d0 0)
    have s1 : ¬|u 1| < r := fun k => by
      have d0 := vu.ker (d := ![0, (A i 2 : ℝ), -(A i 1 : ℝ)]) fun l hl => by
        rcases l with j | p
        · change lin A j _ = 0
          rw [lin_int]
          change (A j 0 : ℝ) * 0 + (A j 1 : ℝ) * (A i 2 : ℝ) + (A j 2 : ℝ) * (-(A i 1 : ℝ)) = 0
          linear_combination -(par j hl).1
        · exact boxPl_kill r Z hz (Or.inl rfl) (Or.inr k) p hl
      exact ic (congrFun d0 1)
    have hu0 : ‖hor u‖ ≤ r := mem_closedBall_zero_iff.1 hu.1
    have b0 : |u 0| ≤ r := (norm_le_pi_norm (hor u) 0).trans hu0
    have b1 : |u 1| ≤ r := (norm_le_pi_norm (hor u) 1).trans hu0
    have e : |u 0| = |u 1| := (le_antisymm b0 (not_lt.1 s0)).trans
      (le_antisymm b1 (not_lt.1 s1)).symm
    -- which is in a diagonal plane
    rcases abs_eq_abs.1 e with k | k
    · obtain ⟨j, hj⟩ := dg
      have j0 : ff (lin A) (con A) j u = 0 := by
        rw [ff_int, hj]
        simp [k]
      have h := (par j j0).1
      rw [hj] at h
      exact ic (by simpa using h)
    · obtain ⟨j, hj⟩ := dg'
      have j0 : ff (lin A) (con A) j u = 0 := by
        rw [ff_int, hj]
        simp [k]
      have h := (par j j0).1
      rw [hj] at h
      exact ic (by simpa using h)
  -- the bound
  rw [ff_int] at i0 j0
  have x0 : horDet A i j * u 0 = A i 1 * levVal A (u 2) j - A j 1 * levVal A (u 2) i := by
    unfold horDet levVal
    linear_combination (A j 1 : ℝ) * i0 - (A i 1 : ℝ) * j0
  have x1 : horDet A i j * u 1 = A j 0 * levVal A (u 2) i - A i 0 * levVal A (u 2) j := by
    unfold horDet levVal
    linear_combination (A i 0 : ℝ) * j0 - (A j 0 : ℝ) * i0
  have hd1 : 1 ≤ |horDet A i j| := by
    have e : horDet A i j = ((A i 0 * A j 1 - A i 1 * A j 0 : ℤ) : ℝ) := by
      unfold horDet
      push_cast
      ring
    rw [e]
    exact one_le_abs_int fun h => hd (by rw [e, h, Int.cast_zero])
  have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have lv : ∀ k, |levVal A (u 2) k| ≤ M * (Z + 1) := fun k => by
    unfold levVal
    calc |(A k 2 : ℝ) * u 2 + A k 3| ≤ |(A k 2 : ℝ) * u 2| + |(A k 3 : ℝ)| := abs_add_le _ _
      _ = |(A k 2 : ℝ)| * |u 2| + |(A k 3 : ℝ)| := by rw [abs_mul]
      _ ≤ M * Z + M := add_le_add (mul_le_mul (hA k 2) hz.le (abs_nonneg _) M0) (hA k 3)
      _ = M * (Z + 1) := by ring
  have key : ∀ (α β : ℝ) (k l : ι), |α| ≤ M → |β| ≤ M →
      |α * levVal A (u 2) k - β * levVal A (u 2) l| ≤ 2 * (M : ℝ) ^ 2 * (Z + 1) :=
    fun α β k l hα hβ => by
    calc |α * levVal A (u 2) k - β * levVal A (u 2) l|
        ≤ |α * levVal A (u 2) k| + |β * levVal A (u 2) l| := abs_sub _ _
      _ = |α| * |levVal A (u 2) k| + |β| * |levVal A (u 2) l| := by rw [abs_mul, abs_mul]
      _ ≤ M * (M * (Z + 1)) + M * (M * (Z + 1)) :=
          add_le_add (mul_le_mul hα (lv k) (abs_nonneg _) M0)
            (mul_le_mul hβ (lv l) (abs_nonneg _) M0)
      _ = 2 * (M : ℝ) ^ 2 * (Z + 1) := by ring
  constructor
  · calc |u 0| ≤ |horDet A i j| * |u 0| := le_mul_of_one_le_left (abs_nonneg _) hd1
      _ = |horDet A i j * u 0| := (abs_mul _ _).symm
      _ ≤ 2 * (M : ℝ) ^ 2 * (Z + 1) := by rw [x0]; exact key _ _ j i (hA i 1) (hA j 1)
  · calc |u 1| ≤ |horDet A i j| * |u 1| := le_mul_of_one_le_left (abs_nonneg _) hd1
      _ = |horDet A i j * u 1| := (abs_mul _ _).symm
      _ ≤ 2 * (M : ℝ) ^ 2 * (Z + 1) := by rw [x1]; exact key _ _ i j (hA j 0) (hA i 0)

/-- **The general position of the box.** The two assumptions of `exists_tower` hold if the base
of the box is large. -/
theorem box_general_position [Finite ι] {A : ι → Fin 4 → ℤ} {M : ℕ}
    (hA : ∀ i k, |(A i k : ℝ)| ≤ M)
    (gp1 : ∀ u w, IsVx (lin A) (con A) u → IsVx (lin A) (con A) w → u 2 = w 2 → u = w)
    (gp2 : ∀ i j, ((A i 1 : ℝ) * A j 2 - A i 2 * A j 1 ≠ 0 ∨
      (A i 2 : ℝ) * A j 0 - A i 0 * A j 2 ≠ 0) → horDet A i j ≠ 0)
    (dg : ∃ i, A i = ![1, -1, 0, 0]) (dg' : ∃ i, A i = ![1, 1, 0, 0]) {r Z : ℕ}
    (hr : 2 * M ^ 2 * (Z + 1) + 1 ≤ r) :
    (∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
      IsVx (lin (Sum.elim A (boxPl r Z))) (con (Sum.elim A (boxPl r Z))) u → |u 2| < Z →
      |u 0| ≤ r - 1 ∧ |u 1| ≤ r - 1) ∧
    ∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, ∀ u' ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
      IsVx (lin (Sum.elim A (boxPl r Z))) (con (Sum.elim A (boxPl r Z))) u →
      IsVx (lin (Sum.elim A (boxPl r Z))) (con (Sum.elim A (boxPl r Z))) u' → |u 2| < Z →
      u 2 = u' 2 → u = u' := by
  have hr' : 2 * (M : ℝ) ^ 2 * (Z + 1) ≤ r - 1 := by
    have : ((2 * M ^ 2 * (Z + 1) + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hr
    push_cast at this
    linarith
  have lat : ∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
      IsVx (lin (Sum.elim A (boxPl r Z))) (con (Sum.elim A (boxPl r Z))) u → |u 2| < Z →
      (|u 0| ≤ r - 1 ∧ |u 1| ≤ r - 1) ∧ IsVx (lin A) (con A) u := fun u hu vu hz => by
    obtain ⟨b0, b1⟩ := box_lateral hA gp2 dg dg' hu vu hz
    exact ⟨⟨b0.trans hr', b1.trans hr'⟩, vu.of_sum fun p =>
      boxPl_ne r Z (by linarith) (by linarith) hz p⟩
  exact ⟨fun u hu vu hz => (lat u hu vu hz).1, fun u hu u' hu' vu vu' hz e =>
    gp1 u u' (lat u hu vu hz).2 (lat u' hu' vu' (by rw [← e]; exact hz)).2 e⟩

/-- **Steps 3 and 4 of Section 4 of [Alex], for a family of planes in general position.** The
box is added to the family, and its base is large. -/
theorem exists_tower_remove_gp {ι : Type} [Fintype ι] {A : ι → Fin 4 → ℤ} {M : ℕ} (hM : 1 ≤ M)
    (hA : ∀ i k, |(A i k : ℝ)| ≤ M)
    (gp1 : ∀ u w, IsVx (lin A) (con A) u → IsVx (lin A) (con A) w → u 2 = w 2 → u = w)
    (gp2 : ∀ i j, ((A i 1 : ℝ) * A j 2 - A i 2 * A j 1 ≠ 0 ∨
      (A i 2 : ℝ) * A j 0 - A i 0 * A j 2 ≠ 0) → horDet A i j ≠ 0)
    (dg : ∃ i, A i = ![1, -1, 0, 0]) (dg' : ∃ i, A i = ![1, 1, 0, 0]) {r Z : ℕ}
    (hr : 2 * M ^ 2 * (Z + 1) + 1 ≤ r)
    {P T₀ : SimplicialComplex ℝ (Sp 3)} (hT₀ : T₀.faces.Finite) (sph : IsSphCx T₀ P)
    (hP : P.space ⊆ interior (wall (closedBall (0 : Sp 2) r) (-Z) Z))
    (cP : ∀ s ∈ P.faces, ∀ x ∈ convexHull ℝ (s : Set (Sp 3)), ∀ y, Fc (lin A) (con A) y x →
      y ∈ convexHull ℝ (s : Set (Sp 3)))
    {Q : ℝ}
    (hQ : towQ (winG r (Fintype.card ι + 6)) (coordW 2) (winN (Fintype.card ι + 6))
      ((Fintype.card ι + 6) ^ 3) ≤ Q)
    (hQn : 8 * (P.faces.ncard : ℝ) + 6 * (((Fintype.card ι + 6 : ℕ) : ℝ) ^ 3 + 2) ≤ Q)
    (hQR : (winR r (Fintype.card ι + 6) : ℝ) ≤ Q) :
    TowerRemoved P r (Fintype.card ι + 6) r Z Q := by
  have e : Fintype.card (ι ⊕ Fin 6) = Fintype.card ι + 6 := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have M2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  have M2' : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ hM
  have h1 : M ^ 2 * (Z + 1) ≤ 2 * M ^ 2 * (Z + 1) := by nlinarith
  have h2 : M ≤ M ^ 2 * (Z + 1) := M2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h3 : Z + 1 ≤ M ^ 2 * (Z + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have Mr : M ≤ r := by omega
  have Zr : Z ≤ r := by omega
  have r1 : 1 ≤ r := by omega
  have hB : ∀ i k, |((Sum.elim A (boxPl r Z)) i k : ℝ)| ≤ r := fun i k => by
    rcases i with i | p
    · exact (hA i k).trans (by exact_mod_cast Mr)
    · exact boxPl_le r Z (by exact_mod_cast r1) le_rfl (by exact_mod_cast Zr) p k
  obtain ⟨hW, hH⟩ := box_general_position hA gp1 gp2 dg dg' hr
  have := exists_tower_remove (A := Sum.elim A (boxPl r Z)) r1 hB le_rfl Zr (box_closed A r Z)
    hW hH hT₀ sph hP (fun s hs x hx y hy => cP s hs x hx y (fc_of_sum hy)) (Q := Q)
    (by rw [e]; exact hQ) (by rw [e]; exact hQn) (by rw [e]; exact hQR)
  rwa [e] at this

end DetCofPos.Alexander
