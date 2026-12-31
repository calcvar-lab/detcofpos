import DetCofPos.Alexander.SquareChoice

/-!
# The cells at the sides of the square

Step 5 of Section 4 of [Alex] needs that the sphere is transverse to the square of a window, at
the lower and upper heights of the window. Here are the two statements on the arrangement that
give this. Let `A` be a family of planes with integral coefficients, and let four vertical planes
over the sides of a square be added. Let `z` be a height such that the arrangement has no vertex
at the height `z`, and let the square be chosen as in `exists_square_grid`, for a height `h`.

* At a point `x` of a side plane, at the height `z`, two planes of `A` through `x` are parallel
  (`side_parallel`). Hence the closed cell of `x` contains two independent directions
  (`exists_two_dirs`), and `x` is on no edge of a complex whose simplices are unions of closed
  cells.
* At a point `x` of two side planes, at the height `z`, no plane of `A` contains `x`
  (`corner_free`), and the closed cell of `x` is a neighbourhood of `x` (`corner_open`).
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {ι : Type*} {A : ι → Fin 4 → ℤ}

/-- Near `x`, the functions that do not vanish at `x` keep their sign. -/
theorem exists_sign_ball [Finite ι] (A : ι → Fin 4 → ℤ) (x : Sp 3) :
    ∃ ρ > 0, ∀ y, dist y x < ρ → ∀ i, ff (lin A) (con A) i x ≠ 0 →
      0 < ff (lin A) (con A) i y * ff (lin A) (con A) i x := by
  have o : IsOpen (⋂ i, {y : Sp 3 | ff (lin A) (con A) i x ≠ 0 →
      0 < ff (lin A) (con A) i y * ff (lin A) (con A) i x}) := by
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases h : ff (lin A) (con A) i x = 0
    · have e : {y : Sp 3 | ff (lin A) (con A) i x ≠ 0 →
          0 < ff (lin A) (con A) i y * ff (lin A) (con A) i x} = univ :=
        eq_univ_of_forall fun y hy => absurd h hy
      rw [e]
      exact isOpen_univ
    · have c : Continuous fun y : Sp 3 => ff (lin A) (con A) i y * ff (lin A) (con A) i x :=
        (((lin A i).continuous.add continuous_const).mul continuous_const)
      have e : {y : Sp 3 | ff (lin A) (con A) i x ≠ 0 →
          0 < ff (lin A) (con A) i y * ff (lin A) (con A) i x} =
          {y : Sp 3 | 0 < ff (lin A) (con A) i y * ff (lin A) (con A) i x} :=
        Set.ext fun y => ⟨fun hy => hy h, fun hy _ => hy⟩
      rw [e]
      exact isOpen_lt continuous_const c
  have hx : x ∈ ⋂ i, {y : Sp 3 | ff (lin A) (con A) i x ≠ 0 →
      0 < ff (lin A) (con A) i y * ff (lin A) (con A) i x} :=
    mem_iInter.2 fun i h => mul_self_pos.2 h
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 o x hx
  exact ⟨ρ, ρ0, fun y hy i => mem_iInter.1 (hρ (mem_ball.2 hy)) i⟩

/-- A small vector in the kernels of the planes through `x` stays in the closed cell of `x`. -/
theorem exists_dir [Finite ι] (A : ι → Fin 4 → ℤ) (x c : Sp 3)
    (hc : ∀ j, ff (lin A) (con A) j x = 0 →
      (A j 0 : ℝ) * c 0 + A j 1 * c 1 + A j 2 * c 2 = 0) :
    ∃ t : ℝ, 0 < t ∧ Fc (lin A) (con A) (x + t • c) x := by
  obtain ⟨ρ, ρ0, hρ⟩ := exists_sign_ball A x
  have n0 : 0 ≤ ‖c‖ := norm_nonneg c
  refine ⟨ρ / (2 * (‖c‖ + 1)), by positivity, fun j => ?_⟩
  by_cases h : ff (lin A) (con A) j x = 0
  · left
    have h' := hc j h
    rw [ff_int] at h ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination h + ρ / (2 * (‖c‖ + 1)) * h'
  · right
    refine hρ _ ?_ j h
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

/-- **Two independent directions in a closed cell.** If two planes through `x` are always
parallel, the closed cell of `x` contains two points `x + d` and `x + d'` with `d` and `d'`
independent. -/
theorem exists_two_dirs [Finite ι] (A : ι → Fin 4 → ℤ) (x : Sp 3)
    (par : ∀ i j, ff (lin A) (con A) i x = 0 → ff (lin A) (con A) j x = 0 →
      (A i 1 : ℝ) * A j 2 - A i 2 * A j 1 = 0 ∧ (A i 2 : ℝ) * A j 0 - A i 0 * A j 2 = 0 ∧
        horDet A i j = 0) :
    ∃ d d' : Sp 3, Fc (lin A) (con A) (x + d) x ∧ Fc (lin A) (con A) (x + d') x ∧
      (d 1 * d' 2 - d 2 * d' 1 ≠ 0 ∨ d 2 * d' 0 - d 0 * d' 2 ≠ 0 ∨
        d 0 * d' 1 - d 1 * d' 0 ≠ 0) := by
  -- two directions give the statement
  have two : ∀ c c' : Sp 3,
      (∀ j, ff (lin A) (con A) j x = 0 → (A j 0 : ℝ) * c 0 + A j 1 * c 1 + A j 2 * c 2 = 0) →
      (∀ j, ff (lin A) (con A) j x = 0 → (A j 0 : ℝ) * c' 0 + A j 1 * c' 1 + A j 2 * c' 2 = 0) →
      (c 1 * c' 2 - c 2 * c' 1 ≠ 0 ∨ c 2 * c' 0 - c 0 * c' 2 ≠ 0 ∨
        c 0 * c' 1 - c 1 * c' 0 ≠ 0) →
      ∃ d d' : Sp 3, Fc (lin A) (con A) (x + d) x ∧ Fc (lin A) (con A) (x + d') x ∧
        (d 1 * d' 2 - d 2 * d' 1 ≠ 0 ∨ d 2 * d' 0 - d 0 * d' 2 ≠ 0 ∨
          d 0 * d' 1 - d 1 * d' 0 ≠ 0) := by
    intro c c' hc hc' ne
    obtain ⟨t, t0, ht⟩ := exists_dir A x c hc
    obtain ⟨t', t0', ht'⟩ := exists_dir A x c' hc'
    refine ⟨t • c, t' • c', ht, ht', ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have tt : t * t' ≠ 0 := (mul_pos t0 t0').ne'
    rcases ne with k | k | k
    · left
      have e : t * c 1 * (t' * c' 2) - t * c 2 * (t' * c' 1) =
          t * t' * (c 1 * c' 2 - c 2 * c' 1) := by ring
      rw [e]
      exact mul_ne_zero tt k
    · right; left
      have e : t * c 2 * (t' * c' 0) - t * c 0 * (t' * c' 2) =
          t * t' * (c 2 * c' 0 - c 0 * c' 2) := by ring
      rw [e]
      exact mul_ne_zero tt k
    · right; right
      have e : t * c 0 * (t' * c' 1) - t * c 1 * (t' * c' 0) =
          t * t' * (c 0 * c' 1 - c 1 * c' 0) := by ring
      rw [e]
      exact mul_ne_zero tt k
  by_cases hn : ∃ i, ff (lin A) (con A) i x = 0 ∧
      ((A i 0 : ℝ) ≠ 0 ∨ (A i 1 : ℝ) ≠ 0 ∨ (A i 2 : ℝ) ≠ 0)
  · obtain ⟨i, i0, ni⟩ := hn
    -- three vectors of the plane `i`
    have k1 : ∀ j, ff (lin A) (con A) j x = 0 →
        (A j 0 : ℝ) * (A i 1 : ℝ) + A j 1 * (-(A i 0 : ℝ)) + A j 2 * 0 = 0 := fun j hj => by
      have h := (par j i hj i0).2.2
      unfold horDet at h
      linear_combination h
    have k2 : ∀ j, ff (lin A) (con A) j x = 0 →
        (A j 0 : ℝ) * (A i 2 : ℝ) + A j 1 * 0 + A j 2 * (-(A i 0 : ℝ)) = 0 := fun j hj => by
      linear_combination -(par j i hj i0).2.1
    have k3 : ∀ j, ff (lin A) (con A) j x = 0 →
        (A j 0 : ℝ) * 0 + A j 1 * (A i 2 : ℝ) + A j 2 * (-(A i 1 : ℝ)) = 0 := fun j hj => by
      linear_combination (par j i hj i0).1
    rcases ni with n0 | n1 | n2
    · refine two ![(A i 1 : ℝ), -(A i 0 : ℝ), 0] ![(A i 2 : ℝ), 0, -(A i 0 : ℝ)] k1 k2 (Or.inl ?_)
      change -(A i 0 : ℝ) * -(A i 0 : ℝ) - 0 * 0 ≠ 0
      have := mul_self_pos.2 n0
      linarith
    · refine two ![(A i 1 : ℝ), -(A i 0 : ℝ), 0] ![0, (A i 2 : ℝ), -(A i 1 : ℝ)] k1 k3
        (Or.inr (Or.inl ?_))
      change 0 * 0 - (A i 1 : ℝ) * -(A i 1 : ℝ) ≠ 0
      have := mul_self_pos.2 n1
      linarith
    · refine two ![(A i 2 : ℝ), 0, -(A i 0 : ℝ)] ![0, (A i 2 : ℝ), -(A i 1 : ℝ)] k2 k3
        (Or.inr (Or.inr ?_))
      change (A i 2 : ℝ) * (A i 2 : ℝ) - 0 * 0 ≠ 0
      have := mul_self_pos.2 n2
      linarith
  · have z : ∀ j, ff (lin A) (con A) j x = 0 →
        (A j 0 : ℝ) = 0 ∧ (A j 1 : ℝ) = 0 ∧ (A j 2 : ℝ) = 0 := fun j hj =>
      ⟨by_contra fun k => hn ⟨j, hj, Or.inl k⟩, by_contra fun k => hn ⟨j, hj, Or.inr (Or.inl k)⟩,
        by_contra fun k => hn ⟨j, hj, Or.inr (Or.inr k)⟩⟩
    refine two ![1, 0, 0] ![0, 1, 0] (fun j hj => ?_) (fun j hj => ?_) (Or.inr (Or.inr ?_))
    · rw [(z j hj).1, (z j hj).2.1, (z j hj).2.2]; simp
    · rw [(z j hj).1, (z j hj).2.1, (z j hj).2.2]; simp
    · change (1 : ℝ) * 1 - 0 * 0 ≠ 0
      norm_num

variable {X : Set (Sp 3)} {Dm : Fin 2 × Bool → Fin 4 → ℤ} {κ s : Fin 2 × Bool → ℝ} {z h : ℝ}

/-- **Two planes through a point of a side plane are parallel**, at a height `z` without
vertex. -/
theorem side_parallel [Finite ι] (hκ : ∀ p, κ p ≠ 0)
    (hD : ∀ p x, ff (lin Dm) (con Dm) p x = κ p * (x p.1.castSucc - s p))
    (kX : IsCompact X) (hX : ∀ x ∈ X, ∀ y, Fc (lin A) (con A) y x → y ∈ X)
    (noV : ∀ u ∈ X, IsVx (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) u → u 2 ≠ z)
    (f0 : ∀ i j ε, horDet A i j ≠ 0 →
      horDet A i j * s (0, ε) ≠ A i 1 * levVal A h j - A j 1 * levVal A h i)
    (f1 : ∀ i j ε, horDet A i j ≠ 0 →
      horDet A i j * s (1, ε) ≠ A j 0 * levVal A h i - A i 0 * levVal A h j)
    {x : Sp 3} (hx : x ∈ X) (xz : x 2 = z) {p₀ : Fin 2 × Bool}
    (xp : x p₀.1.castSucc = s p₀) (i j : ι) (hi : ff (lin A) (con A) i x = 0)
    (hj : ff (lin A) (con A) j x = 0) :
    (A i 1 : ℝ) * A j 2 - A i 2 * A j 1 = 0 ∧ (A i 2 : ℝ) * A j 0 - A i 0 * A j 2 = 0 ∧
      horDet A i j = 0 := by
  have hX' : ∀ x ∈ X, ∀ y, Fc (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) y x → y ∈ X :=
    fun x hx y hy => hX x hx y (fc_of_sum hy)
  have hi' := hi
  have hj' := hj
  rw [ff_int] at hi' hj'
  -- a point of the closed cell of `x`
  have cell : ∀ y, Fc (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) y x →
      (A i 0 : ℝ) * (y 0 - x 0) + A i 1 * (y 1 - x 1) + A i 2 * (y 2 - x 2) = 0 ∧
      (A j 0 : ℝ) * (y 0 - x 0) + A j 1 * (y 1 - x 1) + A j 2 * (y 2 - x 2) = 0 ∧
      y p₀.1.castSucc = x p₀.1.castSucc := by
    intro y hy
    have yi : ff (lin A) (con A) i y = 0 := Fc.zero (i := Sum.inl i) hy hi
    have yj : ff (lin A) (con A) j y = 0 := Fc.zero (i := Sum.inl j) hy hj
    have yp : ff (lin Dm) (con Dm) p₀ y = 0 := Fc.zero (i := Sum.inr p₀) hy (by
      change ff (lin Dm) (con Dm) p₀ x = 0
      rw [hD, xp, sub_self, mul_zero])
    rw [ff_int] at yi yj
    rw [hD] at yp
    refine ⟨by linear_combination yi - hi', by linear_combination yj - hj', ?_⟩
    have := (mul_eq_zero.1 yp).resolve_left (hκ p₀)
    rw [xp]
    linarith
  have nv : ¬ IsVx (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) x := fun vx => noV x hx vx xz
  have flat : (∀ y, Fc (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) y x → y 2 = x 2) → False :=
    fun fl => by
    obtain ⟨u, vu, hu⟩ := exists_vx kX hX' _ x hx rfl
    exact noV u (hX' x hx u hu) vu ((fl u hu).trans xz)
  by_cases hk : p₀.1 = 0
  · have y0 : ∀ y, Fc (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) y x → y 0 = x 0 :=
      fun y hy => by
      have := (cell y hy).2.2
      rw [hk] at this
      exact this
    have hX0 : (A i 1 : ℝ) * A j 2 - A i 2 * A j 1 = 0 := by
      by_contra k
      refine nv fun y hy => ?_
      obtain ⟨c1, c2, -⟩ := cell y hy
      have e0 := y0 y hy
      rw [e0] at c1 c2
      have e1 : y 1 = x 1 := by
        have t : ((A i 1 : ℝ) * A j 2 - A i 2 * A j 1) * (y 1 - x 1) = 0 := by
          linear_combination (A j 2 : ℝ) * c1 - (A i 2 : ℝ) * c2
        linarith [(mul_eq_zero.1 t).resolve_left k]
      have e2 : y 2 = x 2 := by
        have t : ((A i 1 : ℝ) * A j 2 - A i 2 * A j 1) * (y 2 - x 2) = 0 := by
          linear_combination (A i 1 : ℝ) * c2 - (A j 1 : ℝ) * c1
        linarith [(mul_eq_zero.1 t).resolve_left k]
      funext l
      fin_cases l
      exacts [e0, e1, e2]
    by_cases hD0 : horDet A i j = 0
    · refine ⟨hX0, ?_, hD0⟩
      by_contra k
      refine flat fun y hy => ?_
      obtain ⟨c1, c2, -⟩ := cell y hy
      unfold horDet at hD0
      have t : ((A i 2 : ℝ) * A j 0 - A i 0 * A j 2) * (y 2 - x 2) = 0 := by
        linear_combination (A j 0 : ℝ) * c1 - (A i 0 : ℝ) * c2 + (y 1 - x 1) * hD0
      linarith [(mul_eq_zero.1 t).resolve_left k]
    · exfalso
      refine f0 i j p₀.2 hD0 ?_
      have xs : x 0 = s (0, p₀.2) := by
        have e : p₀ = (0, p₀.2) := Prod.ext hk rfl
        rw [← e, ← xp, hk]
        rfl
      rw [← xs]
      unfold horDet levVal
      linear_combination (A j 1 : ℝ) * hi' - (A i 1 : ℝ) * hj' + (x 2 - h) * hX0
  · have hk1 : p₀.1 = 1 := Fin.eq_one_of_ne_zero p₀.1 hk
    have y1 : ∀ y, Fc (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) y x → y 1 = x 1 :=
      fun y hy => by
      have := (cell y hy).2.2
      rw [hk1] at this
      exact this
    have hY0 : (A i 2 : ℝ) * A j 0 - A i 0 * A j 2 = 0 := by
      by_contra k
      refine nv fun y hy => ?_
      obtain ⟨c1, c2, -⟩ := cell y hy
      have e1 := y1 y hy
      rw [e1] at c1 c2
      have e0 : y 0 = x 0 := by
        have t : ((A i 2 : ℝ) * A j 0 - A i 0 * A j 2) * (y 0 - x 0) = 0 := by
          linear_combination (A i 2 : ℝ) * c2 - (A j 2 : ℝ) * c1
        linarith [(mul_eq_zero.1 t).resolve_left k]
      have e2 : y 2 = x 2 := by
        have t : ((A i 2 : ℝ) * A j 0 - A i 0 * A j 2) * (y 2 - x 2) = 0 := by
          linear_combination (A j 0 : ℝ) * c1 - (A i 0 : ℝ) * c2
        linarith [(mul_eq_zero.1 t).resolve_left k]
      funext l
      fin_cases l
      exacts [e0, e1, e2]
    by_cases hD0 : horDet A i j = 0
    · refine ⟨?_, hY0, hD0⟩
      by_contra k
      refine flat fun y hy => ?_
      obtain ⟨c1, c2, -⟩ := cell y hy
      unfold horDet at hD0
      have t : ((A i 1 : ℝ) * A j 2 - A i 2 * A j 1) * (y 2 - x 2) = 0 := by
        linear_combination (A i 1 : ℝ) * c2 - (A j 1 : ℝ) * c1 + (y 0 - x 0) * hD0
      linarith [(mul_eq_zero.1 t).resolve_left k]
    · exfalso
      refine f1 i j p₀.2 hD0 ?_
      have xs : x 1 = s (1, p₀.2) := by
        have e : p₀ = (1, p₀.2) := Prod.ext hk1 rfl
        rw [← e, ← xp, hk1]
        rfl
      rw [← xs]
      unfold horDet levVal
      linear_combination (A i 0 : ℝ) * hj' - (A j 0 : ℝ) * hi' + (x 2 - h) * hY0

/-- **No plane through a point of two side planes**, at a height `z` without vertex. -/
theorem corner_free [Finite ι] (hκ : ∀ p, κ p ≠ 0)
    (hD : ∀ p x, ff (lin Dm) (con Dm) p x = κ p * (x p.1.castSucc - s p))
    (noV : ∀ u ∈ X, IsVx (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) u → u 2 ≠ z)
    (f0' : ∀ i ε, (A i 0 : ℝ) ≠ 0 → A i 0 * s (0, ε) ≠ -levVal A h i)
    (f1' : ∀ i ε ε', (A i 1 : ℝ) ≠ 0 →
      A i 1 * s (1, ε') ≠ -(A i 0 * s (0, ε) + levVal A h i))
    {x : Sp 3} (hx : x ∈ X) (xz : x 2 = z) {ε ε' : Bool} (x0 : x 0 = s (0, ε))
    (x1 : x 1 = s (1, ε')) (i : ι) (hi : ff (lin A) (con A) i x = 0) :
    (A i 0 : ℝ) = 0 ∧ (A i 1 : ℝ) = 0 ∧ (A i 2 : ℝ) = 0 := by
  have hi' := hi
  rw [ff_int] at hi'
  have a2 : (A i 2 : ℝ) = 0 := by
    by_contra k
    refine noV x hx (fun y hy => ?_) xz
    have yi : ff (lin A) (con A) i y = 0 := Fc.zero (i := Sum.inl i) hy hi
    have yp0 : ff (lin Dm) (con Dm) (0, ε) y = 0 := Fc.zero (i := Sum.inr (0, ε)) hy (by
      change ff (lin Dm) (con Dm) (0, ε) x = 0
      rw [hD]
      change κ (0, ε) * (x 0 - s (0, ε)) = 0
      rw [x0, sub_self, mul_zero])
    have yp1 : ff (lin Dm) (con Dm) (1, ε') y = 0 := Fc.zero (i := Sum.inr (1, ε')) hy (by
      change ff (lin Dm) (con Dm) (1, ε') x = 0
      rw [hD]
      change κ (1, ε') * (x 1 - s (1, ε')) = 0
      rw [x1, sub_self, mul_zero])
    rw [ff_int] at yi
    rw [hD] at yp0 yp1
    have e0 : y 0 = x 0 := by
      have t : y 0 - s (0, ε) = 0 := (mul_eq_zero.1 yp0).resolve_left (hκ _)
      linarith
    have e1 : y 1 = x 1 := by
      have t : y 1 - s (1, ε') = 0 := (mul_eq_zero.1 yp1).resolve_left (hκ _)
      linarith
    have e2 : y 2 = x 2 := by
      have t : (A i 2 : ℝ) * (y 2 - x 2) = 0 := by
        rw [e0, e1] at yi
        linear_combination yi - hi'
      linarith [(mul_eq_zero.1 t).resolve_left k]
    funext l
    fin_cases l
    exacts [e0, e1, e2]
  have lv : levVal A h i = A i 3 := by
    unfold levVal
    rw [a2, zero_mul, zero_add]
  rw [a2] at hi'
  have a1 : (A i 1 : ℝ) = 0 := by
    by_contra k
    refine f1' i ε ε' k ?_
    rw [lv, ← x0, ← x1]
    linear_combination hi'
  rw [a1] at hi'
  have a0 : (A i 0 : ℝ) = 0 := by
    by_contra k
    refine f0' i ε k ?_
    rw [lv, ← x0]
    linear_combination hi'
  exact ⟨a0, a1, a2⟩

/-- **The closed cell of a point of two side planes is a neighbourhood of the point**, at a
height `z` without vertex. -/
theorem corner_open [Finite ι] (hκ : ∀ p, κ p ≠ 0)
    (hD : ∀ p x, ff (lin Dm) (con Dm) p x = κ p * (x p.1.castSucc - s p))
    (noV : ∀ u ∈ X, IsVx (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) u → u 2 ≠ z)
    (f0' : ∀ i ε, (A i 0 : ℝ) ≠ 0 → A i 0 * s (0, ε) ≠ -levVal A h i)
    (f1' : ∀ i ε ε', (A i 1 : ℝ) ≠ 0 →
      A i 1 * s (1, ε') ≠ -(A i 0 * s (0, ε) + levVal A h i))
    {x : Sp 3} (hx : x ∈ X) (xz : x 2 = z) {ε ε' : Bool} (x0 : x 0 = s (0, ε))
    (x1 : x 1 = s (1, ε')) : ∃ ρ > 0, ∀ y, dist y x < ρ → Fc (lin A) (con A) y x := by
  obtain ⟨ρ, ρ0, hρ⟩ := exists_sign_ball A x
  refine ⟨ρ, ρ0, fun y hy i => ?_⟩
  by_cases hi : ff (lin A) (con A) i x = 0
  · left
    obtain ⟨a0, a1, a2⟩ := corner_free hκ hD noV f0' f1' hx xz x0 x1 i hi
    rw [ff_int] at hi ⊢
    rw [a0, a1, a2] at hi ⊢
    linear_combination hi
  · exact Or.inr (hρ y hy i hi)

end DetCofPos.Alexander
