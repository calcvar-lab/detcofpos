import DetCofPos.Alexander.ArrangeVx
import DetCofPos.Alexander.Prism

/-!
# Choice of the square of a window

Step 3 of Section 4 of [Alex]: the choice of the rectangle `d`. Let `v` be the only vertex of
height `h` of an arrangement of planes in a compact union of closed cells `X`. Four vertical planes
are added, over the sides of a square. For all positions of the sides, except finitely many, the
point `v` is still the only vertex of height `h` in `X`. The excluded positions are given by
explicit equations.

In [Alex], the abscissae of two sides avoid the abscissae of the vertices of the section of
height `h`, and the ordinates of the other sides avoid the ordinates of these vertices and of the
points where the first two lines meet the edges of the section. Here the section is not used: the
conditions are written with the coefficients of the planes.

* `exists_avoid`: among `J + 1` equally spaced numbers, one avoids finitely many values, together
  with its two translates.
* `horDet`, `levVal`: the horizontal determinant of two planes, and the value of a plane on the
  vertical axis.
* `vx_unique_height`: the statement above.
* `exists_square_grid`: a square that satisfies the conditions of `vx_unique_height`, in a grid.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- Among `J + 1` equally spaced numbers, one avoids finitely many values, together with its two
translates by `ρ` and `-ρ`. -/
theorem exists_avoid {Λ : Type*} [Fintype Λ] (α β : Λ → ℝ) (x₀ : ℝ) {η : ℝ} (hη : η ≠ 0) (ρ : ℝ)
    {J : ℕ} (hJ : 2 * Fintype.card Λ ≤ J) :
    ∃ j ≤ J, ∀ l, α l ≠ 0 → ∀ ε : Bool, α l * (x₀ + j * η + sg ε * ρ) ≠ β l := by
  classical
  by_contra hne
  have hall : ∀ j : Fin (J + 1), ∃ c : Λ × Bool, α c.1 ≠ 0 ∧
      α c.1 * (x₀ + (j : ℕ) * η + sg c.2 * ρ) = β c.1 := fun j => by
    by_contra hj
    exact hne ⟨j, Nat.lt_succ_iff.1 j.2, fun l hl ε e => hj ⟨(l, ε), hl, e⟩⟩
  choose f hf using hall
  have inj : Function.Injective f := fun j j' e => by
    have h1 := (hf j).2
    have h2 := (hf j').2
    rw [e] at h1
    have h3 : α (f j').1 * ((((j : ℕ) : ℝ) - (j' : ℕ)) * η) = 0 := by
      linear_combination h1 - h2
    rcases mul_eq_zero.1 h3 with k | k
    · exact absurd k (hf j').1
    · rcases mul_eq_zero.1 k with k' | k'
      · have : ((j : ℕ) : ℝ) = (j' : ℕ) := by linarith
        exact Fin.ext (by exact_mod_cast this)
      · exact absurd k' hη
  have := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
  omega

variable {ι : Type*}

/-- The horizontal determinant of two planes. It is zero if and only if the two planes are
parallel or meet in a horizontal line. -/
def horDet (A : ι → Fin 4 → ℤ) (i j : ι) : ℝ := A i 0 * A j 1 - A i 1 * A j 0

/-- The value of the function of a plane on the vertical axis, at the height `h`. -/
def levVal (A : ι → Fin 4 → ℤ) (h : ℝ) (i : ι) : ℝ := A i 2 * h + A i 3

/-- **Choice of the square.** The planes `Dm` are the four vertical planes `x j = s (j, ε)`. If
`s` avoids finitely many values, then the only vertex of height `h` of the new arrangement in `X`
is the vertex `v` of the first arrangement. -/
theorem vx_unique_height [Finite ι] {A : ι → Fin 4 → ℤ} {Dm : Fin 2 × Bool → Fin 4 → ℤ}
    {κ s : Fin 2 × Bool → ℝ} (hκ : ∀ p, κ p ≠ 0)
    (hD : ∀ p x, ff (lin Dm) (con Dm) p x = κ p * (x p.1.castSucc - s p))
    {X : Set (Sp 3)} (kX : IsCompact X) (hX : ∀ x ∈ X, ∀ y, Fc (lin A) (con A) y x → y ∈ X)
    {v : Sp 3} {h : ℝ} (uniq : ∀ u ∈ X, IsVx (lin A) (con A) u → u 2 = h → u = v)
    (f0 : ∀ i j ε, horDet A i j ≠ 0 →
      horDet A i j * s (0, ε) ≠ A i 1 * levVal A h j - A j 1 * levVal A h i)
    (f0' : ∀ i ε, (A i 0 : ℝ) ≠ 0 → A i 0 * s (0, ε) ≠ -levVal A h i)
    (f1 : ∀ i j ε, horDet A i j ≠ 0 →
      horDet A i j * s (1, ε) ≠ A j 0 * levVal A h i - A i 0 * levVal A h j)
    (f1' : ∀ i ε ε', (A i 1 : ℝ) ≠ 0 →
      A i 1 * s (1, ε') ≠ -(A i 0 * s (0, ε) + levVal A h i))
    {w : Sp 3} (hw : w ∈ X) (vw : IsVx (lin (Sum.elim A Dm)) (con (Sum.elim A Dm)) w)
    (hh : w 2 = h) : w = v := by
  classical
  have key : IsVx (lin A) (con A) w → w = v := fun k => uniq w hw k hh
  have flat : (∀ y, Fc (lin A) (con A) y w → y 2 = w 2) → w = v := fun fl =>
    key (isVx_of_flat kX hX (φ := fun x => x 2) hw fl fun u hu u' hu' k k' e e' => by
      rw [uniq u hu k (e.trans hh), uniq u' hu' k' (e'.trans hh)])
  have lD : ∀ p (d : Sp 3), lin Dm p d = κ p * d p.1.castSucc := fun p d => by
    have e : lin Dm p d = ff (lin Dm) (con Dm) p d - ff (lin Dm) (con Dm) p 0 := by
      simp [ff]
    rw [e, hD, hD]
    simp only [Pi.zero_apply]
    ring
  -- a non vertical plane through `w`
  obtain ⟨i, i0, ic⟩ : ∃ i, ff (lin A) (con A) i w = 0 ∧ (A i 2 : ℝ) ≠ 0 := by
    by_contra hne
    have hne' : ∀ i, ff (lin A) (con A) i w = 0 → (A i 2 : ℝ) = 0 := fun i hi =>
      by_contra fun k => hne ⟨i, hi, k⟩
    have d0 := vw.ker (d := ![0, 0, 1]) fun i hi => by
      rcases i with i | p
      · change lin A i _ = 0
        rw [lin_int, hne' i hi]
        simp
      · change lin Dm p _ = 0
        rw [lD]
        obtain ⟨j, ε⟩ := p
        by_cases hj : j = 0
        · subst hj; simp
        · obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
          simp
    have := congrFun d0 2
    simp at this
  have i0' := i0
  rw [ff_int, hh] at i0'
  by_cases hpar : ∃ j, ff (lin A) (con A) j w = 0 ∧
      ((A i 1 : ℝ) * A j 2 - A i 2 * A j 1 ≠ 0 ∨ (A i 2 : ℝ) * A j 0 - A i 0 * A j 2 ≠ 0 ∨
        horDet A i j ≠ 0)
  · obtain ⟨j, j0, hc⟩ := hpar
    have j0' := j0
    rw [ff_int, hh] at j0'
    by_cases hd : horDet A i j = 0
    · -- the line of the two planes is horizontal
      refine flat fun y hy => ?_
      have yi := hy.zero i0
      have yj := hy.zero j0
      have wi := i0
      have wj := j0
      rw [ff_int] at yi yj wi wj
      have Ei : (A i 0 : ℝ) * (y 0 - w 0) + A i 1 * (y 1 - w 1) + A i 2 * (y 2 - w 2) = 0 := by
        linear_combination yi - wi
      have Ej : (A j 0 : ℝ) * (y 0 - w 0) + A j 1 * (y 1 - w 1) + A j 2 * (y 2 - w 2) = 0 := by
        linear_combination yj - wj
      have k1 : ((A i 1 : ℝ) * A j 2 - A i 2 * A j 1) * (y 2 - w 2) =
          horDet A i j * (y 0 - w 0) := by
        unfold horDet
        linear_combination (-(A j 1 : ℝ)) * Ei + (A i 1 : ℝ) * Ej
      have k2 : ((A i 2 : ℝ) * A j 0 - A i 0 * A j 2) * (y 2 - w 2) =
          horDet A i j * (y 1 - w 1) := by
        unfold horDet
        linear_combination (A j 0 : ℝ) * Ei - (A i 0 : ℝ) * Ej
      rw [hd, zero_mul] at k1 k2
      rcases hc with c | c | c
      · rcases mul_eq_zero.1 k1 with k | k
        · exact absurd k c
        · linarith
      · rcases mul_eq_zero.1 k2 with k | k
        · exact absurd k c
        · linarith
      · exact absurd hd c
    · -- the point of the line of the two planes at the height `h`
      have x0 : horDet A i j * w 0 = A i 1 * levVal A h j - A j 1 * levVal A h i := by
        unfold horDet levVal
        linear_combination (A j 1 : ℝ) * i0' - (A i 1 : ℝ) * j0'
      have x1 : horDet A i j * w 1 = A j 0 * levVal A h i - A i 0 * levVal A h j := by
        unfold horDet levVal
        linear_combination (A i 0 : ℝ) * j0' - (A j 0 : ℝ) * i0'
      by_cases hp : ∃ p, ff (lin Dm) (con Dm) p w = 0
      · obtain ⟨⟨jj, ε⟩, hp⟩ := hp
        rw [hD] at hp
        have hs : w jj.castSucc = s (jj, ε) := by
          rcases mul_eq_zero.1 hp with k | k
          · exact absurd k (hκ _)
          · exact sub_eq_zero.1 k
        by_cases hj : jj = 0
        · subst hj
          exact absurd (by rw [← hs]; exact x0) (f0 i j ε hd)
        · obtain rfl : jj = 1 := Fin.eq_one_of_ne_zero jj hj
          exact absurd (by rw [← hs]; exact x1) (f1 i j ε hd)
      · exact key (vw.of_sum fun p k => hp ⟨p, k⟩)
  · have hpar' : ∀ j, ff (lin A) (con A) j w = 0 →
        (A i 1 : ℝ) * A j 2 - A i 2 * A j 1 = 0 ∧ (A i 2 : ℝ) * A j 0 - A i 0 * A j 2 = 0 :=
      fun j hj => ⟨by_contra fun k => hpar ⟨j, hj, Or.inl k⟩,
        by_contra fun k => hpar ⟨j, hj, Or.inr (Or.inl k)⟩⟩
    by_cases hh0 : (A i 0 : ℝ) = 0 ∧ (A i 1 : ℝ) = 0
    · -- the plane is horizontal
      refine flat fun y hy => ?_
      have yi := hy.zero i0
      have wi := i0
      rw [ff_int, hh0.1, hh0.2] at yi wi
      have e : (A i 2 : ℝ) * (y 2 - w 2) = 0 := by linear_combination yi - wi
      rcases mul_eq_zero.1 e with k | k
      · exact absurd k ic
      · linarith
    · -- two sides of the square meet the plane at `w`
      obtain ⟨ε, hε⟩ : ∃ ε, ff (lin Dm) (con Dm) (0, ε) w = 0 := by
        by_contra hne
        have d0 := vw.ker (d := ![(A i 2 : ℝ), 0, -(A i 0 : ℝ)]) fun l hl => by
          rcases l with j | p
          · change lin A j _ = 0
            rw [lin_int]
            change (A j 0 : ℝ) * (A i 2 : ℝ) + (A j 1 : ℝ) * 0 + (A j 2 : ℝ) * (-(A i 0 : ℝ)) = 0
            linear_combination (hpar' j hl).2
          · change lin Dm p _ = 0
            rw [lD]
            obtain ⟨jj, ε⟩ := p
            by_cases hj : jj = 0
            · subst hj; exact absurd ⟨ε, hl⟩ hne
            · obtain rfl : jj = 1 := Fin.eq_one_of_ne_zero jj hj
              simp
        exact ic (congrFun d0 0)
      obtain ⟨ε', hε'⟩ : ∃ ε, ff (lin Dm) (con Dm) (1, ε) w = 0 := by
        by_contra hne
        have d0 := vw.ker (d := ![0, (A i 2 : ℝ), -(A i 1 : ℝ)]) fun l hl => by
          rcases l with j | p
          · change lin A j _ = 0
            rw [lin_int]
            change (A j 0 : ℝ) * 0 + (A j 1 : ℝ) * (A i 2 : ℝ) + (A j 2 : ℝ) * (-(A i 1 : ℝ)) = 0
            linear_combination -(hpar' j hl).1
          · change lin Dm p _ = 0
            rw [lD]
            obtain ⟨jj, ε⟩ := p
            by_cases hj : jj = 0
            · subst hj; simp
            · obtain rfl : jj = 1 := Fin.eq_one_of_ne_zero jj hj
              exact absurd ⟨ε, hl⟩ hne
        exact ic (congrFun d0 1)
      rw [hD] at hε hε'
      have s0 : w 0 = s (0, ε) := by
        rcases mul_eq_zero.1 hε with k | k
        · exact absurd k (hκ _)
        · exact sub_eq_zero.1 k
      have s1 : w 1 = s (1, ε') := by
        rcases mul_eq_zero.1 hε' with k | k
        · exact absurd k (hκ _)
        · exact sub_eq_zero.1 k
      by_cases hb : (A i 1 : ℝ) = 0
      · have ha : (A i 0 : ℝ) ≠ 0 := fun k => hh0 ⟨k, hb⟩
        refine absurd ?_ (f0' i ε ha)
        rw [← s0]
        unfold levVal
        rw [hb] at i0'
        linarith
      · refine absurd ?_ (f1' i ε ε' hb)
        rw [← s0, ← s1]
        unfold levVal
        linarith

/-- **A square in a grid.** The conditions of `vx_unique_height` hold for a square of half-side
`ρ` whose centre is in a grid of step `η`. -/
theorem exists_square_grid [Fintype ι] (A : ι → Fin 4 → ℤ) (h x₀ y₀ : ℝ) {η : ℝ} (hη : η ≠ 0)
    (ρ : ℝ) {J : ℕ} (hJ : 2 * (Fintype.card ι ^ 2 + 2 * Fintype.card ι) ≤ J) :
    ∃ j₀ ≤ J, ∃ j₁ ≤ J,
      (∀ i j ε, horDet A i j ≠ 0 → horDet A i j * (x₀ + j₀ * η + sg ε * ρ) ≠
        A i 1 * levVal A h j - A j 1 * levVal A h i) ∧
      (∀ i ε, (A i 0 : ℝ) ≠ 0 → A i 0 * (x₀ + j₀ * η + sg ε * ρ) ≠ -levVal A h i) ∧
      (∀ i j ε, horDet A i j ≠ 0 → horDet A i j * (y₀ + j₁ * η + sg ε * ρ) ≠
        A j 0 * levVal A h i - A i 0 * levVal A h j) ∧
      ∀ i ε ε', (A i 1 : ℝ) ≠ 0 → A i 1 * (y₀ + j₁ * η + sg ε' * ρ) ≠
        -(A i 0 * (x₀ + j₀ * η + sg ε * ρ) + levVal A h i) := by
  classical
  have c0 : 2 * Fintype.card ((ι × ι) ⊕ ι) ≤ J := by
    rw [Fintype.card_sum, Fintype.card_prod, ← pow_two]
    omega
  have c1 : 2 * Fintype.card ((ι × ι) ⊕ (ι × Bool)) ≤ J := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ← pow_two]
    omega
  obtain ⟨j₀, h0, H0⟩ := exists_avoid (Λ := (ι × ι) ⊕ ι)
    (Sum.elim (fun p => horDet A p.1 p.2) (fun i => (A i 0 : ℝ)))
    (Sum.elim (fun p => A p.1 1 * levVal A h p.2 - A p.2 1 * levVal A h p.1)
      (fun i => -levVal A h i)) x₀ hη ρ c0
  obtain ⟨j₁, h1, H1⟩ := exists_avoid (Λ := (ι × ι) ⊕ (ι × Bool))
    (Sum.elim (fun p => horDet A p.1 p.2) (fun p => (A p.1 1 : ℝ)))
    (Sum.elim (fun p => A p.2 0 * levVal A h p.1 - A p.1 0 * levVal A h p.2)
      (fun p => -(A p.1 0 * (x₀ + j₀ * η + sg p.2 * ρ) + levVal A h p.1))) y₀ hη ρ c1
  exact ⟨j₀, h0, j₁, h1, fun i j ε k => H0 (Sum.inl (i, j)) k ε,
    fun i ε k => H0 (Sum.inr i) k ε, fun i j ε k => H1 (Sum.inl (i, j)) k ε,
    fun i ε ε' k => H1 (Sum.inr (i, ε)) k ε'⟩

end DetCofPos.Alexander
