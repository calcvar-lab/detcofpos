import DetCofPos.Alexander.SquareTrans
import DetCofPos.Alexander.Window

/-!
# Construction of a window

Step 3 of Section 4 of [Alex]: the window of a vertex. Let `A` be an arrangement of `m` planes
with integral coefficients at most `M`, and let `X` be the box `[-r, r]² × [-Z, Z]`, a union of
closed cells. Let `v` be a vertex of the arrangement in the interior of `X`, the only one at its
height in `X`. A square `d` is chosen in a grid (`exists_square_grid`), the four vertical planes
over its sides are added, and the new arrangement is triangulated by the principle of integrality
(`exists_arrangement`). The assumptions `IsWin` of the window hold, with explicit constants.

* `winJ`, `winA`, `winE`, `winM`, `winD`, `winG`, `winN`, `winR`: the constants. The half-side of
  the square is `1 / winA M`, the half-height of the window and the margin are `1 / winG M m`.
* `sqPlanes`: the four vertical planes, with integral coefficients.
* `exists_window_at`: the statement above.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

theorem hor_castSucc (x : Sp 3) (i : Fin 2) : hor x i = x i.castSucc := by
  fin_cases i <;> rfl

/-- The number of positions of a side of the square, minus one. -/
def winJ (m : ℕ) : ℕ := 2 * (m ^ 2 + 2 * m)

/-- The inverse of the half-side of the square. -/
def winA (M : ℕ) : ℕ := 40 * M ^ 4

/-- The inverse of the step of the grid. -/
def winE (M m : ℕ) : ℕ := 2 * winA M * (winJ m + 1)

/-- The bound on the coefficients of the planes, with the four planes of the square. -/
def winM (M m : ℕ) : ℕ := 12 * M ^ 3 * winE M m

/-- The bound on the numerators and denominators of the vertices of the window. -/
def winD (M m : ℕ) : ℕ := 6 * winM M m ^ 3

/-- The inverse of the half-height of the window. -/
def winG (M m : ℕ) : ℕ := 4 * (winD M m * (6 * M ^ 3))

/-- The bound on the number of simplices of the window. -/
def winN (m : ℕ) : ℕ := ((m + 4) ^ 3 + 1) ^ 4

/-- The constant of the simplices of the window. -/
def winR (M m : ℕ) : ℕ := 96 * winD M m ^ 5

/-- The four vertical planes `κ * x j = c (j, ε)`, with integral coefficients. -/
def sqPlanes (κ : ℤ) (c : Fin 2 × Bool → ℤ) (p : Fin 2 × Bool) : Fin 4 → ℤ :=
  if p.1 = 0 then ![κ, 0, 0, -c p] else ![0, κ, 0, -c p]

theorem ff_sqPlanes (κ : ℤ) (c : Fin 2 × Bool → ℤ) (p : Fin 2 × Bool) (x : Sp 3) :
    ff (lin (sqPlanes κ c)) (con (sqPlanes κ c)) p x = κ * x p.1.castSucc - c p := by
  obtain ⟨j, ε⟩ := p
  rw [ff_int]
  by_cases hj : j = 0
  · subst hj
    simp [sqPlanes, sub_eq_add_neg]
  · obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
    simp [sqPlanes, sub_eq_add_neg]

theorem sqPlanes_le {κ : ℤ} {c : Fin 2 × Bool → ℤ} {W : ℝ} (hκ : |(κ : ℝ)| ≤ W)
    (hc : ∀ p, |(c p : ℝ)| ≤ W) (p : Fin 2 × Bool) (k : Fin 4) :
    |(sqPlanes κ c p k : ℝ)| ≤ W := by
  have W0 : 0 ≤ W := (abs_nonneg _).trans hκ
  have hc' := hc p
  obtain ⟨j, ε⟩ := p
  by_cases hj : j = 0
  · subst hj
    fin_cases k <;> simp [sqPlanes, hκ, hc', W0]
  · obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
    fin_cases k <;> simp [sqPlanes, hκ, hc', W0]

set_option maxHeartbeats 1000000 in
-- The proof is long, but each step is short.
/-- **The window of a vertex.** The last two conclusions are the general position of the square:
at the lower and upper heights of the window, the closed cell of a point of a side of the square
contains two independent directions, and the closed cell of a corner is a neighbourhood of the
corner. -/
theorem exists_window_at {ι : Type} [Fintype ι] {A : ι → Fin 4 → ℤ} {M : ℕ} (hM : 1 ≤ M)
    (hA : ∀ i k, |(A i k : ℝ)| ≤ M) {r Z : ℕ} (hr : r ≤ M)
    (hX : ∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, ∀ y, Fc (lin A) (con A) y x →
      y ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z)
    {v : Sp 3} (hv : IsVx (lin A) (con A) v) (v0 : |v 0| ≤ r - 1) (v1 : |v 1| ≤ r - 1)
    (vZ : |v 2| < Z)
    (uniq : ∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, IsVx (lin A) (con A) u →
      u 2 = v 2 → u = v) :
    ∃ (q : Sp 2) (T : SimplicialComplex ℝ (Sp 3)),
      IsWin T (winN (Fintype.card ι)) (winR M (Fintype.card ι)) (1 / winG M (Fintype.card ι)) 0 r
        v q (1 / winA M) (v 2 - 1 / winG M (Fintype.card ι))
        (v 2 + 1 / winG M (Fintype.card ι)) ∧
      T.space = wall (closedBall (0 : Sp 2) r) (-Z) Z ∧
      (∀ s ∈ T.faces, ∀ w ∈ s, IsRat (winD M (Fintype.card ι)) w) ∧
      (∀ Y ⊆ wall (closedBall (0 : Sp 2) r) (-Z) Z,
        (∀ x ∈ Y, ∀ y, Fc (lin A) (con A) y x → y ∈ Y) →
        ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = Y) ∧
      (∀ j, ∃ a b : ℤ, 0 < b ∧ (b : ℝ) ≤ winM M (Fintype.card ι) ∧
        |(a : ℝ)| ≤ winM M (Fintype.card ι) ∧ (b : ℝ) * q j = a) ∧
      (∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
        (x 2 = v 2 - 1 / winG M (Fintype.card ι) ∨ x 2 = v 2 + 1 / winG M (Fintype.card ι)) →
        ∀ p : Fin 2 × Bool, x p.1.castSucc = q p.1 + sg p.2 * (1 / winA M) →
        ∃ d d' : Sp 3, Fc (lin A) (con A) (x + d) x ∧ Fc (lin A) (con A) (x + d') x ∧
          (d 1 * d' 2 - d 2 * d' 1 ≠ 0 ∨ d 2 * d' 0 - d 0 * d' 2 ≠ 0 ∨
            d 0 * d' 1 - d 1 * d' 0 ≠ 0)) ∧
      ∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
        (x 2 = v 2 - 1 / winG M (Fintype.card ι) ∨ x 2 = v 2 + 1 / winG M (Fintype.card ι)) →
        ∀ ε ε' : Bool, x 0 = q 0 + sg ε * (1 / winA M) → x 1 = q 1 + sg ε' * (1 / winA M) →
        ∃ ρ > 0, ∀ y, dist y x < ρ → Fc (lin A) (con A) y x := by
  classical
  set m := Fintype.card ι with hm
  have kX : IsCompact (wall (closedBall (0 : Sp 2) r) (-Z) Z) :=
    isCompact_wall (isCompact_closedBall _ _) _ _
  have cX : Convex ℝ (wall (closedBall (0 : Sp 2) r) (-Z) Z) :=
    convex_wall (convex_closedBall _ _) _ _
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have M3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ M1
  have M4 : (1 : ℝ) ≤ (M : ℝ) ^ 4 := one_le_pow₀ M1
  have MM3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := le_self_pow₀ M1 (by norm_num)
  have rM : (r : ℝ) ≤ M := by exact_mod_cast hr
  have hvr : ∀ i : Fin 2, |v i.castSucc| ≤ r - 1 := fun i => by
    by_cases hi : i = 0
    · subst hi; exact v0
    · obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
      exact v1
  have r1 : (1 : ℝ) ≤ r := by linarith [abs_nonneg (v 0)]
  have vX : v ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z := by
    refine ⟨?_, by linarith [(abs_lt.1 vZ).1], by linarith [(abs_lt.1 vZ).2]⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    rw [Real.norm_eq_abs, hor_castSucc]
    linarith [hvr i]
  have rv : IsRat (6 * (M : ℝ) ^ 3) v := hv.isRat hA
  obtain ⟨qv, qv0, qvD, pn, hp⟩ := rv.pos
  have qv0' : (0 : ℝ) < qv := by exact_mod_cast qv0
  -- the constants
  have eA : (winA M : ℝ) = 40 * (M : ℝ) ^ 4 := by simp [winA]
  have eE : (winE M m : ℝ) = 2 * winA M * (winJ m + 1) := by simp [winE]
  have eW : (winM M m : ℝ) = 12 * (M : ℝ) ^ 3 * winE M m := by simp [winM]
  have eD : (winD M m : ℝ) = 6 * (winM M m : ℝ) ^ 3 := by simp [winD]
  have eG : (winG M m : ℝ) = 4 * (winD M m * (6 * (M : ℝ) ^ 3)) := by simp [winG]
  have eR : (winR M m : ℝ) = 96 * (winD M m : ℝ) ^ 5 := by simp [winR]
  have J0 : (0 : ℝ) ≤ winJ m := Nat.cast_nonneg _
  generalize hJ : (winJ m : ℝ) = J at eE J0
  generalize (winA M : ℝ) = A' at eA eE
  generalize hE : (winE M m : ℝ) = E at eE eW
  generalize (winM M m : ℝ) = W at eW eD
  generalize (winD M m : ℝ) = D' at eD eG eR
  generalize (winG M m : ℝ) = G at eG
  generalize (winR M m : ℝ) = R₀ at eR
  have A40 : 40 ≤ A' := by rw [eA]; linarith
  have A0 : 0 < A' := by linarith
  have E0 : 0 < E := by rw [eE]; positivity
  have E80 : 80 ≤ E := by rw [eE]; nlinarith
  have EJ : 3 * J + 2 ≤ E := by rw [eE]; nlinarith
  have W0 : 0 < W := by rw [eW]; positivity
  have WM : 12 * (M : ℝ) ≤ W := by rw [eW]; nlinarith
  have W1 : 1 ≤ W := by linarith
  have WW : W ≤ W ^ 3 := le_self_pow₀ W1 (by norm_num)
  have DM : 72 * (M : ℝ) ≤ D' := by rw [eD]; linarith
  have D1 : 1 ≤ D' := by linarith
  have D0 : 0 < D' := by linarith
  have G0 : 0 < G := by rw [eG]; positivity
  have GA : 2 * A' ≤ G := by rw [eG, eA]; nlinarith
  have GM : 6 * (M : ℝ) ^ 3 ≤ G := by rw [eG]; nlinarith
  have G1 : 1 ≤ G := by linarith
  have RD : D' ≤ R₀ := by
    rw [eR]
    have := le_self_pow₀ D1 (n := 5) (by norm_num)
    linarith
  set δ : ℝ := 1 / G with hδ
  have δ0 : 0 < δ := by positivity
  have δG : G * δ = 1 := by rw [hδ]; field_simp
  have δ1 : δ ≤ 1 := by rw [hδ, div_le_one G0]; exact G1
  have δA : 2 * δ ≤ 1 / A' := by
    rw [hδ, le_div_iff₀ A0]
    have : 2 * (1 / G) * A' = 2 * A' / G := by ring
    rw [this, div_le_one G0]
    exact GA
  have δM : δ ≤ 1 / (6 * (M : ℝ) ^ 3) := by
    rw [hδ]
    exact one_div_le_one_div_of_le (by positivity) GM
  have A2 : 1 / A' ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) A40
  -- the square
  obtain ⟨j₀, h0, j₁, h1, F0, F0', F1, F1'⟩ := exists_square_grid A (v 2) (v 0) (v 1)
    (η := 1 / E) (ne_of_gt (by positivity)) (1 / A') (J := winJ m) (le_refl _)
  set jj : Fin 2 → ℕ := ![j₀, j₁] with hjj
  have jjJ : ∀ j, (jj j : ℝ) ≤ J := fun j => by
    by_cases hj : j = 0
    · subst hj; rw [← hJ]; exact_mod_cast h0
    · obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      rw [← hJ]; exact_mod_cast h1
  have jj0 : ∀ j, (0 : ℝ) ≤ jj j := fun j => Nat.cast_nonneg _
  have jjE : ∀ j, (jj j : ℝ) * (1 / E) ≤ 1 / (2 * A') := fun j => by
    rw [mul_one_div, div_le_div_iff₀ E0 (by positivity), eE]
    nlinarith [jjJ j, jj0 j]
  set q : Sp 2 := fun j => v j.castSucc + jj j * (1 / E) with hq
  set s : Fin 2 × Bool → ℝ := fun p => q p.1 + sg p.2 * (1 / A') with hs
  set sgi : Bool → ℤ := fun ε => if ε then 1 else -1 with hsgi
  have sgi_cast : ∀ ε, ((sgi ε : ℤ) : ℝ) = sg ε := fun ε => by cases ε <;> simp [hsgi, sg]
  set κ : ℤ := qv * winE M m with hκ
  set c : Fin 2 × Bool → ℤ := fun p =>
    pn p.1.castSucc * winE M m + qv * (jj p.1 + sgi p.2 * (2 * (winJ m + 1))) with hc
  have κE : (κ : ℝ) = qv * E := by rw [hκ]; push_cast; rw [hE]
  have κ0 : (0 : ℝ) < κ := by rw [κE]; positivity
  have e1 : ∀ j, E * ((jj j : ℝ) * (1 / E)) = jj j := fun j => by field_simp
  have e2 : E * (1 / A') = 2 * (J + 1) := by rw [eE]; field_simp
  have cs : ∀ p, (c p : ℝ) = κ * s p := fun p => by
    have e3 : (κ : ℝ) * s p = (qv * v p.1.castSucc) * E + qv * (E * ((jj p.1 : ℝ) * (1 / E))) +
        qv * sg p.2 * (E * (1 / A')) := by rw [κE]; simp only [hs, hq]; ring
    rw [e3, e1, e2, (hp _).2, hc]
    push_cast
    rw [sgi_cast, hE, hJ]
    ring
  have hD : ∀ p x, ff (lin (sqPlanes κ c)) (con (sqPlanes κ c)) p x =
      (κ : ℝ) * (x p.1.castSucc - s p) := fun p x => by
    rw [ff_sqPlanes, cs]; ring
  -- the bound on the coefficients
  have qvM : (qv : ℝ) ≤ 6 * (M : ℝ) ^ 3 := qvD
  have κW : |(κ : ℝ)| ≤ W := by
    rw [abs_of_pos κ0, κE, eW]
    have := mul_le_mul_of_nonneg_right qvM E0.le
    have : 0 ≤ (M : ℝ) ^ 3 * E := by positivity
    linarith
  have cW : ∀ p, |(c p : ℝ)| ≤ W := fun p => by
    have t1 : |(pn p.1.castSucc : ℝ)| ≤ 6 * (M : ℝ) ^ 3 := (hp _).1
    have t2 : |(jj p.1 : ℝ) + sg p.2 * (2 * (J + 1))| ≤ 3 * J + 2 := by
      rw [abs_le]
      rcases sg_cases p.2 with k | k <;> rw [k] <;> constructor <;>
        linarith [jjJ p.1, jj0 p.1]
    have e4 : (c p : ℝ) = pn p.1.castSucc * E + qv * ((jj p.1 : ℝ) + sg p.2 * (2 * (J + 1))) := by
      rw [hc]
      push_cast
      rw [sgi_cast, hE, hJ]
    rw [e4, eW]
    calc |(pn p.1.castSucc : ℝ) * E + qv * ((jj p.1 : ℝ) + sg p.2 * (2 * (J + 1)))|
        ≤ |(pn p.1.castSucc : ℝ) * E| + |(qv : ℝ) * ((jj p.1 : ℝ) + sg p.2 * (2 * (J + 1)))| :=
          abs_add_le _ _
      _ = |(pn p.1.castSucc : ℝ)| * E + qv * |(jj p.1 : ℝ) + sg p.2 * (2 * (J + 1))| := by
          rw [abs_mul, abs_mul, abs_of_pos E0, abs_of_pos qv0']
      _ ≤ 6 * (M : ℝ) ^ 3 * E + 6 * (M : ℝ) ^ 3 * E := by
          refine add_le_add (mul_le_mul_of_nonneg_right t1 E0.le) ?_
          exact mul_le_mul qvM (t2.trans EJ) (abs_nonneg _) (by positivity)
      _ = 12 * (M : ℝ) ^ 3 * E := by ring
  have hB : ∀ i k, |((Sum.elim A (sqPlanes κ c)) i k : ℝ)| ≤ W := fun i k => by
    rcases i with i | p
    · exact (hA i k).trans (by linarith)
    · exact sqPlanes_le κW cW p k
  -- the triangulation
  obtain ⟨T, Ts, Tf, Tc, Tctrl, Tsign, Tvx, Tsub⟩ := exists_arrangement
    (A := Sum.elim A (sqPlanes κ c)) W1 hB kX cX fun x hx y hy => hX x hx y (fc_of_sum hy)
  have TX : ∀ t ∈ T.faces, ∀ w ∈ t, w ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z :=
    fun t ht w hw => Ts ▸ T.convexHull_subset_space ht (subset_convexHull ℝ _ hw)
  have ratT : ∀ t ∈ T.faces, ∀ w ∈ t, IsRat D' w := fun t ht w hw => by
    rw [eD]; exact (Tvx t ht w hw).isRat hB
  have hs0 : ∀ ε, s (0, ε) = v 0 + j₀ * (1 / E) + sg ε * (1 / A') := fun ε => rfl
  have hs1 : ∀ ε, s (1, ε) = v 1 + j₁ * (1 / E) + sg ε * (1 / A') := fun ε => rfl
  -- the other vertices are not at the height of `v`
  have f0 : ∀ i j ε, horDet A i j ≠ 0 →
      horDet A i j * s (0, ε) ≠ A i 1 * levVal A (v 2) j - A j 1 * levVal A (v 2) i :=
    fun i j ε k => by rw [hs0]; exact F0 i j ε k
  have f0' : ∀ i ε, (A i 0 : ℝ) ≠ 0 → A i 0 * s (0, ε) ≠ -levVal A (v 2) i :=
    fun i ε k => by rw [hs0]; exact F0' i ε k
  have f1 : ∀ i j ε, horDet A i j ≠ 0 →
      horDet A i j * s (1, ε) ≠ A j 0 * levVal A (v 2) i - A i 0 * levVal A (v 2) j :=
    fun i j ε k => by rw [hs1]; exact F1 i j ε k
  have f1' : ∀ i ε ε', (A i 1 : ℝ) ≠ 0 →
      A i 1 * s (1, ε') ≠ -(A i 0 * s (0, ε) + levVal A (v 2) i) :=
    fun i ε ε' k => by rw [hs1, hs0]; exact F1' i ε ε' k
  have U' : ∀ w ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
      IsVx (lin (Sum.elim A (sqPlanes κ c))) (con (Sum.elim A (sqPlanes κ c))) w → w ≠ v →
      4 * δ ≤ |w 2 - v 2| := fun w hw vw ne => by
    have ne2 : w 2 ≠ v 2 := fun e => ne (vx_unique_height (κ := fun _ => (κ : ℝ)) (s := s)
      (fun _ => κ0.ne') hD kX hX uniq f0 f0' f1 f1' hw vw e)
    have rw' : IsRat D' w := by rw [eD]; exact vw.isRat hB
    have g := IsRat.gap rw' rv ne2
    have e5 : D' * (6 * (M : ℝ) ^ 3) * (4 * δ) = 1 := by rw [← δG, eG]; ring
    rw [← e5] at g
    exact le_of_mul_le_mul_left g (by positivity)
  have U : ∀ t ∈ T.faces, ∀ w ∈ t, w ≠ v → 4 * δ ≤ |w 2 - v 2| := fun t ht w hw ne =>
    U' w (TX t ht w hw) (Tvx t ht w hw) ne
  -- no vertex at the lower and upper heights of the window
  have noV : ∀ σ : ℝ, |σ| = δ → ∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
      IsVx (lin (Sum.elim A (sqPlanes κ c))) (con (Sum.elim A (sqPlanes κ c))) u →
      u 2 ≠ v 2 + σ := fun σ hσ u hu vu e => by
    by_cases ne : u = v
    · rw [ne] at e
      have σ0 : σ = 0 := by linarith
      rw [σ0, abs_zero] at hσ
      linarith
    · have := U' u hu vu ne
      rw [e, add_sub_cancel_left, hσ] at this
      linarith
  -- the heights of the window
  have gZ : δ ≤ Z - v 2 := by
    have g := rv.gap_int (k := 2) (z := (Z : ℤ)) (by
      rw [Int.cast_natCast]; exact ne_of_lt (abs_lt.1 vZ).2)
    rw [Int.cast_natCast, abs_sub_comm, abs_of_pos (by linarith [(abs_lt.1 vZ).2]),
      ← div_le_iff₀' (by positivity)] at g
    exact δM.trans g
  have gZ' : δ ≤ v 2 + Z := by
    have g := rv.gap_int (k := 2) (z := -(Z : ℤ)) (by
      rw [Int.cast_neg, Int.cast_natCast]; exact ne_of_gt (abs_lt.1 vZ).1)
    rw [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add,
      abs_of_pos (by linarith [(abs_lt.1 vZ).1]), ← div_le_iff₀' (by positivity)] at g
    exact δM.trans g
  have hDr : ∀ p w, ff (lin (Sum.elim A (sqPlanes κ c))) (con (Sum.elim A (sqPlanes κ c)))
      (Sum.inr p) w = (κ : ℝ) * (w p.1.castSucc - s p) := fun p w => hD p w
  refine ⟨q, T, ⟨Tf, ?_, ?_, fun t ht => ?_, ?_, δ0, δ1, fun x ha hb hx => ?_,
    fun t ht w hw => (TX t ht w hw).1, fun t ht i ε => ?_, fun t ht w hw ne => ?_, fun i => ?_,
    by linarith, by linarith, fun i => ?_, ?_, ?_⟩, Ts, ratT, fun Y hY cY => ?_, fun j => ?_,
    fun x hx hz p xp => ?_, fun x hx hz ε ε' x0 x1 => ?_⟩
  · -- the number of simplices
    have e : (Fintype.card (ι ⊕ Fin 2 × Bool) ^ 3 + 1) ^ 4 = winN m := by
      simp [winN, hm]
    exact_mod_cast Tc.trans (le_of_eq e)
  · exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  · rw [eR, eD]; exact Tctrl t ht
  · linarith
  · rw [Ts]
    exact ⟨hx, by linarith, by linarith⟩
  · -- the four planes of the square
    cases ε
    · refine (Tsign t ht (Sum.inr (i, false))).symm.imp (fun H w hw => ?_) fun H w hw => ?_
      · have k := H w hw
        rw [hDr] at k
        have k' : 0 ≤ w i.castSucc - s (i, false) := (mul_nonneg_iff_of_pos_left κ0).1 k
        rw [hc_apply, hor_castSucc]
        simp only [hs, sg] at k' ⊢
        simp only [Bool.false_eq_true, if_false] at k' ⊢
        linarith
      · have k := H w hw
        rw [hDr] at k
        have k' : w i.castSucc - s (i, false) ≤ 0 := by
          by_contra hne
          nlinarith [mul_pos κ0 (not_le.1 hne)]
        rw [hc_apply, hor_castSucc]
        simp only [hs, sg] at k' ⊢
        simp only [Bool.false_eq_true, if_false] at k' ⊢
        linarith
    · refine (Tsign t ht (Sum.inr (i, true))).imp (fun H w hw => ?_) fun H w hw => ?_
      · have k := H w hw
        rw [hDr] at k
        have k' : w i.castSucc - s (i, true) ≤ 0 := by
          by_contra hne
          nlinarith [mul_pos κ0 (not_le.1 hne)]
        rw [hc_apply, hor_castSucc]
        simp only [hs, sg] at k' ⊢
        simp only [if_true] at k' ⊢
        linarith
      · have k := H w hw
        rw [hDr] at k
        have k' : 0 ≤ w i.castSucc - s (i, true) := (mul_nonneg_iff_of_pos_left κ0).1 k
        rw [hc_apply, hor_castSucc]
        simp only [hs, sg] at k' ⊢
        simp only [if_true] at k' ⊢
        linarith
  · -- the heights of the other vertices
    have u := U t ht w hw ne
    rcases le_or_gt (w 2) (v 2) with k | k
    · left
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at u
      linarith
    · right
      rw [abs_of_pos (by linarith)] at u
      linarith
  · -- the vertex is near the centre of the square
    rw [hor_castSucc]
    have e : v i.castSucc - q i = -((jj i : ℝ) * (1 / E)) := by simp only [hq]; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg (jj0 i) (by positivity))]
    have t := jjE i
    have : 1 / (2 * A') = 1 / A' / 2 := by rw [div_div, mul_comm]
    linarith
  · -- the square is inside
    have e : q i - (0 : Sp 2) i = v i.castSucc + (jj i : ℝ) * (1 / E) := by simp [hq]
    rw [e]
    have t := jjE i
    have t' : 1 / (2 * A') ≤ 1 / A' := one_div_le_one_div_of_le A0 (by linarith)
    have t2 := abs_add_le (v i.castSucc) ((jj i : ℝ) * (1 / E))
    rw [abs_of_nonneg (mul_nonneg (jj0 i) (by positivity))] at t2
    linarith [hvr i]
  · linarith
  · have : δ ≤ R₀ := by linarith
    linarith
  · -- the subcomplexes
    obtain ⟨K, K1, K2⟩ := Tsub Y hY fun x hx y hy => cY x hx y (fc_of_sum hy)
    exact ⟨K, fun t ht => ((K1 t).1 ht).1, K2⟩
  · -- the centre of the square is rational
    refine ⟨pn j.castSucc * winE M m + qv * jj j, κ, by exact_mod_cast κ0, ?_, ?_, ?_⟩
    · exact (le_abs_self _).trans κW
    · push_cast
      rw [eW, hE]
      calc |(pn j.castSucc : ℝ) * E + qv * (jj j : ℝ)|
          ≤ |(pn j.castSucc : ℝ) * E| + |(qv : ℝ) * (jj j : ℝ)| := abs_add_le _ _
        _ = |(pn j.castSucc : ℝ)| * E + qv * (jj j : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_pos E0, abs_of_pos qv0', abs_of_nonneg (jj0 j)]
        _ ≤ 6 * (M : ℝ) ^ 3 * E + 6 * (M : ℝ) ^ 3 * E := by
            refine add_le_add (mul_le_mul_of_nonneg_right (hp _).1 E0.le) ?_
            exact mul_le_mul qvM ((jjJ j).trans (by linarith)) (jj0 j) (by positivity)
        _ = 12 * (M : ℝ) ^ 3 * E := by ring
    · push_cast
      rw [κE, hE]
      have : (qv : ℝ) * E * q j = (qv * v j.castSucc) * E + qv * (E * ((jj j : ℝ) * (1 / E))) := by
        simp only [hq]; ring
      rw [this, e1, (hp _).2]
  · -- the sides of the square
    rcases hz with xz | xz
    · rw [sub_eq_add_neg] at xz
      exact exists_two_dirs A x (side_parallel (κ := fun _ => (κ : ℝ)) (s := s) (h := v 2)
        (fun _ => κ0.ne') hD kX hX (noV _ (by rw [abs_neg, abs_of_pos δ0])) f0 f1 hx xz xp)
    · exact exists_two_dirs A x (side_parallel (κ := fun _ => (κ : ℝ)) (s := s) (h := v 2)
        (fun _ => κ0.ne') hD kX hX (noV _ (abs_of_pos δ0)) f0 f1 hx xz xp)
  · -- the corners of the square
    rcases hz with xz | xz
    · rw [sub_eq_add_neg] at xz
      exact corner_open (κ := fun _ => (κ : ℝ)) (s := s) (h := v 2) (fun _ => κ0.ne') hD
        (noV _ (by rw [abs_neg, abs_of_pos δ0])) f0' f1' hx xz x0 x1
    · exact corner_open (κ := fun _ => (κ : ℝ)) (s := s) (h := v 2) (fun _ => κ0.ne') hD
        (noV _ (abs_of_pos δ0)) f0' f1' hx xz x0 x1

end DetCofPos.Alexander
