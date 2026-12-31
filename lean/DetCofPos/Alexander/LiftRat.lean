import DetCofPos.Alexander.Lift
import DetCofPos.Alexander.RatCoord
import DetCofPos.Alexander.PlaneCurve

/-!
# The vertical displacement is piecewise rational

The function `e` of `separate_events` is, on each simplex `τ` of `T`, a combination of the
barycentric coordinates of the point `(p, s)`. If `T` satisfies `RatCx` and the weights are
rational, the map `lft e α β` is affine with rational coefficients on closed pieces: one piece for
each simplex of `T` and each of the five regions of `Lift.lean`.

* `liftCoef`: the coefficients of `x ↦ e (hor x)` on a simplex.
* `liftMat`: the matrix of `lft e α β` on a piece.
* `lft_isRatPW`: the map `lft e α β` satisfies `IsRatPW`, with the weight `18 * k + 5` and
  `5 * T.faces.ncard` pieces.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T : SimplicialComplex ℝ (Sp 3)} {Q : ℝ} {k : ℕ}

/-- The coefficients of `x ↦ ∑ v ∈ τ, w v * affFn (c v) (x 0, x 1, s)`. -/
noncomputable def liftCoef (w : Sp 3 → ℝ) (c : Sp 3 → Fin 4 → ℝ) (s : ℝ) (τ : Finset (Sp 3)) :
    Fin 4 → ℝ :=
  ![∑ v ∈ τ, w v * c v 0, ∑ v ∈ τ, w v * c v 1, 0, ∑ v ∈ τ, w v * (c v 2 * s + c v 3)]

theorem affFn_liftCoef (w : Sp 3 → ℝ) (c : Sp 3 → Fin 4 → ℝ) (s : ℝ) (τ : Finset (Sp 3))
    (x : Sp 3) :
    affFn (liftCoef w c s τ) x = ∑ v ∈ τ, w v * affFn (c v) (emb (pt (hor x) s)) := by
  change (∑ v ∈ τ, w v * c v 0) * x 0 + (∑ v ∈ τ, w v * c v 1) * x 1 + 0 * x 2 +
      ∑ v ∈ τ, w v * (c v 2 * s + c v 3) =
    ∑ v ∈ τ, w v * (c v 0 * x 0 + c v 1 * x 1 + c v 2 * s + c v 3)
  rw [Finset.sum_mul, Finset.sum_mul, zero_mul, add_zero, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem liftCoef_wt (hQ : 1 ≤ Q) {τ : Finset (Sp 3)} (hτ : τ ∈ T.faces) {w : Sp 3 → ℝ}
    {c : Sp 3 → Fin 4 → ℝ} {s : ℝ} (hw : ∀ v, Wt Q k (w v)) (hc : ∀ v l, Wt Q k (c v l))
    (ws : Wt Q k s) (l : Fin 4) : Wt Q (16 * k + 1) (liftCoef w c s τ l) := by
  have k0 := ws.pos
  have c4 := card_le_four hτ
  fin_cases l
  · refine (Wt.finset_sum hQ fun v _ => (hw v).mul (hc v 0)).mono hQ ?_
    have := Nat.mul_le_mul_right (k + k) c4
    omega
  · refine (Wt.finset_sum hQ fun v _ => (hw v).mul (hc v 1)).mono hQ ?_
    have := Nat.mul_le_mul_right (k + k) c4
    omega
  · exact (Wt.zero hQ).mono hQ (by omega)
  · refine (Wt.finset_sum hQ fun v _ =>
      (hw v).mul (((hc v 2).mul ws).add (hc v 3))).mono hQ ?_
    have := Nat.mul_le_mul_right (k + (k + k + k)) c4
    omega

/-- The matrix of `x ↦ (x 0, x 1, t.1 * x 2 + t.2.1 + t.2.2 * affFn d x)`. -/
noncomputable def liftMat (t : ℝ × ℝ × ℝ) (d : Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0],
    ![t.2.2 * d 0, t.2.2 * d 1, t.1 + t.2.2 * d 2, t.2.1 + t.2.2 * d 3]]

theorem affMap_liftMat (t : ℝ × ℝ × ℝ) (d : Fin 4 → ℝ) (x : Sp 3) :
    affMap (liftMat t d) x = ![x 0, x 1, t.1 * x 2 + t.2.1 + t.2.2 * affFn d x] := by
  funext i
  fin_cases i
  · change 1 * x 0 + 0 * x 1 + 0 * x 2 + 0 = x 0
    ring
  · change 0 * x 0 + 1 * x 1 + 0 * x 2 + 0 = x 1
    ring
  · change t.2.2 * d 0 * x 0 + t.2.2 * d 1 * x 1 + (t.1 + t.2.2 * d 2) * x 2 +
      (t.2.1 + t.2.2 * d 3) = t.1 * x 2 + t.2.1 + t.2.2 * (d 0 * x 0 + d 1 * x 1 + d 2 * x 2 + d 3)
    ring

theorem liftMat_wt (hQ : 1 ≤ Q) {k₁ k₂ : ℕ} {t : ℝ × ℝ × ℝ} {d : Fin 4 → ℝ}
    (ht : Wt Q k₁ t.1 ∧ Wt Q k₁ t.2.1 ∧ Wt Q k₁ t.2.2) (hd : ∀ l, Wt Q k₂ (d l)) (i : Fin 3)
    (l : Fin 4) : Wt Q (2 * k₁ + k₂) (liftMat t d i l) := by
  have k0 := ht.1.pos
  have one : Wt Q (2 * k₁ + k₂) 1 := (Wt.one hQ).mono hQ (by omega)
  have zero : Wt Q (2 * k₁ + k₂) 0 := (Wt.zero hQ).mono hQ (by omega)
  fin_cases i
  · fin_cases l
    exacts [one, zero, zero, zero]
  · fin_cases l
    exacts [zero, one, zero, zero]
  · fin_cases l
    · exact (ht.2.2.mul (hd 0)).mono hQ (by omega)
    · exact (ht.2.2.mul (hd 1)).mono hQ (by omega)
    · exact (ht.1.add (ht.2.2.mul (hd 2))).mono hQ (by omega)
    · exact (ht.2.1.add (ht.2.2.mul (hd 3))).mono hQ (by omega)

/-- The weights of the numbers of `lout`. -/
theorem lout_wt (hQ : 1 ≤ Q) {a c : ℝ} (wa : Wt Q k a) (wc : Wt Q k c) (j : Fin 5) :
    Wt Q (k + 2) (lout a c j).1 ∧ Wt Q (k + 2) (lout a c j).2.1 ∧
      Wt Q (k + 2) (lout a c j).2.2 := by
  have k0 := wa.pos
  have one : Wt Q (k + 2) 1 := (Wt.one hQ).mono hQ (by omega)
  have zero : Wt Q (k + 2) 0 := (Wt.zero hQ).mono hQ (by omega)
  have two : Wt Q (k + 2) 2 := (Wt.two hQ).mono hQ (by omega)
  have half : Wt Q (k + 2) (1 / 2) := ((Wt.one hQ).div (Wt.two hQ)).mono hQ (by omega)
  fin_cases j
  · exact ⟨one, zero, zero⟩
  · exact ⟨one, zero, zero⟩
  · exact ⟨one, zero, one⟩
  · exact ⟨two, wa.neg.mono hQ (by omega), zero⟩
  · exact ⟨half, wc.div (Wt.two hQ), zero⟩

/-- **The vertical displacement is piecewise rational.** The function `e` is, on each simplex of
`T`, the combination of the barycentric coordinates with the weights `w`. -/
theorem lft_isRatPW (hQ : 1 ≤ Q) (hT : T.faces.Finite) (rc : RatCx Q k T) {A : Set (Sp 3)}
    {s α β : ℝ} (hA : ∀ x ∈ A, emb (pt (hor x) s) ∈ T.space) {e : Sp 2 → ℝ} {w : Sp 3 → ℝ}
    (hw : ∀ v, Wt Q k (w v))
    (he : ∀ τ ∈ T.faces, ∀ p : Sp 2, emb (pt p s) ∈ convexHull ℝ (τ : Set (Sp 3)) →
      e p = ∑ v ∈ τ, w v * coord T (emb (pt p s)) v)
    (h0 : ∀ p, 0 ≤ e p) (ws : Wt Q k s) (wα : Wt Q k α) (wβ : Wt Q k β) :
    IsRatPW Q (18 * k + 5) (5 * T.faces.ncard) (lft e α β) A := by
  classical
  have := hT.fintype
  have k0 := ws.pos
  -- the coefficients of the coordinates
  have ex : ∀ (τ : Finset (Sp 3)) (v : Sp 3), ∃ c : Fin 4 → ℝ, (∀ l, Wt Q k (c l)) ∧
      (τ ∈ T.faces → v ∈ τ → ∀ y ∈ convexHull ℝ (τ : Set (Sp 3)), coord T y v = affFn c y) := by
    intro τ v
    by_cases h : τ ∈ T.faces ∧ v ∈ τ
    · obtain ⟨c, c1, c2⟩ := rc.co τ h.1 v h.2
      exact ⟨c, c1, fun _ _ => c2⟩
    · exact ⟨fun _ => 0, fun _ => (Wt.zero hQ).mono hQ k0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c cw cc using ex
  -- the function `e` on a simplex
  have de : ∀ τ ∈ T.faces, ∀ x : Sp 3, emb (pt (hor x) s) ∈ convexHull ℝ (τ : Set (Sp 3)) →
      e (hor x) = affFn (liftCoef w (c τ) s τ) x := by
    intro τ hτ x hx
    rw [he τ hτ _ hx, affFn_liftCoef]
    exact Finset.sum_congr rfl fun v hv => by rw [cc τ v hτ hv _ hx]
  have e0 : Fintype.card T.faces = T.faces.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  refine ⟨T.faces × Fin 5, inferInstance,
    fun p => {x | emb (pt (hor x) s) ∈ convexHull ℝ ((p.1 : Finset (Sp 3)) : Set (Sp 3))} ∩
      {x | ∀ t ∈ lreg α β p.2, 0 ≤ t.1 * x 2 + t.2.1 +
        t.2.2 * affFn (liftCoef w (c p.1) s p.1) x},
    fun p => liftMat (lout α β p.2) (liftCoef w (c p.1) s p.1), ?_, fun x hx => ?_,
    fun p => ?_, fun p i l => ?_, fun p x hx => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, e0]
    push_cast
    exact (mul_comm _ _).le
  · obtain ⟨τ, hτ, hxτ⟩ := SimplicialComplex.mem_space_iff.1 (hA x hx)
    obtain ⟨j, hj⟩ := lreg_cover α β e x
    refine mem_iUnion.2 ⟨(⟨τ, hτ⟩, j), hxτ, fun t ht => ?_⟩
    have h1 := hj t ht
    rw [hf, de τ hτ x hxτ] at h1
    exact h1
  · refine IsClosed.inter ?_ ?_
    · exact (Set.Finite.isClosed_convexHull (𝕜 := ℝ) (p.1 : Finset (Sp 3)).finite_toSet).preimage
        (continuous_lifted.comp hor.continuous)
    · have e1 : {x : Sp 3 | ∀ t ∈ lreg α β p.2, 0 ≤ t.1 * x 2 + t.2.1 +
          t.2.2 * affFn (liftCoef w (c p.1) s p.1) x} =
          ⋂ t ∈ lreg α β p.2, {x : Sp 3 | 0 ≤ t.1 * x 2 + t.2.1 +
            t.2.2 * affFn (liftCoef w (c p.1) s p.1) x} := by
        ext x; simp
      rw [e1]
      exact isClosed_biInter fun t _ => isClosed_le continuous_const
        (by unfold affFn; fun_prop)
  · exact (liftMat_wt hQ (lout_wt hQ wα wβ p.2)
      (liftCoef_wt hQ p.1.2 hw (cw p.1) ws) i l).mono hQ (by omega)
  · obtain ⟨⟨hxτ, hreg⟩, -⟩ := hx
    have hE := de p.1 p.1.2 x hxτ
    have hreg' : ∀ t ∈ lreg α β p.2, 0 ≤ hf e t x := fun t ht => by
      rw [hf, hE]; exact hreg t ht
    have h2 := lout_eq (h0 (hor x)) hreg'
    rw [hf, hE] at h2
    rw [affMap_liftMat]
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2

end DetCofPos.Alexander
