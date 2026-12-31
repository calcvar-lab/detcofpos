import DetCofPos.Alexander.ArrangeApex
import DetCofPos.Alexander.RatCtrl
import DetCofPos.Alexander.Event

/-!
# The principle of integrality

End of the principle of integrality in Section 4 of [Alex]. Let `X` be a compact convex union of
closed cells of an arrangement of `m` planes of `ℝ³`, whose equations have integral coefficients at
most `M`. Then `X` has a triangulation `T` with the following properties.

* The vertices of `T` are vertices of the arrangement (`IsVx`). They are rational, with numerators
  and denominators at most `6 * M ^ 3`.
* `T` has at most `(m ^ 3 + 1) ^ 4` simplices, and `Ctrl T (96 * (6 * M ^ 3) ^ 5)` holds.
* Each union of closed cells is a subcomplex.

A plane through three rational points has such an equation. This is not in this file.

* `exists_arrangement`: this statement. `good_of`: the assumptions `Good` of Section 2.
* `cell_ineq`: a set defined by inequalities `0 ≤ f i` is a union of closed cells.
* `cube_test`: the cube `[-1, 1]³` cut by the plane `x 0 + x 1 = x 2`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {ι : Type*} (A : ι → Fin 4 → ℤ)

/-- The linear part of the function with the coefficients `A i`. -/
noncomputable def lin (i : ι) : Sp 3 →L[ℝ] ℝ :=
  ∑ k : Fin 3, (A i k.castSucc : ℝ) • ContinuousLinearMap.proj k

/-- The constant part. -/
def con (i : ι) : ℝ := A i 3

variable {A}

theorem lin_apply (i : ι) (x : Sp 3) : lin A i x = ∑ k : Fin 3, (A i k.castSucc : ℝ) * x k := by
  simp [lin]

/-- Three planes of the arrangement determine the vertex. -/
theorem IsVx.exists_triple [Finite ι] {v : Sp 3} (h : IsVx (lin A) (con A) v) :
    ∃ t : Fin 3 → ι, (Matrix.of fun a (k : Fin 3) => (A (t a) k.castSucc : ℝ)).det ≠ 0 ∧
      (Matrix.of fun a (k : Fin 3) => (A (t a) k.castSucc : ℝ)).mulVec v =
        fun a => -(A (t a) 3 : ℝ) := by
  classical
  let Z := {i // ff (lin A) (con A) i v = 0}
  let u : Z → Fin 3 → ℝ := fun i k => A i.1 k.castSucc
  have top : Submodule.span ℝ (range u) = ⊤ := by
    by_contra hne
    obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have fx : ∀ x : Fin 3 → ℝ, f x = ∑ k, x k * f (Pi.single k 1) := fun x => by
      have : x = ∑ k, x k • (Pi.single k 1 : Fin 3 → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [this]
      simp
    have d0 : (fun k => f (Pi.single k 1)) = (0 : Sp 3) := h.ker fun i hi => by
      have : u ⟨i, hi⟩ ∈ LinearMap.ker f := hf (Submodule.subset_span ⟨_, rfl⟩)
      rw [LinearMap.mem_ker, fx] at this
      rw [lin_apply]; exact this
    refine f0 (LinearMap.ext fun x => ?_)
    rw [fx]
    exact Finset.sum_eq_zero fun k _ => by
      have := congrFun d0 k
      simp only [Pi.zero_apply] at this
      rw [this, mul_zero]
  obtain ⟨κ, a, ai, hs, hl⟩ := exists_linearIndependent' ℝ u
  have fin : Finite κ := Finite.of_injective a ai
  have : Fintype κ := Fintype.ofFinite κ
  let bas : Module.Basis κ ℝ (Fin 3 → ℝ) := Module.Basis.mk hl (by rw [hs, top])
  have card : Fintype.card κ = Fintype.card (Fin 3) := by
    rw [← Module.finrank_eq_card_basis bas]; simp
  let g : Fin 3 ≃ κ := (Fintype.equivOfCardEq card).symm
  refine ⟨fun k => (a (g k)).1, ?_, ?_⟩
  · have wli : LinearIndependent ℝ
        (Matrix.of fun b (k : Fin 3) => (A (a (g b)).1 k.castSucc : ℝ)).row :=
      hl.comp g g.injective
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at wli
    exact wli.ne_zero
  · ext b
    have := (a (g b)).2
    unfold ff at this
    rw [lin_apply] at this
    change ∑ k : Fin 3, (A (a (g b)).1 k.castSucc : ℝ) * v k = _
    change _ + (A (a (g b)).1 3 : ℝ) = 0 at this
    linarith

theorem det3_le {W : Matrix (Fin 3) (Fin 3) ℤ} {M : ℝ} (h : ∀ i j, |(W i j : ℝ)| ≤ M) :
    |(W.det : ℝ)| ≤ 6 * M ^ 3 := by
  have h2 := Matrix.det_le (A := W.map (Int.castRingHom ℝ)) (abv := AbsoluteValue.abs) (x := M)
    fun a k => h a k
  have e : (W.map (Int.castRingHom ℝ)).det = (W.det : ℝ) := ((Int.castRingHom ℝ).map_det _).symm
  rw [e] at h2
  refine le_trans h2 (le_of_eq ?_)
  simp [Nat.factorial]

/-- **The vertices of the arrangement are controlled rational points.** -/
theorem IsVx.isRat [Finite ι] {M : ℝ} (hA : ∀ i k, |(A i k : ℝ)| ≤ M) {v : Sp 3}
    (h : IsVx (lin A) (con A) v) : IsRat (6 * M ^ 3) v := by
  obtain ⟨t, h1, h2⟩ := h.exists_triple
  let W : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun a k => A (t a) k.castSucc
  let β : Fin 3 → ℤ := fun a => -A (t a) 3
  have eW : W.map (Int.castRingHom ℝ) =
      Matrix.of fun a (k : Fin 3) => (A (t a) k.castSucc : ℝ) := rfl
  have eβ : (fun a => (Int.castRingHom ℝ) (β a)) = fun a => -(A (t a) 3 : ℝ) := by
    ext a; simp [β]
  have ed : (W.map (Int.castRingHom ℝ)).det = (W.det : ℝ) := ((Int.castRingHom ℝ).map_det _).symm
  rw [← eW] at h1 h2
  refine ⟨W.det, fun k => h1 (by rw [ed, k, Int.cast_zero]), det3_le fun i j => hA _ _,
    fun k => (W.updateCol k β).det, fun k => ⟨det3_le fun i j => ?_, ?_⟩⟩
  · by_cases hj : j = k
    · subst hj
      rw [Matrix.updateCol_self]
      simp only [β, Int.cast_neg, abs_neg]
      exact hA _ _
    · rw [Matrix.updateCol_ne hj]; exact hA _ _
  · have e1 : Matrix.cramer (W.map (Int.castRingHom ℝ)) (fun a => -(A (t a) 3 : ℝ)) =
        (W.map (Int.castRingHom ℝ)).det • v := by
      rw [← h2, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have e2 := congrFun e1 k
    rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul, ed] at e2
    have e3 : (W.map (Int.castRingHom ℝ)).updateCol k (fun a => (Int.castRingHom ℝ) (β a)) =
        (W.updateCol k β).map (Int.castRingHom ℝ) := by
      ext i j
      by_cases hj : j = k
      · subst hj; simp
      · simp [Matrix.updateCol_ne hj]
    rw [← e2, ← eβ, e3]
    exact ((Int.castRingHom ℝ).map_det _).symm

/-- **The number of vertices of the arrangement.** -/
theorem card_vx [Fintype ι] : {v | IsVx (lin A) (con A) v}.Finite ∧
    {v | IsVx (lin A) (con A) v}.ncard ≤ Fintype.card ι ^ 3 := by
  classical
  let F : (Fin 3 → ι) → Sp 3 := fun t =>
    (Matrix.of fun a (k : Fin 3) => (A (t a) k.castSucc : ℝ))⁻¹.mulVec fun a => -(A (t a) 3 : ℝ)
  have sub : {v | IsVx (lin A) (con A) v} ⊆ range F := by
    intro v hv
    obtain ⟨t, h1, h2⟩ := IsVx.exists_triple hv
    refine ⟨t, ?_⟩
    simp only [F]
    rw [← h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h1),
      Matrix.one_mulVec]
  refine ⟨(finite_range F).subset sub, (ncard_le_ncard sub (finite_range F)).trans ?_⟩
  rw [← image_univ]
  refine (ncard_image_le (toFinite _)).trans ?_
  rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- **The principle of integrality.** -/
theorem exists_arrangement [Fintype ι] {M : ℝ} (hM : 1 ≤ M) (hA : ∀ i k, |(A i k : ℝ)| ≤ M)
    {X : Set (Sp 3)} (kX : IsCompact X) (vX : Convex ℝ X)
    (hX : ∀ x ∈ X, ∀ y, Fc (lin A) (con A) y x → y ∈ X) :
    ∃ T : SimplicialComplex ℝ (Sp 3), T.space = X ∧ T.faces.Finite ∧
      T.faces.ncard ≤ (Fintype.card ι ^ 3 + 1) ^ 4 ∧
      (∀ s ∈ T.faces, Ctrl T (96 * (6 * M ^ 3) ^ 5) s) ∧
      (∀ s ∈ T.faces, ∀ i, (∀ v ∈ s, ff (lin A) (con A) i v ≤ 0) ∨
        ∀ v ∈ s, 0 ≤ ff (lin A) (con A) i v) ∧
      (∀ s ∈ T.faces, ∀ v ∈ s, IsVx (lin A) (con A) v) ∧
      ∀ Y ⊆ X, (∀ x ∈ Y, ∀ y, Fc (lin A) (con A) y x → y ∈ Y) →
        ∃ K : SimplicialComplex ℝ (Sp 3),
          (∀ s, s ∈ K.faces ↔ s ∈ T.faces ∧ convexHull ℝ (s : Set (Sp 3)) ⊆ Y) ∧ K.space = Y := by
  have hc := isApex_first (L := lin A) (b := con A) kX hX
  obtain ⟨fV, cV⟩ := card_vx (A := A)
  have vx : ∀ s ∈ (pullCx (lin A) (con A) X (first (lin A) (con A)) vX hc).faces, ∀ v ∈ s,
      IsVx (lin A) (con A) v := fun s hs v hv => IsPull.isVx kX hX hs hv
  obtain ⟨h1, h2⟩ := card_faces_le (T := pullCx (lin A) (con A) X (first (lin A) (con A)) vX hc)
    (V := fV.toFinset) fun s hs v hv => fV.mem_toFinset.2 (vx s hs v hv)
  have M3 : 1 ≤ 6 * M ^ 3 := by have := one_le_pow₀ (n := 3) hM; linarith
  refine ⟨_, pullCx_space kX vX hX hc, h1, h2.trans ?_, fun s hs => ctrl_of_rat hs M3
    fun v hv => (vx s hs v hv).isRat hA, fun s hs i => IsPull.weak_sign hs i, vx,
    fun Y hYX hY => pullCx_union kX vX hX hc hYX hY⟩
  rw [← ncard_eq_toFinset_card _ fV]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right cV 1) 4

/-- The triangulation satisfies the assumptions of Section 2. -/
theorem good_of {T : SimplicialComplex ℝ (Sp 3)} {N R₀ : ℝ} (hf : T.faces.Finite)
    (kX : IsCompact T.space) (vX : Convex ℝ T.space) (hN : 1 ≤ N) (hc : (T.faces.ncard : ℝ) ≤ N)
    (hR : 1 ≤ R₀) (hRN : R₀ ≤ Real.exp N) (h : ∀ s ∈ T.faces, Ctrl T R₀ s) : Good T N R₀ :=
  ⟨hf, isPreconnected_compl_of_convex kX vX, hN, hc, hR, hRN, h⟩

/-- A set defined by weak inequalities is a union of closed cells. -/
theorem cell_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ι → E →L[ℝ] ℝ}
    {b : ι → ℝ} {i : ι} {x y : E} (h : Fc L b y x) (hx : 0 ≤ ff L b i x) : 0 ≤ ff L b i y := by
  rcases h i with k | k
  · exact k.ge
  · by_contra k'
    nlinarith [not_le.1 k']

theorem convex_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ι → E →L[ℝ] ℝ}
    {b : ι → ℝ} (J : Set ι) : Convex ℝ {x | ∀ i ∈ J, 0 ≤ ff L b i x} := by
  intro x hx y hy s t hs ht hst i hi
  rw [ff_combo i x y hst]
  exact add_nonneg (mul_nonneg hs (hx i hi)) (mul_nonneg ht (hy i hi))

/-- The coefficients of the test: the six faces of the cube and one plane. -/
def testA : Fin 7 → Fin 4 → ℤ := ![![1, 0, 0, 1], ![-1, 0, 0, 1], ![0, 1, 0, 1], ![0, -1, 0, 1],
  ![0, 0, 1, 1], ![0, 0, -1, 1], ![1, 1, -1, 0]]

/-- **A test of the principle of integrality.** -/
theorem cube_test : ∃ T : SimplicialComplex ℝ (Sp 3), T.space = closedBall 0 1 ∧
    Good T (344 ^ 4) (96 * 6 ^ 5) ∧ ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧
      K.space = {x ∈ closedBall 0 1 | x 0 + x 1 = x 2} := by
  have eX : closedBall (0 : Sp 3) 1 =
      {x | ∀ i ∈ {i : Fin 7 | i ≠ 6}, 0 ≤ ff (lin testA) (con testA) i x} := by
    ext x
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Real.norm_eq_abs, abs_le]
    constructor
    · intro h i hi
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      unfold ff
      rw [lin_apply, Fin.sum_univ_three]
      fin_cases i <;> simp [testA, con] at hi ⊢ <;> linarith
    · intro h j
      have k := fun i hi => h i hi
      unfold ff at k
      simp only [lin_apply, Fin.sum_univ_three] at k
      have k0 := k 0 (by decide)
      have k1 := k 1 (by decide)
      have k2 := k 2 (by decide)
      have k3 := k 3 (by decide)
      have k4 := k 4 (by decide)
      have k5 := k 5 (by decide)
      simp [testA, con] at k0 k1 k2 k3 k4 k5
      fin_cases j
      · change -1 ≤ x 0 ∧ x 0 ≤ 1; constructor <;> linarith
      · change -1 ≤ x 1 ∧ x 1 ≤ 1; constructor <;> linarith
      · change -1 ≤ x 2 ∧ x 2 ≤ 1; constructor <;> linarith
  have hX : ∀ x ∈ closedBall (0 : Sp 3) 1, ∀ y, Fc (lin testA) (con testA) y x →
      y ∈ closedBall (0 : Sp 3) 1 := by
    rw [eX]; exact fun x hx y h i hi => cell_ineq h (hx i hi)
  obtain ⟨T, h1, h2, h3, h4, -, -, h5⟩ := exists_arrangement (A := testA) (M := 1) le_rfl
    (by
      have : ∀ i k, |testA i k| ≤ 1 := by decide
      exact fun i k => by exact_mod_cast this i k)
    (isCompact_closedBall 0 1) (convex_closedBall 0 1) hX
  refine ⟨T, h1, good_of h2 (h1 ▸ isCompact_closedBall 0 1) (h1 ▸ convex_closedBall 0 1)
    (by norm_num) (by rw [Fintype.card_fin] at h3; exact_mod_cast h3) (by norm_num) ?_
    (by simpa using h4), ?_⟩
  · have := Real.add_one_le_exp ((344 : ℝ) ^ 4)
    exact le_trans (by norm_num) this
  · have e6 : ∀ x : Sp 3, ff (lin testA) (con testA) 6 x = 0 ↔ x 0 + x 1 = x 2 := fun x => by
      unfold ff
      rw [lin_apply, Fin.sum_univ_three]
      have e : (testA 6 (Fin.castSucc 0) : ℝ) * x 0 + (testA 6 (Fin.castSucc 1) : ℝ) * x 1 +
          (testA 6 (Fin.castSucc 2) : ℝ) * x 2 + con testA 6 = x 0 + x 1 - x 2 := by
        simp [testA, con]; ring
      rw [e, sub_eq_zero]
    obtain ⟨K, k1, k2⟩ := h5 {x ∈ closedBall 0 1 | x 0 + x 1 = x 2} (fun x hx => hx.1)
      fun x hx y h => ⟨hX x hx.1 y h, (e6 y).1 ((h 6).resolve_right (by
        rw [(e6 x).2 hx.2, mul_zero]; exact lt_irrefl _))⟩
    exact ⟨K, fun s hs => ((k1 s).1 hs).1, k2⟩

end DetCofPos.Alexander
