import DetCofPos.Alexander.ConeExt
import DetCofPos.Alexander.Move

/-!
# Piecewise affine maps with controlled rational coefficients

Tools for the principle of integrality in Section 4 of [Alex]. The maps of Step 3 are built by
cones, compositions and sections. Their coefficients are followed here by a weight.

* `IsQ A x`: the real `x` is `p / q` with integers `0 < q ≤ A` and `|p| ≤ A`.
* `Wt Q k x`: `IsQ ((2 * Q) ^ k / 2) x`. The weights add under sums, products and quotients, and
  a rational bounded by `Q` has weight one.
* `affFn c`, `affMap M`: the affine function and the affine map with real coefficients.
* `IsRatPW Q k n H A`: `A` is covered by at most `n` closed sets on which `H` is an affine map whose
  coefficients have weight `k`.
* `IsRatPW.comp`, `IsRatPW.union`, `IsRatPW.vslice`: compositions, unions, sections.
* `ConeBody.ratPW`: a map that is a cone over a map `g` of the shell. On the cone over a piece
  where `g` is the affine map `G`, it is `G + (f - 1) • (G p - q)`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-! ### Rational numbers with a weight -/

/-- `x = p / q` with integers `0 < q ≤ A` and `|p| ≤ A`. -/
def IsQ (A x : ℝ) : Prop := ∃ p q : ℤ, 0 < q ∧ (q : ℝ) ≤ A ∧ |(p : ℝ)| ≤ A ∧ (q : ℝ) * x = p

theorem IsQ.mono {A A' x : ℝ} (h : IsQ A x) (hA : A ≤ A') : IsQ A' x := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  exact ⟨p, q, h1, h2.trans hA, h3.trans hA, h4⟩

theorem IsQ.one_le {A x : ℝ} (h : IsQ A x) : 1 ≤ A := by
  obtain ⟨p, q, h1, h2, -, -⟩ := h
  have : (1 : ℝ) ≤ q := by exact_mod_cast h1
  linarith

theorem IsQ.add {A B x y : ℝ} (h : IsQ A x) (h' : IsQ B y) : IsQ (2 * A * B) (x + y) := by
  have hA := h.one_le
  have hB := h'.one_le
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  obtain ⟨p', q', h1', h2', h3', h4'⟩ := h'
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast h1
  have hq' : (1 : ℝ) ≤ q' := by exact_mod_cast h1'
  refine ⟨p * q' + p' * q, q * q', mul_pos h1 h1', ?_, ?_, ?_⟩
  · push_cast; nlinarith
  · push_cast
    calc |(p : ℝ) * q' + p' * q| ≤ |(p : ℝ) * q'| + |(p' : ℝ) * q| := abs_add_le _ _
      _ = |(p : ℝ)| * q' + |(p' : ℝ)| * q := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q'),
            abs_of_pos (by linarith : (0 : ℝ) < q)]
      _ ≤ A * B + B * A := by
          have := abs_nonneg (p : ℝ)
          have := abs_nonneg (p' : ℝ)
          gcongr
      _ = 2 * A * B := by ring
  · push_cast; linear_combination (q' : ℝ) * h4 + (q : ℝ) * h4'

theorem IsQ.mul {A B x y : ℝ} (h : IsQ A x) (h' : IsQ B y) : IsQ (A * B) (x * y) := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  obtain ⟨p', q', h1', h2', h3', h4'⟩ := h'
  have hq : (0 : ℝ) < q := by exact_mod_cast h1
  have hq' : (0 : ℝ) < q' := by exact_mod_cast h1'
  refine ⟨p * p', q * q', mul_pos h1 h1', ?_, ?_, ?_⟩
  · push_cast; exact mul_le_mul h2 h2' hq'.le (hq.le.trans h2)
  · push_cast
    rw [abs_mul]
    exact mul_le_mul h3 h3' (abs_nonneg _) ((abs_nonneg _).trans h3)
  · push_cast; linear_combination (q' : ℝ) * y * h4 + (p : ℝ) * h4'

theorem IsQ.neg {A x : ℝ} (h : IsQ A x) : IsQ A (-x) := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  refine ⟨-p, q, h1, h2, ?_, ?_⟩
  · push_cast; rwa [abs_neg]
  · push_cast; linear_combination -h4

theorem IsQ.inv {A x : ℝ} (h : IsQ A x) : IsQ A x⁻¹ := by
  have hA := h.one_le
  obtain ⟨p, q, h1, h2, h3, h4⟩ := h
  have hq : (0 : ℝ) < q := by exact_mod_cast h1
  rcases lt_trichotomy p 0 with hp | hp | hp
  · have hp' : (p : ℝ) < 0 := by exact_mod_cast hp
    have hx : x ≠ 0 := fun e => by rw [e, mul_zero] at h4; linarith
    refine ⟨-q, -p, neg_pos.2 hp, ?_, ?_, ?_⟩
    · push_cast; exact (neg_le_abs _).trans h3
    · push_cast; rwa [abs_neg, abs_of_pos hq]
    · push_cast; field_simp; linarith
  · have hx : x = 0 := by
      rw [hp, Int.cast_zero] at h4
      exact (mul_eq_zero.1 h4).resolve_left hq.ne'
    exact ⟨0, 1, one_pos, by simpa using hA, by simpa using (zero_le_one.trans hA), by simp [hx]⟩
  · have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hx : x ≠ 0 := fun e => by rw [e, mul_zero] at h4; linarith
    refine ⟨q, p, hp, (le_abs_self _).trans h3, by rwa [abs_of_pos hq], ?_⟩
    field_simp; linarith

/-- The rational `x` has weight `k` with respect to `Q`. -/
def Wt (Q : ℝ) (k : ℕ) (x : ℝ) : Prop := IsQ ((2 * Q) ^ k / 2) x

section Wt

variable {Q x y : ℝ} {k k' : ℕ}

theorem Wt.mono (h : Wt Q k x) (hQ : 1 ≤ Q) (hk : k ≤ k') : Wt Q k' x :=
  IsQ.mono h (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) hk) (by norm_num))

theorem Wt.add (h : Wt Q k x) (h' : Wt Q k' y) : Wt Q (k + k') (x + y) := by
  have := IsQ.add h h'
  unfold Wt
  convert this using 1
  rw [pow_add]; ring

theorem Wt.mul (h : Wt Q k x) (h' : Wt Q k' y) : Wt Q (k + k') (x * y) := by
  refine (IsQ.mul h h').mono ?_
  have h1 := IsQ.one_le h
  have h2 := IsQ.one_le h'
  rw [pow_add]
  nlinarith

theorem Wt.neg (h : Wt Q k x) : Wt Q k (-x) := IsQ.neg h

theorem Wt.inv (h : Wt Q k x) : Wt Q k x⁻¹ := IsQ.inv h

theorem Wt.sub (h : Wt Q k x) (h' : Wt Q k' y) : Wt Q (k + k') (x - y) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem Wt.div (h : Wt Q k x) (h' : Wt Q k' y) : Wt Q (k + k') (x / y) := by
  rw [div_eq_mul_inv]; exact h.mul h'.inv

theorem Wt.of_int (hQ : 1 ≤ Q) {n : ℤ} (hn : |(n : ℝ)| ≤ Q) : Wt Q 1 n :=
  ⟨n, 1, one_pos, by rw [pow_one]; push_cast; linarith, by rw [pow_one]; linarith, by simp⟩

theorem Wt.zero (hQ : 1 ≤ Q) : Wt Q 1 0 := by
  simpa using Wt.of_int hQ (n := 0) (by simpa using zero_le_one.trans hQ)

theorem Wt.one (hQ : 1 ≤ Q) : Wt Q 1 1 := by
  simpa using Wt.of_int hQ (n := 1) (by simpa using hQ)

theorem Wt.two (hQ : 1 ≤ Q) : Wt Q 2 2 := by
  have := (Wt.one hQ).add (Wt.one hQ)
  norm_num at this
  exact this

theorem Wt.pos (h : Wt Q k x) : 0 < k := by
  by_contra hk
  have h0 : k = 0 := by omega
  have := IsQ.one_le h
  rw [h0, pow_zero] at this
  norm_num at this

theorem Wt.sg (hQ : 1 ≤ Q) (ε : Bool) : Wt Q 1 (sg ε) := by
  rcases sg_cases ε with e | e <;> rw [e]
  · exact Wt.one hQ
  · exact (Wt.one hQ).neg

theorem Wt.natCast (hQ : 1 ≤ Q) (n : ℕ) : Wt Q (n + 1) (n : ℝ) := by
  induction n with
  | zero => simpa using Wt.zero hQ
  | succ n ih =>
    have := ih.add (Wt.one hQ)
    push_cast
    exact this

theorem Wt.finset_sum {α : Type*} (hQ : 1 ≤ Q) {s : Finset α} {f : α → ℝ}
    (h : ∀ a ∈ s, Wt Q k (f a)) : Wt Q (s.card * k + 1) (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Wt.zero hQ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    exact this.mono hQ (by ring_nf; omega)

end Wt

/-! ### Affine functions and affine maps -/

/-- The affine function with the coefficients `c`. -/
def affFn (c : Fin 4 → ℝ) (x : Sp 3) : ℝ := c 0 * x 0 + c 1 * x 1 + c 2 * x 2 + c 3

/-- The affine map with the coefficients `M`. -/
def affMap (M : Fin 3 → Fin 4 → ℝ) (x : Sp 3) : Sp 3 := fun i => affFn (M i) x

theorem continuous_affMap (M : Fin 3 → Fin 4 → ℝ) : Continuous (affMap M) := by
  unfold affMap affFn; fun_prop

theorem affMap_combo (M : Fin 3 → Fin 4 → ℝ) (x y : Sp 3) {s t : ℝ} (h : s + t = 1) :
    affMap M (s • x + t • y) = s • affMap M x + t • affMap M y := by
  funext i
  simp only [affMap, affFn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-M i 3) * h

theorem Wt.affFn {Q : ℝ} {k k' : ℕ} {c : Fin 4 → ℝ} {x : Sp 3} (hc : ∀ l, Wt Q k (c l))
    (hx : ∀ l, Wt Q k' (x l)) : Wt Q (4 * k + 3 * k') (affFn c x) := by
  have := ((((hc 0).mul (hx 0)).add ((hc 1).mul (hx 1))).add ((hc 2).mul (hx 2))).add (hc 3)
  have e : k + k' + (k + k') + (k + k') + k = 4 * k + 3 * k' := by ring
  rw [e] at this
  exact this

/-- An affine function of one coordinate. -/
theorem exists_affFn_coord {Q : ℝ} (hQ : 1 ≤ Q) {k : ℕ} (j : Fin 3) {α β : ℝ} (hα : Wt Q k α)
    (hβ : Wt Q k β) :
    ∃ c : Fin 4 → ℝ, (∀ l, Wt Q k (c l)) ∧ ∀ x : Sp 3, α * x j + β = affFn c x := by
  have z := (Wt.zero hQ).mono hQ hα.pos
  match j with
  | 0 =>
    refine ⟨![α, 0, 0, β], fun l => ?_, fun x => ?_⟩
    · fin_cases l
      exacts [hα, z, z, hβ]
    · change _ = α * x 0 + 0 * x 1 + 0 * x 2 + β
      ring
  | 1 =>
    refine ⟨![0, α, 0, β], fun l => ?_, fun x => ?_⟩
    · fin_cases l
      exacts [z, hα, z, hβ]
    · change _ = 0 * x 0 + α * x 1 + 0 * x 2 + β
      ring
  | 2 =>
    refine ⟨![0, 0, α, β], fun l => ?_, fun x => ?_⟩
    · fin_cases l
      exacts [z, z, hα, hβ]
    · change _ = 0 * x 0 + 0 * x 1 + α * x 2 + β
      ring

/-- The barycentre of at most four points. -/
theorem Wt.bar {Q : ℝ} (hQ : 1 ≤ Q) {k : ℕ} {s : Finset (Sp 3)} (hs : s.card ≤ 4)
    (h : ∀ v ∈ s, ∀ l, Wt Q k (v l)) (l : Fin 3) : Wt Q (4 * k + 21) (Alexander.bar s l) := by
  have e : Alexander.bar s l = ∑ v ∈ s, (s.card : ℝ)⁻¹ * v l := by
    unfold Alexander.bar
    rw [Finset.sum_apply]
    rfl
  rw [e]
  have h1 : ∀ v ∈ s, Wt Q (5 + k) ((s.card : ℝ)⁻¹ * v l) := fun v hv =>
    ((Wt.natCast hQ s.card).inv.mono hQ (by omega)).mul (h v hv l)
  refine (Wt.finset_sum hQ h1).mono hQ ?_
  have : s.card * (5 + k) ≤ 4 * (5 + k) := Nat.mul_le_mul_right _ hs
  omega

/-- The vertices of `T` and the coefficients of its barycentric coordinates have weight `k`. -/
structure RatCx (Q : ℝ) (k : ℕ) (T : SimplicialComplex ℝ (Sp 3)) : Prop where
  vx : ∀ s ∈ T.faces, ∀ v ∈ s, ∀ l, Wt Q k (v l)
  co : ∀ s ∈ T.faces, ∀ v ∈ s, ∃ c : Fin 4 → ℝ, (∀ l, Wt Q k (c l)) ∧
    ∀ y ∈ convexHull ℝ (s : Set (Sp 3)), coord T y v = affFn c y

/-- The coefficients of `G + (f - 1) • (G p - q)`. -/
def coneMat (M : Fin 3 → Fin 4 → ℝ) (c : Fin 4 → ℝ) (p q : Sp 3) : Fin 3 → Fin 4 → ℝ :=
  fun i => ![M i 0 + c 0 * (affFn (M i) p - q i), M i 1 + c 1 * (affFn (M i) p - q i),
    M i 2 + c 2 * (affFn (M i) p - q i), M i 3 + (c 3 - 1) * (affFn (M i) p - q i)]

theorem affMap_coneMat (M : Fin 3 → Fin 4 → ℝ) (c : Fin 4 → ℝ) (p q x : Sp 3) :
    affMap (coneMat M c p q) x = affMap M x + (affFn c x - 1) • (affMap M p - q) := by
  funext i
  change (M i 0 + c 0 * (affFn (M i) p - q i)) * x 0 + (M i 1 + c 1 * (affFn (M i) p - q i)) * x 1 +
    (M i 2 + c 2 * (affFn (M i) p - q i)) * x 2 + (M i 3 + (c 3 - 1) * (affFn (M i) p - q i)) =
    affFn (M i) x + (affFn c x - 1) * (affFn (M i) p - q i)
  unfold affFn
  ring

/-- The coefficients of a composition. -/
def mulMat (M' M : Fin 3 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  fun i => ![M' i 0 * M 0 0 + M' i 1 * M 1 0 + M' i 2 * M 2 0,
    M' i 0 * M 0 1 + M' i 1 * M 1 1 + M' i 2 * M 2 1,
    M' i 0 * M 0 2 + M' i 1 * M 1 2 + M' i 2 * M 2 2,
    M' i 0 * M 0 3 + M' i 1 * M 1 3 + M' i 2 * M 2 3 + M' i 3]

theorem affMap_mulMat (M' M : Fin 3 → Fin 4 → ℝ) (x : Sp 3) :
    affMap (mulMat M' M) x = affMap M' (affMap M x) := by
  funext i
  change (M' i 0 * M 0 0 + M' i 1 * M 1 0 + M' i 2 * M 2 0) * x 0 +
    (M' i 0 * M 0 1 + M' i 1 * M 1 1 + M' i 2 * M 2 1) * x 1 +
    (M' i 0 * M 0 2 + M' i 1 * M 1 2 + M' i 2 * M 2 2) * x 2 +
    (M' i 0 * M 0 3 + M' i 1 * M 1 3 + M' i 2 * M 2 3 + M' i 3) =
    M' i 0 * affFn (M 0) x + M' i 1 * affFn (M 1) x + M' i 2 * affFn (M 2) x + M' i 3
  unfold affFn
  ring

/-- The coefficients of the vertical extension of the section at the height `z`. -/
def sliceMat (M : Fin 3 → Fin 4 → ℝ) (z : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![M 0 0, M 0 1, 0, M 0 2 * z + M 0 3], ![M 1 0, M 1 1, 0, M 1 2 * z + M 1 3], ![0, 0, 1, 0]]

theorem affMap_sliceMat (M : Fin 3 → Fin 4 → ℝ) (z : ℝ) (x : Sp 3) :
    affMap (sliceMat M z) x = emb (pt (hor (affMap M (lev z x))) (x 2)) := by
  funext i
  fin_cases i
  · change M 0 0 * x 0 + M 0 1 * x 1 + 0 * x 2 + (M 0 2 * z + M 0 3) =
      M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * z + M 0 3
    ring
  · change M 1 0 * x 0 + M 1 1 * x 1 + 0 * x 2 + (M 1 2 * z + M 1 3) =
      M 1 0 * x 0 + M 1 1 * x 1 + M 1 2 * z + M 1 3
    ring
  · change 0 * x 0 + 0 * x 1 + 1 * x 2 + 0 = x 2
    ring

/-! ### Piecewise affine maps -/

/-- `A` is covered by at most `n` closed sets on which `H` is an affine map whose coefficients have
weight `k`. -/
def IsRatPW (Q : ℝ) (k : ℕ) (n : ℝ) (H : Sp 3 → Sp 3) (A : Set (Sp 3)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (P : κ → Set (Sp 3)) (M : κ → Fin 3 → Fin 4 → ℝ),
    (Fintype.card κ : ℝ) ≤ n ∧ A ⊆ ⋃ j, P j ∧ (∀ j, IsClosed (P j)) ∧
    (∀ j i l, Wt Q k (M j i l)) ∧ ∀ j, ∀ x ∈ P j ∩ A, H x = affMap (M j) x

section PW

variable {Q n n' : ℝ} {k k' : ℕ} {H H' : Sp 3 → Sp 3} {A A' : Set (Sp 3)}

theorem IsRatPW.mono (h : IsRatPW Q k n H A) (hQ : 1 ≤ Q) (hk : k ≤ k') (hn : n ≤ n')
    (hA : A' ⊆ A) : IsRatPW Q k' n' H A' := by
  obtain ⟨κ, i, P, M, h1, h2, h3, h4, h5⟩ := h
  exact ⟨κ, i, P, M, h1.trans hn, hA.trans h2, h3, fun j i l => (h4 j i l).mono hQ hk,
    fun j x hx => h5 j x ⟨hx.1, hA hx.2⟩⟩

theorem IsRatPW.congr (h : IsRatPW Q k n H A) (e : EqOn H' H A) : IsRatPW Q k n H' A := by
  obtain ⟨κ, i, P, M, h1, h2, h3, h4, h5⟩ := h
  exact ⟨κ, i, P, M, h1, h2, h3, h4, fun j x hx => (e hx.2).trans (h5 j x hx)⟩

/-- The identity. -/
theorem isRatPW_id (hQ : 1 ≤ Q) (A : Set (Sp 3)) : IsRatPW Q 1 1 id A := by
  refine ⟨Unit, inferInstance, fun _ => univ,
    fun _ => ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], by simp, fun _ _ => by simp,
    fun _ => isClosed_univ, fun _ i l => ?_, fun _ x _ => ?_⟩
  · fin_cases i <;> fin_cases l <;> first | exact Wt.one hQ | exact Wt.zero hQ
  · funext i
    fin_cases i <;> simp [affMap, affFn]

theorem isRatPW_empty (hn : 0 ≤ n) : IsRatPW Q k n H ∅ :=
  ⟨Empty, inferInstance, fun j => j.elim, fun j => j.elim, by simpa using hn,
    empty_subset _, fun j => j.elim, fun j => j.elim, fun j => j.elim⟩

/-- A finite union of closed sets. -/
theorem IsRatPW.iUnion {ι : Type} [Fintype ι] {A : ι → Set (Sp 3)}
    (h : ∀ i, IsRatPW Q k n H (A i)) (hA : ∀ i, IsClosed (A i)) :
    IsRatPW Q k (Fintype.card ι * n) H (⋃ i, A i) := by
  choose κ inst P M h1 h2 h3 h4 h5 using h
  refine ⟨(i : ι) × κ i, inferInstance, fun j => P j.1 j.2 ∩ A j.1, fun j => M j.1 j.2, ?_,
    fun x hx => ?_, fun j => (h3 j.1 j.2).inter (hA j.1), fun j => h4 j.1 j.2,
    fun j x hx => h5 j.1 j.2 x hx.1⟩
  · rw [Fintype.card_sigma]; push_cast
    calc ∑ i, (Fintype.card (κ i) : ℝ) ≤ ∑ _i : ι, n := Finset.sum_le_sum fun i _ => h1 i
      _ = Fintype.card ι * n := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h2 i hi)
    exact mem_iUnion.2 ⟨⟨i, j⟩, hj, hi⟩

theorem IsRatPW.union (h : IsRatPW Q k n H A) (h' : IsRatPW Q k n' H A') (hA : IsClosed A)
    (hA' : IsClosed A') : IsRatPW Q k (n + n') H (A ∪ A') := by
  obtain ⟨κ, i, P, M, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨κ', i', P', M', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim (fun j => P j ∩ A) fun j => P' j ∩ A',
    Sum.elim M M', ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]; push_cast; linarith
  · rintro x (hx | hx)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (h2 hx)
      exact mem_iUnion.2 ⟨Sum.inl j, hj, hx⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (h2' hx)
      exact mem_iUnion.2 ⟨Sum.inr j, hj, hx⟩
  · rintro (j | j)
    exacts [(h3 j).inter hA, (h3' j).inter hA']
  · rintro (j | j) i l
    exacts [h4 j i l, h4' j i l]
  · rintro (j | j) x ⟨hx, -⟩
    exacts [h5 j x hx, h5' j x hx]

/-- Two maps that are glued. -/
theorem IsRatPW.glue {f f' : Sp 3 → Sp 3} (h : IsRatPW Q k n f A) (h' : IsRatPW Q k n' f' A')
    (hA : IsClosed A) (hA' : IsClosed A') (e : EqOn H f A) (e' : EqOn H f' A') :
    IsRatPW Q k (n + n') H (A ∪ A') :=
  (h.congr e).union (h'.congr e') hA hA'

theorem IsRatPW.comp {g f : Sp 3 → Sp 3} {B : Set (Sp 3)} (hg : IsRatPW Q k' n' g B)
    (hf : IsRatPW Q k n f A) (hm : MapsTo f A B) (hQ : 1 ≤ Q) :
    IsRatPW Q (3 * k + 4 * k') (n * n') (g ∘ f) A := by
  obtain ⟨κ, i, P, M, h1, h2, h3, h4, h5⟩ := hf
  obtain ⟨κ', i', P', M', h1', h2', h3', h4', h5'⟩ := hg
  refine ⟨κ × κ', inferInstance, fun j => P j.1 ∩ affMap (M j.1) ⁻¹' P' j.2,
    fun j => mulMat (M' j.2) (M j.1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod]; push_cast
    exact mul_le_mul h1 h1' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h1)
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h2 hx)
    obtain ⟨j', hj'⟩ := mem_iUnion.1 (h2' (hm hx))
    refine mem_iUnion.2 ⟨(j, j'), hj, ?_⟩
    change affMap (M j) x ∈ P' j'
    rw [← h5 j x ⟨hj, hx⟩]; exact hj'
  · exact fun j => (h3 j.1).inter ((h3' j.2).preimage (continuous_affMap _))
  · intro j i l
    have b := fun l => (((h4' j.2 i 0).mul (h4 j.1 0 l)).add
      ((h4' j.2 i 1).mul (h4 j.1 1 l))).add ((h4' j.2 i 2).mul (h4 j.1 2 l))
    have b' := fun l => (b l).mono hQ (by omega : k' + k + (k' + k) + (k' + k) ≤ 3 * k + 4 * k')
    have b3 := ((b 3).add (h4' j.2 i 3)).mono hQ
      (by omega : k' + k + (k' + k) + (k' + k) + k' ≤ 3 * k + 4 * k')
    fin_cases l
    exacts [b' 0, b' 1, b' 2, b3]
  · rintro j x ⟨⟨hx, hx'⟩, hxA⟩
    have e := h5 j.1 x ⟨hx, hxA⟩
    change g (f x) = _
    rw [affMap_mulMat, e, h5' j.2 _ ⟨hx', e ▸ hm hxA⟩]

/-- The vertical extension of the section at a rational height. -/
theorem IsRatPW.vslice (h : IsRatPW Q k n H A) {z : ℝ} {kz : ℕ} (hz : Wt Q kz z)
    (hA : ∀ x ∈ A', lev z x ∈ A) (hQ : 1 ≤ Q) :
    IsRatPW Q (2 * k + kz + 1) n (fun x => emb (pt (hor (H (lev z x))) (x 2))) A' := by
  obtain ⟨κ, i, P, M, h1, h2, h3, h4, h5⟩ := h
  refine ⟨κ, i, fun j => lev z ⁻¹' P j, fun j => sliceMat (M j) z, h1, fun x hx => ?_,
    fun j => (h3 j).preimage (continuous_lev z), fun j i l => ?_, fun j x hx => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (h2 (hA x hx))
    exact mem_iUnion.2 ⟨j, hj⟩
  · have a := fun i => (((h4 j i 2).mul hz).add (h4 j i 3)).mono hQ
      (by omega : k + kz + k ≤ 2 * k + kz + 1)
    have b := fun i l => (h4 j i l).mono hQ (by omega : k ≤ 2 * k + kz + 1)
    have z0 := (Wt.zero hQ).mono hQ (by omega : 1 ≤ 2 * k + kz + 1)
    have z1 := (Wt.one hQ).mono hQ (by omega : 1 ≤ 2 * k + kz + 1)
    fin_cases i <;> fin_cases l
    exacts [b 0 0, b 0 1, z0, a 0, b 1 0, b 1 1, z0, a 1, z0, z0, z1, z0]
  · rw [affMap_sliceMat, ← h5 j _ ⟨hx.1, hA x hx.2⟩]

end PW

/-! ### Cones -/

section Cone

variable {ι : Type} {X : Set (Sp 3)} {p q : Sp 3} {f : ι → Sp 3 → ℝ} {Λ Δ : ℝ}

theorem ConeBody.isCompact_face (h : ConeBody X p f Λ Δ) (i : ι) : IsCompact (faceOf X f i) := by
  have c : ContinuousOn (f i) X := by
    refine LipschitzOnWith.continuousOn (K := Real.toNNReal Λ)
      (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal']
    exact (h.lip i x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact h.compact.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed h.compact.isClosed (isClosed_singleton (x := (1 : ℝ))))
    inter_subset_left

/-- **A cone over a piecewise affine map.** The map `F` sends the segment from `p` to a point `y`
of the shell onto the segment from `q` to `g y`. -/
theorem ConeBody.ratPW [Fintype ι] (h : ConeBody X p f Λ Δ) (hne : (shellOf X f).Nonempty)
    {F g : Sp 3 → Sp 3}
    (hF : ∀ y ∈ shellOf X f, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → F (p + t • (y - p)) = q + t • (g y - q))
    {Q n : ℝ} (hQ : 1 ≤ Q) {k k₁ k₂ k₃ : ℕ}
    (hf : ∀ i, ∃ c : Fin 4 → ℝ, (∀ l, Wt Q k₁ (c l)) ∧ ∀ x ∈ X, f i x = affFn c x)
    (hp : ∀ l, Wt Q k₂ (p l)) (hq : ∀ l, Wt Q k₃ (q l))
    (hg : ∀ i, IsRatPW Q k n g (faceOf X f i)) :
    IsRatPW Q (5 * k + k₁ + 3 * k₂ + k₃ + 1) (Fintype.card ι * n) F X := by
  choose c hc hfc using hf
  choose κ inst P M hcard hcov hcl hW hM using hg
  have key : ∀ x ∈ X, ∃ y ∈ shellOf X f, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = p + t • (y - p) := by
    intro x hx
    by_cases e : x = p
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, 0, le_rfl, zero_le_one, by rw [e, zero_smul, add_zero]⟩
    · obtain ⟨r, r0, r1, y, hy, hi, e'⟩ := h.exit x hx e
      exact ⟨y, ⟨hy, hi⟩, r, r0.le, r1, e'⟩
  refine ⟨(i : ι) × κ i, inferInstance,
    fun j => (fun z : ℝ × Sp 3 => p + z.1 • (z.2 - p)) ''
      (Icc (0 : ℝ) 1 ×ˢ (P j.1 j.2 ∩ faceOf X f j.1)),
    fun j => coneMat (M j.1 j.2) (c j.1) p q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]; push_cast
    calc ∑ i, (Fintype.card (κ i) : ℝ) ≤ ∑ _i : ι, n := Finset.sum_le_sum fun i _ => hcard i
      _ = Fintype.card ι * n := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  · intro x hx
    obtain ⟨y, ⟨hy, i, hi⟩, t, t0, t1, e⟩ := key x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov i (⟨hy, hi⟩ : y ∈ faceOf X f i))
    exact mem_iUnion.2 ⟨⟨i, j⟩, (t, y), ⟨⟨t0, t1⟩, hj, hy, hi⟩, e.symm⟩
  · intro j
    refine ((isCompact_Icc.prod ((h.isCompact_face j.1).inter_left (hcl j.1 j.2))).image
      ?_).isClosed
    fun_prop
  · intro j i l
    have w := (Wt.affFn (hW j.1 j.2 i) hp).sub (hq i)
    have a := fun l => ((hW j.1 j.2 i l).add ((hc j.1 l).mul w)).mono hQ
      (by omega : k + (k₁ + (4 * k + 3 * k₂ + k₃)) ≤ 5 * k + k₁ + 3 * k₂ + k₃ + 1)
    have a3 := ((hW j.1 j.2 i 3).add (((hc j.1 3).sub (Wt.one hQ)).mul w)).mono hQ
      (by omega : k + (k₁ + 1 + (4 * k + 3 * k₂ + k₃)) ≤ 5 * k + k₁ + 3 * k₂ + k₃ + 1)
    fin_cases l
    exacts [a 0, a 1, a 2, a3]
  · rintro j x ⟨⟨⟨t, y⟩, ⟨⟨t0, t1⟩, hyP, hyX, hyi⟩, rfl⟩, hx⟩
    have t0 : 0 ≤ t := t0
    have t1 : t ≤ 1 := t1
    beta_reduce at hx ⊢
    have e1 : f j.1 (p + t • (y - p)) = t := by
      rw [h.value hyX t0 t1, hyi, mul_one]
    have e2 : p + t • (y - p) = (1 - t) • p + t • y := by module
    rw [hF y ⟨hyX, j.1, hyi⟩ t t0 t1, hM j.1 j.2 y ⟨hyP, hyX, hyi⟩, affMap_coneMat,
      ← hfc j.1 _ hx, e1, e2, affMap_combo _ _ _ (by ring)]
    module

end Cone

end DetCofPos.Alexander
