import DetCofPos.Paper.WeightedForm

/-!
# A finite frame-indifferent function

`psi k` is the function `ψ` of Example 3. It depends on `Gᵀ G` and on `max (0, - det G)`.
`exists_psi` proves that for some `k` it is bounded from below, that `ψ (I + X) ≥ Lam X` for every
matrix `X`, and that the mean of `ψ` over the eight matrices `I + η X₀ (e, s, t)` is negative.
The inequality holds near `0` by a Taylor expansion, for large `X` by the growth of `|E|³`, and
in the remaining compact set because the rotations are the zeros of `VG`.
-/

open Filter Topology Set Function

namespace DetCofPos.Paper

/-- The strain `E (G) = (Gᵀ G - I) / 2`. -/
noncomputable def EG (G : M3) : M3 := (1 / 2 : ℝ) • (G.transpose * G - 1)

/-- The symmetric part. -/
noncomputable def symM (X : M3) : M3 := (1 / 2 : ℝ) • (X + X.transpose)

/-- The quadratic form `a` of Example 3. -/
def aE (E : M3) : ℝ :=
  8 * E 1 1 ^ 2 + E 2 2 ^ 2 + 20 * E 0 1 ^ 2 + 16 * E 1 2 ^ 2 - 18 * (E 0 0 * E 1 1) -
    12 * (E 1 1 * E 2 2) - 4 * (E 2 2 * E 0 0)

/-- `E ↦ tr (S E)` with `S = diag (4, -4, 0) + I / 20`. -/
noncomputable def trS (E : M3) : ℝ :=
  (4 + 1 / 20) * E 0 0 + (-4 + 1 / 20) * E 1 1 + 1 / 20 * E 2 2

/-- The penalty. -/
noncomputable def VG (G : M3) : ℝ := frob (EG G) ^ 3 + max 0 (-G.det)

/-- The function `ψ` of Example 3. -/
noncomputable def psi (k : ℝ) (G : M3) : ℝ := aE (EG G) + 2 * trS (EG G) + k * VG G

/-- The function `Λ` of Example 3. -/
noncomputable def Lam (X : M3) : ℝ :=
  2 * trS X + quadR X - 8 * (X 1 1 * X 2 2 - X 1 2 * X 2 1) - 10 * (X 0 0 * X 1 1 - X 0 1 * X 1 0)

/-- The function `b` of Example 3. -/
noncomputable def bX (X : M3) : ℝ := aE (EG (1 + X)) + 2 * trS (EG (1 + X)) - Lam X

theorem EG_apply (G : M3) (i j : Fin 3) :
    EG G i j = 1 / 2 * (G 0 i * G 0 j + G 1 i * G 1 j + G 2 i * G 2 j - (1 : M3) i j) := by
  simp [EG, Matrix.mul_apply, Fin.sum_univ_three]

theorem EG_add (X : M3) (i j : Fin 3) : EG (1 + X) i j = symM X i j +
    1 / 2 * (X 0 i * X 0 j + X 1 i * X 1 j + X 2 i * X 2 j) := by
  rw [EG_apply]
  fin_cases i <;> fin_cases j <;> simp [symM] <;> ring

theorem frob_sq' (X : M3) : frob X ^ 2 = X 0 0 ^ 2 + X 0 1 ^ 2 + X 0 2 ^ 2 +
    (X 1 0 ^ 2 + X 1 1 ^ 2 + X 1 2 ^ 2) + (X 2 0 ^ 2 + X 2 1 ^ 2 + X 2 2 ^ 2) := by
  rw [frob_sq]; simp only [Fin.sum_univ_three]

/-- The decomposition of the form of Example 3. -/
theorem bX_eq (X : M3) : bX X = aE (EG (1 + X)) - aE (symM X) + 1 / 20 * frob X ^ 2 := by
  have h : 2 * trS (EG (1 + X)) - Lam X = - aE (symM X) + 1 / 20 * frob X ^ 2 := by
    rw [frob_sq']
    simp only [trS, EG_add, Lam, quadR, aE, symM, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [bX]; linarith

/-! ## The rotations -/

theorem aE_neg (E : M3) : aE (-E) = aE E := by simp [aE]

/-- The form `a` is nonpositive on the symmetric parts of `R - I`, for the rotations `R`. -/
theorem aE_rot {R : M3} (h1 : R.transpose * R = 1) (h2 : R.det = 1) : aE (symM (R - 1)) ≤ 0 := by
  have h1' : R * R.transpose = 1 := mul_eq_one_comm.1 h1
  have hadj : R.adjugate = R.transpose := by
    have h3 : R.adjugate * R = 1 := by rw [Matrix.adjugate_mul, h2, one_smul]
    calc R.adjugate = R.adjugate * (R * R.transpose) := by rw [h1', mul_one]
      _ = R.transpose := by rw [← mul_assoc, h3, one_mul]
  have r : ∀ i j, R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 = (1 : M3) i j := fun i j => by
    rw [← h1']; simp [Matrix.mul_apply, Fin.sum_univ_three]
  have r' : ∀ i j, R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = (1 : M3) i j := fun i j => by
    rw [← h1]; simp [Matrix.mul_apply, Fin.sum_univ_three]
  have ad : ∀ i j, R.adjugate i j = R j i := fun i j => by rw [hadj]; rfl
  have c2 := ad 2 2
  have c1 := ad 1 1
  have c0 := ad 0 0
  replace c2 : R 0 0 * R 1 1 - R 0 1 * R 1 0 = R 2 2 := by
    rw [← c2]; simp [Matrix.adjugate_fin_three]
  replace c1 : R 0 0 * R 2 2 - R 0 2 * R 2 0 = R 1 1 := by
    rw [← c1]; simp [Matrix.adjugate_fin_three]
  replace c0 : R 1 1 * R 2 2 - R 1 2 * R 2 1 = R 0 0 := by
    rw [← c0]; simp [Matrix.adjugate_fin_three]
  have r00 := r 0 0; have r11 := r 1 1; have r22 := r 2 2
  have s00 := r' 0 0; have s11 := r' 1 1; have s22 := r' 2 2
  rw [Matrix.one_apply_eq] at r00 r11 r22 s00 s11 s22
  obtain ⟨u, hu⟩ : ∃ u, u = (1 + R 0 0 - R 1 1 - R 2 2) / 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - R 0 0 + R 1 1 - R 2 2) / 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - R 0 0 - R 1 1 + R 2 2) / 2 := ⟨_, rfl⟩
  have e01 : ((R 0 1 + R 1 0) / 2) ^ 2 = u * v := by
    rw [hu, hv]; linear_combination (r00 + r11 - s22 - 2 * c2) / 4
  have e12 : ((R 1 2 + R 2 1) / 2) ^ 2 = v * w := by
    rw [hv, hw]; linear_combination (r11 + r22 - s00 - 2 * c0) / 4
  have e02 : ((R 0 2 + R 2 0) / 2) ^ 2 = u * w := by
    rw [hu, hw]; linear_combination (r00 + r22 - s11 - 2 * c1) / 4
  have p01 : 0 ≤ u * v := e01 ▸ sq_nonneg _
  have p12 : 0 ≤ v * w := e12 ▸ sq_nonneg _
  have p02 : 0 ≤ u * w := e02 ▸ sq_nonneg _
  have e : aE (symM (R - 1)) = 8 * (u + w) ^ 2 + (u + v) ^ 2 + 20 * (u * v) + 16 * (v * w) -
      18 * ((v + w) * (u + w)) - 12 * ((u + w) * (u + v)) - 4 * ((u + v) * (v + w)) := by
    rw [← e01, ← e12, hu, hv, hw]
    simp [aE, symM, Matrix.sub_apply]
    ring
  have e' : aE (symM (R - 1)) = -(3 * u ^ 2 + 3 * v ^ 2 + 10 * w ^ 2 + 12 * (u * v) +
      18 * (u * w) + 18 * (v * w)) := by rw [e]; ring
  rw [e']
  linarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]

/-! ## The bounds -/

theorem aE_diff {A B : M3} {r : ℝ} (hr : 0 ≤ r) (hA : ∀ i j, |A i j| ≤ r)
    (hB : ∀ i j, |B i j - A i j| ≤ r ^ 2 * (3 / 2)) : |aE B - aE A| ≤ 1000 * (r ^ 3 + r ^ 4) := by
  have key : ∀ i j k l, |B i j * B k l - A i j * A k l| ≤ 3 * r ^ 3 + 9 / 4 * r ^ 4 := by
    intro i j k l
    have e : B i j * B k l - A i j * A k l = A i j * (B k l - A k l) + (B i j - A i j) * A k l +
        (B i j - A i j) * (B k l - A k l) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have a1 := mul_le_mul (hA i j) (hB k l) (abs_nonneg _) hr
    have a2 := mul_le_mul (hB i j) (hA k l) (abs_nonneg _) (by positivity)
    have a3 := mul_le_mul (hB i j) (hB k l) (abs_nonneg _) (by positivity)
    nlinarith
  have h1 := abs_le.1 (key 1 1 1 1)
  have h2 := abs_le.1 (key 2 2 2 2)
  have h3 := abs_le.1 (key 0 1 0 1)
  have h4 := abs_le.1 (key 1 2 1 2)
  have h5 := abs_le.1 (key 0 0 1 1)
  have h6 := abs_le.1 (key 1 1 2 2)
  have h7 := abs_le.1 (key 2 2 0 0)
  have p3 : 0 ≤ r ^ 3 := by positivity
  have p4 : 0 ≤ r ^ 4 := by positivity
  rw [abs_le]
  simp only [aE, pow_two]
  constructor <;> nlinarith

theorem symM_le (X : M3) (i j : Fin 3) : |symM X i j| ≤ frob X := by
  have e : symM X i j = (X i j + X j i) / 2 := by simp [symM]; ring
  have h1 := abs_le.1 (abs_le_frob X i j)
  have h2 := abs_le.1 (abs_le_frob X j i)
  rw [e, abs_le]; constructor <;> linarith

theorem EG_sub_le (X : M3) (i j : Fin 3) :
    |EG (1 + X) i j - symM X i j| ≤ frob X ^ 2 * (3 / 2) := by
  have h : ∀ l, |X l i * X l j| ≤ frob X ^ 2 := fun l => by
    rw [abs_mul, pow_two]
    exact mul_le_mul (abs_le_frob X l i) (abs_le_frob X l j) (abs_nonneg _) (frob_nonneg _)
  have h0 := abs_le.1 (h 0); have h1 := abs_le.1 (h 1); have h2 := abs_le.1 (h 2)
  rw [EG_add, abs_le]; constructor <;> linarith

theorem bX_sub (X : M3) : |bX X - 1 / 20 * frob X ^ 2| ≤ 1000 * (frob X ^ 3 + frob X ^ 4) := by
  have := aE_diff (frob_nonneg X) (symM_le X) (EG_sub_le X)
  rw [bX_eq]; simpa using this

/-- The strain of a large matrix. -/
theorem frob_EG_ge (X : M3) : frob X ^ 2 / 6 - frob X ≤ frob (EG (1 + X)) := by
  have h := fun i => (abs_le.1 (abs_le_frob (EG (1 + X)) i i)).2
  have h' := fun i => (abs_le.1 (symM_le X i i)).1
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [EG_add] at h0 h1 h2
  have g0 := h' 0; have g1 := h' 1; have g2 := h' 2
  have := frob_sq' X
  nlinarith

theorem frob_EG_le (X : M3) : frob (EG (1 + X)) ≤ 3 * frob X + 9 / 2 * frob X ^ 2 := by
  have h : ∀ i j, |EG (1 + X) i j| ≤ frob X + 3 / 2 * frob X ^ 2 := fun i j => by
    have h1 := abs_le.1 (symM_le X i j)
    have h2 := abs_le.1 (EG_sub_le X i j)
    rw [abs_le]; constructor <;> linarith
  have h0 := frob_nonneg X
  set c := frob X + 3 / 2 * frob X ^ 2 with hc
  have c0 : 0 ≤ c := by positivity
  have h2 : ∀ i j, EG (1 + X) i j ^ 2 ≤ c ^ 2 := fun i j => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  have h3 : frob (EG (1 + X)) ^ 2 ≤ (3 * c) ^ 2 := by
    rw [frob_sq']
    linarith [h2 0 0, h2 0 1, h2 0 2, h2 1 0, h2 1 1, h2 1 2, h2 2 0, h2 2 1, h2 2 2]
  have := le_of_sq_le_sq h3 (by positivity)
  linarith

theorem VG_nonneg (G : M3) : 0 ≤ VG G :=
  add_nonneg (pow_nonneg (frob_nonneg _) _) (le_max_left _ _)

theorem continuous_EG : Continuous EG := by
  unfold EG
  have h : Continuous fun G : M3 => G.transpose * G := by fun_prop
  exact (h.sub continuous_const).const_smul (1 / 2 : ℝ)

theorem continuous_aE : Continuous aE := by
  unfold aE
  have : ∀ i a, Continuous fun X : M3 => X i a := fun i a => continuous_id.matrix_elem i a
  fun_prop

theorem continuous_trS : Continuous trS := by
  unfold trS
  have : ∀ i a, Continuous fun X : M3 => X i a := fun i a => continuous_id.matrix_elem i a
  fun_prop

theorem continuous_Lam : Continuous Lam := by
  unfold Lam trS quadR
  have : ∀ i a, Continuous fun X : M3 => X i a := fun i a => continuous_id.matrix_elem i a
  fun_prop

theorem continuous_VG : Continuous VG := by
  unfold VG
  exact ((continuous_frob.comp continuous_EG).pow 3).add
    (continuous_const.max (continuous_id.matrix_det).neg)

theorem continuous_psi (k : ℝ) : Continuous (psi k) := by
  unfold psi
  exact ((continuous_aE.comp continuous_EG).add
    ((continuous_trS.comp continuous_EG).const_mul 2)).add (continuous_VG.const_mul k)

theorem continuous_bX : Continuous bX := by
  unfold bX
  have h : Continuous fun X : M3 => EG (1 + X) := continuous_EG.comp (continuous_const.add
    continuous_id)
  exact ((continuous_aE.comp h).add ((continuous_trS.comp h).const_mul 2)).sub continuous_Lam

theorem eq_zero_of_frob {X : M3} (h : frob X = 0) : X = 0 := by
  ext i j
  have := abs_le_frob X i j
  rw [h] at this; exact abs_nonpos_iff.1 this

/-- The zeros of the penalty are the rotations, and `b` is positive there. -/
theorem bX_pos {X : M3} (h0 : 0 < frob X) (hV : VG (1 + X) = 0) : 0 < bX X := by
  have h1 : 0 ≤ frob (EG (1 + X)) ^ 3 := pow_nonneg (frob_nonneg _) _
  have h2 : 0 ≤ max 0 (-(1 + X).det) := le_max_left _ _
  rw [VG] at hV
  have h3 : frob (EG (1 + X)) = 0 := by
    have : frob (EG (1 + X)) ^ 3 = 0 := by linarith
    exact pow_eq_zero_iff (three_ne_zero) |>.1 this
  have h4 : 0 ≤ (1 + X).det := by
    have := le_max_right 0 (-(1 + X).det); linarith
  have hE := eq_zero_of_frob h3
  have h5 : (1 + X).transpose * (1 + X) = 1 := by
    have h6 : (1 / 2 : ℝ) • ((1 + X).transpose * (1 + X) - 1) = 0 := hE
    exact sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_left (by norm_num))
  have h7 : (1 + X).det = 1 := by
    have := congrArg Matrix.det h5
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    nlinarith
  have h8 := aE_rot h5 h7
  rw [add_sub_cancel_left] at h8
  rw [bX_eq, hE]
  have : aE 0 = 0 := by simp [aE]
  rw [this]
  have : 0 < frob X ^ 2 := by positivity
  linarith

/-- **The pointwise inequality.** -/
theorem exists_k : ∃ k ≥ 1, ∀ X : M3, 0 ≤ bX X + k * VG (1 + X) := by
  set r₀ : ℝ := 1 / 40001 with hr₀
  set K : Set M3 := {X | r₀ ≤ frob X ∧ frob X ≤ 12 ∧ bX X ≤ 0} with hK
  have hKc : IsCompact K := by
    have h1 : IsCompact (Set.pi univ fun _ : Fin 3 => Set.pi univ fun _ : Fin 3 =>
        Icc (-12 : ℝ) 12) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine h1.of_isClosed_subset ?_ fun X hX i _ j _ =>
      abs_le.1 ((abs_le_frob X i j).trans hX.2.1)
    exact (isClosed_le continuous_const continuous_frob).inter
      ((isClosed_le continuous_frob continuous_const).inter
        (isClosed_le continuous_bX continuous_const))
  have hcV : Continuous fun X : M3 => VG (1 + X) := continuous_VG.comp (continuous_const.add
    continuous_id)
  -- the compact set
  have hc : ∃ k : ℝ, ∀ X ∈ K, -bX X ≤ k * VG (1 + X) ∧ 0 ≤ k := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp [h]⟩
    obtain ⟨X₁, h1, h2⟩ := hKc.exists_isMinOn h hcV.continuousOn
    obtain ⟨X₂, h3, h4⟩ := hKc.exists_isMinOn h continuous_bX.continuousOn
    have hv : 0 < VG (1 + X₁) := by
      refine (VG_nonneg _).lt_of_ne fun h5 => ?_
      have := bX_pos (lt_of_lt_of_le (by norm_num) h1.1) h5.symm
      linarith [h1.2.2]
    refine ⟨-bX X₂ / VG (1 + X₁), fun X hX => ?_⟩
    have k0 : 0 ≤ -bX X₂ / VG (1 + X₁) := div_nonneg (by linarith [h3.2.2]) hv.le
    refine ⟨?_, k0⟩
    have h5 : VG (1 + X₁) ≤ VG (1 + X) := h2 hX
    have h6 : bX X₂ ≤ bX X := h4 hX
    have h7 := mul_le_mul_of_nonneg_left h5 k0
    rw [div_mul_cancel₀ _ hv.ne'] at h7
    linarith
  obtain ⟨k, hk⟩ := hc
  refine ⟨max k 0 + 12000000, by linarith [le_max_right k 0], fun X => ?_⟩
  have hV := VG_nonneg (1 + X)
  have hr := frob_nonneg X
  have h1 := abs_le.1 (bX_sub X)
  set r := frob X with hrd
  have hm := mul_nonneg (le_max_right k 0) hV
  rcases lt_or_ge r r₀ with h | h
  · -- near zero
    have h2 : 1000 * (r ^ 3 + r ^ 4) ≤ 1 / 20 * r ^ 2 := by
      have e : 1 / 20 * r ^ 2 - 1000 * (r ^ 3 + r ^ 4) = r ^ 2 * (1 / 20 - 1000 * (r + r ^ 2)) := by
        ring
      have : 0 ≤ 1 / 20 - 1000 * (r + r ^ 2) := by rw [hr₀] at h; nlinarith
      nlinarith [mul_nonneg (sq_nonneg r) this]
    nlinarith
  rcases le_or_gt r 12 with h' | h'
  · by_cases hb : bX X ≤ 0
    · have h2 := (hk X ⟨h, h', hb⟩).1
      have h3 := mul_le_mul_of_nonneg_right (le_max_left k 0) hV
      nlinarith
    · push Not at hb; nlinarith
  · -- large matrices
    have h2 := frob_EG_ge X
    rw [← hrd] at h2
    have h3 : r ^ 2 / 12 ≤ frob (EG (1 + X)) := by nlinarith
    have h4 : (r ^ 2 / 12) ^ 3 ≤ VG (1 + X) :=
      (pow_le_pow_left₀ (by positivity) h3 3).trans (le_add_of_nonneg_right (le_max_left _ _))
    have h5 : 1000 * (r ^ 3 + r ^ 4) ≤ 12000000 * (r ^ 2 / 12) ^ 3 := by
      have p3 : r ^ 3 ≤ r ^ 4 := by
        have : 0 ≤ r ^ 3 := by positivity
        nlinarith
      have p6 : r ^ 4 ≤ r ^ 6 := by
        have : 0 ≤ r ^ 4 := by positivity
        have e : r ^ 6 = r ^ 4 * r ^ 2 := by ring
        rw [e]; nlinarith
      have e : 12000000 * (r ^ 2 / 12) ^ 3 = 12000000 / 1728 * r ^ 6 := by ring
      rw [e]; nlinarith
    nlinarith [sq_nonneg r]

theorem Lam_le_psi {k : ℝ} (hk : ∀ X : M3, 0 ≤ bX X + k * VG (1 + X)) (X : M3) :
    Lam X ≤ psi k (1 + X) := by
  have := hk X
  rw [bX] at this; rw [psi]; linarith

theorem psi_mul {R : M3} (h1 : R.transpose * R = 1) (h2 : R.det = 1) (k : ℝ) (G : M3) :
    psi k (R * G) = psi k G := by
  have e : EG (R * G) = EG G := by
    rw [EG, EG, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.transpose, h1,
      Matrix.one_mul]
  rw [psi, psi, VG, VG, e, Matrix.det_mul, h2, one_mul]

/-- The lower bound. -/
theorem psi_ge {k : ℝ} (hk : 1 ≤ k) (G : M3) : -1000000 ≤ psi k G := by
  have hV := VG_nonneg G
  set E := EG G with hE
  have h : ∀ i j, |E i j| ≤ frob E := abs_le_frob E
  have h0 := frob_nonneg E
  have hp : ∀ i j k l, |E i j * E k l| ≤ frob E ^ 2 := fun i j k l => by
    rw [abs_mul, pow_two]; exact mul_le_mul (h i j) (h k l) (abs_nonneg _) h0
  have h1 : frob E ^ 3 ≤ VG G := le_add_of_nonneg_right (le_max_left _ _)
  have h2 : frob E ^ 3 ≤ k * VG G := h1.trans (le_mul_of_one_le_left hV hk)
  have a1 := (abs_le.1 (hp 0 0 1 1)).2
  have a2 := (abs_le.1 (hp 1 1 2 2)).2
  have a3 := (abs_le.1 (hp 2 2 0 0)).2
  have b0 := (abs_le.1 (h 0 0)).1
  have b1 := (abs_le.1 (h 1 1)).2
  have b2 := (abs_le.1 (h 2 2)).1
  have h3 : -(34 * frob E ^ 2) - 17 * frob E ≤ aE E + 2 * trS E := by
    simp only [aE, trS]
    nlinarith [sq_nonneg (E 1 1), sq_nonneg (E 2 2), sq_nonneg (E 0 1), sq_nonneg (E 1 2)]
  have h4 : 34 * frob E ^ 2 + 17 * frob E ≤ frob E ^ 3 + 1000000 := by
    rcases le_total (frob E) 40 with h5 | h5
    · have : 0 ≤ frob E ^ 3 := by positivity
      nlinarith
    · have e : frob E ^ 3 = frob E * frob E ^ 2 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right h5 (sq_nonneg (frob E))
      nlinarith
  rw [psi]; linarith

/-! ## The eight matrices -/

/-- The matrices `e D X₀ D` of Example 3, with `D = diag (1, s, t)`. -/
def X₀ (e s t : ℝ) : M3 :=
  !![e * 2, e * s * 4, e * t * 8; e * s, e * 2, e * (s * t); e * t, e * (s * t) * 8, e * 4]

theorem frob_X₀ {e s t : ℝ} (he : e ^ 2 = 1) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (η : ℝ) :
    frob (η • X₀ e s t) ^ 2 = 171 * η ^ 2 := by
  have : frob (η • X₀ e s t) ^ 2 = η ^ 2 * e ^ 2 * (24 + 17 * s ^ 2 + 65 * t ^ 2 +
      65 * s ^ 2 * t ^ 2) := by rw [frob_sq']; simp [X₀]; ring
  rw [this, he, hs, ht]; ring

theorem Lam_X₀ {e s t : ℝ} (he : e ^ 2 = 1) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (η : ℝ) :
    Lam (η • X₀ e s t) = e * (2 * trS (η • X₀ 1 1 1)) - 15 * η ^ 2 := by
  have : Lam (η • X₀ e s t) = e * (2 * trS (η • X₀ 1 1 1)) + η ^ 2 * e ^ 2 *
      (-64 + 25 * s ^ 2 + 4 * s ^ 2 * t ^ 2 + 4 * t ^ 2 - 64 + 64 * (s ^ 2 * t ^ 2) - 40 +
        40 * s ^ 2 + 16) := by
    simp [Lam, trS, quadR, X₀]; ring
  rw [this, he, hs, ht]; ring

theorem det_X₀ {e s t : ℝ} (he : e ^ 2 = 1) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) (η : ℝ) :
    (1 + η • X₀ e s t).det = 1 + e * (8 * η + 36 * η ^ 3) := by
  have : (1 + η • X₀ e s t).det = 1 + e * (8 * η) + η ^ 2 * e ^ 2 * (20 - 4 * s ^ 2 - 8 * t ^ 2 -
      8 * s ^ 2 * t ^ 2) + η ^ 3 * e * e ^ 2 * (16 - 16 * s ^ 2 - 16 * t ^ 2 +
        52 * s ^ 2 * t ^ 2) := by
    rw [Matrix.det_fin_three]; simp [X₀]; ring
  rw [this, he, hs, ht]; ring

theorem frob_one_sq : frob (1 : M3) ^ 2 = 3 := by rw [frob_sq']; simp; norm_num

/-- **The mean of `ψ` is negative.** -/
theorem exists_eta {k : ℝ} (hk : 1 ≤ k) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 100 ∧
    ∀ e s t : ℝ, e ^ 2 = 1 → s ^ 2 = 1 → t ^ 2 = 1 →
      psi k (1 + η • X₀ e s t) ≤ e * (2 * trS (η • X₀ 1 1 1)) - 6 * η ^ 2 := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (100000000 * k) := ⟨_, rfl⟩
  have h0 : 0 < η := by rw [hη]; positivity
  have h1 : 100000000 * (k * η) = 1 := by rw [hη]; field_simp
  have h2 : η ≤ 1 / 100000000 := by nlinarith
  refine ⟨η, h0, by linarith, fun e s t he hs ht => ?_⟩
  have f1 := frob_X₀ he hs ht η
  have f0 := frob_nonneg (η • X₀ e s t)
  have hd := det_X₀ he hs ht η
  have hL := Lam_X₀ he hs ht η
  have hb := (abs_le.1 (bX_sub (η • X₀ e s t))).2
  have hE := frob_EG_le (η • X₀ e s t)
  set r := frob (η • X₀ e s t) with hr
  have r1 : r ≤ 14 * η := by nlinarith
  have r2 : r ≤ 1 := by linarith
  have e1 : |e| = 1 := by
    rw [← sq_abs] at he
    nlinarith [abs_nonneg e]
  have hdet : 0 ≤ (1 + η • X₀ e s t).det := by
    rw [hd]
    have h3 : 8 * η + 36 * η ^ 3 ≤ 1 := by
      have : η ^ 3 ≤ η := by nlinarith [sq_nonneg η]
      linarith
    have h4 : 0 ≤ 8 * η + 36 * η ^ 3 := by positivity
    nlinarith [abs_le.1 e1.le]
  have hV : VG (1 + η • X₀ e s t) ≤ 1200000 * η ^ 3 := by
    rw [VG, max_eq_left (by linarith), add_zero]
    have h3 : frob (EG (1 + η • X₀ e s t)) ≤ 105 * η := by nlinarith
    refine (pow_le_pow_left₀ (frob_nonneg _) h3 3).trans ?_
    have : 0 < η ^ 3 := by positivity
    nlinarith
  have r3 : r ^ 3 ≤ 2744 * η ^ 3 := by
    refine (pow_le_pow_left₀ f0 r1 3).trans (le_of_eq (by ring))
  have r4 : r ^ 4 ≤ r ^ 3 := by
    have : 0 ≤ r ^ 3 := by positivity
    nlinarith
  have hkV := mul_le_mul_of_nonneg_left hV (by linarith : 0 ≤ k)
  have e2 : k * (1200000 * η ^ 3) = 12 / 1000 * η ^ 2 := by
    linear_combination (12 / 1000 * η ^ 2) * h1
  have e3 : 5488000 * η ^ 3 ≤ 6 / 100 * η ^ 2 := by
    have : 0 ≤ η ^ 2 := by positivity
    have e4 : η ^ 3 = η * η ^ 2 := by ring
    rw [e4]; nlinarith
  have hψ : psi k (1 + η • X₀ e s t) = Lam (η • X₀ e s t) + bX (η • X₀ e s t) +
      k * VG (1 + η • X₀ e s t) := by rw [psi, bX]; ring
  rw [hψ, hL]
  have : 0 ≤ η ^ 2 := by positivity
  linarith

end DetCofPos.Paper
