import DetCofPos.RT.Frames

/-!
# The immersed torus, and the homotopies between its derivative and simpler maps

`tor (y) = ((2 + cos 4πy₀) cos 4πy₁, (2 + cos 4πy₀) sin 4πy₁, sin 4πy₀)` is the torus of revolution
run through twice in each direction.

* `fderiv_tor`: its derivative is `qmap (torQ y) (torD y)`, with `torQ` a `ℤ²`-periodic family of
  unit quaternions.
* `fHtpy_tor`: the derivative of `tor` is homotopic to that of `y ↦ tor (2y)`.
* `fHtpy_incl`: the inclusion `y ↦ (y, 0)` and `y ↦ (y, 0) + c tor (y)` have homotopic derivatives,
  if `c` is large enough.
-/

open Set Function Filter Topology
open scoped ContDiff

namespace DetCofPos

/-- The torus of revolution, run through twice in each direction. -/
noncomputable def tor (y : Sp 2) : Tgt 3 :=
  ![(2 + Real.cos (4 * Real.pi * y 0)) * Real.cos (4 * Real.pi * y 1),
    (2 + Real.cos (4 * Real.pi * y 0)) * Real.sin (4 * Real.pi * y 1),
    Real.sin (4 * Real.pi * y 0)]

/-- The quaternion of the frame of `tor`. -/
noncomputable def torQ (y : Sp 2) : Fin 4 → ℝ :=
  ![Real.cos (2 * Real.pi * y 1) * Real.cos (2 * Real.pi * y 0),
    Real.sin (2 * Real.pi * y 1) * Real.sin (2 * Real.pi * y 0),
    -(Real.cos (2 * Real.pi * y 1) * Real.sin (2 * Real.pi * y 0)),
    Real.sin (2 * Real.pi * y 1) * Real.cos (2 * Real.pi * y 0)]

/-- The lengths of the two vectors of the frame of `tor`. -/
noncomputable def torD (y : Sp 2) : Sp 2 :=
  ![4 * Real.pi, 4 * Real.pi * (2 + Real.cos (4 * Real.pi * y 0))]

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun y : Sp 2 => y i :=
  contDiff_apply ℝ ℝ i

theorem contDiff_tor : ContDiff ℝ ∞ tor := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun y : Sp 2 => 4 * Real.pi * y i := fun i =>
    contDiff_const.mul (contDiff_coord i)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_const.add (h 0).cos).mul (h 1).cos
  · exact (contDiff_const.add (h 0).cos).mul (h 1).sin
  · exact (h 0).sin

theorem contDiff_torQ : ContDiff ℝ ∞ torQ := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun y : Sp 2 => 2 * Real.pi * y i := fun i =>
    contDiff_const.mul (contDiff_coord i)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact (h 1).cos.mul (h 0).cos
  · exact (h 1).sin.mul (h 0).sin
  · exact ((h 1).cos.mul (h 0).sin).neg
  · exact (h 1).sin.mul (h 0).cos

theorem contDiff_torD : ContDiff ℝ ∞ torD := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul (contDiff_coord 0)).cos)

theorem torD_pos (y : Sp 2) (i : Fin 2) : 0 < torD y i := by
  have h := Real.neg_one_le_cos (4 * Real.pi * y 0)
  have hp := Real.pi_pos
  fin_cases i
  · change 0 < 4 * Real.pi; positivity
  · exact mul_pos (by positivity) (by linarith)

theorem cos_add_int (k : ℕ) (x : ℝ) (n : ℤ) :
    Real.cos (2 * k * Real.pi * (x + n)) = Real.cos (2 * k * Real.pi * x) := by
  have h : 2 * k * Real.pi * (x + n) = 2 * k * Real.pi * x + ((k * n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi]

theorem sin_add_int (k : ℕ) (x : ℝ) (n : ℤ) :
    Real.sin (2 * k * Real.pi * (x + n)) = Real.sin (2 * k * Real.pi * x) := by
  have h : 2 * k * Real.pi * (x + n) = 2 * k * Real.pi * x + ((k * n : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_int_mul_two_pi]

theorem tor_add (v : Fin 2 → ℤ) (y : Sp 2) : tor (y + iv v) = tor y := by
  have h1 := cos_add_int 2; have h2 := sin_add_int 2
  norm_num at h1 h2
  simp only [tor, Pi.add_apply, iv, h1, h2]

theorem torQ_add (v : Fin 2 → ℤ) (y : Sp 2) : torQ (y + iv v) = torQ y := by
  have h1 := cos_add_int 1; have h2 := sin_add_int 1
  norm_num at h1 h2
  simp only [torQ, Pi.add_apply, iv, h1, h2]

theorem torD_add (v : Fin 2 → ℤ) (y : Sp 2) : torD (y + iv v) = torD y := by
  have h1 := cos_add_int 2
  norm_num at h1
  simp only [torD, Pi.add_apply, iv, h1]

theorem cos_four (x : ℝ) : Real.cos (4 * Real.pi * x)
    = Real.cos (2 * Real.pi * x) ^ 2 - Real.sin (2 * Real.pi * x) ^ 2 := by
  rw [show 4 * Real.pi * x = 2 * (2 * Real.pi * x) by ring, Real.cos_two_mul']

theorem sin_four (x : ℝ) : Real.sin (4 * Real.pi * x)
    = 2 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * x) := by
  rw [show 4 * Real.pi * x = 2 * (2 * Real.pi * x) by ring, Real.sin_two_mul]

theorem N1_torQ (y : Sp 2) : N1 (torQ y) =
    ![-(Real.sin (4 * Real.pi * y 0) * Real.cos (4 * Real.pi * y 1)),
      -(Real.sin (4 * Real.pi * y 0) * Real.sin (4 * Real.pi * y 1)),
      Real.cos (4 * Real.pi * y 0)] := by
  have h0 := Real.sin_sq_add_cos_sq (2 * Real.pi * y 0)
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * y 1)
  rw [N1, cos_four, cos_four, sin_four, sin_four]
  simp only [torQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  · ring
  · congr 1
    · ring
    · congr 1
      linear_combination (Real.cos (2 * Real.pi * y 0) ^ 2 - Real.sin (2 * Real.pi * y 0) ^ 2) * h1

theorem N2_torQ (y : Sp 2) : N2 (torQ y) =
    ![-Real.sin (4 * Real.pi * y 1), Real.cos (4 * Real.pi * y 1), 0] := by
  have h0 := Real.sin_sq_add_cos_sq (2 * Real.pi * y 0)
  rw [N2, cos_four, sin_four]
  simp only [torQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  · linear_combination (-2 * Real.sin (2 * Real.pi * y 1) * Real.cos (2 * Real.pi * y 1)) * h0
  · congr 1
    · linear_combination (Real.cos (2 * Real.pi * y 1) ^ 2 - Real.sin (2 * Real.pi * y 1) ^ 2) * h0
    · congr 1
      ring

theorem hasFDerivAt_tor (y : Sp 2) : HasFDerivAt tor (qmap (torQ y) (torD y)) y := by
  have h : ∀ i : Fin 2, HasFDerivAt (fun y : Sp 2 => 4 * Real.pi * y i)
      ((4 * Real.pi) • (ContinuousLinearMap.proj i : Sp 2 →L[ℝ] ℝ)) y := fun i =>
    (hasFDerivAt_apply i y).const_mul (4 * Real.pi)
  refine hasFDerivAt_pi'' fun i => ?_
  fin_cases i
  · refine (((h 0).cos.const_add 2).mul (h 1).cos).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [qmap, N1_torQ, N2_torQ, torD]
    ring
  · refine (((h 0).cos.const_add 2).mul (h 1).sin).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [qmap, N1_torQ, N2_torQ, torD]
    ring
  · refine (h 0).sin.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [qmap, N1_torQ, N2_torQ, torD]
    ring

theorem fderiv_tor : fderiv ℝ tor = fun y => qmap (torQ y) (torD y) :=
  funext fun y => (hasFDerivAt_tor y).fderiv

/-- The segments from `torQ (y)` to the quaternion `1 + i` avoid `0`. -/
theorem seg_torQ (y : Sp 2) (s : ℝ) :
    (1 - s) • torQ y + s • (![1, 1, 0, 0] : Fin 4 → ℝ) ≠ 0 := by
  intro h
  have h0 := Real.sin_sq_add_cos_sq (2 * Real.pi * y 0)
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * y 1)
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, torQ, Fin.isValue, Matrix.smul_cons,
    smul_eq_mul, mul_neg, Matrix.smul_empty, mul_one, mul_zero, Pi.add_apply,
    Matrix.cons_val_zero, Pi.zero_apply] at e0
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, torQ, Fin.isValue, Matrix.smul_cons,
    smul_eq_mul, mul_neg, Matrix.smul_empty, mul_one, mul_zero, Pi.add_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at e1
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, torQ, Fin.isValue, Matrix.smul_cons,
    smul_eq_mul, mul_neg, Matrix.smul_empty, mul_one, mul_zero, Pi.add_apply, Matrix.cons_val,
    add_zero, Pi.zero_apply, neg_eq_zero, mul_eq_zero] at e2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, torQ, Fin.isValue, Matrix.smul_cons,
    smul_eq_mul, mul_neg, Matrix.smul_empty, mul_one, mul_zero, Pi.add_apply, Matrix.cons_val,
    add_zero, Pi.zero_apply, mul_eq_zero] at e3
  set c0 := Real.cos (2 * Real.pi * y 0)
  set s0 := Real.sin (2 * Real.pi * y 0)
  set c1 := Real.cos (2 * Real.pi * y 1)
  set s1 := Real.sin (2 * Real.pi * y 1)
  have hs1 : 1 - s ≠ 0 := by
    intro h'
    rw [h'] at e0
    linarith
  have f2 : c1 * s0 = 0 := by
    rcases e2 with h' | h' | h'
    · exact absurd h' hs1
    · rw [h']; ring
    · rw [h']; ring
  have f3 : s1 * c0 = 0 := by
    rcases e3 with h' | h' | h'
    · exact absurd h' hs1
    · rw [h']; ring
    · rw [h']; ring
  have f : c1 * c0 = s1 * s0 := by
    have : (1 - s) * (c1 * c0 - s1 * s0) = 0 := by linear_combination e0 - e1
    linarith [(mul_eq_zero.1 this).resolve_left hs1]
  have g : (c1 * c0) * (s1 * s0) = 0 := by linear_combination (s1 * c0) * f2
  have g1 : c1 * c0 = 0 := by rw [← f] at g; exact mul_self_eq_zero.1 g
  have g2 : s1 * s0 = 0 := by rw [← f]; exact g1
  have : (1 : ℝ) = 0 := by
    calc (1 : ℝ) = (s0 ^ 2 + c0 ^ 2) * (s1 ^ 2 + c1 ^ 2) := by rw [h0, h1]; ring
      _ = (s1 * s0) ^ 2 + (c1 * s0) ^ 2 + (s1 * c0) ^ 2 + (c1 * c0) ^ 2 := by ring
      _ = 0 := by rw [f2, f3, g1, g2]; ring
  norm_num at this

/-- The derivative of the inclusion `y ↦ (y, 0)`. -/
noncomputable def incl : Mat 3 2 := two ![1, 0, 0] ![0, 1, 0]

theorem incl_eq : incl = qmap ![1, 0, 1, 0] ![1 / 2, 1 / 2] := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  fin_cases i <;> simp [incl, qmap, N1, N2]
  all_goals ring

theorem ones_pos (i : Fin 2) : (0 : ℝ) < (![1, 1] : Sp 2) i := by fin_cases i <;> simp

/-- A map `qmap (q (y)) (d (y))` whose quaternions can be joined to `1 + i` is homotopic to a fixed
constant map. -/
theorem fHtpy_const {q : Sp 2 → Fin 4 → ℝ} {d : Sp 2 → Sp 2} (hq : ContDiff ℝ ∞ q)
    (hd : ContDiff ℝ ∞ d) (pq : ∀ v y, q (y + iv v) = q y) (pd : ∀ v y, d (y + iv v) = d y)
    (h0 : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • q y + s • (![1, 1, 0, 0] : Fin 4 → ℝ) ≠ 0)
    (hpos : ∀ y i, 0 < d y i) :
    ∃ G, FHtpy (fun y => qmap (q y) (d y)) (fun _ => qmap ![1, 1, 0, 0] ![1, 1]) G :=
  fHtpy_qmap hq contDiff_const hd contDiff_const pq (fun _ _ => rfl) pd (fun _ _ => rfl) h0 hpos
    fun _ i => ones_pos i

/-- The derivative of `tor` is homotopic to a fixed constant map. -/
theorem fHtpy_tor_const {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ G, FHtpy (fun y => c • fderiv ℝ tor ((k : ℝ) • y))
      (fun _ => qmap ![1, 1, 0, 0] ![1, 1]) G := by
  have hk : ∀ (v : Fin 2 → ℤ) (y : Sp 2), (k : ℝ) • (y + iv v)
      = (k : ℝ) • y + iv (fun i => k * v i) := by
    intro v y; funext i; simp [iv, mul_add]
  have hkc : ContDiff ℝ ∞ fun y : Sp 2 => (k : ℝ) • y := contDiff_const_smul _
  obtain ⟨G, hG⟩ := fHtpy_const (q := fun y => torQ ((k : ℝ) • y))
    (d := fun y => c • torD ((k : ℝ) • y)) (contDiff_torQ.comp hkc)
    (contDiff_const.fun_smul (contDiff_torD.comp hkc)) (fun v y => by rw [hk, torQ_add])
    (fun v y => by rw [hk, torD_add]) (fun y s _ => seg_torQ _ s)
    (fun y i => mul_pos hc (torD_pos _ i))
  refine ⟨G, ?_⟩
  have e : (fun y => c • fderiv ℝ tor ((k : ℝ) • y))
      = fun y => qmap (torQ ((k : ℝ) • y)) (c • torD ((k : ℝ) • y)) := by
    funext y
    rw [fderiv_tor]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [qmap, smul_smul, mul_left_comm]
  rwa [e]

theorem fHtpy_incl_const :
    ∃ G, FHtpy (fun _ => incl) (fun _ => qmap ![1, 1, 0, 0] ![1, 1]) G := by
  rw [incl_eq]
  refine fHtpy_const contDiff_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ s hs h => ?_) (fun _ i => by fin_cases i <;> simp)
  have e0 := congrFun h 0
  simp at e0

/-- **First homotopy.** The derivatives of `tor` and of `y ↦ tor (2y)` are homotopic. -/
theorem fHtpy_tor :
    ∃ G, FHtpy (fderiv ℝ tor) (fun y => (2 : ℝ) • fderiv ℝ tor ((2 : ℝ) • y)) G := by
  obtain ⟨G, hG⟩ := fHtpy_tor_const one_pos 1
  obtain ⟨G', hG'⟩ := fHtpy_tor_const two_pos 2
  have h := hG.trans hG'.symm
  simp only [one_smul, Nat.cast_one, Nat.cast_ofNat] at h
  exact ⟨_, h⟩

/-- **Second homotopy.** If `s incl + c D tor` is injective for `0 ≤ s ≤ 1`, the derivatives of the
inclusion and of `y ↦ (y, 0) + c tor (y)` are homotopic. -/
theorem fHtpy_incl {c : ℝ} (hc : 0 < c)
    (hinj : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1, Injective (s • incl + c • fderiv ℝ tor y)) :
    ∃ G, FHtpy (fun _ => incl) (fun y => incl + c • fderiv ℝ tor y) G := by
  obtain ⟨G, hG⟩ := fHtpy_incl_const
  obtain ⟨G', hG'⟩ := fHtpy_tor_const hc 1
  simp only [one_smul, Nat.cast_one] at hG'
  have h1 : ContDiff ℝ ∞ fun y => c • fderiv ℝ tor y := hG'.smooth_left
  have h2 : ∀ (v : Fin 2 → ℤ) (y : Sp 2), c • fderiv ℝ tor (y + iv v) = c • fderiv ℝ tor y := by
    intro v y; rw [fderiv_tor]; simp only [torQ_add, torD_add]
  have h3 := fHtpy_add h1 (contDiff_const (c := incl)) h2 (fun _ _ => rfl) (fun y s hs => by
    rw [add_comm]; exact hinj y s hs)
  have h4 := (hG.trans hG'.symm).trans h3.symm
  have e : (fun y => c • fderiv ℝ tor y + incl) = fun y => incl + c • fderiv ℝ tor y := by
    funext y; rw [add_comm]
  rw [e] at h4
  exact ⟨_, h4⟩

end DetCofPos
