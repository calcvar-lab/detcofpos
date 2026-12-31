import DetCofPos.RT.Thick
import DetCofPos.RT.Torus

/-!
# The surfaces used at all scales

`Srf n`: two chains of surfaces, given by the chain lemma.

* `A j` goes from the plane `y ↦ (y, 0)` to `y ↦ (y, 0) + k tor (y)`;
* `B j` goes from the torus `tor` to `y ↦ tor (2y)`.

`S.fam b j e` is the surface `A j` if `b = false`, and `e (y, 0) + k B j (y)` if `b = true`. The
parameter `e ∈ [0, 1]` is the scale at which the surface is used.
`Srf.exists_const` gives the uniform estimates of all their thickenings.
-/

open Set Function Filter Topology Metric
open scoped ContDiff

namespace DetCofPos

theorem torQ_ne_zero (y : Sp 2) : torQ y ≠ 0 := by
  have h := seg_torQ y 0
  simpa using h

theorem adm_tor : Adm 0 tor :=
  ⟨contDiff_tor, fun y => by
    rw [fderiv_tor]; exact qmap_injective (torQ_ne_zero y) (torD_pos y 0) (torD_pos y 1),
    fun v y => by rw [tor_add]; simp⟩

theorem adm_tor_two : Adm 0 fun y => tor ((2 : ℝ) • y) := by
  refine ⟨contDiff_tor.comp (contDiff_const_smul _), fun y => ?_, fun v y => ?_⟩
  · rw [fderiv_comp_smul]
    exact injective_smul_iff two_ne_zero (adm_tor.inj _)
  · have h : (2 : ℝ) • (y + iv v) = (2 : ℝ) • y + iv (fun i => 2 * v i) := by
      funext i; simp [iv, mul_add]
    rw [h, tor_add]; simp

theorem incl_injective : Injective incl := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 := congrFun hv 0; have h1 := congrFun hv 1
  simp only [incl, Fin.isValue, two_apply, Matrix.smul_cons, smul_eq_mul, mul_one, mul_zero,
    Matrix.smul_empty, Pi.add_apply, Matrix.cons_val_zero, add_zero, Pi.zero_apply] at h0
  simp only [incl, Fin.isValue, two_apply, Matrix.smul_cons, smul_eq_mul, mul_one, mul_zero,
    Matrix.smul_empty, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add,
    Pi.zero_apply] at h1
  funext i; fin_cases i
  · exact h0
  · exact h1

theorem fderiv_incl (y : Sp 2) : fderiv ℝ (fun y => incl y) y = incl := incl.fderiv

theorem adm_incl : Adm incl fun y => incl y :=
  ⟨incl.contDiff, fun y => by rw [fderiv_incl]; exact incl_injective, fun v y => map_add _ _ _⟩

/-- The two chains of surfaces. -/
structure Srf (n : ℕ) where
  A : ℕ → Sp 2 → Tgt 3
  B : ℕ → Sp 2 → Tgt 3
  k : ℝ
  k_pos : 0 < k
  A_zero : A 0 = fun y => incl y
  A_adm : ∀ j, Adm incl (A j)
  B_adm : ∀ j, Adm 0 (B j)
  A_last : A (n ^ 2) = fun y => incl y + k • B 0 y
  B_last : B (n ^ 2) = fun y => B 0 ((2 : ℝ) • y)
  A_step : ∀ j y, (∀ v, (1 : ℝ) / n < ‖y - (ctr n j + iv v)‖) → A (j + 1) y = A j y
  B_step : ∀ j y, (∀ v, (1 : ℝ) / n < ‖y - (ctr n j + iv v)‖) → B (j + 1) y = B j y
  B_inj : ∀ j ≤ n ^ 2, ∀ e ∈ Icc (0 : ℝ) 1, ∀ y,
    Injective (e • incl + k • fderiv ℝ (B j) y : Mat 3 2)

theorem fderiv_incl_add {s : Sp 2 → Tgt 3} (hs : Differentiable ℝ s) (e k : ℝ) (y : Sp 2) :
    fderiv ℝ (fun y => e • incl y + k • s y) y = e • incl + k • fderiv ℝ s y :=
  ((incl.hasFDerivAt.const_smul e).add ((hs y).hasFDerivAt.const_smul k)).fderiv

/-- **Existence of the two chains.** -/
theorem exists_srf {n : ℕ} (hn : 4 ≤ n) : Nonempty (Srf n) := by
  obtain ⟨G, hG⟩ := fHtpy_tor
  have e1 : (fun y => (2 : ℝ) • fderiv ℝ tor ((2 : ℝ) • y))
      = fderiv ℝ fun y => tor ((2 : ℝ) • y) := by
    funext y; rw [fderiv_comp_smul]
  rw [e1] at hG
  obtain ⟨B, b0, b1, b2, b3⟩ := chain adm_tor adm_tor_two hG hn
  obtain ⟨k, k0, k1⟩ := exists_large b1 incl (n ^ 2)
  have hd : Differentiable ℝ tor := contDiff_tor.differentiable (by simp)
  have e2 : ∀ y, fderiv ℝ (fun y => incl y + k • tor y) y = incl + k • fderiv ℝ tor y := by
    intro y
    have h := fderiv_incl_add hd 1 k y
    simpa using h
  have hP : Adm incl fun y => incl y + k • tor y := by
    refine ⟨incl.contDiff.add (contDiff_const.fun_smul contDiff_tor), fun y => ?_, fun v y => ?_⟩
    · rw [e2]
      have h := k1 0 (by positivity) 1 ⟨zero_le_one, le_rfl⟩ y
      rwa [b0, one_smul] at h
    · rw [tor_add, map_add]; abel
  obtain ⟨G', hG'⟩ := fHtpy_incl k0 fun y s hs => by
    have h := k1 0 (by positivity) s hs y
    rwa [b0] at h
  have e3 : (fun y => incl + k • fderiv ℝ tor y) = fderiv ℝ fun y => incl y + k • tor y :=
    funext fun y => (e2 y).symm
  have e4 : (fun _ : Sp 2 => incl) = fderiv ℝ fun y => incl y :=
    funext fun y => (fderiv_incl y).symm
  rw [e3, e4] at hG'
  obtain ⟨A, a0, a1, a2, a3⟩ := chain adm_incl hP hG' hn
  exact ⟨⟨A, B, k, k0, a0, a1, b1, by rw [a2 _ le_rfl, b0], by rw [b2 _ le_rfl, b0], a3, b3, k1⟩⟩

namespace Srf

variable {n : ℕ} (S : Srf n)

/-- The surface of type `b` and index `j`, used at the scale `e`. -/
noncomputable def fam : Bool → ℕ → ℝ → Sp 2 → Tgt 3
  | false, j, _, y => S.A j y
  | true, j, e, y => e • incl y + S.k • S.B j y

theorem fam_smooth (b : Bool) (j : ℕ) : ContDiff ℝ ∞ (uncurry (S.fam b j)) := by
  cases b
  · exact (S.A_adm j).smooth.comp contDiff_snd
  · exact (contDiff_fst.smul (incl.contDiff.comp contDiff_snd)).add
      (contDiff_const.fun_smul ((S.B_adm j).smooth.comp contDiff_snd))

theorem fderiv_fam_true (j : ℕ) (e : ℝ) (y : Sp 2) :
    fderiv ℝ (S.fam true j e) y = e • incl + S.k • fderiv ℝ (S.B j) y :=
  fderiv_incl_add ((S.B_adm j).smooth.differentiable (by simp)) e S.k y

theorem fam_per (b : Bool) (j : ℕ) (e : ℝ) (v : Fin 2 → ℤ) (y : Sp 2) :
    fderiv ℝ (S.fam b j e) (y + iv v) = fderiv ℝ (S.fam b j e) y := by
  cases b
  · exact (S.A_adm j).fderiv_add v y
  · rw [fderiv_fam_true, fderiv_fam_true, (S.B_adm j).fderiv_add]

theorem fam_inj (b : Bool) {j : ℕ} (hj : j ≤ n ^ 2) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (y : Sp 2) :
    Injective (fderiv ℝ (S.fam b j e) y) := by
  cases b
  · exact (S.A_adm j).inj y
  · rw [fderiv_fam_true]; exact S.B_inj j hj e he y

/-- The drift of the surface under a translation. -/
def drift : Bool → ℝ → ℝ
  | false, _ => 1
  | true, e => e

theorem fam_add (b : Bool) (j : ℕ) (e : ℝ) (v : Fin 2 → ℤ) (y : Sp 2) :
    S.fam b j e (y + iv v) = S.fam b j e y + drift b e • incl (iv v) := by
  cases b
  · simp only [fam, drift, one_smul, (S.A_adm j).per]
  · simp only [fam, drift, (S.B_adm j).per, _root_.zero_apply, add_zero, map_add,
      smul_add]
    abel

/-- The function `t ↦ c t²`. -/
def sqf (c t : ℝ) : ℝ := c * t ^ 2

theorem contDiff_sqf (c : ℝ) : ContDiff ℝ ∞ (sqf c) := contDiff_const.mul (contDiff_id.pow 2)

theorem deriv_sqf (c t : ℝ) : deriv (sqf c) t = c * (2 * t) := by
  have h : HasDerivAt (fun y => c * y ^ 2) (c * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul c
  exact h.deriv

/-- A property of a constant and of a radius, for finitely many indices. -/
theorem unif_fin {P : ℕ → ℝ → ℝ → ℝ → Prop}
    (hP : ∀ {j C C' η c c'}, P j C η c → C ≤ C' → 0 < c' → c' ≤ c → P j C' η c') (N : ℕ)
    (h : ∀ j < N, ∃ C, 1 ≤ C ∧ ∀ η > 0, ∃ c > 0, P j C η c) :
    ∃ C, 1 ≤ C ∧ ∀ η > 0, ∃ c > 0, ∀ j < N, P j C η c := by
  induction N with
  | zero => exact ⟨1, le_rfl, fun η _ => ⟨1, one_pos, fun j hj => absurd hj (by omega)⟩⟩
  | succ N ih =>
    obtain ⟨C, h1, h2⟩ := ih fun j hj => h j (by omega)
    obtain ⟨C', h1', h2'⟩ := h N (by omega)
    refine ⟨max C C', h1.trans (le_max_left _ _), fun η hη => ?_⟩
    obtain ⟨c, h3, h4⟩ := h2 η hη
    obtain ⟨c', h3', h4'⟩ := h2' η hη
    refine ⟨min c c', lt_min h3 h3', fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h5 | rfl
    · exact hP (h4 j h5) (le_max_left _ _) (lt_min h3 h3') (min_le_left _ _)
    · exact hP h4' (le_max_right _ _) (lt_min h3 h3') (min_le_right _ _)

/-- **Uniform estimates for the thickenings of all the surfaces**, on the levels `[a, b]`. The
constants come from a compactness argument: they have no known expression. -/
theorem exists_const {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ c₁ > 0, ∀ c > 0, c ≤ c₁ → ∃ C, 1 ≤ C ∧ ∀ η > 0, ∃ r > 0, ∀ i, ∀ j ≤ n ^ 2,
      ∀ e ∈ Icc (0 : ℝ) 1, ∀ z : Sp 2 × ℝ, z.2 ∈ Icc a b →
        NearLin (thk (S.fam i j e) (sqf c)) (ball z r) C η 1 := by
  have h1 : ∀ i : Bool × Fin (n ^ 2 + 1), ∃ a₀ > 0, ∀ e ∈ Icc (0 : ℝ) 1, ∀ y a, |a| ≤ a₀ →
      ThkInj (S.fam i.1 i.2 e) y a := fun i =>
    exists_small (S.fam_smooth i.1 i.2) (S.fam_per i.1 i.2)
      fun e he y => S.fam_inj i.1 (Nat.lt_succ_iff.1 i.2.2) he y
  choose f f0 hf using h1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
  have hb : 0 < b := ha.trans_le hab
  refine ⟨f i₀ / b ^ 2, div_pos (f0 i₀) (by positivity), fun c hc hcc => ?_⟩
  have key : ∀ i, ∃ C, 1 ≤ C ∧ ∀ η > 0, ∃ r > 0, ∀ j < n ^ 2 + 1,
      ∀ e ∈ Icc (0 : ℝ) 1, ∀ z : Sp 2 × ℝ, z.2 ∈ Icc a b →
        NearLin (thk (S.fam i j e) (sqf c)) (ball z r) C η 1 := by
    intro i
    refine unif_fin (P := fun j C η r => ∀ e ∈ Icc (0 : ℝ) 1, ∀ z : Sp 2 × ℝ, z.2 ∈ Icc a b →
        NearLin (thk (S.fam i j e) (sqf c)) (ball z r) C η 1) ?_ _ fun j hj => ?_
    · intro j C C' η c c' h h2 _ h4 e he z hz
      exact (h e he z hz).mono (ball_subset_ball h4) h2 le_rfl zero_le_one
    · refine thick_nearLin (S.fam_smooth i j) (S.fam_per i j) (contDiff_sqf c)
        (fun e he y t ht => ?_) (fun t ht => ?_)
      · refine hf (i, ⟨j, hj⟩) e he y _ (le_trans ?_ (hi₀ _))
        have ht0 : 0 ≤ t := ha.le.trans ht.1
        rw [sqf, abs_of_nonneg (by positivity)]
        calc c * t ^ 2 ≤ f i₀ / b ^ 2 * b ^ 2 :=
              mul_le_mul hcc (pow_le_pow_left₀ ht0 ht.2 2) (by positivity)
                (div_nonneg (f0 i₀).le (by positivity))
          _ = f i₀ := div_mul_cancel₀ _ (by positivity)
      · rw [deriv_sqf]
        have ht0 : 0 < t := ha.trans_le ht.1
        positivity
  obtain ⟨C, h2, h3⟩ := key false
  obtain ⟨C', h2', h3'⟩ := key true
  refine ⟨max C C', h2.trans (le_max_left _ _), fun η hη => ?_⟩
  obtain ⟨r, h4, h5⟩ := h3 η hη
  obtain ⟨r', h4', h5'⟩ := h3' η hη
  refine ⟨min r r', lt_min h4 h4', fun i j hj e he z hz => ?_⟩
  cases i
  · exact (h5 j (by omega) e he z hz).mono (ball_subset_ball (min_le_left _ _)) (le_max_left _ _)
      le_rfl zero_le_one
  · exact (h5' j (by omega) e he z hz).mono (ball_subset_ball (min_le_right _ _))
      (le_max_right _ _) le_rfl zero_le_one

end Srf

end DetCofPos
