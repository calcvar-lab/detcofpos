import DetCofPos.RT.Chain
import DetCofPos.RT.NearLin
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Thickening of immersed surfaces

For a surface `s : ℝ² → ℝ³`, `cr (Ds (y))` is the cross product of the two partial derivatives, and
`thk s θ (y, t) = s (y) + θ (t) cr (Ds (y))`. If `s` is an immersion, `θ' ≠ 0` and `θ` is small,
then `thk s θ` has invertible derivatives.

* `exists_small`: for a smooth periodic family of immersions, one bound on `θ` is enough for all
  parameters in `[0, 1]`.
* `thick_nearLin`: the resulting uniform estimates.
* `exists_large`: `s incl + c DS (y)` is injective for `0 ≤ s ≤ 1` if `c` is large.
-/

open Set Function Filter Topology Metric
open scoped ContDiff

namespace DetCofPos

/-- The cross product of the two columns. -/
noncomputable def cr (A : Mat 3 2) : Tgt 3 :=
  crossProduct (A (Pi.single 0 1)) (A (Pi.single 1 1))

theorem cr_eq (A : Mat 3 2) : cr A =
    ![A (Pi.single 0 1) 1 * A (Pi.single 1 1) 2 - A (Pi.single 0 1) 2 * A (Pi.single 1 1) 1,
      A (Pi.single 0 1) 2 * A (Pi.single 1 1) 0 - A (Pi.single 0 1) 0 * A (Pi.single 1 1) 2,
      A (Pi.single 0 1) 0 * A (Pi.single 1 1) 1 - A (Pi.single 0 1) 1 * A (Pi.single 1 1) 0] := by
  rw [cr, cross_apply]

theorem contDiff_cr : ContDiff ℝ ∞ cr := by
  have h : ∀ i j, ContDiff ℝ ∞ fun A : Mat 3 2 => A (Pi.single i 1) j := fun i j =>
    (contDiff_apply ℝ ℝ j).comp (contDiff_id.clm_apply contDiff_const)
  have e : cr = fun A => _ := funext cr_eq
  rw [e]
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact ((h 0 1).mul (h 1 2)).sub ((h 0 2).mul (h 1 1))
  · exact ((h 0 2).mul (h 1 0)).sub ((h 0 0).mul (h 1 2))
  · exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem cr_smul (c : ℝ) (A : Mat 3 2) : cr (c • A) = c ^ 2 • cr A := by
  rw [cr_eq, cr_eq]
  funext i
  fin_cases i <;> simp <;> ring

theorem apply_eq (A : Mat 3 2) (v : Sp 2) :
    A v = v 0 • A (Pi.single 0 1) + v 1 • A (Pi.single 1 1) := by
  conv_lhs => rw [two_ext A]
  rfl

/-- The linear map `(v, τ) ↦ A v + τ n`. -/
noncomputable def ext3 (A : Mat 3 2) (n : Tgt 3) : Sp 2 × ℝ →L[ℝ] Tgt 3 :=
  A.comp (ContinuousLinearMap.fst ℝ (Sp 2) ℝ) + (ContinuousLinearMap.snd ℝ (Sp 2) ℝ).smulRight n

@[simp] theorem ext3_apply (A : Mat 3 2) (n : Tgt 3) (z : Sp 2 × ℝ) :
    ext3 A n z = A z.1 + z.2 • n := rfl

theorem ext3_cr_injective {A : Mat 3 2} (hA : Injective A) : Injective (ext3 A (cr A)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨v, τ⟩ hz
  rw [ext3_apply] at hz
  set a := A (Pi.single 0 1) with ha
  set b := A (Pi.single 1 1) with hb
  have hn := cr_eq A
  rw [← ha, ← hb] at hn
  have e : ∀ i, v 0 * a i + v 1 * b i + τ * cr A i = 0 := fun i => by
    have := congrFun hz i
    simpa [apply_eq A v] using this
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  have n0 := congrFun hn 0; have n1 := congrFun hn 1; have n2 := congrFun hn 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at n0 n1 n2
  -- the tangential part vanishes
  have hsq : (v 0 * a 0 + v 1 * b 0) ^ 2 + (v 0 * a 1 + v 1 * b 1) ^ 2
      + (v 0 * a 2 + v 1 * b 2) ^ 2 = 0 := by
    have h1 : v 0 * a 0 + v 1 * b 0 = -(τ * cr A 0) := by linarith
    have h2 : v 0 * a 1 + v 1 * b 1 = -(τ * cr A 1) := by linarith
    have h3 : v 0 * a 2 + v 1 * b 2 = -(τ * cr A 2) := by linarith
    calc _ = (v 0 * a 0 + v 1 * b 0) * (-(τ * cr A 0)) + (v 0 * a 1 + v 1 * b 1) * (-(τ * cr A 1))
        + (v 0 * a 2 + v 1 * b 2) * (-(τ * cr A 2)) := by rw [← h1, ← h2, ← h3]; ring
      _ = 0 := by rw [n0, n1, n2]; ring
  have hv : v = 0 := by
    refine (injective_iff_map_eq_zero _).1 hA v ?_
    rw [apply_eq A v]
    funext i
    have h1 := sq_nonneg (v 0 * a 0 + v 1 * b 0)
    have h2 := sq_nonneg (v 0 * a 1 + v 1 * b 1)
    have h3 := sq_nonneg (v 0 * a 2 + v 1 * b 2)
    fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      refine pow_eq_zero_iff (two_ne_zero) |>.1 ?_ <;> linarith
  subst hv
  simp only [Pi.zero_apply, zero_mul, zero_add] at e0 e1 e2
  have hτ : τ = 0 := by
    by_contra hτ
    have c0 := (mul_eq_zero.1 e0).resolve_left hτ
    have c1 := (mul_eq_zero.1 e1).resolve_left hτ
    have c2 := (mul_eq_zero.1 e2).resolve_left hτ
    rw [n0] at c0; rw [n1] at c1; rw [n2] at c2
    have h1 : A ![-(a 0 * b 0 + a 1 * b 1 + a 2 * b 2), a 0 * a 0 + a 1 * a 1 + a 2 * a 2] = 0 := by
      rw [apply_eq]
      funext i
      fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← ha, ← hb]
      · linear_combination a 2 * c1 - a 1 * c2
      · linear_combination a 0 * c2 - a 2 * c0
      · linear_combination a 1 * c0 - a 0 * c1
    have h2 := congrFun ((injective_iff_map_eq_zero _).1 hA _ h1) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h2
    have h3 : a = 0 := by
      funext i
      have := mul_self_nonneg (a 0); have := mul_self_nonneg (a 1)
      have := mul_self_nonneg (a 2)
      fin_cases i <;> simp only [Pi.zero_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        refine mul_self_eq_zero.1 ?_ <;> linarith
    have h4 := congrFun ((injective_iff_map_eq_zero _).1 hA _ h3) 0
    simp at h4
  rw [hτ]; rfl

/-- The thickening of the surface `s`. -/
noncomputable def thk (s : Sp 2 → Tgt 3) (θ : ℝ → ℝ) (z : Sp 2 × ℝ) : Tgt 3 :=
  s z.1 + θ z.2 • cr (fderiv ℝ s z.1)

theorem contDiff_nrm {s : Sp 2 → Tgt 3} (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ fun y => cr (fderiv ℝ s y) :=
  contDiff_cr.comp (hs.fderiv_right (m := ∞) (by simp))

theorem contDiff_thk {s : Sp 2 → Tgt 3} (hs : ContDiff ℝ ∞ s) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (thk s θ) :=
  (hs.comp contDiff_fst).add ((hθ.comp contDiff_snd).smul ((contDiff_nrm hs).comp contDiff_fst))

theorem hasFDerivAt_thk {s : Sp 2 → Tgt 3} (hs : ContDiff ℝ ∞ s) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (z : Sp 2 × ℝ) :
    HasFDerivAt (thk s θ)
      (ext3 (fderiv ℝ s z.1 + θ z.2 • fderiv ℝ (fun y => cr (fderiv ℝ s y)) z.1)
        (deriv θ z.2 • cr (fderiv ℝ s z.1))) z := by
  have h1 : HasFDerivAt (fun z : Sp 2 × ℝ => s z.1)
      ((fderiv ℝ s z.1).comp (ContinuousLinearMap.fst ℝ (Sp 2) ℝ)) z :=
    ((hs.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : Sp 2 × ℝ => cr (fderiv ℝ s z.1))
      ((fderiv ℝ (fun y => cr (fderiv ℝ s y)) z.1).comp (ContinuousLinearMap.fst ℝ (Sp 2) ℝ)) z :=
    (((contDiff_nrm hs).differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h3 : HasFDerivAt (fun z : Sp 2 × ℝ => θ z.2)
      (deriv θ z.2 • ContinuousLinearMap.snd ℝ (Sp 2) ℝ) z :=
    (((hθ.differentiable (by simp)) z.2).hasDerivAt).comp_hasFDerivAt z hasFDerivAt_snd
  refine (h1.add (h3.smul h2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  simp [smul_smul, add_assoc, mul_comm]

/-- The injectivity condition for the thickening. -/
def ThkInj (s : Sp 2 → Tgt 3) (y : Sp 2) (a : ℝ) : Prop :=
  Injective (ext3 (fderiv ℝ s y + a • fderiv ℝ (fun y => cr (fderiv ℝ s y)) y)
    (cr (fderiv ℝ s y)))

theorem fderiv_thk_injective {s : Sp 2 → Tgt 3} (hs : ContDiff ℝ ∞ s) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {z : Sp 2 × ℝ} (h : ThkInj s z.1 (θ z.2)) (h' : deriv θ z.2 ≠ 0) :
    Injective (fderiv ℝ (thk s θ) z) := by
  rw [(hasFDerivAt_thk hs hθ z).fderiv]
  rintro ⟨v, a⟩ ⟨w, b⟩ hab
  have h1 := @h (v, deriv θ z.2 * a) (w, deriv θ z.2 * b) (by
    simpa [smul_smul, mul_comm] using hab)
  rw [Prod.mk.injEq] at h1 ⊢
  exact ⟨h1.1, mul_left_cancel₀ h' h1.2⟩

theorem fderiv_add_per {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Sp 2 → E}
    (h : ∀ v y, g (y + iv v) = g y) (v : Fin 2 → ℤ) (y : Sp 2) :
    fderiv ℝ g (y + iv v) = fderiv ℝ g y := by
  rw [← fderiv_comp_add_right (iv v)]
  have h1 : (fun x => g (x + iv v)) = g := funext fun x => h v x
  rw [h1]

theorem thkInj_add {s : Sp 2 → Tgt 3} (h : ∀ v y, fderiv ℝ s (y + iv v) = fderiv ℝ s y)
    {v : Fin 2 → ℤ} {y : Sp 2} {a : ℝ} : ThkInj s (y + iv v) a ↔ ThkInj s y a := by
  have h1 := fderiv_add_per (g := fun y => cr (fderiv ℝ s y)) (fun v y => by rw [h]) v y
  rw [ThkInj, ThkInj, h, h1]

/-- Every point has a translate by `ℤ²` in the closed unit square of center `0`. -/
theorem rep_zero_mem (y : Sp 2) : y + iv (-rd 0 y) ∈ closedBall (0 : Sp 2) (1 / 2) := by
  have h : y + iv (-rd 0 y) = rep 0 y := by
    funext i; simp [rep, iv]; ring
  rw [h, mem_closedBall, dist_pi_le_iff (by norm_num)]
  intro i
  have := abs_rep_le 0 y i
  rwa [Real.dist_eq]

section Family

variable {s : ℝ → Sp 2 → Tgt 3}

theorem contDiff_fam (hs : ContDiff ℝ ∞ (uncurry s)) (e : ℝ) : ContDiff ℝ ∞ (s e) :=
  hs.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_fam_fderiv (hs : ContDiff ℝ ∞ (uncurry s)) :
    ContDiff ℝ ∞ fun p : ℝ × Sp 2 => fderiv ℝ (s p.1) p.2 := by
  have h : ContDiff ℝ ∞ (uncurry fun (p : ℝ × Sp 2) (y : Sp 2) => s p.1 y) :=
    hs.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact ContDiff.fderiv h contDiff_snd (by simp)

theorem contDiff_fam_nrm (hs : ContDiff ℝ ∞ (uncurry s)) :
    ContDiff ℝ ∞ (uncurry fun e y => cr (fderiv ℝ (s e) y)) :=
  contDiff_cr.comp (contDiff_fam_fderiv hs)

theorem continuous_ext3 {X : Type*} [TopologicalSpace X] {A : X → Mat 3 2} {n : X → Tgt 3}
    (hA : Continuous A) (hn : Continuous n) : Continuous fun x => ext3 (A x) (n x) :=
  (hA.clm_comp continuous_const).add
    ((ContinuousLinearMap.smulRightL ℝ (Sp 2 × ℝ) (Tgt 3)
      (ContinuousLinearMap.snd ℝ (Sp 2) ℝ)).continuous.comp hn)

/-- For a smooth periodic family of immersions, one bound on `θ` is enough. -/
theorem exists_small (hs : ContDiff ℝ ∞ (uncurry s))
    (hper : ∀ e v y, fderiv ℝ (s e) (y + iv v) = fderiv ℝ (s e) y)
    (hinj : ∀ e ∈ Icc (0 : ℝ) 1, ∀ y, Injective (fderiv ℝ (s e) y)) :
    ∃ a₀ > 0, ∀ e ∈ Icc (0 : ℝ) 1, ∀ y a, |a| ≤ a₀ → ThkInj (s e) y a := by
  have h1 : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Sp 2) (1 / 2),
      ThkInj (s p.1) p.2 a := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
      fun p hp => ?_
    have c1 := (contDiff_fam_fderiv hs).continuous
    have c2 := (contDiff_fam_fderiv (contDiff_fam_nrm hs)).continuous
    have c3 := (contDiff_fam_nrm hs).continuous
    have c : Continuous fun q : ℝ × (ℝ × Sp 2) => ext3 (fderiv ℝ (s q.2.1) q.2.2
        + q.1 • fderiv ℝ (fun y => cr (fderiv ℝ (s q.2.1) y)) q.2.2)
        (cr (fderiv ℝ (s q.2.1) q.2.2)) :=
      continuous_ext3 ((c1.comp continuous_snd).add
        (continuous_fst.smul (c2.comp continuous_snd))) (c3.comp continuous_snd)
    refine c.continuousAt.eventually_mem
      (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    have h2 := ext3_cr_injective (hinj p.1 hp.1 p.2)
    simpa using h2
  obtain ⟨a₀, h0, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨a₀ / 2, by positivity, fun e he y a ha => ?_⟩
  have h3 := h2 (y := a) (by rw [Real.dist_eq, sub_zero]; linarith) (e, y + iv (-rd 0 y))
    ⟨he, rep_zero_mem y⟩
  rwa [thkInj_add (hper e)] at h3

/-- **Uniform estimates for the thickenings** of a smooth periodic family of surfaces. -/
theorem thick_nearLin (hs : ContDiff ℝ ∞ (uncurry s))
    (hper : ∀ e v y, fderiv ℝ (s e) (y + iv v) = fderiv ℝ (s e) y) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) {a b : ℝ}
    (hθ1 : ∀ e ∈ Icc (0 : ℝ) 1, ∀ y, ∀ t ∈ Icc a b, ThkInj (s e) y (θ t))
    (hθ2 : ∀ t ∈ Icc a b, deriv θ t ≠ 0) :
    ∃ C, 1 ≤ C ∧ ∀ η > 0, ∃ c > 0, ∀ e ∈ Icc (0 : ℝ) 1, ∀ z : Sp 2 × ℝ, z.2 ∈ Icc a b →
      NearLin (thk (s e) θ) (ball z c) C η 1 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × (Sp 2 × ℝ) => thk (s p.1) θ p.2 :=
    (hs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).add
      ((hθ.comp (contDiff_snd.comp contDiff_snd)).smul
        ((contDiff_fam_nrm hs).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))
  have hD : ContDiff ℝ ∞ fun p : ℝ × (Sp 2 × ℝ) => fderiv ℝ (thk (s p.1) θ) p.2 := by
    have h : ContDiff ℝ ∞
        (uncurry fun (p : ℝ × (Sp 2 × ℝ)) (z : Sp 2 × ℝ) => thk (s p.1) θ z) :=
      hc.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact ContDiff.fderiv h contDiff_snd (by simp)
  have hp : ∀ z ∈ {z : Sp 2 × ℝ | z.2 ∈ Icc a b}, ∃ w, z + w ∈ closedBall (0 : Sp 2) (1 / 2) ×ˢ
      Icc a b ∧ ∀ e u, fderiv ℝ (thk (s e) θ) (u + w) = fderiv ℝ (thk (s e) θ) u := by
    intro z hz
    refine ⟨(iv (-rd 0 z.1), 0), ⟨rep_zero_mem z.1, by simpa using hz⟩, fun e u => ?_⟩
    have h3 := fderiv_add_per (g := fun y => cr (fderiv ℝ (s e) y)) (fun v y => by rw [hper])
      (-rd 0 z.1) u.1
    rw [(hasFDerivAt_thk (contDiff_fam hs e) hθ _).fderiv,
      (hasFDerivAt_thk (contDiff_fam hs e) hθ _).fderiv]
    simp only [Prod.fst_add, Prod.snd_add, add_zero, hper, h3]
  have hi : ∀ e ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : Sp 2) (1 / 2) ×ˢ Icc a b,
      Injective (fderiv ℝ (thk (s e) θ) z) := fun e he z hz =>
    fderiv_thk_injective (contDiff_fam hs e) hθ (hθ1 e he z.1 z.2 hz.2) (hθ2 z.2 hz.2)
  obtain ⟨C, h1, h2⟩ := uniform_nearLin (X := ℝ) (KX := Icc 0 1) (f := fun e => thk (s e) θ)
    isCompact_Icc (fun e => (contDiff_thk (contDiff_fam hs e) hθ).differentiable (by simp))
    hD.continuous ((isCompact_closedBall _ _).prod isCompact_Icc) hp hi
  refine ⟨C, h1, fun η hη => ?_⟩
  obtain ⟨c, h3, h4⟩ := h2 η hη
  exact ⟨c, h3, fun e he z hz => h4 e he z hz⟩

end Family

theorem injective_smul_iff {A : Mat 3 2} {c : ℝ} (hc : c ≠ 0) (h : Injective A) :
    Injective (c • A) := by
  rw [injective_iff_map_eq_zero] at h ⊢
  intro v hv
  rw [_root_.smul_apply] at hv
  exact h v ((smul_eq_zero.1 hv).resolve_left hc)

/-- For finitely many periodic immersions `S j`, the map `e L + c DS j (y)` is injective for
`0 ≤ e ≤ 1` if `c` is large. -/
theorem exists_large {S : ℕ → Sp 2 → Tgt 3} (hS : ∀ j, Adm 0 (S j)) (L : Mat 3 2) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ j ≤ N, ∀ e ∈ Icc (0 : ℝ) 1, ∀ y,
      Injective (e • L + c • fderiv ℝ (S j) y : Mat 3 2) := by
  have h1 : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ j ∈ Finset.range (N + 1), ∀ y ∈ closedBall (0 : Sp 2) (1 / 2),
      Injective (a • L + fderiv ℝ (S j) y : Mat 3 2) := by
    rw [Filter.eventually_all_finset]
    intro j _
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    have c : Continuous fun q : ℝ × Sp 2 => (q.1 • L + fderiv ℝ (S j) q.2 : Mat 3 2) :=
      (continuous_fst.smul continuous_const).add
        (((hS j).smooth.continuous_fderiv (by simp)).comp continuous_snd)
    refine c.continuousAt.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    simpa using (hS j).inj y
  obtain ⟨a₀, h0, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨2 / a₀, by positivity, fun j hj e he y => ?_⟩
  have h3 := h2 (y := e * (a₀ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg he.1 (by positivity))]
    nlinarith [he.2]) j (Finset.mem_range.2 (by omega)) _ (rep_zero_mem y)
  rw [(hS j).fderiv_add] at h3
  have h4 := injective_smul_iff (show 2 / a₀ ≠ 0 by positivity) h3
  rwa [smul_add, smul_smul, show 2 / a₀ * (e * (a₀ / 2)) = e by field_simp] at h4

end DetCofPos
