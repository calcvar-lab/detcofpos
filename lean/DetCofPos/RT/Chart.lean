import DetCofPos.RT.Flat
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# A solid torus and its collar

The solid torus is `{dep > 0}`. It is contained in the unit cube. The map `psi` gives coordinates
near its boundary: `psi (y₀, y₁, t)` is the point of angles `2πy₀` and `2πy₁` on the torus of
revolution of level `t`, and `dep (psi (y, t)) = t`.

[RT] works in a cube. A torus has no edges and no corners, and its collar has the periodicity of the
immersion of `Flat.lean`. The result does not depend on this choice.

* `psi_tht`: every point `x` is `psi (tht x)`, and the last coordinate of `tht x` is `dep x`.
* `psi_inj`: `psi` is injective modulo `ℤ²`.
* `nearLin_psi`: uniform estimates for `|t| ≤ 1/2`.
* `volume_collar`: the volume of `{0 ≤ dep < s}` is at most `C s`.
-/

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace DetCofPos

/-- Ten times the distance to the axis of the solid torus. -/
noncomputable def rad2 (x : Sp 3) : ℝ := ‖(⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ : ℂ)‖

/-- The depth in the solid torus. It is positive exactly in the open solid torus. -/
noncomputable def dep (x : Sp 3) : ℝ := 1 - ‖(⟨rad2 x - 3, 10 * (x 2 - 1 / 2)⟩ : ℂ)‖

/-- Coordinates near the boundary of the solid torus. -/
noncomputable def psi (u : Sp 3) : Sp 3 :=
  ![1 / 2 + (3 + (1 - u 2) * Real.cos (2 * Real.pi * u 0)) * Real.cos (2 * Real.pi * u 1) / 10,
    1 / 2 + (3 + (1 - u 2) * Real.cos (2 * Real.pi * u 0)) * Real.sin (2 * Real.pi * u 1) / 10,
    1 / 2 + (1 - u 2) * Real.sin (2 * Real.pi * u 0) / 10]

/-- A right inverse of `psi`. -/
noncomputable def tht (x : Sp 3) : Sp 3 :=
  ![Complex.arg ⟨rad2 x - 3, 10 * (x 2 - 1 / 2)⟩ / (2 * Real.pi),
    Complex.arg ⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ / (2 * Real.pi), dep x]

theorem two_pi_mul_div (a : ℝ) : 2 * Real.pi * (a / (2 * Real.pi)) = a :=
  mul_div_cancel₀ _ (by positivity)

theorem psi_tht (x : Sp 3) : psi (tht x) = x := by
  have h1 := Complex.norm_mul_cos_arg (⟨rad2 x - 3, 10 * (x 2 - 1 / 2)⟩ : ℂ)
  have h2 := Complex.norm_mul_sin_arg (⟨rad2 x - 3, 10 * (x 2 - 1 / 2)⟩ : ℂ)
  have h3 := Complex.norm_mul_cos_arg (⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ : ℂ)
  have h4 := Complex.norm_mul_sin_arg (⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ : ℂ)
  have e : 1 - dep x = ‖(⟨rad2 x - 3, 10 * (x 2 - 1 / 2)⟩ : ℂ)‖ := by rw [dep]; ring
  rw [← e] at h1 h2
  change rad2 x * _ = _ at h3
  change rad2 x * _ = _ at h4
  simp only at h1 h2 h3 h4
  funext i
  fin_cases i
  · simp only [psi, tht, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      two_pi_mul_div]
    rw [h1, show 3 + (rad2 x - 3) = rad2 x by ring, h3]; ring
  · simp only [psi, tht, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      two_pi_mul_div]
    rw [h1, show 3 + (rad2 x - 3) = rad2 x by ring, h4]; ring
  · simp only [psi, tht, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val,
      two_pi_mul_div]
    rw [h2]; ring

theorem tht_two (x : Sp 3) : tht x 2 = dep x := rfl

theorem norm_polar {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    ‖(⟨a * Real.cos t, a * Real.sin t⟩ : ℂ)‖ = a := by
  have h : ‖(⟨a * Real.cos t, a * Real.sin t⟩ : ℂ)‖ ^ 2 = a ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    linear_combination a ^ 2 * Real.sin_sq_add_cos_sq t
  exact (pow_left_inj₀ (norm_nonneg _) ha two_ne_zero).1 h

theorem radius_pos {u : Sp 3} (h0 : -2 < u 2) (h1 : u 2 < 1) :
    0 < 3 + (1 - u 2) * Real.cos (2 * Real.pi * u 0) := by
  have h2 := Real.neg_one_le_cos (2 * Real.pi * u 0)
  nlinarith

theorem rad2_psi {u : Sp 3} (h0 : -2 < u 2) (h1 : u 2 < 1) :
    rad2 (psi u) = 3 + (1 - u 2) * Real.cos (2 * Real.pi * u 0) := by
  have h := norm_polar (radius_pos h0 h1).le (2 * Real.pi * u 1)
  rw [rad2]
  convert h using 3 <;> simp [psi] <;> ring

theorem dep_psi {u : Sp 3} (h0 : -2 < u 2) (h1 : u 2 < 1) : dep (psi u) = u 2 := by
  have h := norm_polar (show (0 : ℝ) ≤ 1 - u 2 by linarith) (2 * Real.pi * u 0)
  rw [dep, rad2_psi h0 h1]
  have e : (⟨3 + (1 - u 2) * Real.cos (2 * Real.pi * u 0) - 3, 10 * (psi u 2 - 1 / 2)⟩ : ℂ)
      = ⟨(1 - u 2) * Real.cos (2 * Real.pi * u 0), (1 - u 2) * Real.sin (2 * Real.pi * u 0)⟩ := by
    congr 1
    · ring
    · simp [psi]; ring
  rw [e, h]; ring

theorem incl_iv (v : Fin 2 → ℤ) : incl (iv v) = ![(v 0 : ℝ), (v 1 : ℝ), 0] := by
  funext i; fin_cases i <;> simp [incl, iv]

theorem psi_add (v : Fin 2 → ℤ) (u : Sp 3) : psi (u + incl (iv v)) = psi u := by
  have h1 := fun x n => cos_add_int 1 x n
  have h2 := fun x n => sin_add_int 1 x n
  norm_num at h1 h2
  rw [incl_iv]
  simp [psi, h1, h2]

/-- Two angles with the same cosine and the same sine. -/
theorem exists_int_of_cos_sin {a b : ℝ}
    (h1 : Real.cos (2 * Real.pi * a) = Real.cos (2 * Real.pi * b))
    (h2 : Real.sin (2 * Real.pi * a) = Real.sin (2 * Real.pi * b)) : ∃ k : ℤ, b = a + k := by
  have h : Real.cos (2 * Real.pi * b - 2 * Real.pi * a) = 1 := by
    rw [Real.cos_sub, h1, h2]
    linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * b)
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
  refine ⟨k, ?_⟩
  have hp := Real.pi_pos
  have h3 : 2 * Real.pi * (b - a - k) = 0 := by linarith
  have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
  linarith

/-- The coordinates are injective modulo `ℤ²`. -/
theorem psi_inj {u u' : Sp 3} (h0 : -2 < u 2) (h1 : u 2 < 1) (h0' : -2 < u' 2) (h1' : u' 2 < 1)
    (h : psi u = psi u') : ∃ v : Fin 2 → ℤ, u' = u + incl (iv v) := by
  have e2 : u 2 = u' 2 := by rw [← dep_psi h0 h1, ← dep_psi h0' h1', h]
  have er : 3 + (1 - u 2) * Real.cos (2 * Real.pi * u 0)
      = 3 + (1 - u' 2) * Real.cos (2 * Real.pi * u' 0) := by
    rw [← rad2_psi h0 h1, ← rad2_psi h0' h1', h]
  have c0 := congrFun h 0
  have c1 := congrFun h 1
  have c2 := congrFun h 2
  simp only [psi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2
  have hR := radius_pos h0' h1'
  rw [er] at c0 c1
  rw [e2] at er c2
  have hs : (1 : ℝ) - u' 2 ≠ 0 := by linarith
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin (a := u 0) (b := u' 0)
    (mul_left_cancel₀ hs (by linarith)) (mul_left_cancel₀ hs (by linarith))
  obtain ⟨l, hl⟩ := exists_int_of_cos_sin (a := u 1) (b := u' 1)
    (mul_left_cancel₀ hR.ne' (by linarith)) (mul_left_cancel₀ hR.ne' (by linarith))
  refine ⟨![k, l], ?_⟩
  rw [incl_iv]
  funext i
  fin_cases i
  · simpa using hk
  · simpa using hl
  · simpa using e2.symm

theorem contDiff_psi : ContDiff ℝ ∞ psi := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun u : Sp 3 => u i := fun i => contDiff_apply ℝ ℝ i
  have h' : ∀ i : Fin 3, ContDiff ℝ ∞ fun u : Sp 3 => 2 * Real.pi * u i := fun i =>
    contDiff_const.mul (h i)
  have hR : ContDiff ℝ ∞ fun u : Sp 3 => 3 + (1 - u 2) * Real.cos (2 * Real.pi * u 0) :=
    contDiff_const.add ((contDiff_const.sub (h 2)).mul (h' 0).cos)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add ((hR.mul (h' 1).cos).div_const _)
  · exact contDiff_const.add ((hR.mul (h' 1).sin).div_const _)
  · exact contDiff_const.add (((contDiff_const.sub (h 2)).mul (h' 0).sin).div_const _)

theorem fderiv_psi_apply (u h : Sp 3) : fderiv ℝ psi u h =
    ![(-h 2 * Real.cos (2 * Real.pi * u 0) * Real.cos (2 * Real.pi * u 1)
        - 2 * Real.pi * (1 - u 2) * h 0 * Real.sin (2 * Real.pi * u 0)
          * Real.cos (2 * Real.pi * u 1)
        - 2 * Real.pi * (3 + (1 - u 2) * Real.cos (2 * Real.pi * u 0)) * h 1
          * Real.sin (2 * Real.pi * u 1)) / 10,
      (-h 2 * Real.cos (2 * Real.pi * u 0) * Real.sin (2 * Real.pi * u 1)
        - 2 * Real.pi * (1 - u 2) * h 0 * Real.sin (2 * Real.pi * u 0)
          * Real.sin (2 * Real.pi * u 1)
        + 2 * Real.pi * (3 + (1 - u 2) * Real.cos (2 * Real.pi * u 0)) * h 1
          * Real.cos (2 * Real.pi * u 1)) / 10,
      (-h 2 * Real.sin (2 * Real.pi * u 0)
        + 2 * Real.pi * (1 - u 2) * h 0 * Real.cos (2 * Real.pi * u 0)) / 10] := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun u : Sp 3 => u i)
      (ContinuousLinearMap.proj i : Sp 3 →L[ℝ] ℝ) u := fun i => hasFDerivAt_apply i u
  have h' : ∀ i : Fin 3, HasFDerivAt (fun u : Sp 3 => 2 * Real.pi * u i)
      ((2 * Real.pi) • (ContinuousLinearMap.proj i : Sp 3 →L[ℝ] ℝ)) u := fun i =>
    (hc i).const_mul _
  have hR := (((hc 2).const_sub 1).mul (h' 0).cos).const_add 3
  funext i
  have hi : fderiv ℝ psi u h i = fderiv ℝ (fun u => psi u i) u h := by
    rw [fderiv_apply (contDiff_psi.differentiable (by simp) u)]
    rfl
  rw [hi]
  fin_cases i
  · have hh := ((hR.mul (h' 1).cos).mul_const (1 / 10)).const_add (1 / 2)
    have e : (fun u => psi u 0) = fun u : Sp 3 => 1 / 2 + (3 + (1 - u 2)
        * Real.cos (2 * Real.pi * u 0)) * Real.cos (2 * Real.pi * u 1) * (1 / 10) := by
      funext u; simp [psi]; ring
    simp only [Fin.zero_eta, e]
    rw [show fderiv ℝ (fun u : Sp 3 => 1 / 2 + (3 + (1 - u 2)
        * Real.cos (2 * Real.pi * u 0)) * Real.cos (2 * Real.pi * u 1) * (1 / 10)) u = _ from
          hh.fderiv]
    simp
    ring
  · have hh := ((hR.mul (h' 1).sin).mul_const (1 / 10)).const_add (1 / 2)
    have e : (fun u => psi u 1) = fun u : Sp 3 => 1 / 2 + (3 + (1 - u 2)
        * Real.cos (2 * Real.pi * u 0)) * Real.sin (2 * Real.pi * u 1) * (1 / 10) := by
      funext u; simp [psi]; ring
    simp only [Fin.mk_one, e]
    rw [show fderiv ℝ (fun u : Sp 3 => 1 / 2 + (3 + (1 - u 2)
        * Real.cos (2 * Real.pi * u 0)) * Real.sin (2 * Real.pi * u 1) * (1 / 10)) u = _ from
          hh.fderiv]
    simp
    ring
  · have hh := ((((hc 2).const_sub 1).mul (h' 0).sin).mul_const (1 / 10)).const_add (1 / 2)
    have e : (fun u => psi u 2) = fun u : Sp 3 => 1 / 2 + (1 - u 2)
        * Real.sin (2 * Real.pi * u 0) * (1 / 10) := by
      funext u; simp [psi]; ring
    simp only [Fin.reduceFinMk, e]
    rw [show fderiv ℝ (fun u : Sp 3 => 1 / 2 + (1 - u 2)
        * Real.sin (2 * Real.pi * u 0) * (1 / 10)) u = _ from hh.fderiv]
    simp
    ring

theorem fderiv_psi_injective {u : Sp 3} (h0 : -2 < u 2) (h1 : u 2 < 1) :
    Injective (fderiv ℝ psi u) := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  rw [fderiv_psi_apply] at hh
  have e0 := congrFun hh 0
  have e1 := congrFun hh 1
  have e2 := congrFun hh 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
    div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at e0 e1 e2
  have hR := radius_pos h0 h1
  have hp := Real.pi_pos
  have k0 := Real.sin_sq_add_cos_sq (2 * Real.pi * u 0)
  have k1 := Real.sin_sq_add_cos_sq (2 * Real.pi * u 1)
  set c0 := Real.cos (2 * Real.pi * u 0)
  set s0 := Real.sin (2 * Real.pi * u 0)
  set c1 := Real.cos (2 * Real.pi * u 1)
  set s1 := Real.sin (2 * Real.pi * u 1)
  set a := 2 * Real.pi * (1 - u 2) * h 0 with ha
  set b := 2 * Real.pi * (3 + (1 - u 2) * c0) * h 1 with hb
  have hb0 : b = 0 := by
    linear_combination (-s1) * e0 + c1 * e1 - b * k1
  rw [hb0] at e0 e1
  have hr : -h 2 * c0 - a * s0 = 0 := by
    linear_combination c1 * e0 + s1 * e1 - (-h 2 * c0 - a * s0) * k1
  have ha0 : a = 0 := by linear_combination (-s0) * hr + c0 * e2 - a * k0
  have h20 : h 2 = 0 := by linear_combination (-c0) * hr - s0 * e2 - h 2 * k0
  funext i
  fin_cases i
  · exact (mul_eq_zero.1 ha0).resolve_left (by
      have : (0 : ℝ) < 1 - u 2 := by linarith
      positivity)
  · exact (mul_eq_zero.1 hb0).resolve_left (by positivity)
  · exact h20

/-- The slab where the coordinates are used. -/
def slab : Set (Sp 3) := {u | |u 2| ≤ 1 / 2}

theorem convex_slab : Convex ℝ slab := by
  have h : slab = (LinearMap.proj 2 : Sp 3 →ₗ[ℝ] ℝ) ⁻¹' Icc (-(1 / 2)) (1 / 2) := by
    ext u; simp [slab, abs_le]
  rw [h]
  exact (convex_Icc _ _).linear_preimage _

/-- Every point of the slab has a translate by `ℤ²` in the unit cube of center `0`. -/
theorem slab_per : ∀ u ∈ slab, ∃ w, u + w ∈ closedBall (0 : Sp 3) (1 / 2) ∧
    ∀ (_ : Unit) u', fderiv ℝ psi (u' + w) = fderiv ℝ psi u' := by
  intro u hu
  have hu2 : |u 2| ≤ 1 / 2 := hu
  refine ⟨incl (iv ![-round (u 0), -round (u 1)]), ?_, fun _ u' => ?_⟩
  · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num), incl_iv]
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs, ← sub_eq_add_neg] using abs_sub_round (u 0)
    · simpa [Real.norm_eq_abs, ← sub_eq_add_neg] using abs_sub_round (u 1)
    · simpa [Real.norm_eq_abs] using hu2
  · rw [← fderiv_comp_add_right]
    congr 1
    exact funext fun x => psi_add _ x

/-- **Uniform estimates for the coordinates.** -/
theorem nearLin_psi : ∃ C, 1 ≤ C ∧ (∀ η > 0, ∃ c > 0, ∀ u ∈ slab, NearLin psi (ball u c) C η 1) ∧
    ∀ u ∈ slab, ∀ u' ∈ slab, ‖psi u - psi u'‖ ≤ C * ‖u - u'‖ := by
  have hd : Differentiable ℝ psi := contDiff_psi.differentiable (by simp)
  have hD : Continuous (fderiv ℝ psi) := contDiff_psi.continuous_fderiv (by simp)
  obtain ⟨C, h1, h2⟩ := uniform_nearLin (X := Unit) (KX := univ) (f := fun _ => psi) (S := slab)
    isCompact_univ (fun _ => hd) (hD.comp continuous_snd) (isCompact_closedBall 0 (1 / 2)) slab_per
    (fun _ _ u hu => by
      rw [mem_closedBall, dist_zero_right] at hu
      have h3 := abs_le.1 ((norm_le_pi_norm u 2).trans hu)
      exact fderiv_psi_injective (by linarith [h3.1]) (by linarith [h3.2]))
  obtain ⟨C', h3⟩ := (isCompact_closedBall (0 : Sp 3) (1 / 2)).exists_bound_of_continuousOn
    hD.continuousOn
  refine ⟨max C C', h1.trans (le_max_left _ _), fun η hη => ?_, fun u hu u' hu' => ?_⟩
  · obtain ⟨c, hc, h4⟩ := h2 η hη
    exact ⟨c, hc, fun u hu => (h4 () (mem_univ _) u hu).mono Subset.rfl (le_max_left _ _) le_rfl
      zero_le_one⟩
  · refine convex_slab.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun v _ => hd v)
      (fun v hv => ?_) hu' hu
    obtain ⟨w, hw, hw'⟩ := slab_per v hv
    rw [← hw' () v]
    exact (h3 _ hw).trans (le_max_right _ _)

/-- The depth is Lipschitz continuous. -/
theorem dep_lip (x y : Sp 3) : |dep x - dep y| ≤ 30 * ‖x - y‖ := by
  have hc : ∀ i, |x i - y i| ≤ ‖x - y‖ := fun i => norm_le_pi_norm (x - y) i
  have hn : ∀ a b a' b' : ℝ, |‖(⟨a, b⟩ : ℂ)‖ - ‖(⟨a', b'⟩ : ℂ)‖| ≤ |a - a'| + |b - b'| := by
    intro a b a' b'
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have h := Complex.norm_le_abs_re_add_abs_im ((⟨a, b⟩ : ℂ) - ⟨a', b'⟩)
    simpa using h
  have h1 : |rad2 x - rad2 y| ≤ 20 * ‖x - y‖ := by
    refine (hn _ _ _ _).trans ?_
    rw [show 10 * (x 0 - 1 / 2) - 10 * (y 0 - 1 / 2) = 10 * (x 0 - y 0) by ring,
      show 10 * (x 1 - 1 / 2) - 10 * (y 1 - 1 / 2) = 10 * (x 1 - y 1) by ring, abs_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < 10 by norm_num)]
    linarith [hc 0, hc 1]
  rw [dep, dep, show ∀ a b : ℝ, 1 - a - (1 - b) = -(a - b) by intros; ring, abs_neg]
  refine (hn _ _ _ _).trans ?_
  rw [show rad2 x - 3 - (rad2 y - 3) = rad2 x - rad2 y by ring,
    show 10 * (x 2 - 1 / 2) - 10 * (y 2 - 1 / 2) = 10 * (x 2 - y 2) by ring, abs_mul,
    abs_of_pos (show (0 : ℝ) < 10 by norm_num)]
  linarith [hc 2]

theorem continuous_dep : Continuous dep :=
  (LipschitzWith.of_dist_le_mul (K := 30) fun x y => by
    rw [Real.dist_eq, dist_eq_norm]; exact dep_lip x y).continuous

/-- The solid torus is far from the boundary of the unit cube. -/
theorem torus_subset {x : Sp 3} (hx : 0 < dep x) (i : Fin 3) : |x i - 1 / 2| < 2 / 5 := by
  have h1 : ‖(⟨rad2 x - 3, 10 * (x 2 - 1 / 2)⟩ : ℂ)‖ < 1 := by rw [dep] at hx; linarith
  have h2 : |rad2 x - 3| < 1 := (Complex.abs_re_le_norm _).trans_lt h1
  have h3 : |10 * (x 2 - 1 / 2)| < 1 := (Complex.abs_im_le_norm _).trans_lt h1
  have h4 : |10 * (x 0 - 1 / 2)| ≤ rad2 x :=
    Complex.abs_re_le_norm (⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ : ℂ)
  have h5 : |10 * (x 1 - 1 / 2)| ≤ rad2 x :=
    Complex.abs_im_le_norm (⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ : ℂ)
  have h6 := (abs_lt.1 h2).2
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 10 by norm_num)] at h3 h4 h5
  fin_cases i
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith
  · simp only [Fin.reduceFinMk]; linarith

/-- The volume of the collar of width `s` is at most `C s`. -/
theorem volume_collar : ∃ C : ℝ≥0, ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 →
    volume {x : Sp 3 | 0 ≤ dep x ∧ dep x < s} ≤ C * ENNReal.ofReal s := by
  obtain ⟨C, h1, -, h3⟩ := nearLin_psi
  lift C to ℝ≥0 using by linarith
  refine ⟨C ^ 3, fun s hs0 hs => ?_⟩
  set S : Set (Sp 3) := Icc ![-(1 / 2), -(1 / 2), 0] ![1 / 2, 1 / 2, s] with hS
  have hSs : S ⊆ slab := by
    intro u hu
    have h4 : (0 : ℝ) ≤ u 2 := hu.1 2
    have h5 : u 2 ≤ s := hu.2 2
    change |u 2| ≤ 1 / 2
    rw [abs_of_nonneg h4]; linarith
  have hsub : {x : Sp 3 | 0 ≤ dep x ∧ dep x < s} ⊆ psi '' S := by
    rintro x ⟨hx0, hx1⟩
    refine ⟨tht x, ⟨fun i => ?_, fun i => ?_⟩, psi_tht x⟩
    all_goals
      have hp := Real.pi_pos
      have k1 := Complex.neg_pi_lt_arg (⟨rad2 x - 3, 10 * (x 2 - 1 / 2)⟩ : ℂ)
      have k2 := Complex.arg_le_pi (⟨rad2 x - 3, 10 * (x 2 - 1 / 2)⟩ : ℂ)
      have k3 := Complex.neg_pi_lt_arg (⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ : ℂ)
      have k4 := Complex.arg_le_pi (⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ : ℂ)
      fin_cases i
    · change -(1 / 2) ≤ _ / (2 * Real.pi)
      rw [le_div_iff₀ (by positivity)]; linarith
    · change -(1 / 2) ≤ _ / (2 * Real.pi)
      rw [le_div_iff₀ (by positivity)]; linarith
    · exact hx0
    · change _ / (2 * Real.pi) ≤ 1 / 2
      rw [div_le_iff₀ (by positivity)]; linarith
    · change _ / (2 * Real.pi) ≤ 1 / 2
      rw [div_le_iff₀ (by positivity)]; linarith
    · exact hx1.le
  have hlip : LipschitzOnWith C psi S :=
    LipschitzOnWith.of_dist_le_mul fun u hu u' hu' => by
      rw [dist_eq_norm, dist_eq_norm]; exact h3 u (hSs hu) u' (hSs hu')
  have h4 := hlip.hausdorffMeasure_image_le (d := 3) (by norm_num)
  have h5 : (MeasureTheory.Measure.hausdorffMeasure 3 : MeasureTheory.Measure (Sp 3)) = volume := by
    have := @MeasureTheory.hausdorffMeasure_pi_real (Fin 3) _
    simpa using this
  rw [h5] at h4
  have h6 : volume S = ENNReal.ofReal s := by
    rw [hS, Real.volume_Icc_pi]
    simp [Fin.prod_univ_three]
    norm_num
  calc volume {x : Sp 3 | 0 ≤ dep x ∧ dep x < s} ≤ volume (psi '' S) := measure_mono hsub
    _ ≤ _ := h4
    _ = _ := by rw [h6]; norm_num

end DetCofPos
