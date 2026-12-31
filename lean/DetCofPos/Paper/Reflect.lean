import DetCofPos.Paper.Local
import DetCofPos.Paper.Usc

/-!
# An involution that changes the sign of the depth

In the coordinates `psi`, the map `theta` is `(a, b, d) ↦ (a, -b, -d)`. It exchanges the two sides
of the boundary of the solid torus and preserves the orientation. The definition of the article is
`(ω, κ) ↦ (-ω, (2 - |κ|) κ / |κ|)`, which is the same map.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

/-- The linear map `(a, b, d) ↦ (a, -b, -d)`. -/
noncomputable def sg : Mat 3 3 := ofMt (Matrix.diagonal ![1, -1, -1])

theorem sg_apply (u : Sp 3) : sg u = ![u 0, -u 1, -u 2] := by
  rw [sg, ofMt_apply]
  funext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp

theorem sg_sg (u : Sp 3) : sg (sg u) = u := by
  rw [sg_apply, sg_apply]; funext i; fin_cases i <;> simp

theorem det_sg : sg.det = 1 := by
  rw [← det_mt, sg, mt_ofMt, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

theorem sg_two (u : Sp 3) : sg u 2 = -u 2 := by rw [sg_apply]; simp

/-- The involution. -/
noncomputable def theta (x : Sp 3) : Sp 3 := psi (sg (tht x))

theorem theta_psi {u : Sp 3} (h : |u 2| < 1) : theta (psi u) = psi (sg u) := by
  have h1 := abs_lt.1 h
  have hd : dep (psi u) = u 2 := dep_psi (by linarith) h1.2
  obtain ⟨v, hv⟩ := psi_inj (u := tht (psi u)) (u' := u) (by rw [tht_two, hd]; linarith)
    (by rw [tht_two, hd]; exact h1.2) (by linarith) h1.2 (psi_tht _)
  have e : sg u = sg (tht (psi u)) + incl (iv ![v 0, -v 1]) := by
    conv_lhs => rw [hv]
    rw [map_add, sg_apply (incl (iv v)), incl_iv, incl_iv]
    congr 1
    funext i; fin_cases i <;> simp
  rw [theta, e, psi_add]

theorem dep_theta {x : Sp 3} (h : |dep x| < 1) : dep (theta x) = -dep x := by
  have h1 := abs_lt.1 h
  rw [theta, dep_psi (by rw [sg_two, tht_two]; linarith) (by rw [sg_two, tht_two]; linarith),
    sg_two, tht_two]

theorem abs_dep_theta {x : Sp 3} (h : |dep x| < 1) : |dep (theta x)| = |dep x| := by
  rw [dep_theta h, abs_neg]

theorem theta_theta {x : Sp 3} (h : |dep x| < 1) : theta (theta x) = x := by
  have h1 : |(sg (tht x)) 2| < 1 := by rwa [sg_two, abs_neg, tht_two]
  rw [show theta x = psi (sg (tht x)) from rfl, theta_psi h1, sg_sg, psi_tht]

theorem maps_theta {s : ℝ} (hs : s ≤ 1) : MapsTo theta (nbd s) (nbd s) := fun x hx => by
  have hx : |dep x| < s := hx
  change |dep (theta x)| < s
  rwa [abs_dep_theta (hx.trans_le hs)]

theorem injOn_theta : InjOn theta (nbd 1) := fun x hx y hy h => by
  rw [← theta_theta hx, h, theta_theta hy]

/-- The derivative of the coordinates as an equivalence. -/
theorem exists_equiv_psi {u : Sp 3} (h : |u 2| < 1) :
    ∃ e : Sp 3 ≃L[ℝ] Sp 3, (e : Mat 3 3) = fderiv ℝ psi u := by
  have h1 := abs_lt.1 h
  have hi := fderiv_psi_injective (u := u) (by linarith) h1.2
  exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ psi u : Sp 3 →ₗ[ℝ] Sp 3)
    hi).toContinuousLinearEquiv,
    by ext v : 1; rfl⟩

theorem contDiffAt_theta {x : Sp 3} (h : |dep x| < 1) : ContDiffAt ℝ ∞ theta x := by
  set u := tht x with hu
  have hu2 : |u 2| < 1 := by rwa [hu, tht_two]
  obtain ⟨e, he⟩ := exists_equiv_psi hu2
  have hc : ContDiffAt ℝ ∞ psi u := contDiff_psi.contDiffAt
  have hf : HasFDerivAt psi (e : Sp 3 →L[ℝ] Sp 3) u := by
    rw [show (e : Sp 3 →L[ℝ] Sp 3) = fderiv ℝ psi u from he]
    exact (contDiff_psi.differentiable (by simp) u).hasFDerivAt
  have h1 := hc.to_localInverse hf (by simp)
  have hx : psi u = x := psi_tht x
  set φ := hc.localInverse hf (by simp) with hφ
  have h2 : ∀ᶠ y in 𝓝 (psi u), psi (φ y) = y :=
    (hc.hasStrictFDerivAt' hf (by simp)).eventually_right_inverse
  have h3 : φ (psi u) = u := hc.localInverse_apply_image hf (by simp)
  have h4 : ∀ᶠ y in 𝓝 (psi u), |φ y 2| < 1 := by
    have : ContinuousAt (fun y => |φ y 2|) (psi u) :=
      ((continuous_apply 2).continuousAt.comp h1.continuousAt).abs
    refine this.eventually_lt_const ?_
    change |φ (psi u) 2| < 1
    rw [h3]; exact hu2
  rw [← hx]
  refine ((contDiff_psi.contDiffAt.comp _ (sg.contDiff.contDiffAt.comp _ h1))).congr_of_eventuallyEq
    ?_
  filter_upwards [h2, h4] with y hy1 hy2
  conv_lhs => rw [← hy1]
  exact theta_psi hy2

theorem contDiffOn_theta : ContDiffOn ℝ ∞ theta (nbd 1) := fun _ hx =>
  (contDiffAt_theta hx).contDiffWithinAt

theorem hasFDerivAt_theta {x : Sp 3} (h : |dep x| < 1) :
    HasFDerivAt theta (fderiv ℝ theta x) x :=
  ((contDiffAt_theta h).differentiableAt (by simp)).hasFDerivAt

/-- The sign of the jacobian of the coordinates is constant. -/
theorem det_psi_mul_pos {u u' : Sp 3} (h : |u 2| < 1) (h' : |u' 2| < 1) :
    0 < (fderiv ℝ psi u).det * (fderiv ℝ psi u').det := by
  set A : Set (Sp 3) := {u | |u 2| < 1} with hA
  have hAc : Convex ℝ A := by
    have : A = (LinearMap.proj 2 : Sp 3 →ₗ[ℝ] ℝ) ⁻¹' Ioo (-1) 1 := by
      ext u; simp [hA, abs_lt]
    rw [this]; exact (convex_Ioo _ _).linear_preimage _
  have hc : ContinuousOn (fun u => (fderiv ℝ psi u).det) A :=
    (continuous_clmDet.comp (contDiff_psi.continuous_fderiv (by simp))).continuousOn
  have h0 : ∀ u ∈ A, (fderiv ℝ psi u).det ≠ 0 := fun u hu h0 => by
    have h1 := abs_lt.1 (show |u 2| < 1 from hu)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hv0 (fderiv_psi_injective (by linarith) h1.2 (by rw [map_zero]; exact hv))
  by_contra hneg
  have hneg := not_lt.1 hneg
  have key : ∀ a ∈ A, ∀ b ∈ A, (fderiv ℝ psi a).det < 0 → 0 < (fderiv ℝ psi b).det → False := by
    intro a ha b hb h1 h2
    obtain ⟨c, hc1, hc2⟩ := hAc.isPreconnected.intermediate_value ha hb hc ⟨h1.le, h2.le⟩
    exact h0 c hc1 hc2
  rcases lt_or_gt_of_ne (h0 u h) with h1 | h1 <;> rcases lt_or_gt_of_ne (h0 u' h') with h2 | h2
  · exact absurd (mul_pos_of_neg_of_neg h1 h2) (not_lt.2 hneg)
  · exact key u h u' h' h1 h2
  · exact key u' h' u h h2 h1
  · exact absurd (mul_pos h1 h2) (not_lt.2 hneg)

/-- **The involution preserves the orientation.** -/
theorem det_theta_pos {x : Sp 3} (h : |dep x| < 1) : 0 < (fderiv ℝ theta x).det := by
  set u := tht x with hu
  have hx : psi u = x := psi_tht x
  have hu2 : |u 2| < 1 := by rwa [hu, tht_two]
  have hu2' : |sg u 2| < 1 := by rwa [sg_two, abs_neg]
  have hd := contDiff_psi.differentiable (n := ∞) (by simp)
  have h1 : HasFDerivAt (fun y => theta (psi y)) ((fderiv ℝ theta x).comp (fderiv ℝ psi u)) u := by
    have := hasFDerivAt_theta h
    rw [← hx] at this
    rw [← hx]
    exact this.comp u (hd u).hasFDerivAt
  have h2 : HasFDerivAt (fun y => psi (sg y)) ((fderiv ℝ psi (sg u)).comp sg) u :=
    (hd (sg u)).hasFDerivAt.comp u sg.hasFDerivAt
  have h3 : (fun y => theta (psi y)) =ᶠ[𝓝 u] fun y => psi (sg y) := by
    filter_upwards [(isOpen_lt (continuous_apply 2).abs continuous_const).mem_nhds hu2] with y hy
    exact theta_psi hy
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  have h5 : (fderiv ℝ theta x).det * (fderiv ℝ psi u).det = (fderiv ℝ psi (sg u)).det := by
    have e1 : ((fderiv ℝ theta x).comp (fderiv ℝ psi u)).det =
        (fderiv ℝ theta x).det * (fderiv ℝ psi u).det := LinearMap.det_comp _ _
    have e2 : ((fderiv ℝ psi (sg u)).comp sg).det = (fderiv ℝ psi (sg u)).det * sg.det :=
      LinearMap.det_comp _ _
    rw [← e1, h4, e2, det_sg, mul_one]
  have h6 := det_psi_mul_pos hu2' hu2
  rw [← h5, mul_assoc] at h6
  exact pos_of_mul_pos_left h6 (mul_self_nonneg _)

theorem nbd_half_sub : {x : Sp 3 | |dep x| ≤ 1 / 2} ⊆ closedBall cQ (9 / 20) := by
  intro x hx
  have hx : |dep x| ≤ 1 / 2 := hx
  rw [mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  change |x i - 1 / 2| ≤ 9 / 20
  have h1 : ‖(⟨rad2 x - 3, 10 * (x 2 - 1 / 2)⟩ : ℂ)‖ ≤ 3 / 2 := by
    have := (abs_le.1 hx).1
    rw [dep] at this; linarith
  have h2 : |rad2 x - 3| ≤ 3 / 2 := (Complex.abs_re_le_norm _).trans h1
  have h3 : |10 * (x 2 - 1 / 2)| ≤ 3 / 2 := (Complex.abs_im_le_norm _).trans h1
  have h4 : |10 * (x 0 - 1 / 2)| ≤ rad2 x :=
    Complex.abs_re_le_norm (⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ : ℂ)
  have h5 : |10 * (x 1 - 1 / 2)| ≤ rad2 x :=
    Complex.abs_im_le_norm (⟨10 * (x 0 - 1 / 2), 10 * (x 1 - 1 / 2)⟩ : ℂ)
  have h6 := (abs_le.1 h2).2
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 10 by norm_num)] at h3 h4 h5
  fin_cases i
  · simp only [Fin.zero_eta]; linarith
  · simp only [Fin.mk_one]; linarith
  · simp only [Fin.reduceFinMk]; linarith

/-- **`eq:theta`.** Uniform bounds of the derivative of the involution. -/
theorem exists_theta_bounds {p : ℝ} (hp : 0 ≤ p) (sc : CofExp) (q : ℝ) : ∃ Λ : ℝ, 1 ≤ Λ ∧
    ∀ x : Sp 3, |dep x| ≤ 1 / 4 → ‖fderiv ℝ theta x‖ ≤ Λ ∧ Λ⁻¹ ≤ (fderiv ℝ theta x).det ∧
      (fderiv ℝ theta x).det ≤ Λ ∧ 1 + H p sc q (mt (fderiv ℝ theta x)) ≤ ENNReal.ofReal Λ := by
  set K : Set (Sp 3) := {x | |dep x| ≤ 1 / 4} with hK
  have hKc : IsCompact K := (isCompact_closedBall cQ (9 / 20)).of_isClosed_subset
    (isClosed_le continuous_dep.abs continuous_const) fun x hx => nbd_half_sub
      (show |dep x| ≤ 1 / 2 from le_trans hx (by norm_num))
  have hK1 : K ⊆ nbd 1 := fun x hx => lt_of_le_of_lt (show |dep x| ≤ 1 / 4 from hx) (by norm_num)
  have hc : ContinuousOn (fderiv ℝ theta) K :=
    (contDiffOn_theta.continuousOn_fderiv_of_isOpen (isOpen_nbd 1) (by simp)).mono hK1
  have hd : ContinuousOn (fun x => (fderiv ℝ theta x).det) K :=
    continuous_clmDet.comp_continuousOn hc
  have hdp : ∀ x ∈ K, 0 < (fderiv ℝ theta x).det := fun x hx => det_theta_pos (hK1 hx)
  have hH : ContinuousOn (fun x => Hr p sc q (mt (fderiv ℝ theta x))) K := fun x hx =>
    (continuousAt_Hr hp (by rw [det_mt]; exact hdp x hx)).comp_continuousWithinAt
      (continuous_mt.comp_continuousOn hc x hx)
  obtain ⟨a1, h1⟩ := hKc.exists_bound_of_continuousOn hc
  obtain ⟨a2, h2⟩ := hKc.exists_bound_of_continuousOn hd
  obtain ⟨a3, h3⟩ := hKc.exists_bound_of_continuousOn (hd.inv₀ fun x hx => (hdp x hx).ne')
  obtain ⟨a4, h4⟩ := hKc.exists_bound_of_continuousOn hH
  refine ⟨1 + |a1| + |a2| + |a3| + |a4|, by
    linarith [abs_nonneg a1, abs_nonneg a2, abs_nonneg a3, abs_nonneg a4], fun x hx => ?_⟩
  have b1 := abs_nonneg a1
  have b2 := abs_nonneg a2
  have b3 := abs_nonneg a3
  have b4 := abs_nonneg a4
  have k1 := (h1 x hx).trans (le_abs_self _)
  have k2 := (le_abs_self _).trans ((h2 x hx).trans (le_abs_self _))
  have k3 : ((fderiv ℝ theta x).det)⁻¹ ≤ |a3| :=
    (le_abs_self _).trans ((h3 x hx).trans (le_abs_self _))
  have k4 := (le_abs_self _).trans ((h4 x hx).trans (le_abs_self _))
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · rw [inv_le_comm₀ (by positivity) (hdp x hx)]; linarith
  · rw [one_add_H_of_pos (by rw [det_mt]; exact hdp x hx)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## Conjugation by the involution -/

/-- The bounds of `exists_theta_bounds`. -/
def ThetaBound (p : ℝ) (sc : CofExp) (q Λ : ℝ) : Prop :=
  1 ≤ Λ ∧ ∀ x : Sp 3, |dep x| ≤ 1 / 4 → ‖fderiv ℝ theta x‖ ≤ Λ ∧ Λ⁻¹ ≤ (fderiv ℝ theta x).det ∧
    (fderiv ℝ theta x).det ≤ Λ ∧ 1 + H p sc q (mt (fderiv ℝ theta x)) ≤ ENNReal.ofReal Λ

/-- The map `θ ∘ u ∘ θ`. -/
noncomputable def cj (u : Sp 3 → Sp 3) (x : Sp 3) : Sp 3 := theta (u (theta x))

/-- The gradient of `θ ∘ u ∘ θ`. -/
noncomputable def Dcj (u : Sp 3 → Sp 3) (g : Sp 3 → Mat 3 3) (x : Sp 3) : Mat 3 3 :=
  ((fderiv ℝ theta (u (theta x))).comp (g (theta x))).comp (fderiv ℝ theta x)

/-- **`eq:triple`.** -/
theorem one_add_H_triple {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 0 ≤ p) {A : M3} (hA : 0 < A.det) (X B : M3) :
    1 + H p sc q (A * X * B) ≤ (1 + H p sc q A) * (1 + H p sc q X) * (1 + H p sc q B) := by
  rw [mul_assoc, mul_assoc]
  refine (one_add_H_mul_le hp hA _).trans ?_
  gcongr
  by_cases hX : 0 < X.det
  · exact one_add_H_mul_le hp hX B
  · have h1 : 1 + H p sc q B ≠ 0 := by simp
    rw [H_of_nonpos hX, add_top, ENNReal.top_mul h1]
    exact le_top

namespace ThetaBound

variable {p : ℝ} {sc : CofExp} {q Λ : ℝ} (hb : ThetaBound p sc q Λ) {u : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}
  {Ω V S : Set (Sp 3)}
include hb

theorem pos : 0 < Λ := lt_of_lt_of_le one_pos hb.1

/-- The involution is Lipschitz continuous at small distances. -/
theorem norm_sub_le {x y : Sp 3} (hx : |dep x| ≤ 1 / 8) (hxy : 30 * ‖x - y‖ ≤ 1 / 8) :
    ‖theta x - theta y‖ ≤ Λ * ‖x - y‖ := by
  have hs : ∀ z ∈ segment ℝ y x, |dep z| ≤ 1 / 4 := fun z hz => by
    have h1 : ‖z - x‖ ≤ ‖x - y‖ := by
      have := norm_sub_le_of_mem_segment (segment_symm ℝ y x ▸ hz)
      rwa [norm_sub_rev y x] at this
    have h2 := dep_lip z x
    have h3 := abs_sub_abs_le_abs_sub (dep z) (dep x)
    linarith
  refine (convex_segment y x).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f' := fderiv ℝ theta) (fun z hz => (hasFDerivAt_theta ?_).hasFDerivWithinAt)
    (fun z hz => (hb.2 z (hs z hz)).1) (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  exact (hs z hz).trans_lt (by norm_num)

theorem volume_image_le (hS : MeasurableSet S) (h : ∀ x ∈ S, |dep x| ≤ 1 / 4) :
    volume (theta '' S) ≤ ENNReal.ofReal Λ * volume S := by
  have h1 := lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) hS (f := theta)
    (f' := fderiv ℝ theta) (fun x hx => (hasFDerivAt_theta ((h x hx).trans_lt
      (by norm_num))).hasFDerivWithinAt)
    (injOn_theta.mono fun x hx => (h x hx).trans_lt (by norm_num))
  rw [← h1, ← setLIntegral_const]
  refine setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨-, h2, h3, -⟩ := hb.2 x (h x hx)
  rw [abs_of_pos ((inv_pos.2 hb.pos).trans_le h2)]
  exact h3

theorem lintegral_comp_le (hS : MeasurableSet S) (h : ∀ x ∈ S, |dep x| ≤ 1 / 4)
    (f : Sp 3 → ℝ≥0∞) :
    ∫⁻ x in S, f (theta x) ≤ ENNReal.ofReal Λ * ∫⁻ y in theta '' S, f y := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS (f' := fderiv ℝ theta)
    (fun x hx => (hasFDerivAt_theta ((h x hx).trans_lt (by norm_num))).hasFDerivWithinAt)
    (injOn_theta.mono fun x hx => (h x hx).trans_lt (by norm_num)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hS fun x hx => ?_
  obtain ⟨-, h2, -, -⟩ := hb.2 x (h x hx)
  have h3 := (inv_pos.2 hb.pos).trans_le h2
  rw [abs_of_pos h3, ← mul_assoc, ← ENNReal.ofReal_mul hb.pos.le]
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 : ℝ) = Λ * Λ⁻¹ := (mul_inv_cancel₀ hb.pos.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hb.pos.le

omit hb in
theorem cj_wloc (hp : 1 < p) (hΩ : IsOpen Ω) (hV : IsOpen V) (hV1 : V ⊆ nbd 1)
    (hVΩ : MapsTo theta V Ω) (hu : WLoc (ENNReal.ofReal p) Ω u g) (hm : MapsTo u Ω (nbd 1)) :
    WLoc (ENNReal.ofReal p) V (cj u) (Dcj u g) := by
  have f1 := fact_one_lt hp
  have f2 := fact_ne_top (p := p)
  have h1 := WLoc.comp_diffeo hΩ hV (contDiffOn_theta.mono hV1) (injOn_theta.mono hV1)
    (fun x hx => (det_theta_pos (hV1 hx)).ne') hVΩ hu
  have h2 := h1.comp_contDiffOn hV (isOpen_nbd 1) (fun x hx => hm (hVΩ hx)) contDiffOn_theta
  exact h2.congr (fun _ _ => rfl) fun _ _ => rfl

omit hb in
theorem Dcj_det {x : Sp 3} (hx : |dep x| < 1) (hux : |dep (u (theta x))| < 1)
    (hg : 0 < (g (theta x)).det) : 0 < (Dcj u g x).det := by
  have e1 : (Dcj u g x).det = ((fderiv ℝ theta (u (theta x))).comp (g (theta x))).det *
      (fderiv ℝ theta x).det := LinearMap.det_comp _ _
  have e2 : ((fderiv ℝ theta (u (theta x))).comp (g (theta x))).det =
      (fderiv ℝ theta (u (theta x))).det * (g (theta x)).det := LinearMap.det_comp _ _
  rw [e1, e2]
  exact mul_pos (mul_pos (det_theta_pos hux) hg) (det_theta_pos hx)

theorem one_add_H_Dcj (hp : 0 ≤ p) {x : Sp 3} (hx : |dep x| ≤ 1 / 4)
    (hux : |dep (u (theta x))| ≤ 1 / 4) :
    1 + H p sc q (mt (Dcj u g x)) ≤ ENNReal.ofReal (Λ ^ 2) * (1 + H p sc q (mt (g (theta x)))) := by
  have hlt : ∀ {t : ℝ}, t ≤ 1 / 4 → t < 1 := fun h => h.trans_lt (by norm_num)
  rw [Dcj, mt_comp', mt_comp']
  refine (one_add_H_triple hp (by rw [det_mt]; exact det_theta_pos (hlt hux)) _ _).trans ?_
  calc _ ≤ ENNReal.ofReal Λ * (1 + H p sc q (mt (g (theta x)))) * ENNReal.ofReal Λ := by
        gcongr
        · exact (hb.2 _ hux).2.2.2
        · exact (hb.2 _ hx).2.2.2
    _ = _ := by rw [pow_two, ENNReal.ofReal_mul hb.pos.le]; ring

theorem norm_Dcj {x : Sp 3} (hx : |dep x| ≤ 1 / 4) (hux : |dep (u (theta x))| ≤ 1 / 4) :
    ‖Dcj u g x‖ ≤ Λ ^ 2 * ‖g (theta x)‖ := by
  calc _ ≤ ‖fderiv ℝ theta (u (theta x))‖ * ‖g (theta x)‖ * ‖fderiv ℝ theta x‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ Λ * ‖g (theta x)‖ * Λ := by
        have := hb.pos
        gcongr
        · exact (hb.2 _ hux).1
        · exact (hb.2 _ hx).1
    _ = _ := by ring

/-- **The energy of the conjugate map.** -/
theorem cj_energy (hp : 0 ≤ p) (hS : MeasurableSet S) (h : ∀ x ∈ S, |dep x| ≤ 1 / 4)
    (hu : ∀ x ∈ S, |dep (u (theta x))| ≤ 1 / 4) :
    ∫⁻ x in S, 1 + H p sc q (mt (Dcj u g x)) ≤
      ENNReal.ofReal (Λ ^ 3) * ∫⁻ y in theta '' S, 1 + H p sc q (mt (g y)) := by
  calc _ ≤ ∫⁻ x in S, ENNReal.ofReal (Λ ^ 2) * (1 + H p sc q (mt (g (theta x)))) :=
        setLIntegral_mono' hS fun x hx => hb.one_add_H_Dcj hp (h x hx) (hu x hx)
    _ = ENNReal.ofReal (Λ ^ 2) * ∫⁻ x in S, 1 + H p sc q (mt (g (theta x))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Λ ^ 2) * (ENNReal.ofReal Λ *
          ∫⁻ y in theta '' S, 1 + H p sc q (mt (g y))) := by
        gcongr
        exact hb.lintegral_comp_le hS h fun y => 1 + H p sc q (mt (g y))
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2

theorem cj_memLp (hp : 1 < p) (hV : IsOpen V) (h : ∀ x ∈ V, |dep x| ≤ 1 / 4)
    (hu : ∀ x ∈ V, |dep (u (theta x))| ≤ 1 / 4) (hVΩ : MapsTo theta V Ω)
    (hw : WLoc (ENNReal.ofReal p) V (cj u) (Dcj u g))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict Ω)) :
    MemLp (Dcj u g) (ENNReal.ofReal p) (volume.restrict V) := by
  have hp0 : 0 < p := by linarith
  refine memLp_of_lintegral hp (hw.aesm (fact_one_lt hp).out.le hV) ?_
  have h1 : ∀ x ∈ V, ‖Dcj u g x‖ₑ ^ p ≤ ENNReal.ofReal (Λ ^ 2) ^ p * ‖g (theta x)‖ₑ ^ p := by
    intro x hx
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hb.norm_Dcj (h x hx) (hu x hx))
  have h2 : ENNReal.ofReal (Λ ^ 2) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  calc _ ≤ ∫⁻ x in V, ENNReal.ofReal (Λ ^ 2) ^ p * ‖g (theta x)‖ₑ ^ p :=
        setLIntegral_mono' hV.measurableSet h1
    _ = ENNReal.ofReal (Λ ^ 2) ^ p * ∫⁻ x in V, ‖g (theta x)‖ₑ ^ p :=
        lintegral_const_mul' _ _ h2
    _ ≤ ENNReal.ofReal (Λ ^ 2) ^ p * (ENNReal.ofReal Λ * ∫⁻ y in Ω, ‖g y‖ₑ ^ p) := by
        gcongr
        refine (hb.lintegral_comp_le hV.measurableSet h fun y => ‖g y‖ₑ ^ p).trans ?_
        gcongr
        exact hVΩ.image_subset
    _ < ⊤ := ENNReal.mul_lt_top h2.lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_lt_top_of_memLp hp hg))

omit hb in
/-- The preimage of a null set under the involution is a null set. -/
theorem ae_comp {Q : Sp 3 → Prop} (hQ : ∀ᵐ y, Q y) : ∀ᵐ x, x ∈ nbd 1 → Q (theta x) := by
  have h1 := volume_inter_preimage_null (f := theta) (f' := fderiv ℝ theta) (s := nbd 1)
    (isOpen_nbd 1).measurableSet (fun x hx => (hasFDerivAt_theta hx).hasFDerivWithinAt)
    (fun x hx => (det_theta_pos hx).ne') injOn_theta (ae_iff.1 hQ)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h1
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  exact ⟨hx.1, hx.2⟩

end ThetaBound

end DetCofPos.Paper
