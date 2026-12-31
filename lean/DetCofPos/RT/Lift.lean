import DetCofPos.RT.Immersion
import DetCofPos.RT.Average
import DetCofPos.BlowUp

/-!
# The lift of a map close to the identity through the immersion with holes

Let `γ` be as in `Gam`, and let `u` be close to the identity. For a point `x` of the solid torus
outside the small balls around the points of `P`, the *lift* `lft x` is the point close to `x` with
`γ (lft x) = u (γ x)`.

* `RTSet`: the conditions on the constants; `UData`: the conditions on `u`.
* `lft_spec`: existence of the lift, and `‖lft x - x‖ ≤ 2 C₀ (msc x / h) ε`. The distance to the
  identity tends to zero at the boundary of the solid torus.
* `wloc_lft`: the lift is a Sobolev map, with the gradient `Dlft`.
* `H_Dlft_le`, `det_Dlft_pos`: bounds on the gradient, with constants that depend only on `C₀`.
* `ball_energy`: the energy of the lift on small balls.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

/-! ## Nearly linear maps in dimension three -/

section Pair

variable {f : Sp 3 → Sp 3} {s : Set (Sp 3)} {C κ lam : ℝ}

/-- The image of an open set under a nearly linear map is open. -/
theorem NearLin.isOpen_image (hf : NearLin f s C κ lam) (hs : IsOpen s) (hC : 0 < C)
    (hκ : C * κ ≤ 1 / 2) (hκ0 : 0 ≤ κ) (hl : 0 < lam) : IsOpen (f '' s) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hs x hx
  exact ⟨lam * r / (4 * C), by positivity,
    ((hf.mono hrs le_rfl le_rfl hl.le).surj rfl hC hκ hκ0 hl hr).trans (image_mono hrs)⟩

/-- The derivatives at two points. -/
theorem NearLin.pair (hf : NearLin f s C κ lam) (hs : IsOpen s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hC : 1 ≤ C) (hκ : C * κ ≤ 1 / 8) (hκ0 : 0 ≤ κ)
    (hl : 0 < lam) {a b : Sp 3} (ha : a ∈ s) (hb : b ∈ s) :
    (fderiv ℝ f a).det ≠ 0 ∧ ‖(fderiv ℝ f a).inverse‖ ≤ 2 * C / lam ∧
      ‖fderiv ℝ f b‖ ≤ 2 * C * lam ∧
        1 / 48 ≤ (fderiv ℝ f a).inverse.det * (fderiv ℝ f b).det := by
  have hκ' : C * κ ≤ 1 / 2 := by linarith
  have hκC : κ ≤ C := by nlinarith
  have low := (hf.fderiv_bounds (hs.mem_nhds ha) (hd a ha) (by linarith) hκ' hκ0 hl.le).2
  have up := (hf.fderiv_bounds (hs.mem_nhds hb) (hd b hb) (by linarith) hκ' hκ0 hl.le).1
  obtain ⟨L, h1, h2, h3⟩ := hf
  have da := NearLin.fderiv_sub h3 (hs.mem_nhds ha) (hd a ha) hκ0 hl.le
  have db := NearLin.fderiv_sub h3 (hs.mem_nhds hb) (hd b hb) hκ0 hl.le
  have hdet : (fderiv ℝ f a).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have h4 := low v
    have h5 : (fderiv ℝ f a) v = 0 := hv
    rw [h5, norm_zero, mul_zero] at h4
    exact hv0 (norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h4 hl) (norm_nonneg _)))
  have hinv : ‖(fderiv ℝ f a).inverse‖ ≤ 2 * C / lam := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h4 := low ((fderiv ℝ f a).inverse v)
    rw [apply_inverse_apply hdet] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith
  refine ⟨hdet, hinv, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v =>
    (up v).trans ?_, ?_⟩
  · gcongr; linarith
  · set T : Mat 3 3 := (fderiv ℝ f a).inverse.comp (fderiv ℝ f b) with hT
    have e1 : T.det = (fderiv ℝ f a).inverse.det * (fderiv ℝ f b).det := LinearMap.det_comp _ _
    have e2 : T - ContinuousLinearMap.id ℝ (Sp 3) =
        (fderiv ℝ f a).inverse.comp (fderiv ℝ f b - fderiv ℝ f a) := by
      refine ContinuousLinearMap.ext fun v => ?_
      change (fderiv ℝ f a).inverse (fderiv ℝ f b v) - v =
        (fderiv ℝ f a).inverse (fderiv ℝ f b v - fderiv ℝ f a v)
      rw [map_sub, inverse_apply_apply hdet]
    rw [← e1]
    refine det_ge_of_near_one ?_
    rw [e2]
    have h5 : ‖fderiv ℝ f b - fderiv ℝ f a‖ ≤ 2 * (κ * lam) := by
      calc _ = ‖(fderiv ℝ f b - L) - (fderiv ℝ f a - L)‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ 2 * C / lam * (2 * (κ * lam)) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
      _ = 4 * (C * κ) := by field_simp; ring
      _ ≤ _ := by linarith

/-- The derivative of the inverse map. -/
theorem fderiv_invFunOn (hinj : InjOn f s) (hs : IsOpen s) {a : Sp 3} (ha : a ∈ s)
    (hd : DifferentiableAt ℝ f a) (hdet : (fderiv ℝ f a).det ≠ 0)
    (hi : DifferentiableAt ℝ (invFunOn f s) (f a)) :
    fderiv ℝ (invFunOn f s) (f a) = (fderiv ℝ f a).inverse := by
  have h1 : (fun x => invFunOn f s (f x)) =ᶠ[𝓝 a] fun x => x := by
    filter_upwards [hs.mem_nhds ha] with x hx using hinj.leftInvOn_invFunOn hx
  have h2 : (fderiv ℝ (invFunOn f s) (f a)).comp (fderiv ℝ f a) = ContinuousLinearMap.id ℝ _ := by
    have h3 := fderiv_comp a hi hd
    have h4 : fderiv ℝ (invFunOn f s ∘ f) a = ContinuousLinearMap.id ℝ (Sp 3) := by
      rw [show (invFunOn f s ∘ f) = fun x => invFunOn f s (f x) from rfl, h1.fderiv_eq]
      exact fderiv_fun_id
    rw [← h3, h4]
  refine ContinuousLinearMap.ext fun v => ?_
  have h5 := congrArg (fun L : Mat 3 3 => L ((fderiv ℝ f a).inverse v)) h2
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h5
  rwa [apply_inverse_apply hdet] at h5

end Pair

/-! ## The holes -/

/-- The conditions on the immersion with holes and on its constants. -/
structure RTSet (C₀ c₀ r₀ B h : ℝ) (γ : Sp 3 → Sp 3) (P : Set (Sp 3)) : Prop where
  gam : Gam C₀ c₀ r₀ B h γ P
  hC : 1 ≤ C₀
  hc : 0 < c₀
  hc' : c₀ ≤ 1 / 40
  hr : 0 < r₀
  hr' : r₀ ≤ 1 / 60
  hB : 4 ≤ B
  hh : 0 < h
  hCh : C₀ * h ≤ 1 / 40

/-- The points where the estimates on the immersion hold. -/
def okSet (r₀ B h : ℝ) (P : Set (Sp 3)) : Set (Sp 3) :=
  {x | 0 < dep x ∧ ∀ p ∈ P, r₀ / 4 * msc B h p ≤ ‖x - p‖}

/-- The radius of the hole centered at `p`. -/
noncomputable def rad (r₀ B h : ℝ) (p : Sp 3) : ℝ := 5 / 6 * (r₀ * msc B h p)

/-- The points of the solid torus outside the balls of radius `(3/4) rad p`. -/
def outSet (r₀ B h : ℝ) (P : Set (Sp 3)) : Set (Sp 3) :=
  {x | 0 < dep x ∧ ∀ p ∈ P, 3 / 4 * rad r₀ B h p ≤ eN (x - p)}

section Holes

variable {C₀ c₀ r₀ B h : ℝ} {γ : Sp 3 → Sp 3} {P : Set (Sp 3)}

theorem msc_pos {B h : ℝ} (hB : 0 < B) (hh : 0 < h) {x : Sp 3} (hx : 0 < dep x) : 0 < msc B h x :=
  lt_min hh (by positivity)

theorem msc_le (B h : ℝ) (x : Sp 3) : msc B h x ≤ h := min_le_left _ _

theorem msc_le_dep {B h : ℝ} (hB : 4 ≤ B) {x : Sp 3} (hx : 0 < dep x) :
    4 * msc B h x ≤ dep x := by
  have h1 : msc B h x ≤ dep x / B := min_le_right _ _
  rw [le_div_iff₀ (by linarith)] at h1
  by_cases h2 : 0 ≤ msc B h x
  · nlinarith
  · push Not at h2; linarith

theorem continuous_msc (B h : ℝ) : Continuous (msc B h) :=
  continuous_const.min (continuous_dep.div_const B)

namespace RTSet

variable (S : RTSet C₀ c₀ r₀ B h γ P)
include S

theorem mpos {x : Sp 3} (hx : 0 < dep x) : 0 < msc B h x :=
  msc_pos (by linarith [S.hB]) S.hh hx

theorem mlip (x y : Sp 3) : msc B h x ≤ msc B h y + 30 * ‖x - y‖ := by
  have := (abs_le.1 (msc_lip (by linarith [S.hB]) h x y)).2
  linarith

theorem rad_pos {p : Sp 3} (hp : p ∈ P) : 0 < rad r₀ B h p := by
  have := S.mpos (S.gam.mem p hp).1
  have := S.hr
  rw [rad]; positivity

theorem out_sub_ok : outSet r₀ B h P ⊆ okSet r₀ B h P := by
  rintro x ⟨h1, h2⟩
  refine ⟨h1, fun p hp => ?_⟩
  have h3 := h2 p hp
  have h4 := eN_le_two_mul_norm (x - p)
  have h5 : 0 < r₀ * msc B h p := mul_pos S.hr (S.mpos (S.gam.mem p hp).1)
  rw [rad] at h3
  linarith

/-- A ball around a point outside the holes. -/
theorem ball_ok {x₀ : Sp 3} (hx₀ : x₀ ∈ outSet r₀ B h P) :
    ball x₀ (r₀ / 32 * msc B h x₀) ⊆ okSet r₀ B h P := by
  obtain ⟨h1, h2⟩ := hx₀
  have hm := S.mpos h1
  have hr := S.hr
  have hr' := S.hr'
  intro x hx
  rw [mem_ball, dist_eq_norm] at hx
  have hrm : r₀ * msc B h x₀ ≤ 1 / 60 * msc B h x₀ := by gcongr
  refine ⟨?_, fun p hp => ?_⟩
  · have h3 := (abs_le.1 (dep_lip x x₀)).1
    have h4 := msc_le_dep (h := h) S.hB h1
    linarith
  · have h3 := h2 p hp
    have h4 := eN_le_two_mul_norm (x₀ - p)
    have h5 : 0 < msc B h p := S.mpos (S.gam.mem p hp).1
    have h6 : ‖x₀ - p‖ ≤ ‖x - p‖ + ‖x - x₀‖ := by
      calc ‖x₀ - p‖ = ‖(x - p) - (x - x₀)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    rw [rad] at h3
    by_cases h7 : msc B h x₀ ≤ 2 * msc B h p
    · have : r₀ * msc B h x₀ ≤ r₀ * (2 * msc B h p) := by gcongr
      linarith
    · push Not at h7
      have h8 := S.mlip x₀ p
      have h9 : r₀ * msc B h p ≤ 1 / 60 * msc B h p := by gcongr
      linarith

/-- In a small ball there is at most one hole. -/
theorem one_hole {x : Sp 3} (hx : 0 < dep x) {y y' p p' : Sp 3} (hp : p ∈ P) (hp' : p' ∈ P)
    (hy : ‖y - x‖ < r₀ / 32 * msc B h x) (hy' : ‖y' - x‖ < r₀ / 32 * msc B h x)
    (h1 : eN (y - p) ≤ rad r₀ B h p) (h2 : eN (y' - p') ≤ rad r₀ B h p') : p = p' := by
  by_contra hne
  have h3 := S.gam.sep p hp p' hp' hne
  have hm := S.mpos hx
  have hr := S.hr
  have hr' := S.hr'
  have k1 := (norm_le_eN (y - p)).trans h1
  have k2 := (norm_le_eN (y' - p')).trans h2
  have k3 : ‖p - p'‖ ≤ ‖y - p‖ + ‖y - x‖ + ‖y' - x‖ + ‖y' - p'‖ := by
    calc ‖p - p'‖ = ‖-(y - p) + (y - x) + -(y' - x) + (y' - p')‖ := by congr 1; abel
      _ ≤ _ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) ?_)) le_rfl)
        · rw [norm_neg]
        · rw [norm_neg]
  have k4 := S.mlip x p
  have k5 : ‖x - p‖ ≤ ‖y - x‖ + ‖y - p‖ := by
    calc ‖x - p‖ = ‖-(y - x) + (y - p)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_neg])
  rw [rad] at k1 k2
  have hmp := S.mpos (S.gam.mem p hp).1
  have hmp' := S.mpos (S.gam.mem p' hp').1
  have k6 : r₀ * msc B h x ≤ 1 / 60 * msc B h x := by gcongr
  have k7 : r₀ * msc B h p ≤ 1 / 60 * msc B h p := by gcongr
  have k8 : msc B h x ≤ 2 * msc B h p := by linarith
  have k9 : r₀ * msc B h x ≤ r₀ * (2 * msc B h p) := by gcongr
  have k10 : 0 < r₀ * msc B h p' := by positivity
  have k11 : 0 < r₀ * msc B h p := by positivity
  linarith

end RTSet

end Holes

/-! ## The lift -/

/-- The cube where the map `u` is defined. -/
def cub : Set (Sp 3) := ball cQ (19 / 40)

/-- The conditions on the map `u`: `ε` is the distance to the identity, `ρ` the scale where the
energy is controlled, with the constant `T`. -/
structure UData (p : ℝ) (sc : CofExp) (q ε ρ : ℝ) (T : ℝ≥0∞) (u : Sp 3 → Sp 3) (g : Sp 3 → Mat 3 3) : Prop where
  wloc : WLoc (ENNReal.ofReal p) cub u g
  near : ∀ y ∈ cub, ‖u y - y‖ ≤ ε
  pos : ∀ᵐ y, y ∈ cub → 0 < (g y).det
  energy : ∀ y, ball y ρ ⊆ cub →
    ∫⁻ z in ball y ρ, H p sc q (mt (g z)) ≤ T * ENNReal.ofReal (ρ ^ 3)

/-- The conditions on `u` when the Sobolev regularity is known only at depth less than
`s₀` in absolute value. -/
structure UDataOn (s₀ p : ℝ) (sc : CofExp) (q ε ρ : ℝ) (T : ℝ≥0∞) (u : Sp 3 → Sp 3) (g : Sp 3 → Mat 3 3) :
    Prop where
  wloc : WLoc (ENNReal.ofReal p) (cub ∩ {y | |dep y| < s₀}) u g
  near : ∀ y ∈ cub, ‖u y - y‖ ≤ ε
  pos : ∀ᵐ y, y ∈ cub → 0 < (g y).det
  energy : ∀ y, ball y ρ ⊆ cub →
    ∫⁻ z in ball y ρ, H p sc q (mt (g z)) ≤ T * ENNReal.ofReal (ρ ^ 3)

theorem UData.on {p : ℝ} {sc : CofExp} {q ε ρ : ℝ} {T : ℝ≥0∞} {u : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}
    (h : UData p sc q ε ρ T u g) (s₀ : ℝ) : UDataOn s₀ p sc q ε ρ T u g :=
  ⟨h.wloc.mono inter_subset_left, h.near, h.pos, h.energy⟩

theorem dep_le_one (x : Sp 3) : dep x ≤ 1 := sub_le_self _ (norm_nonneg _)

/-- The lift of `u` through `γ`. -/
noncomputable def lft (c₀ B h : ℝ) (γ u : Sp 3 → Sp 3) (x : Sp 3) : Sp 3 :=
  invFunOn γ (ball x (c₀ * msc B h x / 2)) (u (γ x))

/-- The gradient of the lift. -/
noncomputable def Dlft (c₀ B h : ℝ) (γ u : Sp 3 → Sp 3) (g : Sp 3 → Mat 3 3) (x : Sp 3) : Mat 3 3 :=
  ((fderiv ℝ γ (lft c₀ B h γ u x)).inverse.comp (g (γ x))).comp (fderiv ℝ γ x)

namespace RTSet

variable {C₀ c₀ r₀ B h : ℝ} {γ : Sp 3 → Sp 3} {P : Set (Sp 3)} (S : RTSet C₀ c₀ r₀ B h γ P)
include S

theorem C0pos : 0 < C₀ := by linarith [S.hC]

theorem Ck : C₀ * (1 / (8 * C₀)) = 1 / 8 := by have := S.C0pos; field_simp

theorem k0 : 0 ≤ 1 / (8 * C₀) := by have := S.C0pos; positivity

theorem lpos {x : Sp 3} (hx : 0 < dep x) : 0 < h / msc B h x := div_pos S.hh (S.mpos hx)

theorem near {x : Sp 3} (hx : x ∈ okSet r₀ B h P) :
    ContDiffOn ℝ ∞ γ (ball x (c₀ * msc B h x)) ∧
      NearLin γ (ball x (c₀ * msc B h x)) C₀ (1 / (8 * C₀)) (h / msc B h x) :=
  S.gam.near x hx.1 hx.2

theorem diff {x : Sp 3} (hx : x ∈ okSet r₀ B h P) :
    ∀ y ∈ ball x (c₀ * msc B h x), DifferentiableAt ℝ γ y := fun y hy =>
  ((S.near hx).1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)

/-- The derivatives of the immersion at two points of a small ball. -/
theorem pair {x : Sp 3} (hx : x ∈ okSet r₀ B h P) {a b : Sp 3} (ha : a ∈ ball x (c₀ * msc B h x))
    (hb : b ∈ ball x (c₀ * msc B h x)) :
    (fderiv ℝ γ a).det ≠ 0 ∧ ‖(fderiv ℝ γ a).inverse‖ ≤ 2 * C₀ / (h / msc B h x) ∧
      ‖fderiv ℝ γ b‖ ≤ 2 * C₀ * (h / msc B h x) ∧
        1 / 48 ≤ (fderiv ℝ γ a).inverse.det * (fderiv ℝ γ b).det :=
  (S.near hx).2.pair isOpen_ball (S.diff hx) S.hC S.Ck.le S.k0 (S.lpos hx.1) ha hb

/-- The points of the solid torus and their images stay in the cube. -/
theorem maps {x : Sp 3} (hx : 0 < dep x) : γ x ∈ ball cQ (17 / 40) := by
  have h1 := S.gam.close x hx
  have h2 := S.hCh
  have h3 : ‖x - cQ‖ < 2 / 5 := by
    refine (pi_norm_lt_iff (by norm_num)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact torus_subset hx i
  rw [mem_ball, dist_eq_norm]
  calc ‖γ x - cQ‖ = ‖(γ x - x) + (x - cQ)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < _ := by linarith

theorem maps' {x : Sp 3} (hx : 0 < dep x) : γ x ∈ cub :=
  ball_subset_ball (by norm_num) (S.maps hx)

/-- **Existence of the lift.** -/
theorem lft_spec {u : Sp 3 → Sp 3} {ε : ℝ} (hε : 16 * C₀ * ε ≤ c₀ * h)
    {x : Sp 3} (hx : x ∈ okSet r₀ B h P) (hu : ‖u (γ x) - γ x‖ ≤ ε) :
    lft c₀ B h γ u x ∈ ball x (c₀ * msc B h x / 2) ∧ γ (lft c₀ B h γ u x) = u (γ x) ∧
      ‖lft c₀ B h γ u x - x‖ ≤ 2 * C₀ * (msc B h x / h) * ε := by
  have hC := S.C0pos
  have hh := S.hh
  have hc := S.hc
  have hm := S.mpos hx.1
  have hl := S.lpos hx.1
  have hs : ball x (c₀ * msc B h x / 2) ⊆ ball x (c₀ * msc B h x) :=
    ball_subset_ball (by have := mul_pos hc hm; linarith)
  have n1 := (S.near hx).2.mono hs le_rfl le_rfl hl.le
  have h1 := n1.surj rfl hC (by rw [S.Ck]; norm_num) S.k0 hl (by positivity)
  have h2 : u (γ x) ∈ ball (γ x) (h / msc B h x * (c₀ * msc B h x / 2) / (4 * C₀)) := by
    rw [mem_ball, dist_eq_norm]
    refine hu.trans_lt ?_
    have e : h / msc B h x * (c₀ * msc B h x / 2) / (4 * C₀) = c₀ * h / (8 * C₀) := by
      field_simp; norm_num
    rw [e, lt_div_iff₀ (by positivity)]
    have : 0 < c₀ * h := by positivity
    linarith
  have h3 := h1 h2
  have h4 : lft c₀ B h γ u x ∈ ball x (c₀ * msc B h x / 2) := invFunOn_mem h3
  have h5 : γ (lft c₀ B h γ u x) = u (γ x) := invFunOn_eq h3
  refine ⟨h4, h5, ?_⟩
  have h6 := n1.lower hC.le (by rw [S.Ck]; norm_num) h4 (mem_ball_self (by positivity)) hl.le
  rw [h5] at h6
  have h7 : h / msc B h x * ‖lft c₀ B h γ u x - x‖ ≤ 2 * C₀ * ε :=
    h6.trans (by gcongr)
  rw [div_mul_eq_mul_div, div_le_iff₀ hm] at h7
  rw [show 2 * C₀ * (msc B h x / h) * ε = 2 * C₀ * ε * msc B h x / h by ring, le_div_iff₀ hh]
  linarith

/-- The lift stays in a fixed ball around a point `x₀`. -/
theorem lft_mem {u : Sp 3 → Sp 3} {ε : ℝ} (hε : 16 * C₀ * ε ≤ c₀ * h) {x x₀ : Sp 3}
    (hx : x ∈ okSet r₀ B h P) (hu : ‖u (γ x) - γ x‖ ≤ ε) (hx₀ : 0 < dep x₀)
    (hxx : ‖x - x₀‖ < c₀ * msc B h x₀ / 8) :
    lft c₀ B h γ u x ∈ ball x₀ (c₀ * msc B h x₀) := by
  have h1 := (S.lft_spec hε hx hu).1
  rw [mem_ball, dist_eq_norm] at h1 ⊢
  have hm := S.mpos hx₀
  have h2 := S.mlip x x₀
  have hc := S.hc
  have h3 : c₀ * msc B h x₀ ≤ 1 / 40 * msc B h x₀ := by gcongr; exact S.hc'
  have h4 : c₀ * msc B h x ≤ c₀ * (11 / 10 * msc B h x₀) := by gcongr; linarith
  have h5 : 0 < c₀ * msc B h x₀ := by positivity
  calc _ = ‖(lft c₀ B h γ u x - x) + (x - x₀)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < _ := by linarith

/-- Near `x₀`, the lift is the composition with a fixed inverse of the immersion. -/
theorem lft_eq {u : Sp 3 → Sp 3} {ε : ℝ} (hε : 16 * C₀ * ε ≤ c₀ * h) {x x₀ : Sp 3}
    (hx : x ∈ okSet r₀ B h P) (hu : ‖u (γ x) - γ x‖ ≤ ε) (hx₀ : x₀ ∈ okSet r₀ B h P)
    (hxx : ‖x - x₀‖ < c₀ * msc B h x₀ / 8) :
    lft c₀ B h γ u x = invFunOn γ (ball x₀ (c₀ * msc B h x₀)) (u (γ x)) := by
  have hinj : InjOn γ (ball x₀ (c₀ * msc B h x₀)) :=
    (S.near hx₀).2.injOn S.C0pos.le (by rw [S.Ck]; norm_num) (S.lpos hx₀.1)
  have h1 := S.lft_mem hε hx hu hx₀.1 hxx
  rw [← (S.lft_spec hε hx hu).2.1]
  exact (hinj.leftInvOn_invFunOn h1).symm

/-- The small ball around a point outside the holes. -/
theorem small_ball {x₀ : Sp 3} (hx₀ : x₀ ∈ outSet r₀ B h P) :
    ∃ s > 0, ball x₀ s ⊆ okSet r₀ B h P ∧ s ≤ c₀ * msc B h x₀ / 8 := by
  have hm := S.mpos hx₀.1
  have hc := S.hc
  have hr := S.hr
  exact ⟨min (r₀ / 32 * msc B h x₀) (c₀ * msc B h x₀ / 8), by positivity,
    (ball_subset_ball (min_le_left _ _)).trans (S.ball_ok hx₀), min_le_right _ _⟩

variable {s₀ p : ℝ} {sc : CofExp} {q ε ρ : ℝ} {T : ℝ≥0∞} {u : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}

/-- The immersion preserves the region where the depth is less than `s₀`. -/
theorem maps_lt (hs : 32 * C₀ * h ≤ s₀) {x : Sp 3} (hx : 0 < dep x) (hxs : dep x < s₀) :
    γ x ∈ cub ∩ {y | |dep y| < s₀} := by
  refine ⟨S.maps' hx, ?_⟩
  change |dep (γ x)| < s₀
  have hCh : 0 < C₀ * h := mul_pos S.C0pos S.hh
  by_cases h1 : C₀ * h ≤ dep x
  · rw [S.gam.far x h1, abs_of_pos hx]; exact hxs
  · have h2 := S.gam.close x hx
    have h3 := abs_le.1 (dep_lip (γ x) x)
    rw [abs_lt]
    constructor <;> linarith [h3.1, h3.2, not_le.1 h1]

/-- **The lift is a Sobolev map.** -/
theorem wloc_lft (hp : 1 < p) (hu : UDataOn s₀ p sc q ε ρ T u g) (hs : 32 * C₀ * h ≤ s₀)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {x₀ : Sp 3} (hx₀ : x₀ ∈ outSet r₀ B h P) (hxs : dep x₀ < s₀) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ okSet r₀ B h P ∧
      WLoc (ENNReal.ofReal p) U (lft c₀ B h γ u) (Dlft c₀ B h γ u g) := by
  have f1 := fact_one_lt hp
  have f2 := fact_ne_top (p := p)
  obtain ⟨s', hs0', hsok', hs'⟩ := S.small_ball hx₀
  obtain ⟨s'', hs0'', hs''⟩ := Metric.isOpen_iff.1
    (isOpen_lt continuous_dep (continuous_const (y := s₀))) x₀ hxs
  set s := min s' s'' with hsdef
  have hs0 : 0 < s := lt_min hs0' hs0''
  have hsok : ball x₀ s ⊆ okSet r₀ B h P := (ball_subset_ball (min_le_left _ _)).trans hsok'
  have hsd : ∀ x ∈ ball x₀ s, dep x < s₀ := fun x hx =>
    hs'' (ball_subset_ball (min_le_right _ _) hx)
  have hsm : s ≤ c₀ * msc B h x₀ / 8 := (min_le_left _ _).trans hs'
  have hm := S.mpos hx₀.1
  have hc := S.hc
  have hok := S.out_sub_ok hx₀
  set b := ball x₀ (c₀ * msc B h x₀) with hb
  have hsb : ball x₀ s ⊆ b := ball_subset_ball (by have := mul_pos hc hm; linarith)
  obtain ⟨n1, n2⟩ := S.near hok
  have hκ : C₀ * (1 / (8 * C₀)) ≤ 1 / 2 := by rw [S.Ck]; norm_num
  have hinj : InjOn γ b := n2.injOn S.C0pos.le hκ (S.lpos hx₀.1)
  have hdet : ∀ x ∈ b, (fderiv ℝ γ x).det ≠ 0 := fun x hx => (S.pair hok hx hx).1
  -- composition on the right
  have w1 : WLoc (ENNReal.ofReal p) (ball x₀ s) (fun x => u (γ x))
      fun x => (g (γ x)).comp (fderiv ℝ γ x) :=
    WLoc.comp_diffeo (isOpen_ball.inter (isOpen_lt continuous_dep.abs continuous_const))
      isOpen_ball (n1.mono hsb) (hinj.mono hsb)
      (fun x hx => hdet x (hsb hx)) (fun x hx => S.maps_lt hs (hsok hx).1 (hsd x hx)) hu.wloc
  -- composition on the left
  have hI : IsOpen (γ '' b) := n2.isOpen_image isOpen_ball S.C0pos hκ S.k0 (S.lpos hx₀.1)
  have hi : ContDiffOn ℝ ∞ (invFunOn γ b) (γ '' b) :=
    n2.contDiffOn_inv rfl isOpen_ball hI (by simp) n1 (fun y hy => invFunOn_mem hy)
      (fun y hy => invFunOn_eq hy) S.C0pos.le hκ S.k0 (S.lpos hx₀.1)
  have hn : ∀ x ∈ ball x₀ s, ‖u (γ x) - γ x‖ ≤ ε := fun x hx =>
    hu.near _ (S.maps' (hsok hx).1)
  have hxx : ∀ x ∈ ball x₀ s, ‖x - x₀‖ < c₀ * msc B h x₀ / 8 := fun x hx => by
    rw [← dist_eq_norm]; exact (mem_ball.1 hx).trans_le hsm
  have hmem : ∀ x ∈ ball x₀ s, lft c₀ B h γ u x ∈ b := fun x hx =>
    S.lft_mem hε (hsok hx) (hn x hx) hx₀.1 (hxx x hx)
  have hγl : ∀ x ∈ ball x₀ s, γ (lft c₀ B h γ u x) = u (γ x) := fun x hx =>
    (S.lft_spec hε (hsok hx) (hn x hx)).2.1
  have w2 := w1.comp_contDiffOn isOpen_ball hI
    (fun x hx => ⟨_, hmem x hx, hγl x hx⟩) hi
  refine ⟨ball x₀ s, isOpen_ball, mem_ball_self hs0, hsok, w2.congr (fun x hx => ?_) fun x hx => ?_⟩
  · exact (S.lft_eq hε (hsok hx) (hn x hx) hok (hxx x hx)).symm
  · have h1 := fderiv_invFunOn hinj isOpen_ball (hmem x hx) (S.diff hok _ (hmem x hx))
      (hdet _ (hmem x hx))
      ((hi.contDiffAt (hI.mem_nhds ⟨_, hmem x hx, rfl⟩)).differentiableAt (by simp))
    rw [hγl x hx] at h1
    simp only [h1, Dlft]
    rfl

/-- The gradients of the immersion in the formula for `Dlft`. -/
theorem pair_lft (hu : UDataOn s₀ p sc q ε ρ T u g) (hε : 16 * C₀ * ε ≤ c₀ * h) {x : Sp 3}
    (hx : x ∈ okSet r₀ B h P) :
    ‖(fderiv ℝ γ (lft c₀ B h γ u x)).inverse‖ * ‖fderiv ℝ γ x‖ ≤ 4 * C₀ ^ 2 ∧
      1 / 48 ≤ (fderiv ℝ γ (lft c₀ B h γ u x)).inverse.det * (fderiv ℝ γ x).det := by
  have hm := S.mpos hx.1
  have hc := S.hc
  have h1 := (S.lft_spec hε hx (hu.near _ (S.maps' hx.1))).1
  have h2 : lft c₀ B h γ u x ∈ ball x (c₀ * msc B h x) :=
    ball_subset_ball (by have := mul_pos hc hm; linarith) h1
  obtain ⟨-, h3, h4, h5⟩ := S.pair hx h2 (mem_ball_self (by positivity))
  refine ⟨?_, h5⟩
  have hl := S.lpos hx.1
  have hC := S.C0pos
  have hh := S.hh
  calc _ ≤ 2 * C₀ / (h / msc B h x) * (2 * C₀ * (h / msc B h x)) := by gcongr
    _ = _ := by field_simp; norm_num

/-- The constant for the energy density of the lift. -/
noncomputable def _root_.DetCofPos.kH (p : ℝ) (sc : CofExp) (q C₀ : ℝ) : ℝ :=
  (27 * (4 * C₀ ^ 2)) ^ p + ((27 * (4 * C₀ ^ 2)) ^ 2) ^ (sc : ℝ) + (1 / 48) ^ (-q)

theorem H_Dlft_le (hp : 0 < p) (hq : 0 < q) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {x : Sp 3} (hx : x ∈ okSet r₀ B h P) :
    H p sc q (mt (Dlft c₀ B h γ u g x)) ≤ ENNReal.ofReal (kH p sc q C₀) * H p sc q (mt (g (γ x))) :=
  H_comp_le hp hq (by norm_num) (S.pair_lft hu hε hx).1 (S.pair_lft hu hε hx).2

theorem det_Dlft_pos (hu : UDataOn s₀ p sc q ε ρ T u g) (hε : 16 * C₀ * ε ≤ c₀ * h) {x : Sp 3}
    (hx : x ∈ okSet r₀ B h P) (hg : 0 < (g (γ x)).det) : 0 < (Dlft c₀ B h γ u g x).det := by
  have h1 := (S.pair_lft hu hε hx).2
  have e1 : (Dlft c₀ B h γ u g x).det =
      (fderiv ℝ γ (lft c₀ B h γ u x)).inverse.det * (g (γ x)).det * (fderiv ℝ γ x).det := by
    have e2 : (Dlft c₀ B h γ u g x).det = ((fderiv ℝ γ (lft c₀ B h γ u x)).inverse.comp
        (g (γ x))).det * (fderiv ℝ γ x).det := LinearMap.det_comp _ _
    have e3 : ((fderiv ℝ γ (lft c₀ B h γ u x)).inverse.comp (g (γ x))).det =
        (fderiv ℝ γ (lft c₀ B h γ u x)).inverse.det * (g (γ x)).det := LinearMap.det_comp _ _
    rw [e2, e3]
  rw [e1]
  have h2 : 0 < (fderiv ℝ γ (lft c₀ B h γ u x)).inverse.det * (fderiv ℝ γ x).det := by linarith
  calc 0 < (fderiv ℝ γ (lft c₀ B h γ u x)).inverse.det * (fderiv ℝ γ x).det * (g (γ x)).det :=
        mul_pos h2 hg
    _ = _ := by ring

/-- The determinant of the lift is positive almost everywhere outside the small balls. -/
theorem ae_det_Dlft (hu : UDataOn s₀ p sc q ε ρ T u g) (hε : 16 * C₀ * ε ≤ c₀ * h) :
    ∀ᵐ x, x ∈ outSet r₀ B h P → 0 < (Dlft c₀ B h γ u g x).det := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  have hx₀ : x₀ ∈ outSet r₀ B h P := by
    by_contra hne; exact hx₀ fun h' => absurd h' hne
  obtain ⟨s, hs0, hsok, hs⟩ := S.small_ball hx₀
  have hm := S.mpos hx₀.1
  have hc := S.hc
  have hok := S.out_sub_ok hx₀
  have hsb : ball x₀ s ⊆ ball x₀ (c₀ * msc B h x₀) :=
    ball_subset_ball (by have := mul_pos hc hm; linarith)
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x₀ hs0), ?_⟩
  obtain ⟨n1, n2⟩ := S.near hok
  have hinj : InjOn γ (ball x₀ s) :=
    (n2.injOn S.C0pos.le (by rw [S.Ck]; norm_num) (S.lpos hx₀.1)).mono hsb
  have h1 := volume_inter_preimage_null (f := γ) (f' := fun x => fderiv ℝ γ x)
    (s := ball x₀ s) measurableSet_ball
    (fun x hx => (S.diff hok x (hsb hx)).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => (S.pair hok (hsb hx) (hsb hx)).1) hinj (ae_iff.1 hu.pos)
  have h2 : {a | ¬ (a ∈ outSet r₀ B h P → 0 < (Dlft c₀ B h γ u g a).det)} ∩ ball x₀ s ⊆
      ball x₀ s ∩ γ ⁻¹' {a | ¬ (a ∈ cub → 0 < (g a).det)} := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨hx2, fun h' => hx1 fun _ => ?_⟩
    exact S.det_Dlft_pos hu hε (hsok hx2) (h' (S.maps' (hsok hx2).1))
  exact measure_mono_null h2 h1

/-- **The energy of the lift on small balls.** -/
theorem ball_energy (hp : 0 < p) (hq : 0 < q) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ c₀) (hρ : ρ = 2 * C₀ * t * h)
    {x : Sp 3} (hx : x ∈ okSet r₀ B h P) {E : Set (Sp 3)} (hE : MeasurableSet E)
    (hEok : E ⊆ okSet r₀ B h P) :
    ∫⁻ y in E ∩ ball x (t * msc B h x), H p sc q (mt (Dlft c₀ B h γ u g y)) ≤
      ENNReal.ofReal (kH p sc q C₀ * (384 * C₀ ^ 6)) * T * ENNReal.ofReal ((t * msc B h x) ^ 3) := by
  have hm := S.mpos hx.1
  have hc := S.hc
  have hC := S.C0pos
  have hh := S.hh
  have hl := S.lpos hx.1
  have hok := hx
  have hkH : 0 ≤ kH p sc q C₀ :=
    add_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (by norm_num) _)
  set b := ball x (t * msc B h x) with hb
  have hbb : b ⊆ ball x (c₀ * msc B h x) := ball_subset_ball (by gcongr)
  have hκ : C₀ * (1 / (8 * C₀)) ≤ 1 / 2 := by rw [S.Ck]; norm_num
  obtain ⟨n1, n2⟩ := S.near hok
  -- the image of the small ball
  have him : γ '' b ⊆ ball (γ x) ρ := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := n2.upper (hbb hy) (mem_ball_self (by positivity))
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have h2 : C₀ + 1 / (8 * C₀) ≤ 2 * C₀ := by
      have : 1 / (8 * C₀) ≤ C₀ := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [S.hC]
      linarith
    calc _ ≤ (C₀ + 1 / (8 * C₀)) * (h / msc B h x) * ‖y - x‖ := h1
      _ ≤ 2 * C₀ * (h / msc B h x) * ‖y - x‖ := by gcongr
      _ < 2 * C₀ * (h / msc B h x) * (t * msc B h x) := by gcongr
      _ = ρ := by rw [hρ]; field_simp
  have hcub : ball (γ x) ρ ⊆ cub := by
    have h1 := S.maps hx.1
    rw [mem_ball] at h1
    refine ball_subset_ball' ?_
    have h2 : ρ ≤ 2 / 40 := by
      rw [hρ]
      calc 2 * C₀ * t * h = 2 * t * (C₀ * h) := by ring
        _ ≤ 2 * 1 * (1 / 40) := by
          gcongr
          · linarith [S.hc']
          · exact S.hCh
        _ = _ := by norm_num
    linarith
  -- change of variables
  set K : ℝ := 48 * C₀ ^ 3 / (h / msc B h x) ^ 3 with hK
  have hK0 : 0 < K := by positivity
  have hdet : ∀ y ∈ b, 1 ≤ K * |(fderiv ℝ γ y).det| := by
    intro y hy
    obtain ⟨h1, h2, -, -⟩ := S.pair hok (hbb hy) (hbb hy)
    have h3 := abs_det_le (fderiv ℝ γ y).inverse
    rw [det_inverse h1, abs_inv] at h3
    have h4 : ‖(fderiv ℝ γ y).inverse‖ ^ 3 ≤ (2 * C₀ / (h / msc B h x)) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 3
    have h5 : |(fderiv ℝ γ y).det|⁻¹ ≤ K := by
      refine h3.trans ?_
      calc _ ≤ 6 * (2 * C₀ / (h / msc B h x)) ^ 3 := by gcongr
        _ = K := by rw [hK, div_pow]; ring
    have h6 : 0 < |(fderiv ℝ γ y).det| := abs_pos.2 h1
    rwa [inv_le_iff_one_le_mul₀ h6] at h5
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (s := b) (f := γ)
    (f' := fun y => fderiv ℝ γ y) measurableSet_ball
    (fun y hy => (S.diff hok y (hbb hy)).hasFDerivAt.hasFDerivWithinAt)
    ((n2.injOn hC.le hκ hl).mono hbb) (fun z => H p sc q (mt (g z)))
  calc _ ≤ ∫⁻ y in E ∩ b, ENNReal.ofReal (kH p sc q C₀) * H p sc q (mt (g (γ y))) :=
        setLIntegral_mono' (hE.inter measurableSet_ball) fun y hy =>
          S.H_Dlft_le hp hq hu hε (hEok hy.1)
    _ ≤ ∫⁻ y in b, ENNReal.ofReal (kH p sc q C₀) * H p sc q (mt (g (γ y))) :=
        lintegral_mono_set inter_subset_right
    _ = ENNReal.ofReal (kH p sc q C₀) * ∫⁻ y in b, H p sc q (mt (g (γ y))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (kH p sc q C₀) * (ENNReal.ofReal K *
        ∫⁻ y in b, ENNReal.ofReal |(fderiv ℝ γ y).det| * H p sc q (mt (g (γ y)))) := by
        gcongr
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hK0.le]
        exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 (hdet y hy))
    _ ≤ ENNReal.ofReal (kH p sc q C₀) * (ENNReal.ofReal K * (T * ENNReal.ofReal (ρ ^ 3))) := by
        rw [← hcv]
        gcongr
        exact (lintegral_mono_set him).trans (hu.energy _ hcub)
    _ = _ := by
        have e : kH p sc q C₀ * (K * ρ ^ 3) =
            kH p sc q C₀ * (384 * C₀ ^ 6) * (t * msc B h x) ^ 3 := by
          rw [hK, hρ]; field_simp; ring
        have hρ0 : 0 < ρ := by rw [hρ]; positivity
        rw [show ENNReal.ofReal (kH p sc q C₀) * (ENNReal.ofReal K * (T * ENNReal.ofReal (ρ ^ 3))) =
          ENNReal.ofReal (kH p sc q C₀) * (ENNReal.ofReal K * ENNReal.ofReal (ρ ^ 3)) * T by ring,
          ← ENNReal.ofReal_mul hK0.le, ← ENNReal.ofReal_mul hkH, e,
          ENNReal.ofReal_mul (by positivity)]
        ring

end RTSet

end DetCofPos
