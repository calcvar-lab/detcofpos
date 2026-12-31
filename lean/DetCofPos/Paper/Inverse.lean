import DetCofPos.RT.Immersion
import DetCofPos.RT.Glue
import DetCofPos.RT.Lift

/-!
# The local inverse of the immersion

`local_inverse` is `lem:inv` of the article. The numbers `(L, α, λ, β)` of the article are
`(C₀, c₀, r₀, B)`, and `m`, `μ` are `msc B h` and `h / msc B h`.
-/

open Set Function Metric Topology
open scoped ContDiff

namespace DetCofPos.Paper

open DetCofPos

/-- **`lem:inv`.** -/
theorem local_inverse {C₀ c₀ r₀ B h : ℝ} {γ : Sp 3 → Sp 3} {P : Set (Sp 3)}
    (G : Gam C₀ c₀ r₀ B h γ P) (hC : 1 ≤ C₀) (hc : 0 < c₀) (hB : 0 < B) (hh : 0 < h) {x : Sp 3}
    (hx : x ∈ tors) (hd : ∀ a ∈ P, r₀ / 4 * msc B h a ≤ ‖x - a‖) :
    (IsOpen (γ '' ball x (c₀ * msc B h x)) ∧ ContDiffOn ℝ ∞ γ (ball x (c₀ * msc B h x)) ∧
      ∃ i : Sp 3 → Sp 3, ContDiffOn ℝ ∞ i (γ '' ball x (c₀ * msc B h x)) ∧
        LeftInvOn i γ (ball x (c₀ * msc B h x))) ∧
    ball (γ x) (c₀ * h / (8 * C₀)) ⊆ γ '' ball x (1 / 2 * c₀ * msc B h x) ∧
    ∀ y ∈ ball x (c₀ * msc B h x), ∀ z ∈ ball x (c₀ * msc B h x),
      (h / msc B h x / (2 * C₀) * ‖y - z‖ ≤ ‖γ y - γ z‖ ∧
        ‖γ y - γ z‖ ≤ 2 * C₀ * (h / msc B h x) * ‖y - z‖) ∧
      1 / 48 ≤ (fderiv ℝ γ y).det / (fderiv ℝ γ z).det := by
  have hx0 : 0 < dep x := hx
  have hm : 0 < msc B h x := lt_min hh (div_pos hx0 hB)
  have hC0 : 0 < C₀ := by linarith
  set m := msc B h x with hmdef
  set U := ball x (c₀ * m) with hU
  set lam := h / m with hlam
  have hl : 0 < lam := div_pos hh hm
  obtain ⟨hs, hN⟩ := G.near x hx0 hd
  have hκ0 : (0 : ℝ) ≤ 1 / (8 * C₀) := by positivity
  have hκ8 : C₀ * (1 / (8 * C₀)) ≤ 1 / 8 := le_of_eq (by field_simp)
  have hκ : C₀ * (1 / (8 * C₀)) ≤ 1 / 2 := by linarith
  have hUo : IsOpen U := isOpen_ball
  have hinj : InjOn γ U := hN.injOn hC0.le hκ hl
  have hd' : ∀ y ∈ U, DifferentiableAt ℝ γ y := fun y hy =>
    (hs.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)
  have hopen : IsOpen (γ '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo y hy
    have h1 := (hN.mono hrU le_rfl le_rfl hl.le).surj rfl hC0 hκ hκ0 hl hr
    exact Filter.mem_of_superset (ball_mem_nhds _ (by positivity)) (h1.trans (image_mono hrU))
  refine ⟨⟨hopen, hs, invFunOn γ U, ?_, hinj.leftInvOn_invFunOn⟩, ?_,
    fun y hy z hz => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact hN.contDiffOn_inv rfl hUo hopen (by simp) hs
      (fun b hb => invFunOn_mem hb) (fun b hb => invFunOn_eq hb) hC0.le hκ hκ0 hl
  · have hr : 0 < 1 / 2 * c₀ * m := by positivity
    have hsub : ball x (1 / 2 * c₀ * m) ⊆ U := ball_subset_ball (by nlinarith [mul_pos hc hm])
    have h1 := (hN.mono hsub le_rfl le_rfl hl.le).surj rfl hC0 hκ hκ0 hl hr
    have e : lam * (1 / 2 * c₀ * m) / (4 * C₀) = c₀ * h / (8 * C₀) := by
      rw [hlam]; field_simp; ring
    rwa [e] at h1
  · have h1 := hN.lower hC0.le hκ hy hz hl.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  · refine (hN.upper hy hz).trans ?_
    have h1 : 1 / (8 * C₀) ≤ C₀ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : (C₀ + 1 / (8 * C₀)) ≤ 2 * C₀ := by linarith
    gcongr
  · have h1 := (hN.pair hUo hd' hC hκ8 hκ0 hl hz hy)
    rw [det_inverse h1.1] at h1
    rw [show (fderiv ℝ γ y).det / (fderiv ℝ γ z).det = _ from div_eq_inv_mul _ _]
    exact h1.2.2.2

end DetCofPos.Paper
