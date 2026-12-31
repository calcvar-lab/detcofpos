import DetCofPos.Annulus.Affine
import DetCofPos.Annulus.Push

/-!
# The region between two spheres

`exists_annulusChart`: let `f` be a chart of a ball with its outer collar, and `h₀` a chart of a
larger region `E₀` onto a convex body. If both charts have cost `L`, then the region
`E₀ \ inner S` has a chart onto the annulus `{1 ≤ |z| ≤ 2}` with cost `2 · 10¹² L²⁵`.

The chart is the composition of three maps: `Θ` makes the hole small (`exists_push`), the outer
chart `h₀` sends the small hole to a convex body because it is affine near it
(`exists_affine_ball`), and `ringMap` sends the region between two convex bodies onto the annulus.

No cited result is used, and the constant is explicit: there is no compactness argument.
-/

open Set Function

namespace DetCofPos

variable {L : ℝ} {S G : Set (Sp 3)} {f h₀ : Sp 3 → Sp 3}

/-- The hole seen in the chart `h₀`: near `p`, the two charts differ by a linear map `M`. -/
theorem exists_transition (hL : 1 ≤ L) (hf : IsBallChart L S G f) {E₀ : Set (Sp 3)}
    (hh : BiLip L h₀ E₀) (hG : G ⊆ E₀)
    (hpieces : ∃ I : Finset (Set (Sp 3)), (I.card : ℝ) ≤ L ∧ (∀ C ∈ I, Convex ℝ C) ∧
      inner S ⊆ ⋃ C ∈ I, C ∧ ∀ C ∈ I, ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn h₀ A C) :
    ∃ (q q₀ : Sp 3) (M : Sp 3 →ₗ[ℝ] Sp 3), tetN q ≤ 1 / 2 ∧
      (∀ w, (L ^ 2)⁻¹ * eN w ≤ eN (M w) ∧ eN (M w) ≤ L ^ 2 * eN w) ∧
      (∀ y, eN (y - q₀) ≤ 1 / (18432 * L ^ 8) → y ∈ h₀ '' E₀) ∧
      (∀ x ∈ E₀, tetN (M (h₀ x - q₀)) ≤ 1 / (18432 * L ^ 8) →
        x ∈ G ∧ f x - q = M (h₀ x - q₀)) ∧
      ∀ x ∈ G, tetN (f x - q) ≤ 1 / (18432 * L ^ 8) → M (h₀ x - q₀) = f x - q := by
  have hL0 : 0 < L := by linarith
  obtain ⟨p, a₁, a₀, hp, hball⟩ := exists_affine_ball hL hf hpieces
  set r : ℝ := 1 / (18432 * L ^ 7) with hr
  have hr0 : 0 < r := by positivity
  have hrL : L * (1 / (18432 * L ^ 8)) = r := by rw [hr]; field_simp
  have hSG : inner S ⊆ G := subset_union_right.trans hf.sub
  have hpS : p ∈ inner S := by
    have := (hball 0 (by rw [eN_eq_zero.2 rfl]; exact hr0.le)).1
    rwa [add_zero] at this
  -- the two linear parts
  have hb₁ := linear_bound (a := a₁) (l := L⁻¹) (c := L) hr0 fun v hv => by
    obtain ⟨h1, h2, -⟩ := hball v hv
    have h3 := hf.biLip _ (hSG h1) _ (hSG hpS)
    rwa [h2, add_sub_cancel_left, add_sub_cancel_left] at h3
  have hb₀ := linear_bound (a := a₀) (l := L⁻¹) (c := L) hr0 fun v hv => by
    obtain ⟨h1, -, h2⟩ := hball v hv
    have h3 := hh _ (hG (hSG h1)) _ (hG (hSG hpS))
    rwa [h2, add_sub_cancel_left, add_sub_cancel_left] at h3
  have hinj : Injective a₀ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := (hb₀ v).1
    rw [hv, eN_eq_zero.2 rfl, inv_mul_le_iff₀ hL0, mul_zero] at h1
    exact eN_eq_zero.1 (le_antisymm h1 (eN_nonneg v))
  set e := LinearEquiv.ofInjectiveEndo a₀ hinj with he
  have hev : ∀ v, e v = a₀ v := fun _ => rfl
  have hes : ∀ w, a₀ (e.symm w) = w := fun w => e.apply_symm_apply w
  have hsv : ∀ v, e.symm (a₀ v) = v := fun v => e.symm_apply_apply v
  have hbs : ∀ w, L⁻¹ * eN w ≤ eN (e.symm w) ∧ eN (e.symm w) ≤ L * eN w := by
    intro w
    have h1 := hb₀ (e.symm w)
    rw [hes, inv_mul_le_iff₀ hL0] at h1
    exact ⟨by rw [inv_mul_le_iff₀ hL0]; exact h1.2, h1.1⟩
  refine ⟨f p, h₀ p, a₁ ∘ₗ e.symm.toLinearMap, hp, fun w => ?_, fun y hy => ?_, fun x hx h => ?_,
    fun x hx h => ?_⟩
  · change (L ^ 2)⁻¹ * eN w ≤ eN (a₁ (e.symm w)) ∧ eN (a₁ (e.symm w)) ≤ L ^ 2 * eN w
    constructor
    · calc (L ^ 2)⁻¹ * eN w = L⁻¹ * (L⁻¹ * eN w) := by rw [sq, mul_inv, mul_assoc]
        _ ≤ L⁻¹ * eN (e.symm w) := by gcongr; exact (hbs w).1
        _ ≤ _ := (hb₁ _).1
    · calc _ ≤ L * eN (e.symm w) := (hb₁ _).2
        _ ≤ L * (L * eN w) := by gcongr; exact (hbs w).2
        _ = _ := by ring
  · have h1 : eN (e.symm (y - h₀ p)) ≤ r := by
      rw [← hrL]; exact (hbs _).2.trans (by gcongr)
    obtain ⟨h2, -, h3⟩ := hball _ h1
    rw [hes, add_sub_cancel] at h3
    exact ⟨_, hG (hSG h2), h3⟩
  · -- the point `x` is in the small ball
    change tetN (a₁ (e.symm (h₀ x - h₀ p))) ≤ _ at h
    change x ∈ G ∧ f x - f p = a₁ (e.symm (h₀ x - h₀ p))
    set v := e.symm (h₀ x - h₀ p) with hv
    have h1 : eN v ≤ r := by
      have h2 := (hb₁ v).1
      rw [inv_mul_le_iff₀ hL0] at h2
      have h3 := isGauge_tetN.lower (a₁ v)
      rw [one_mul] at h3
      rw [← hrL]
      exact h2.trans (by gcongr; exact h3.trans h)
    obtain ⟨h2, h3, h4⟩ := hball v h1
    rw [hv, hes, add_sub_cancel] at h4
    have h5 : p + v = x := hh.injOn hL (hG (hSG h2)) hx h4
    rw [h5] at h2 h3
    exact ⟨hSG h2, by rw [h3, add_sub_cancel_left]⟩
  · change a₁ (e.symm (h₀ x - h₀ p)) = f x - f p
    have h1 : eN (x - p) ≤ r := by
      have h2 := (hf.biLip x hx p (hSG hpS)).1
      rw [inv_mul_le_iff₀ hL0] at h2
      have h3 := isGauge_tetN.lower (f x - f p)
      rw [one_mul] at h3
      rw [← hrL]
      exact h2.trans (by gcongr; exact h3.trans h)
    obtain ⟨-, h3, h4⟩ := hball _ h1
    rw [add_sub_cancel] at h3 h4
    rw [h4, h3, add_sub_cancel_left, add_sub_cancel_left, hsv]

/-- **The region between two spheres.** -/
theorem exists_annulusChart (hL : 1 ≤ L) (hf : IsBallChart L S G f) {E₀ L₀ : Set (Sp 3)}
    (hh : BiLip L h₀ E₀) (him : h₀ '' E₀ = L₀) (hconv : Convex ℝ L₀) (hcl : IsClosed L₀)
    (hdiam : ∀ y ∈ L₀, ∀ y' ∈ L₀, eN (y - y') ≤ 2) (hG : ∀ x ∈ G, x ∈ E₀ ∧ h₀ x ∈ interior L₀)
    (hpieces : ∃ I : Finset (Set (Sp 3)), (I.card : ℝ) ≤ L ∧ (∀ C ∈ I, Convex ℝ C) ∧
      inner S ⊆ ⋃ C ∈ I, C ∧ ∀ C ∈ I, ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn h₀ A C) :
    ∃ φ : Sp 3 → Sp 3, BiLip (2 * 10 ^ 12 * L ^ 25) φ (E₀ \ inner S) ∧
      φ '' (E₀ \ inner S) = annulus 1 2 ∧ φ '' S = sph 1 ∧
      φ '' {x | x ∈ E₀ ∧ h₀ x ∈ frontier L₀} = sph 2 := by
  have hL0 : 0 < L := by linarith
  obtain ⟨q, q₀, M, hq, hM, hq₀, hA, hB⟩ :=
    exists_transition hL hf hh (fun x hx => (hG x hx).1) hpieces
  rw [him] at hq₀
  -- the two gauges
  set r₀ : ℝ := 1 / (18432 * L ^ 8) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  set ρ : ℝ := 1 / (36864 * L ^ 10) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : 2 * L ^ 2 * ρ = r₀ := by rw [hρ, hr₀]; field_simp; norm_num
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hρr' : ρ ≤ r₀ := by rw [← hρr]; nlinarith
  have hr₀1 : r₀ ≤ 1 / 2 := by
    rw [hr₀]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : 1 ≤ L ^ 8 := one_le_pow₀ hL
    linarith
  obtain ⟨b, hb, hb1, hb2⟩ := exists_gauge hconv hcl hr₀0 two_pos hq₀ fun y hy =>
    hdiam y hy q₀ (hq₀ q₀ (by rw [sub_self, eN_eq_zero.2 rfl]; exact hr₀0.le))
  set A : ℝ := 4 * L ^ 2 / ρ with hAdef
  set a : Sp 3 → ℝ := fun w => tetN (M w) / ρ with ha
  have ha' : IsGauge a (1 * (L ^ 2)⁻¹ / ρ) A :=
    isGauge_tetN.comp_linear zero_le_one (by norm_num) (fun w => (hM w).1) (fun w => (hM w).2) hρ0
  have hm1 : (1 : ℝ) / 2 ≤ 1 * (L ^ 2)⁻¹ / ρ := by
    rw [one_mul, div_le_div_iff₀ two_pos hρ0]
    have h1 : ρ * L ^ 2 ≤ 2 := by nlinarith
    rw [one_mul, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h1
  have hA1 : 1 / r₀ ≤ A := by
    rw [hAdef, ← hρr, div_le_div_iff₀ (by positivity) hρ0]
    nlinarith [mul_pos hρ0 (by positivity : 0 < L ^ 2), mul_le_mul_of_nonneg_left hL2 hρ0.le,
      mul_nonneg hρ0.le (mul_nonneg (by positivity : 0 ≤ L ^ 2) (by linarith : 0 ≤ L ^ 2 - 1))]
  have hA2 : 1 ≤ A := le_trans (by rw [le_div_iff₀ hr₀0]; linarith) hA1
  have haG : IsGauge a (1 / 2) A := ha'.mono hm1 le_rfl
  have hbG : IsGauge b (1 / 2) A := hb.mono le_rfl hA1
  have hab : ∀ w, 2 * b w ≤ a w := by
    intro w
    have h1 := hb.upper w
    have h2 := ha'.lower w
    have h3 : 1 * (L ^ 2)⁻¹ / ρ = 2 * (1 / r₀) := by rw [← hρr]; field_simp
    rw [h3] at h2
    linarith
  have ha1 : ∀ w, a w < 1 ↔ tetN (M w) < ρ := fun w => by rw [ha, div_lt_one hρ0]
  have ha2 : ∀ w, a w = 1 ↔ tetN (M w) = ρ := fun w => by rw [ha, div_eq_one_iff_eq hρ0.ne']
  -- the hole becomes small
  obtain ⟨Θ, hΘ1, hΘ2, hΘ3, hΘ4⟩ := exists_push hL hf hρ0 (hρr'.trans hr₀1) hq
  have hGE : G ⊆ E₀ := fun x hx => (hG x hx).1
  set Bq : Set (Sp 3) := {x | x ∈ G ∧ tetN (f x - q) < ρ} with hBq
  set T : Sp 3 → Sp 3 := fun x => h₀ x - q₀ with hT
  have hTb : ∀ x ∈ E₀, b (T x) ≤ 1 := fun x hx =>
    (hb1 (h₀ x)).2 (him.subset (mem_image_of_mem h₀ hx))
  have hTs : ∀ w, b w ≤ 1 → ∃ x ∈ E₀, T x = w := by
    intro w hw
    have h1 : w + q₀ ∈ L₀ := (hb1 _).1 (by rwa [add_sub_cancel_right])
    obtain ⟨x, hx, h2⟩ := him.symm.subset h1
    exact ⟨x, hx, by rw [hT]; simp only; rw [h2, add_sub_cancel_right]⟩
  have hTY : T '' (E₀ \ Bq) = {w | 1 ≤ a w ∧ b w ≤ 1} := by
    ext w
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      refine ⟨not_lt.1 fun h => hx' ?_, hTb x hx⟩
      have h1 := (ha1 _).1 h
      obtain ⟨h2, h3⟩ := hA x hx (h1.le.trans hρr')
      exact ⟨h2, by rw [h3]; exact h1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx, rfl⟩ := hTs w h2
      refine ⟨x, ⟨hx, fun h3 => not_lt.2 h1 ((ha1 _).2 ?_)⟩, rfl⟩
      have h4 := hB x h3.1 (h3.2.le.trans hρr')
      rw [show M (T x) = f x - q from h4]
      exact h3.2
  have hTS : T '' {x | x ∈ G ∧ tetN (f x - q) = ρ} = {w | a w = 1} := by
    ext w
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      refine (ha2 _).2 ?_
      rw [show M (T x) = f x - q from hB x hx (hx'.le.trans hρr')]
      exact hx'
    · intro h1
      have h1' : a w = 1 := h1
      obtain ⟨x, hx, rfl⟩ := hTs w (by linarith [hab w])
      have h2 := (ha2 _).1 h1'
      obtain ⟨h3, h4⟩ := hA x hx (h2.le.trans hρr')
      exact ⟨x, ⟨h3, by rw [h4]; exact h2⟩, rfl⟩
  have hTF : T '' {x | x ∈ E₀ ∧ h₀ x ∈ frontier L₀} = {w | b w = 1} := by
    ext w
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact (hb2 _).2 hx'
    · intro h1
      have h1' : b w = 1 := h1
      obtain ⟨x, hx, rfl⟩ := hTs w h1'.le
      exact ⟨x, ⟨hx, (hb2 _).1 h1'⟩, rfl⟩
  have hΘE : Θ '' (E₀ \ inner S) = E₀ \ Bq := hΘ3 E₀ hGE
  have hΘF : Θ '' {x | x ∈ E₀ ∧ h₀ x ∈ frontier L₀} = {x | x ∈ E₀ ∧ h₀ x ∈ frontier L₀} := by
    have h1 : EqOn Θ id {x | x ∈ E₀ ∧ h₀ x ∈ frontier L₀} := fun x hx =>
      hΘ2 x fun hxG => hx.2.2 (hG x hxG).2
    rw [h1.image_eq, image_id]
  refine ⟨ringMap a b ∘ T ∘ Θ, ?_, ?_, ?_, ?_⟩
  · -- the constant
    have h1 := ringMap_biLip (by norm_num : (0 : ℝ) < 1 / 2) hA2 haG hbG hab
    have h2 : BiLip L T (E₀ \ Bq) := by
      intro x hx y hy
      have := hh x hx.1 y hy.1
      simp only [hT, sub_sub_sub_cancel_right]
      exact this
    have h3 := h2.comp hL (hΘ1.subset (fun x hx => hx.2) : BiLip _ Θ (E₀ \ inner S))
      fun x hx => hΘE.subset (mem_image_of_mem Θ hx)
    have hc : 1 ≤ 7 * A + 2 * A / (1 / 2) ^ 2 + 1 / (1 / 2) := by
      have : 0 ≤ 2 * A / (1 / 2) ^ 2 := by positivity
      linarith
    have h4 := h1.comp hc h3 fun x hx =>
      hTY.subset (mem_image_of_mem T (hΘE.subset (mem_image_of_mem Θ hx)))
    refine h4.mono ?_ ?_
    · have h5 : 1 ≤ 21 * L ^ 2 / ρ := by
        rw [le_div_iff₀ hρ0]; nlinarith
      exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le hL h5)
    · have e1 : A = 147456 * L ^ 12 := by rw [hAdef, hρ]; field_simp; norm_num
      have e2 : 21 * L ^ 2 / ρ = 774144 * L ^ 12 := by rw [hρ]; field_simp; norm_num
      rw [e1, e2]
      have e3 : 1 ≤ L ^ 12 := one_le_pow₀ hL
      calc _ = (2211840 * L ^ 12 + 2) * (774144 * L ^ 13) := by ring
        _ ≤ (2211840 * L ^ 12 + 2 * L ^ 12) * (774144 * L ^ 13) := by gcongr; linarith
        _ = 1712284213248 * L ^ 25 := by ring
        _ ≤ _ := by gcongr; norm_num
  · rw [image_comp, image_comp, hΘE, hTY]
    exact ringMap_image (by norm_num) haG hbG hab
  · rw [image_comp, image_comp, hΘ4, hTS]
    exact ringMap_image_inner (by norm_num) haG hbG hab
  · rw [image_comp, image_comp, hΘF, hTF]
    exact ringMap_image_outer (by norm_num) haG hbG hab

end DetCofPos
