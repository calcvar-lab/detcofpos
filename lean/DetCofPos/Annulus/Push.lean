import DetCofPos.Annulus.Ball

/-!
# The hole becomes small

Let `f` be a chart of a neighbourhood `G` of `S ∪ inner S` onto `{tetN ≤ 2}`. The map `Θ` of
`exists_push` is the identity outside `G`, and `f⁻¹ ∘ shrink ∘ f` in `G \ inner S`. It sends `S`
onto a small body around a given point. It is bi-Lipschitz on the complement of `inner S`, because a
segment that leaves `G` crosses `{tetN ∘ f = 2}`, where `Θ` is the identity.

No cited result is used.
-/

open Set Function

namespace DetCofPos

variable {L ρ : ℝ} {S G : Set (Sp 3)} {f : Sp 3 → Sp 3} {q : Sp 3}

/-- **The hole becomes small.** -/
theorem exists_push (hL : 1 ≤ L) (hf : IsBallChart L S G f) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hq : tetN q ≤ 1 / 2) :
    ∃ Θ : Sp 3 → Sp 3, BiLip (21 * L ^ 2 / ρ) Θ (inner S)ᶜ ∧ (∀ x ∉ G, Θ x = x) ∧
      (∀ Y, G ⊆ Y → Θ '' (Y \ inner S) = Y \ {x | x ∈ G ∧ tetN (f x - q) < ρ}) ∧
      Θ '' S = {x | x ∈ G ∧ tetN (f x - q) = ρ} := by
  classical
  have hL0 : 0 < L := by linarith
  set F := invFunOn f G with hF
  have hFf : ∀ x ∈ G, F (f x) = x := (hf.biLip.injOn hL).leftInvOn_invFunOn
  have hFG : ∀ y, tetN y ≤ 2 → F y ∈ G ∧ f (F y) = y := fun y hy =>
    invFunOn_pos (hf.image.symm.subset hy)
  have hN2 : ∀ x ∈ G, tetN (f x) ≤ 2 := fun x hx => hf.image.subset (mem_image_of_mem f hx)
  have hN1 : ∀ x ∈ G \ inner S, 1 ≤ tetN (f x) := fun x hx =>
    not_lt.1 fun h => hx.2 ((hf.inside x hx.1).1 h)
  have hG1 : ∀ x ∈ G, 1 ≤ tetN (f x) → x ∈ G \ inner S := fun x hx h =>
    ⟨hx, fun h1 => absurd ((hf.inside x hx).2 h1) (not_lt.2 h)⟩
  set σ := shrink tetN q ρ with hσ
  have hσ2 : ∀ y, 1 ≤ tetN y → tetN y ≤ 2 → tetN (σ y) ≤ 2 ∧ ρ ≤ tetN (σ y - q) := fun y h1 h2 =>
    (shrink_image isGauge_tetN hρ hρ1 hq).subset (mem_image_of_mem σ ⟨h1, h2⟩)
  set Θ : Sp 3 → Sp 3 := fun x => if x ∈ G then F (σ (f x)) else x with hΘ
  have hin : ∀ x ∈ G, Θ x = F (σ (f x)) := fun x hx => if_pos hx
  have hout : ∀ x ∉ G, Θ x = x := fun x hx => if_neg hx
  have hfix : ∀ z ∈ G, tetN (f z) = 2 → Θ z = z := fun z hz h => by
    rw [hin z hz, hσ, shrink_of_eq_two _ h, hFf z hz]
  set D := 21 * L ^ 2 / ρ with hD
  have hD1 : 1 ≤ D := by
    rw [hD, le_div_iff₀ hρ]
    nlinarith
  have hD0 : 0 < D := by linarith
  -- the estimate in `G`
  have hGG : BiLip D Θ (G \ inner S) := by
    have h1 := shrink_biLip (m := 1) (A := 4) one_pos (by norm_num) isGauge_tetN hρ hρ1 hq
    have hc : 1 ≤ (1 + 5 * 4 / 1) / ρ := by rw [le_div_iff₀ hρ]; linarith
    have h2 := h1.comp hc (hf.biLip.subset sdiff_subset) (E := G \ inner S)
      fun x hx => ⟨hN1 x hx, hN2 x hx.1⟩
    have h3 := (hf.biLip.inv hL).comp hL h2 (E := G \ inner S) fun x hx => by
      rw [hf.image]; exact (hσ2 _ (hN1 x hx) (hN2 x hx.1)).1
    have h4 := h3.congr (g := Θ) fun x hx => hin x hx.1
    convert h4 using 1
    rw [hD]; ring
  have hΘG : ∀ x ∈ G \ inner S, Θ x ∈ G ∧ f (Θ x) = σ (f x) := fun x hx => by
    rw [hin x hx.1]; exact hFG _ (hσ2 _ (hN1 x hx) (hN2 x hx.1)).1
  -- a point of `G` and a point outside `G`
  have hmix : ∀ x ∈ G \ inner S, ∀ y ∉ G,
      D⁻¹ * eN (x - y) ≤ eN (Θ x - Θ y) ∧ eN (Θ x - Θ y) ≤ D * eN (x - y) := by
    intro x hx y hy
    rw [hout y hy]
    constructor
    · obtain ⟨z, hz, hz1, h1⟩ := exists_exit hf.compact.isClosed (hΘG x hx).1 hy
      have hz2 := hf.eq_two hL hz hz1
      have h2 := (hGG x hx z (hG1 z hz (by rw [hz2]; norm_num))).1
      rw [hfix z hz hz2, inv_mul_le_iff₀ hD0] at h2
      rw [inv_mul_le_iff₀ hD0, h1]
      have h3 := eN_sub_le x z y
      nlinarith [eN_nonneg (z - y)]
    · obtain ⟨z, hz, hz1, h1⟩ := exists_exit hf.compact.isClosed hx.1 hy
      have hz2 := hf.eq_two hL hz hz1
      have h2 := (hGG x hx z (hG1 z hz (by rw [hz2]; norm_num))).2
      rw [hfix z hz hz2] at h2
      rw [h1]
      have h3 := eN_sub_le (Θ x) z y
      nlinarith [eN_nonneg (z - y)]
  refine ⟨Θ, ?_, hout, fun Y hY => ?_, ?_⟩
  · intro x hx y hy
    by_cases hxG : x ∈ G <;> by_cases hyG : y ∈ G
    · exact hGG x ⟨hxG, hx⟩ y ⟨hyG, hy⟩
    · exact hmix x ⟨hxG, hx⟩ y hyG
    · have := hmix y ⟨hyG, hy⟩ x hxG
      rwa [eN_sub_comm y, eN_sub_comm (Θ y)] at this
    · rw [hout x hxG, hout y hyG]
      have h1 := eN_nonneg (x - y)
      exact ⟨mul_le_of_le_one_left h1 (inv_le_one_of_one_le₀ hD1), le_mul_of_one_le_left h1 hD1⟩
  · ext x
    constructor
    · rintro ⟨y, ⟨hy, hyS⟩, rfl⟩
      by_cases hyG : y ∈ G
      · obtain ⟨h1, h2⟩ := hΘG y ⟨hyG, hyS⟩
        refine ⟨hY h1, fun h3 => absurd h3.2 (not_lt.2 ?_)⟩
        rw [h2]; exact (hσ2 _ (hN1 y ⟨hyG, hyS⟩) (hN2 y hyG)).2
      · rw [hout y hyG]; exact ⟨hy, fun h => hyG h.1⟩
    · rintro ⟨hx, h1⟩
      by_cases hxG : x ∈ G
      · have h2 : ρ ≤ tetN (f x - q) := not_lt.1 fun h => h1 ⟨hxG, h⟩
        obtain ⟨y, ⟨hy1, hy2⟩, h3⟩ := (shrink_image isGauge_tetN hρ hρ1 hq).symm.subset
          (show f x ∈ {z | tetN z ≤ 2 ∧ ρ ≤ tetN (z - q)} from ⟨hN2 x hxG, h2⟩)
        obtain ⟨h4, h5⟩ := hFG y hy2
        have h6 := hG1 _ h4 (by rw [h5]; exact hy1)
        exact ⟨F y, ⟨hY h4, h6.2⟩, by rw [hin _ h4, h5, hσ, h3, hFf x hxG]⟩
      · exact ⟨x, ⟨hx, fun h => hxG (hf.sub (Or.inr h))⟩, hout x hxG⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyG := hf.sub (Or.inl hy)
      have h1 := (hf.sphere y hyG).2 hy
      obtain ⟨h2, h3⟩ := hΘG y (hG1 y hyG h1.ge)
      refine ⟨h2, ?_⟩
      rw [h3]
      exact (shrink_image_inner isGauge_tetN hρ hρ1 hq).subset (mem_image_of_mem σ h1)
    · rintro ⟨hxG, h1⟩
      obtain ⟨y, hy, h3⟩ := (shrink_image_inner isGauge_tetN hρ hρ1 hq).symm.subset
        (show f x ∈ {z | tetN (z - q) = ρ} from h1)
      have hy' : tetN y = 1 := hy
      obtain ⟨h4, h5⟩ := hFG y (by linarith)
      exact ⟨F y, (hf.sphere _ h4).1 (by rw [h5]; exact hy'),
        by rw [hin _ h4, h5, hσ, h3, hFf x hxG]⟩

end DetCofPos
