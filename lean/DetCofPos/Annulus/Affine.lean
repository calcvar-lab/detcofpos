import DetCofPos.Annulus.Ball
import DetCofPos.Annulus.Grid

/-!
# A ball on which two charts are affine

Two maps are affine on the sets of two finite convex covers of `inner S`. The grid of
`exists_ball_of_cover` gives a ball of controlled radius on which both maps are affine, close to the
centre of a chart of `S`.

No cited result is used.
-/

open Set Function

namespace DetCofPos

variable {L : ℝ} {S G : Set (Sp 3)} {f h₀ : Sp 3 → Sp 3}

/-- A ball around the centre of the chart is sent into `{tetN ≤ 1 / 2}`. -/
theorem IsBallChart.exists_centre (hL : 1 ≤ L) (hf : IsBallChart L S G f) :
    ∃ p, ∀ x, eN (x - p) ≤ 1 / (8 * L) → x ∈ inner S ∧ tetN (f x) ≤ 1 / 2 := by
  have hL0 : 0 < L := by linarith
  obtain ⟨p, hp, hp0⟩ := hf.image.symm.subset
    (show (0 : Sp 3) ∈ {y | tetN y ≤ 2} by
      change tetN 0 ≤ 2; rw [isGauge_tetN.zero]; norm_num)
  have key : ∀ x ∈ G, eN (x - p) ≤ 1 / (8 * L) → tetN (f x) ≤ 1 / 2 := by
    intro x hx h
    have h1 := isGauge_tetN.upper (f x)
    have h2 := (hf.biLip x hx p hp).2
    rw [hp0, sub_zero] at h2
    calc _ ≤ _ := h1
      _ ≤ 4 * (L * (1 / (8 * L))) := by gcongr; exact h2.trans (by gcongr)
      _ = 1 / 2 := by field_simp; norm_num
  refine ⟨p, fun x h => ?_⟩
  have hxG : x ∈ G := by
    by_contra hx
    obtain ⟨z, hz, hz1, h1⟩ := exists_exit hf.compact.isClosed hp hx
    have h2 := key z hz (by
      rw [eN_sub_comm] at h ⊢; linarith [eN_nonneg (z - x)])
    rw [hf.eq_two hL hz hz1] at h2
    norm_num at h2
  have h1 := key x hxG h
  exact ⟨(hf.inside x hxG).1 (by linarith), h1⟩

theorem affine_add (A : Sp 3 →ᵃ[ℝ] Sp 3) (p v : Sp 3) : A (p + v) = A p + A.linear v := by
  have := A.map_vadd p v
  rwa [vadd_eq_add, vadd_eq_add, add_comm v p, add_comm (A.linear v)] at this

/-- **A ball on which two charts are affine.** -/
theorem exists_affine_ball (hL : 1 ≤ L) (hf : IsBallChart L S G f)
    (hpieces : ∃ I : Finset (Set (Sp 3)), (I.card : ℝ) ≤ L ∧ (∀ C ∈ I, Convex ℝ C) ∧
      inner S ⊆ ⋃ C ∈ I, C ∧ ∀ C ∈ I, ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn h₀ A C) :
    ∃ (p : Sp 3) (a₁ a₀ : Sp 3 →ₗ[ℝ] Sp 3), tetN (f p) ≤ 1 / 2 ∧
      ∀ v, eN v ≤ 1 / (18432 * L ^ 7) →
        p + v ∈ inner S ∧ f (p + v) = f p + a₁ v ∧ h₀ (p + v) = h₀ p + a₀ v := by
  classical
  have hL0 : 0 < L := by linarith
  obtain ⟨c, hc⟩ := hf.exists_centre hL
  obtain ⟨I₁, hI₁, hconv₁, hcov₁, haff₁⟩ := hf.pieces
  obtain ⟨I₀, hI₀, hconv₀, hcov₀, haff₀⟩ := hpieces
  -- the grid
  set n : ℕ := ⌊L ^ 2⌋₊ + 1 with hn
  have hn1 : L ^ 2 < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one _
  have hn2 : (n : ℝ) ≤ 2 * L ^ 2 := by
    rw [hn]; push_cast
    have h1 := Nat.floor_le (by positivity : 0 ≤ L ^ 2)
    have h2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    linarith
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn1
  set η : ℝ := 1 / (32 * L * n) with hη
  have hη0 : 0 < η := by positivity
  have hηn : 2 * (η * n) = 1 / (16 * L) := by rw [hη]; field_simp; norm_num
  have h16 : 1 / (16 * L) ≤ 1 / (8 * L) := by gcongr; norm_num
  have hcard : (I₁ ×ˢ I₀).card < n := by
    have h1 : ((I₁ ×ˢ I₀).card : ℝ) < n := by
      rw [Finset.card_product]; push_cast
      calc (I₁.card : ℝ) * I₀.card ≤ L * L := by gcongr
        _ = L ^ 2 := by ring
        _ < n := hn1
    exact_mod_cast h1
  obtain ⟨⟨C₁, C₀⟩, hi, p, hp, hball⟩ := exists_ball_of_cover (I₁ ×ˢ I₀) (C := fun i => i.1 ∩ i.2)
    (fun i hi => (hconv₁ _ (Finset.mem_product.1 hi).1).inter
      (hconv₀ _ (Finset.mem_product.1 hi).2)) hcard c hη0 fun a => by
      have h1 : eN (c + η • (fun i => ((a i : ℕ) : ℝ)) - c) ≤ 1 / (8 * L) := by
        rw [add_sub_cancel_left]
        refine (eN_le_two_of_abs (c := η * n) fun i => ?_).trans (hηn.le.trans h16)
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hη0, Nat.abs_cast]
        gcongr
        exact_mod_cast (a i).2.le
      have h2 := (hc _ h1).1
      obtain ⟨C₁, hC₁, h3⟩ := mem_iUnion₂.1 (hcov₁ h2)
      obtain ⟨C₀, hC₀, h4⟩ := mem_iUnion₂.1 (hcov₀ h2)
      exact ⟨(C₁, C₀), Finset.mem_product.2 ⟨hC₁, hC₀⟩, h3, h4⟩
  obtain ⟨hC₁, hC₀⟩ := Finset.mem_product.1 hi
  obtain ⟨A₁, hA₁⟩ := haff₁ _ hC₁
  obtain ⟨A₀, hA₀⟩ := haff₀ _ hC₀
  have hr0 : 0 < 1 / (18432 * L ^ 7) := by positivity
  have hr1 : 1 / (18432 * L ^ 7) ≤ η / (72 * (n : ℝ) ^ 2) := by
    have h1 : η / (72 * (n : ℝ) ^ 2) = 1 / (2304 * L * (n : ℝ) ^ 3) := by
      rw [hη]; field_simp; norm_num
    rw [h1]
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 2304 * L * (n : ℝ) ^ 3 ≤ 2304 * L * (2 * L ^ 2) ^ 3 := by gcongr
      _ = 18432 * L ^ 7 := by ring
  have hr2 : 1 / (18432 * L ^ 7) ≤ 1 / (16 * L) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : L ≤ L ^ 7 := le_self_pow₀ hL (by norm_num)
    linarith
  have hpc : eN (p - c) ≤ 1 / (16 * L) := by
    rw [← hηn]
    refine eN_le_two_of_abs fun j => ?_
    rw [Pi.sub_apply, abs_of_nonneg (by linarith [(hp j).1])]
    linarith [(hp j).2]
  have hin : ∀ v, eN v ≤ 1 / (18432 * L ^ 7) → p + v ∈ C₁ ∩ C₀ := fun v hv =>
    hball _ fun j => by
      rw [Pi.add_apply, add_sub_cancel_left]
      exact (abs_le_eN v j).trans (hv.trans hr1)
  have h0 := hin 0 (by rw [eN_eq_zero.2 rfl]; exact hr0.le)
  rw [add_zero] at h0
  refine ⟨p, A₁.linear, A₀.linear, (hc p (hpc.trans h16)).2, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · refine (hc _ ?_).1
    have h1 : p + v - c = (p - c) + v := by abel
    rw [h1]
    calc _ ≤ _ := eN_add_le _ _
      _ ≤ 1 / (16 * L) + 1 / (16 * L) := add_le_add hpc (hv.trans hr2)
      _ = _ := by field_simp; norm_num
  · rw [hA₁ (hin v hv).1, hA₁ h0.1, affine_add]
  · rw [hA₀ (hin v hv).2, hA₀ h0.2, affine_add]

/-- The bounds of a linear map on a small ball hold everywhere. -/
theorem linear_bound {a : Sp 3 →ₗ[ℝ] Sp 3} {r l c : ℝ} (hr : 0 < r)
    (h : ∀ v, eN v ≤ r → l * eN v ≤ eN (a v) ∧ eN (a v) ≤ c * eN v) (v : Sp 3) :
    l * eN v ≤ eN (a v) ∧ eN (a v) ≤ c * eN v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact h 0 (by rw [eN_eq_zero.2 rfl]; exact hr.le)
  have hv0 := eN_pos hv
  have ht : 0 < r / eN v := by positivity
  have h1 := h ((r / eN v) • v) (by
    rw [eN_smul, abs_of_pos ht, div_mul_cancel₀ _ hv0.ne'])
  rw [map_smul, eN_smul, eN_smul, abs_of_pos ht] at h1
  constructor
  · have h2 := h1.1
    rw [mul_left_comm] at h2
    exact le_of_mul_le_mul_left h2 ht
  · have h2 := h1.2
    rw [mul_left_comm c] at h2
    exact le_of_mul_le_mul_left h2 ht

end DetCofPos
