import DetCofPos.Annulus.Statement

/-!
# Charts of balls with an outer collar

`Selection` contains a piecewise linear bicollar and a triangulation adapted to it. The proof of
Proposition 5.1 of [v2] uses less: only the outer side of the collar, only its bi-Lipschitz
constant, and no triangulation of the collar.

* `IsOuterCollar`: a bi-Lipschitz outer collar. It is not asked to be piecewise linear.
* `exists_ballChart_col`: the chart of a ball and of its outer collar.

This is a part of step (B6) of the proof without the theorem of Bing. The data are not built here.
-/

open Set Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

namespace DetCofPos

/-- `J` is a collar of `S` on its outer side, in the interior of `K`, with bi-Lipschitz constant at
most `Λ`. -/
structure IsOuterCollar (S K : Set (Sp 3)) (J : Sp 3 × ℝ → Sp 3) (Λ : ℝ) : Prop where
  zero : ∀ x ∈ S, J (x, 0) = x
  mem : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, J (x, s) ∈ interior K
  pos : ∀ x ∈ S, ∀ s ∈ Ioc (0 : ℝ) 1, J (x, s) ∈ outer S
  lip : ∀ x ∈ S, ∀ y ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    Λ⁻¹ * (eN (x - y) + |s - t|) ≤ eN (J (x, s) - J (y, t)) ∧
      eN (J (x, s) - J (y, t)) ≤ Λ * (eN (x - y) + |s - t|)

section Collar

variable {S K₀ : Set (Sp 3)} {J : Sp 3 × ℝ → Sp 3} {L : ℝ}

theorem IsOuterCollar.injOn (hJ : IsOuterCollar S K₀ J L) (hL : 1 ≤ L) :
    InjOn J (S ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩ h
  have h1 := (hJ.lip x hx y hy s hs t ht).1
  rw [h, sub_self, eN_eq_zero.2 rfl, inv_mul_le_iff₀ (by linarith), mul_zero] at h1
  have h2 := eN_nonneg (x - y)
  have h3 := abs_nonneg (s - t)
  have h4 : x - y = 0 := eN_eq_zero.1 (by linarith)
  have h5 : s - t = 0 := abs_eq_zero.1 (by linarith)
  rw [sub_eq_zero.1 h4, sub_eq_zero.1 h5]

/-- A point of `S` is a limit of points on the outer side. -/
theorem IsOuterCollar.not_mem_nhds (hJ : IsOuterCollar S K₀ J L) (hL : 1 ≤ L) {x : Sp 3}
    (hx : x ∈ S) : S ∪ inner S ∉ 𝓝 x := by
  intro h
  obtain ⟨δ, hδ, h1⟩ := exists_eN_ball h
  have hs0 : 0 < min 1 (δ / (2 * L)) := lt_min one_pos (by positivity)
  have hs1 : min 1 (δ / (2 * L)) ≤ 1 := min_le_left _ _
  refine not_mem_of_outer (hJ.pos x hx _ ⟨hs0, hs1⟩) (h1 _ ?_)
  have h2 := (hJ.lip x hx x hx _ ⟨hs0.le, hs1⟩ 0 ⟨le_rfl, zero_le_one⟩).2
  rw [hJ.zero x hx, sub_self, eN_eq_zero.2 rfl, zero_add, sub_zero, abs_of_pos hs0] at h2
  calc _ ≤ _ := h2
    _ ≤ L * (δ / (2 * L)) := by gcongr; exact min_le_right _ _
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

theorem IsOuterCollar.isCompact_image (hJ : IsOuterCollar S K₀ J L) (hL : 1 ≤ L)
    (hS : IsCompact S) : IsCompact (J '' (S ×ˢ Icc 0 1)) := by
  refine (hS.prod isCompact_Icc).image_of_continuousOn ?_
  have h : LipschitzOnWith (3 * L).toNNReal J (S ×ˢ Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩
    rw [Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
    have h1 := (hJ.lip x hx y hy s hs t ht).2
    have h2 : eN (x - y) ≤ 2 * ‖((x, s) : Sp 3 × ℝ) - (y, t)‖ :=
      eN_le_two_of_abs fun i => (norm_le_pi_norm (x - y) i).trans (norm_fst_le ((x, s) - (y, t)))
    have h3 : |s - t| ≤ ‖((x, s) : Sp 3 × ℝ) - (y, t)‖ := norm_snd_le ((x, s) - (y, t))
    calc _ ≤ _ := norm_le_eN _
      _ ≤ _ := h1
      _ ≤ L * (2 * ‖((x, s) : Sp 3 × ℝ) - (y, t)‖ + ‖((x, s) : Sp 3 × ℝ) - (y, t)‖) := by gcongr
      _ = _ := by ring
  exact h.continuousOn

end Collar

/-- **A chart of the ball and of its outer collar**, from a bi-Lipschitz chart `g` of the ball which
is affine on finitely many convex sets. The collar is only bi-Lipschitz. In the ball, the chart is
`g`, up to a translation. -/
theorem exists_ballChart_col {L : ℝ} (hL : 1 ≤ L) {S K₀ : Set (Sp 3)} (hS : IsClosed S)
    (hE : IsCompact (S ∪ inner S)) {J : Sp 3 × ℝ → Sp 3} (hJ : IsOuterCollar S K₀ J L)
    {g : Sp 3 → Sp 3} (hg : BiLip (32 * L ^ 2) g (S ∪ inner S))
    (himg : g '' (S ∪ inner S) = tetD)
    (hpieces : ∃ I : Finset (Set (Sp 3)), (I.card : ℝ) ≤ L ∧ (∀ C ∈ I, Convex ℝ C) ∧
      ⋃ C ∈ I, C = S ∪ inner S ∧ ∀ C ∈ I, ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn g A C) :
    ∃ f, IsBallChart (2080 * L ^ 5) S (S ∪ inner S ∪ J '' (S ×ˢ Icc 0 1)) f ∧
      ∀ x ∈ S ∪ inner S, f x = g x - tetC := by
  classical
  obtain ⟨I, hcard, hconvI, hcovI, haffI⟩ := hpieces
  set E := S ∪ inner S with hEdef
  set P := J '' (S ×ˢ Icc (0 : ℝ) 1) with hPdef
  have hL0 : 0 < L := by linarith
  have hgE : ∀ x ∈ E, g x ∈ tetD := fun x hx => himg.subset (mem_image_of_mem g hx)
  -- the chart in the ball
  set f₁ : Sp 3 → Sp 3 := fun x => g x - tetC with hf₁
  have h1 : BiLip (32 * L ^ 2) f₁ E := by
    intro x hx y hy
    simp only [hf₁, sub_sub_sub_cancel_right]
    exact hg x hx y hy
  have hc1 : (1 : ℝ) ≤ 32 * L ^ 2 := by nlinarith
  have him₁ : f₁ '' E = {y | tetN y ≤ 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact mem_tetD_iff.1 (hgE x hx)
    · intro hy
      have h2 : y + tetC ∈ tetD := mem_tetD_iff.2 (by rw [add_sub_cancel_right]; exact hy)
      obtain ⟨x, hx, h3⟩ := himg.symm.subset h2
      exact ⟨x, hx, by simp only [hf₁, h3, add_sub_cancel_right]⟩
  have hle₁ : ∀ x ∈ E, tetN (f₁ x) ≤ 1 := fun x hx => him₁.subset (mem_image_of_mem f₁ hx)
  have hon : ∀ x ∈ S, tetN (f₁ x) = 1 := fun x hx =>
    le_antisymm (hle₁ x (Or.inl hx)) (not_lt.1 fun h =>
      hJ.not_mem_nhds hL hx (h1.mem_nhds hc1 isGauge_tetN him₁ (Or.inl hx) h))
  have hin : ∀ x ∈ inner S, tetN (f₁ x) < 1 := by
    intro x hx
    have h2 : IsOpen (f₁ '' inner S) := isOpen_image_three (isOpen_inner hS)
      (h1.continuousOn.mono subset_union_right) ((h1.injOn hc1).mono subset_union_right)
    have h3 : f₁ '' inner S ⊆ interior {y | tetN y ≤ 1} := interior_maximal (by
      rintro _ ⟨y, hy, rfl⟩; exact hle₁ y (Or.inr hy)) h2
    rw [isGauge_tetN.interior_le one_pos] at h3
    exact h3 (mem_image_of_mem f₁ hx)
  -- the chart in the collar
  set Ji := invFunOn J (S ×ˢ Icc (0 : ℝ) 1) with hJi
  set f : Sp 3 → Sp 3 := fun y => if y ∈ E then f₁ y else (1 + (Ji y).2) • f₁ (Ji y).1 with hf
  have hfE : ∀ x ∈ E, f x = f₁ x := fun x hx => if_pos hx
  have hfJ : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, f (J (x, s)) = (1 + s) • f₁ x := by
    intro x hx s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hJ.zero x hx, hfE x (Or.inl hx), add_zero, one_smul]
    · have h2 := not_mem_of_outer (hJ.pos x hx s ⟨h, hs.2⟩)
      have h3 : Ji (J (x, s)) = (x, s) := (hJ.injOn hL).leftInvOn_invFunOn ⟨hx, hs⟩
      simp only [hf]
      rw [if_neg h2, h3]
  have hNJ : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, tetN (f (J (x, s))) = 1 + s := by
    intro x hx s hs
    rw [hfJ x hx s hs, isGauge_tetN.smul _ (by linarith [hs.1]), hon x hx, mul_one]
  have hN2 : ∀ x ∈ E ∪ P, tetN (f x) ≤ 2 := by
    rintro x (hx | ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩)
    · rw [hfE x hx]; linarith [hle₁ x hx]
    · rw [hNJ y hy s hs]; linarith [hs.2]
  have hSP : S ⊆ P := fun x hx => ⟨(x, 0), ⟨hx, by norm_num, by norm_num⟩, hJ.zero x hx⟩
  have e1 : ∀ x : Sp 3, eN x ≤ tetN x := fun x => by
    have := isGauge_tetN.lower x; rwa [one_mul] at this
  have hlipJ : ∀ x ∈ S, ∀ y ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      eN (x - y) + |s - t| ≤ L * eN (J (x, s) - J (y, t)) ∧
        eN (J (x, s) - J (y, t)) ≤ L * (eN (x - y) + |s - t|) := by
    intro x hx y hy s hs t ht
    have h2 := hJ.lip x hx y hy s hs t ht
    rw [inv_mul_le_iff₀ hL0] at h2
    exact h2
  -- the estimates in the collar
  have hPu : LipE (64 * L ^ 3) f P := by
    rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    rw [hfJ x hx s hs, hfJ y hy t ht]
    have h2 := collar_upper (u := f₁ x) (t := t) ((e1 _).trans (hle₁ y (Or.inl hy))) hs.1 hs.2
    have h3 := (h1 x (Or.inl hx) y (Or.inl hy)).2
    have h4 := (hlipJ x hx y hy s hs t ht).1
    have h5 := abs_nonneg (s - t)
    calc _ ≤ _ := h2
      _ ≤ 2 * (32 * L ^ 2 * eN (x - y)) + 64 * L ^ 2 * |s - t| := by
          gcongr; nlinarith
      _ = 64 * L ^ 2 * (eN (x - y) + |s - t|) := by ring
      _ ≤ 64 * L ^ 2 * (L * eN (J (x, s) - J (y, t))) := by gcongr
      _ = _ := by ring
  have hPl : ∀ x ∈ P, ∀ y ∈ P, eN (x - y) ≤ 288 * L ^ 3 * eN (f x - f y) := by
    rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    rw [hfJ x hx s hs, hfJ y hy t ht]
    obtain ⟨h2, h3⟩ := collar_lower (hon x hx) (hon y hy) hs.1 ht.1
    have h4 := (h1 x (Or.inl hx) y (Or.inl hy)).1
    rw [inv_mul_le_iff₀ (by positivity)] at h4
    set X := eN ((1 + s) • f₁ x - (1 + t) • f₁ y) with hX
    have hX0 : 0 ≤ X := eN_nonneg _
    have h5 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    calc _ ≤ _ := (hlipJ x hx y hy s hs t ht).2
      _ ≤ L * (32 * L ^ 2 * (5 * X) + 4 * X) :=
          mul_le_mul_of_nonneg_left (add_le_add (h4.trans (by gcongr)) h2) hL0.le
      _ ≤ L * (32 * L ^ 2 * (5 * X) + 4 * X * L ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left h5 hX0]) hL0.le
      _ = 164 * (L ^ 3 * X) := by ring
      _ ≤ 288 * (L ^ 3 * X) := by gcongr; norm_num
      _ = _ := by ring
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
  have hEl : ∀ x ∈ E, ∀ y ∈ E, eN (x - y) ≤ 288 * L ^ 3 * eN (f x - f y) := by
    intro x hx y hy
    have h2 := (h1 x hx y hy).1
    rw [inv_mul_le_iff₀ (by positivity)] at h2
    rw [hfE x hx, hfE y hy]
    exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hL0 3]) (eN_nonneg _))
  have hEu : LipE (64 * L ^ 3) f E := by
    intro x hx y hy
    rw [hfE x hx, hfE y hy]
    exact (h1 x hx y hy).2.trans
      (mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hL0 3]) (eN_nonneg _))
  have hEPu : ∀ x ∈ E, ∀ y ∈ P, eN (f x - f y) ≤ 64 * L ^ 3 * eN (x - y) := by
    intro x hx y hy
    by_cases hyE : y ∈ E
    · exact hEu x hx y hyE
    · obtain ⟨z, hzE, hz, h2⟩ := exists_exit hE.isClosed hx hyE
      have hzS : z ∈ S := hzE.resolve_right fun h => hz
        (Filter.mem_of_superset ((isOpen_inner hS).mem_nhds h) subset_union_right)
      calc eN (f x - f y) ≤ eN (f x - f z) + eN (f z - f y) := eN_sub_le _ _ _
        _ ≤ 64 * L ^ 3 * eN (x - z) + 64 * L ^ 3 * eN (z - y) :=
            add_le_add (hEu x hx z hzE) (hPu z (hSP hzS) y hy)
        _ = _ := by rw [h2]; ring
  have hup : LipE (64 * L ^ 3) f (E ∪ P) := by
    rintro x (hx | hx) y (hy | hy)
    · exact hEu x hx y hy
    · exact hEPu x hx y hy
    · rw [eN_sub_comm x, eN_sub_comm (f x)]; exact hEPu y hy x hx
    · exact hPu x hx y hy
  -- a point of the ball and a point of the collar
  have hmix : ∀ x ∈ E, ∀ y ∈ P, eN (x - y) ≤ 288 * L ^ 3 * eN (f x - f y) := by
    intro x hx y hy
    have h2 : tetN (f x) ≤ 1 := by rw [hfE x hx]; exact hle₁ x hx
    have h3 : 1 ≤ tetN (f y) := by
      obtain ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩ := hy
      rw [hNJ w hw s hs]; linarith [hs.1]
    obtain ⟨z, hz, h4⟩ := exists_level isGauge_tetN.continuous h2 h3
    obtain ⟨w, hw, rfl⟩ := him₁.symm.subset (show z ∈ {y | tetN y ≤ 1} from hz.le)
    have hwS : w ∈ S := hw.resolve_right fun h => (hin w h).ne hz
    rw [← hfE w hw] at h4
    calc eN (x - y) ≤ eN (x - w) + eN (w - y) := eN_sub_le _ _ _
      _ ≤ 288 * L ^ 3 * eN (f x - f w) + 288 * L ^ 3 * eN (f w - f y) :=
          add_le_add (hEl x hx w hw) (hPl w (hSP hwS) y hy)
      _ = _ := by rw [h4]; ring
  have hL5 : 288 * L ^ 3 ≤ 2080 * L ^ 5 := by
    have : L ^ 3 ≤ L ^ 5 := pow_le_pow_right₀ hL (by norm_num)
    nlinarith [pow_pos hL0 3]
  have hLL : L ≤ L ^ 5 := le_self_pow₀ hL (by norm_num)
  refine ⟨f, ⟨hE.union (hJ.isCompact_image hL (hE.of_isClosed_subset hS subset_union_left)),
    ?_, ?_, subset_union_left, ?_, ?_, ?_⟩, fun x hx => hfE x hx⟩
  · intro x hx y hy
    have hX0 := eN_nonneg (f x - f y)
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hL5 hX0)
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hEl x hx y hy
      · exact hmix x hx y hy
      · rw [eN_sub_comm x, eN_sub_comm (f x)]; exact hmix y hy x hx
      · exact hPl x hx y hy
    · refine (hup x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (eN_nonneg _))
      linarith [pow_pos hL0 3]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hN2 x hx
    · intro hy
      by_cases h2 : tetN y ≤ 1
      · obtain ⟨x, hx, rfl⟩ := him₁.symm.subset h2
        exact ⟨x, Or.inl hx, hfE x hx⟩
      · rw [not_le] at h2
        have h3 : tetN ((tetN y)⁻¹ • y) = 1 := by
          rw [isGauge_tetN.smul _ (by positivity), inv_mul_cancel₀ (by linarith)]
        obtain ⟨x, hx, h4⟩ := him₁.symm.subset (show _ ∈ {y | tetN y ≤ 1} from h3.le)
        have hxS : x ∈ S := hx.resolve_right fun h => (hin x h).ne (by rw [h4, h3])
        have h5 : tetN y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by
          have : tetN y ≤ 2 := hy
          linarith⟩
        refine ⟨J (x, tetN y - 1), Or.inr ⟨_, ⟨hxS, h5⟩, rfl⟩, ?_⟩
        rw [hfJ x hxS _ h5, h4, smul_smul, add_sub_cancel, mul_inv_cancel₀ (by linarith), one_smul]
  · intro x hx
    constructor
    · intro h2
      rcases hx with hx | ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
      · rw [hfE x hx] at h2
        exact hx.resolve_right fun h => (hin x h).ne h2
      · rw [hNJ w hw s hs] at h2
        have h3 : s = 0 := by linarith
        rw [h3, hJ.zero w hw]; exact hw
    · intro h2; rw [hfE x (Or.inl h2)]; exact hon x h2
  · intro x hx
    constructor
    · intro h2
      rcases hx with hx | ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
      · rw [hfE x hx] at h2
        exact hx.resolve_left fun h => h2.ne (hon x h)
      · rw [hNJ w hw s hs] at h2
        linarith [hs.1]
    · intro h2; rw [hfE x (Or.inr h2)]; exact hin x h2
  · refine ⟨I, ?_, hconvI, fun x hx => hcovI.symm.subset (Or.inr hx), fun C hC => ?_⟩
    · have : 0 < L ^ 5 := by positivity
      linarith
    · obtain ⟨A, hA⟩ := haffI C hC
      refine ⟨A + AffineMap.const ℝ (Sp 3) (-tetC), fun x hx => ?_⟩
      have hxE : x ∈ E := hcovI.subset (mem_iUnion₂.2 ⟨C, hC, hx⟩)
      rw [hfE x hxE, AffineMap.coe_add, Pi.add_apply, AffineMap.const_apply, ← hA hx,
        ← sub_eq_add_neg]

end DetCofPos
