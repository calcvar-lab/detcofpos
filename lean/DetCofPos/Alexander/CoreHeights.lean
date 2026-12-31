import DetCofPos.Alexander.LevelTri
import DetCofPos.Alexander.CoresFill
import DetCofPos.Alexander.BandMap

/-!
# The heights of a chain of cores

Auxiliary statements for the end of Step 5 of Section 4 of [Alex].

* `coreHeights`: the finite set of the heights of the horizontal planes used by `IsCores.filled`.
* `exists_levelArr_finset`: `exists_levelArr` for a finite set of heights.
* `IsBand.isMove`: the middle of a band is a displacement.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- The weight with respect to a larger bound. -/
theorem Wt.base {Q Q' x : ℝ} {k : ℕ} (h : Wt Q k x) (h0 : 0 ≤ Q) (hQ : Q ≤ Q') : Wt Q' k x :=
  IsQ.mono h (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) k)
    (by norm_num))

/-- The constant of the image triangulation is at least the bound for the coefficients. -/
theorem le_imgN {Q R : ℝ} (hQ : 1 ≤ Q) (hR : 0 ≤ R) : Q ≤ imgN Q R := by
  have Q0 : 0 ≤ Q := by linarith
  have a : Q ≤ Q ^ 6 := le_self_pow₀ hQ (by norm_num)
  have b : 1 ≤ 65 * Q ^ 6 := by linarith
  have c : 65 * Q ^ 6 ≤ (65 * Q ^ 6) ^ 4 := le_self_pow₀ b (by norm_num)
  have d : 0 ≤ 96 * (48 * Q ^ 6) ^ 5 := by positivity
  unfold imgN
  linarith

/-- A point of the interior of a wall is over the interior of its base. -/
theorem hor_mem_interior {C : Set (Sp 2)} {lo hi : ℝ} {x : Sp 3}
    (hx : x ∈ interior (wall C lo hi)) : hor x ∈ interior C := by
  have o : IsOpen (lifted (x 2) ⁻¹' interior (wall C lo hi)) :=
    isOpen_interior.preimage continuous_lifted
  have sub : lifted (x 2) ⁻¹' interior (wall C lo hi) ⊆ C := fun p hp => by
    have := (interior_subset hp : lifted (x 2) p ∈ wall C lo hi).1
    rwa [hor_lifted] at this
  have mem : hor x ∈ lifted (x 2) ⁻¹' interior (wall C lo hi) := by
    change lifted (x 2) (hor x) ∈ interior (wall C lo hi)
    rw [lifted_hor rfl]
    exact hx
  exact interior_maximal sub o mem

/-! ### Bands -/

/-- **The middle of a band is a displacement** of the section at the lower height. -/
theorem IsBand.isMove {C : Set (Sp 2)} {X Y : Set (Sp 3)} {a b η K N' : ℝ}
    (h : IsBand C X a b η K) (hK : K ≤ Real.exp (N' ^ 2))
    (hY : ∀ x : Sp 3, a + η ≤ x 2 → x 2 ≤ b - η → (x ∈ Y ↔ x ∈ X)) :
    IsMove N' C {p | emb (pt p a) ∈ X} Y (a + η) (b - η) := by
  obtain ⟨G, g1, g2, g3, g4⟩ := h.move
  refine ⟨G, g1.mono hK, g2, g3, ?_⟩
  rw [← g4]
  ext x
  exact ⟨fun hx => ⟨(hY x hx.2.1 hx.2.2).1 hx.1, hx.2⟩,
    fun hx => ⟨(hY x hx.2.1 hx.2.2).2 hx.1, hx.2⟩⟩

/-- The section of a band at the lower height has an empty interior, if the surface has. -/
theorem IsBand.interior_curve {C : Set (Sp 2)} {X : Set (Sp 3)} {a b η K : ℝ}
    (h : IsBand C X a b η K) (η0 : 0 < η) (hX : interior X = ∅) :
    interior {p | emb (pt p a) ∈ X} = ∅ := by
  refine interior_curve_eq_empty hX (lt_add_of_pos_right a η0) fun x h1 h2 =>
    ⟨fun hx => ?_, fun hx => ?_⟩
  · exact h.low x hx ⟨h1.le, h2.le⟩ a ⟨le_rfl, by linarith⟩
  · have e : hor (emb (pt (hor x) a)) = hor x := hor_emb _
    have h2' : emb (pt (hor x) a) 2 ∈ Icc a (a + η) := ⟨le_of_eq rfl, by
      change a ≤ a + η
      linarith⟩
    have := h.low _ hx h2' (x 2) ⟨h1.le, h2.le⟩
    rwa [e, emb_hor] at this

/-! ### Chains of cores -/

/-- The heights of a chain of cores are ordered. -/
theorem IsCores.heights_mono {N ℓ : ℝ} {C : Set (Sp 2)} {X : Set (Sp 3)} {K : ℕ} {u w : ℕ → ℝ}
    {Γ : ℕ → Set (Sp 2)} (h : IsCores N C X ℓ K u w Γ) :
    ∀ j ≤ K, ∀ i ≤ j, w i ≤ w j ∧ u i ≤ u j := by
  intro j
  induction j with
  | zero =>
    intro _ i hi
    obtain rfl : i = 0 := by omega
    exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · obtain ⟨a1, a2⟩ := ih (by omega) i (by omega)
      have b1 := h.col_le j (by omega)
      have b2 := h.core_lt j (by omega)
      have b3 := h.col_le (j + 1) hj
      exact ⟨by linarith, by linarith⟩
    · obtain rfl : i = j + 1 := by omega
      exact ⟨le_rfl, le_rfl⟩

/-- The heights of the horizontal planes for a chain of `K` cores: the two ends and the middle of
each core, and the heights of the bands of the discs of depth `e ≤ E` at the two ends of each
column between two cores. -/
noncomputable def coreHeights (K E : ℕ) (u w : ℕ → ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range K).image u ∪ (Finset.range K).image (fun k => w (k + 1)) ∪
    (Finset.range K).image (fun k => (u k + w (k + 1)) / 2)) ∪
  ((Finset.Ioo 0 K ×ˢ Finset.range (E + 1)).image (fun p => u p.1 - η - η / (2 + (p.2 : ℝ))) ∪
    (Finset.Ioo 0 K ×ˢ Finset.range (E + 1)).image (fun p => u p.1 - η + η / (2 + (p.2 : ℝ))) ∪
    (Finset.Ioo 0 K ×ˢ Finset.range (E + 1)).image (fun p => w p.1 + η - η / (2 + (p.2 : ℝ))) ∪
    (Finset.Ioo 0 K ×ˢ Finset.range (E + 1)).image (fun p => w p.1 + η + η / (2 + (p.2 : ℝ))))

variable {K E : ℕ} {u w : ℕ → ℝ} {η : ℝ}

theorem mem_coreHeights_core {k : ℕ} (hk : k < K) :
    u k ∈ coreHeights K E u w η ∧ w (k + 1) ∈ coreHeights K E u w η ∧
      (u k + w (k + 1)) / 2 ∈ coreHeights K E u w η := by
  have hr := Finset.mem_range.2 hk
  unfold coreHeights
  simp only [Finset.mem_union]
  exact ⟨Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem u hr))),
    Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem (fun k => w (k + 1)) hr))),
    Or.inl (Or.inr (Finset.mem_image_of_mem (fun k => (u k + w (k + 1)) / 2) hr))⟩

theorem mem_coreHeights_band {k e : ℕ} (hk0 : 0 < k) (hk : k < K) (he : e ≤ E) :
    u k - η - η / (2 + (e : ℝ)) ∈ coreHeights K E u w η ∧
      u k - η + η / (2 + (e : ℝ)) ∈ coreHeights K E u w η ∧
      w k + η - η / (2 + (e : ℝ)) ∈ coreHeights K E u w η ∧
      w k + η + η / (2 + (e : ℝ)) ∈ coreHeights K E u w η := by
  have hp : (k, e) ∈ Finset.Ioo 0 K ×ˢ Finset.range (E + 1) :=
    Finset.mem_product.2 ⟨Finset.mem_Ioo.2 ⟨hk0, hk⟩, Finset.mem_range.2 (by omega)⟩
  unfold coreHeights
  simp only [Finset.mem_union]
  exact ⟨Or.inr (Or.inl (Or.inl (Or.inl
      (Finset.mem_image_of_mem (fun p : ℕ × ℕ => u p.1 - η - η / (2 + (p.2 : ℝ))) hp)))),
    Or.inr (Or.inl (Or.inl (Or.inr
      (Finset.mem_image_of_mem (fun p : ℕ × ℕ => u p.1 - η + η / (2 + (p.2 : ℝ))) hp)))),
    Or.inr (Or.inl (Or.inr
      (Finset.mem_image_of_mem (fun p : ℕ × ℕ => w p.1 + η - η / (2 + (p.2 : ℝ))) hp))),
    Or.inr (Or.inr
      (Finset.mem_image_of_mem (fun p : ℕ × ℕ => w p.1 + η + η / (2 + (p.2 : ℝ))) hp))⟩

/-- A property of the heights of `coreHeights`. -/
theorem coreHeights_forall {p : ℝ → Prop}
    (h1 : ∀ k < K, p (u k) ∧ p (w (k + 1)) ∧ p ((u k + w (k + 1)) / 2))
    (h2 : ∀ k, 0 < k → k < K → ∀ e ≤ E, p (u k - η - η / (2 + (e : ℝ))) ∧
      p (u k - η + η / (2 + (e : ℝ))) ∧ p (w k + η - η / (2 + (e : ℝ))) ∧
      p (w k + η + η / (2 + (e : ℝ)))) :
    ∀ t ∈ coreHeights K E u w η, p t := by
  intro t ht
  unfold coreHeights at ht
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_product,
    Finset.mem_Ioo, Prod.exists] at ht
  rcases ht with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
    (((⟨k, e, ⟨⟨hk0, hk⟩, he⟩, rfl⟩ | ⟨k, e, ⟨⟨hk0, hk⟩, he⟩, rfl⟩) |
      ⟨k, e, ⟨⟨hk0, hk⟩, he⟩, rfl⟩) | ⟨k, e, ⟨⟨hk0, hk⟩, he⟩, rfl⟩)
  · exact (h1 k hk).1
  · exact (h1 k hk).2.1
  · exact (h1 k hk).2.2
  · exact (h2 k hk0 hk e (by omega)).1
  · exact (h2 k hk0 hk e (by omega)).2.1
  · exact (h2 k hk0 hk e (by omega)).2.2.1
  · exact (h2 k hk0 hk e (by omega)).2.2.2

theorem card_union_le_add {α : Type*} [DecidableEq α] {s t : Finset α} {a b : ℕ}
    (hs : s.card ≤ a) (ht : t.card ≤ b) : (s ∪ t).card ≤ a + b :=
  (Finset.card_union_le s t).trans (add_le_add hs ht)

/-- The number of heights of `coreHeights`. -/
theorem card_coreHeights_le (K E : ℕ) (u w : ℕ → ℝ) (η : ℝ) :
    (coreHeights K E u w η).card ≤ 7 * K * (E + 1) := by
  have h1 : ∀ f : ℕ → ℝ, ((Finset.range K).image f).card ≤ K := fun f =>
    Finset.card_image_le.trans (Finset.card_range K).le
  have h2 : ∀ f : ℕ × ℕ → ℝ,
      ((Finset.Ioo 0 K ×ˢ Finset.range (E + 1)).image f).card ≤ K * (E + 1) := fun f => by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range, Nat.card_Ioo]
    exact Nat.mul_le_mul_right _ (by omega)
  have h := card_union_le_add (card_union_le_add (card_union_le_add (h1 u)
      (h1 fun k => w (k + 1))) (h1 fun k => (u k + w (k + 1)) / 2))
    (card_union_le_add (card_union_le_add (card_union_le_add
      (h2 fun p => u p.1 - η - η / (2 + (p.2 : ℝ))) (h2 fun p => u p.1 - η + η / (2 + (p.2 : ℝ))))
      (h2 fun p => w p.1 + η - η / (2 + (p.2 : ℝ)))) (h2 fun p => w p.1 + η + η / (2 + (p.2 : ℝ))))
  have hK : K ≤ K * (E + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos E)
  have e : 7 * K * (E + 1) = 7 * (K * (E + 1)) := by ring
  rw [e]
  unfold coreHeights
  omega

/-! ### The triangulation for a finite set of heights -/

/-- **A controlled triangulation adapted to a finite set of horizontal planes.** -/
theorem exists_levelArr_finset {T₁ S₁ : SimplicialComplex ℝ (Sp 3)} {Q : ℝ} {k : ℕ} (hQ : 1 ≤ Q)
    (hT₁ : T₁.faces.Finite) (σ₁ : IsSphCx T₁ S₁)
    (wS : ∀ t ∈ S₁.faces, ∀ w ∈ t, ∀ l, Wt Q k (w l)) {c : Sp 2} {r lo hi : ℝ} (r0 : 0 < r)
    (hS₁ : S₁.space ⊆ interior (wall (closedBall c r) lo hi))
    (wc : ∀ i, Wt Q k (c i)) (wr : Wt Q k r) (wlo : Wt Q k lo) (whi : Wt Q k hi)
    {ℋ : Finset ℝ} (ws : ∀ t ∈ ℋ, Wt Q k t) (hs : ∀ t ∈ ℋ, lo < t ∧ t < hi) {Q' : ℝ}
    (hQ' : ((2 * Q) ^ simpW k / 2) ^ 4 ≤ Q')
    (hn : 8 * (S₁.faces.ncard : ℝ) + 6 * (ℋ.card + 1) ≤ Q') :
    ∃ (T₂ S₂ : SimplicialComplex ℝ (Sp 3)) (σ : Type) (𝒞 : σ → Fin 4 → ℤ),
      Good T₂ (imgN Q' 1) (1 * (96 * (48 * Q' ^ 6) ^ 5)) ∧ IsSphCx T₂ S₂ ∧
      S₂.space = S₁.space ∧ S₂.space ⊆ interior T₂.space ∧
      IsLevelArr T₂ S₁ 𝒞 (closedBall c r) lo hi (ℋ : Set ℝ) := by
  have key : ∀ t, t ∈ ℋ ↔ ∃ i < ℋ.card, t = ℋ.toList.getD i 0 := by
    intro t
    rw [← Finset.mem_toList, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rwa [Finset.length_toList] at hi, (List.getD_eq_getElem _ _ hi).symm⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < ℋ.toList.length := by rwa [Finset.length_toList]
      exact ⟨i, hi', (List.getD_eq_getElem _ _ hi').symm⟩
  have e : {t | ∃ i < ℋ.card, t = ℋ.toList.getD i 0} = (ℋ : Set ℝ) := by
    ext t
    exact (key t).symm
  rw [← e]
  exact exists_levelArr hQ hT₁ σ₁ wS r0 hS₁ wc wr wlo whi
    (fun i hi => ws _ ((key _).2 ⟨i, hi, rfl⟩)) (fun i hi => hs _ ((key _).2 ⟨i, hi, rfl⟩)) hQ' hn

end DetCofPos.Alexander
