import DetCofPos.Alexander.PlateCx
import DetCofPos.Alexander.HeightFn
import DetCofPos.Alexander.LiftRat

/-!
# The map that separates the events of a floor

`IsFloor.exists_lift` chains `IsFloor.exists_plate_cx`, `separate_events` and `lft_isRatPW`. Let `K`
be a subcomplex of a triangulation `T` that satisfies `Good` and `RatCx`, and let the space of `K`
have a floor at the height `s`. Then there is a function `e`, equal to `t i - s` on the region
`Q i`, such that the map `lft e α β` has a controlled distortion and is piecewise rational.

`exists_floor_lift` chooses the heights: the region `Q j` is moved to the height
`s + ε * (j + 1) / (m + 1)`, with a rational number `ε` of controlled weight.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- **The map that separates the events of a floor.** -/
theorem IsFloor.exists_lift {T K : SimplicialComplex ℝ (Sp 3)} {N R₀ Q₀ : ℝ} {k : ℕ}
    (g : Good T N R₀) (hQ₀ : 1 ≤ Q₀) (rc : RatCx Q₀ k T) (hK : K.faces ⊆ T.faces)
    {Γ Γ' : Set (Sp 2)} {r : ℕ} {Q : ℕ → Set (Sp 2)} {α s β : ℝ} {t : ℕ → ℝ}
    (h : IsFloor Γ Γ' r Q K.space α s β t) (hβ : s < β) {C : Set (Sp 2)}
    (hC : ∀ p ∈ C, emb (pt p s) ∈ T.space) (cC : IsCompact C) (vC : Convex ℝ C)
    (ht : ∀ i < r, t i - s ≤ 1) (ws : Wt Q₀ k s) (wα : Wt Q₀ k α) (wβ : Wt Q₀ k β)
    (wt : ∀ i < r, Wt Q₀ k (t i - s)) :
    ∃ e : Sp 2 → ℝ, (∀ lo hi : ℝ, lo ≤ α → β ≤ hi →
        IsDist (5 * N * R₀) (lft e α β) (wall C lo hi) (wall C lo hi) ∧
        IsRatPW Q₀ (18 * k + 5) (5 * T.faces.ncard) (lft e α β) (wall C lo hi)) ∧
      ∀ i < r, ∀ p ∈ Q i, e p = t i - s := by
  have ex : ∀ i, ∃ F : SimplicialComplex ℝ (Sp 3), i < r →
      F.faces ⊆ T.faces ∧ F.space = flat (Q i) s := fun i => by
    by_cases hi : i < r
    · obtain ⟨F, f1, f2⟩ := h.exists_plate_cx (g.fin.subset hK) hβ hi
      exact ⟨F, fun _ => ⟨f1.trans hK, f2⟩⟩
    · exact ⟨K, fun k => absurd k hi⟩
  choose F hF using ex
  obtain ⟨e, e1, e2, e3, w, w1, w2⟩ := separate_events g h hC cC vC (K := F)
    (fun i hi => (hF i hi).1) (fun i hi => (hF i hi).2) le_rfl ht
  have k0 := ws.pos
  have ww : ∀ v, Wt Q₀ k (w v) := fun v => by
    rcases w1 v with e | ⟨i, hi, e⟩
    · rw [e]; exact (Wt.zero hQ₀).mono hQ₀ k0
    · rw [e]; exact wt i hi
  refine ⟨e, fun lo hi h1 h2 => ⟨?_, ?_⟩, e2⟩
  · have := e1 lo hi h1 h2
    rwa [one_mul] at this
  · exact lft_isRatPW hQ₀ g.fin rc (fun x hx => hC _ hx.1) ww w2 e3 ws wα wβ

/-- The data of a floor with separated events: the region `Q j` is moved to the height
`s + ε * (j + 1) / (m + 1)`, and the function `e` is the displacement of the regions. -/
structure IsSepFloor (Γ Γ' : Set (Sp 2)) (X : Set (Sp 3)) (Q₀ : ℝ) (w : ℕ) (α s β : ℝ) (m : ℕ)
    (Q : ℕ → Set (Sp 2)) (ε : ℝ) (e : Sp 2 → ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ s - α
  le' : 2 * ε ≤ β - s
  wt : Wt Q₀ w ε
  card : (m : ℝ) + 1 ≤ Q₀
  floor : IsFloor Γ Γ' m Q X α s β (fun j => s + ε * ((j + 1) / (m + 1)))
  eq : ∀ j < m, ∀ p ∈ Q j, e p = ε * ((j + 1) / (m + 1))

/-- **The map that separates the events of a floor, with rational heights.** The floor is given
for all the heights `t`, as in `HasFloors`. The region `Q j` is moved to the height
`s + ε * (j + 1) / (m + 1)`. -/
theorem exists_floor_lift {T K : SimplicialComplex ℝ (Sp 3)} {N R₀ Q₀ : ℝ} {k k₀ : ℕ}
    (g : Good T N R₀) (hQ₀ : 1 ≤ Q₀) (rc : RatCx Q₀ k T) (hK : K.faces ⊆ T.faces)
    (hcard : (T.faces.ncard : ℝ) + 1 ≤ Q₀) (hk : 2 * k₀ + 3 ≤ k)
    {Γ Γ' : Set (Sp 2)} {X : Set (Sp 3)} {α s β : ℝ} (hα : α < s) (hβ : s < β)
    (hX : ∀ x : Sp 3, α ≤ x 2 → x 2 ≤ β → (x ∈ K.space ↔ x ∈ X))
    (F : ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)), ∀ t : ℕ → ℝ, (∀ j < m, s ≤ t j) →
      (∀ j < m, t j - s ≤ s - α) → (∀ j < m, 2 * (t j - s) ≤ β - s) →
      (∀ j < m, ∀ l < m, j < l → t j < t l) → IsFloor Γ Γ' m Q X α s β t)
    {C : Set (Sp 2)} (hC : ∀ p ∈ C, emb (pt p s) ∈ T.space) (cC : IsCompact C) (vC : Convex ℝ C)
    (ws : Wt Q₀ k₀ s) (wα : Wt Q₀ k₀ α) (wβ : Wt Q₀ k₀ β) :
    ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)) (ε : ℝ) (e : Sp 2 → ℝ),
      IsSepFloor Γ Γ' K.space Q₀ (2 * k₀ + 2) α s β m Q ε e ∧
      ∀ lo hi : ℝ, lo ≤ α → β ≤ hi →
        IsDist (5 * N * R₀) (lft e α β) (wall C lo hi) (wall C lo hi) ∧
        IsRatPW Q₀ (18 * k + 5) (5 * T.faces.ncard) (lft e α β) (wall C lo hi) := by
  obtain ⟨m, Q, F⟩ := F
  have k0 := ws.pos
  set ε := min (min (s - α) ((β - s) / 2)) 1 with hε
  have ε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) one_pos
  have ε1 : ε ≤ s - α := (min_le_left _ _).trans (min_le_left _ _)
  have ε2 : 2 * ε ≤ β - s := by
    have : ε ≤ (β - s) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have ε3 : ε ≤ 1 := min_le_right _ _
  have wε : Wt Q₀ (2 * k₀ + 2) ε := by
    rcases min_choice (min (s - α) ((β - s) / 2)) 1 with c | c
    · rcases min_choice (s - α) ((β - s) / 2) with c' | c'
      · rw [hε, c, c']; exact (ws.sub wα).mono hQ₀ (by omega)
      · rw [hε, c, c']; exact ((wβ.sub ws).div (Wt.two hQ₀)).mono hQ₀ (by omega)
    · rw [hε, c]; exact (Wt.one hQ₀).mono hQ₀ (by omega)
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have fr : ∀ j : ℕ, j < m → 0 < ((j : ℝ) + 1) / (m + 1) ∧ ((j : ℝ) + 1) / (m + 1) ≤ 1 :=
    fun j hj => by
      have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      exact ⟨by positivity, by rw [div_le_one m0]; linarith⟩
  set t : ℕ → ℝ := fun j => s + ε * (((j : ℝ) + 1) / (m + 1)) with ht
  have ts : ∀ j, t j - s = ε * (((j : ℝ) + 1) / (m + 1)) := fun j => by rw [ht]; ring
  have tle : ∀ j < m, t j - s ≤ ε := fun j hj => by
    rw [ts]; exact mul_le_of_le_one_right ε0.le (fr j hj).2
  have h := (F t (fun j hj => by
      have := mul_pos ε0 (fr j hj).1
      have := ts j
      linarith)
    (fun j hj => (tle j hj).trans ε1) (fun j hj => by linarith [tle j hj])
    (fun j _ l _ hjl => by
      have h1 : (j : ℝ) + 1 < (l : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hjl
      have h2 := div_lt_div_of_pos_right h1 m0
      have h3 := mul_lt_mul_of_pos_left h2 ε0
      rw [ht]; linarith)).congr hX
  have mc : (m : ℝ) + 1 ≤ Q₀ := by
    have h1 := h.card_le (g.fin.subset hK) hβ
    have h2 := Set.ncard_le_ncard hK g.fin
    have h3 : (m : ℝ) ≤ T.faces.ncard := by exact_mod_cast h1.trans h2
    linarith
  obtain ⟨e, e1, e2⟩ := h.exists_lift g hQ₀ rc hK hβ hC cC vC
    (fun j hj => (tle j hj).trans ε3) (ws.mono hQ₀ (by omega)) (wα.mono hQ₀ (by omega))
    (wβ.mono hQ₀ (by omega)) (fun j hj => by
      rw [ts]
      have wr : Wt Q₀ 1 (((j : ℝ) + 1) / (m + 1)) := by
        refine Wt.of_ratio ((j : ℤ) + 1) ((m : ℤ) + 1) (by positivity) ?_ ?_ ?_
        · push_cast; exact mc
        · push_cast
          rw [abs_of_nonneg (by positivity)]
          have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
          linarith
        · push_cast; field_simp
      exact (wε.mul wr).mono hQ₀ (by omega))
  exact ⟨m, Q, ε, e, ⟨ε0, ε1, ε2, wε, mc, h, fun j hj p hp => by rw [e2 j hj p hp, ts]⟩, e1⟩

end DetCofPos.Alexander
