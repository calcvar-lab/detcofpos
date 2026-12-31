import DetCofPos.Alexander.FloorCores

/-!
# Chains of cores between two heights

`HasCores N C Y ℓ Q₀ κ M ℓ₀ ℓ₁ lo hi`: between the heights `lo` and `hi`, the surface `Y` is a chain
of at most `M` cores (`IsCores`). The first column has a height at least `ℓ₀` and the last column a
height at least `ℓ₁`. The heights of the columns are rational numbers of weight `κ`.

* `hasCores_col`, `hasCores_single`: a column, and one core.
* `HasCores.append`: two chains on adjacent height intervals.
* `IsMove.hasCores`: a displacement is one core.
* `IsSepFloor.hasCores`: the chain of a floor with separated events.
* `HasCores.tower`: chains for `n + 1` windows, and one core between two consecutive windows, give
  one chain.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {N ℓ Q₀ : ℝ} {κ : ℕ} {C : Set (Sp 2)} {Y : Set (Sp 3)}

/-- Between the heights `lo` and `hi`, the surface `Y` is a chain of at most `M` cores. -/
def HasCores (N : ℝ) (C : Set (Sp 2)) (Y : Set (Sp 3)) (ℓ Q₀ : ℝ) (κ M : ℕ)
    (ℓ₀ ℓ₁ lo hi : ℝ) : Prop :=
  ∃ (K : ℕ) (u w : ℕ → ℝ) (Γ : ℕ → Set (Sp 2)), IsCores N C Y ℓ K u w Γ ∧ w 0 = lo ∧ u K = hi ∧
    lo + ℓ₀ ≤ u 0 ∧ w K + ℓ₁ ≤ hi ∧ K ≤ M ∧ ∀ k ≤ K, Wt Q₀ κ (u k) ∧ Wt Q₀ κ (w k)

theorem HasCores.mono {M M' : ℕ} {ℓ₀ ℓ₁ ℓ₀' ℓ₁' lo hi : ℝ}
    (h : HasCores N C Y ℓ Q₀ κ M ℓ₀ ℓ₁ lo hi) (hM : M ≤ M') (h0 : ℓ₀' ≤ ℓ₀) (h1 : ℓ₁' ≤ ℓ₁) :
    HasCores N C Y ℓ Q₀ κ M' ℓ₀' ℓ₁' lo hi := by
  obtain ⟨K, u, w, Γ, c, a1, a2, a3, a4, a5, a6⟩ := h
  exact ⟨K, u, w, Γ, c, a1, a2, by linarith, by linarith, a5.trans hM, a6⟩

/-- A column. -/
theorem hasCores_col {lo hi ℓ' : ℝ} {Γ : Set (Sp 2)} (h : lo + ℓ' ≤ hi) (h' : 0 ≤ ℓ')
    (col : ∀ x : Sp 3, lo ≤ x 2 → x 2 ≤ hi → (x ∈ Y ↔ hor x ∈ Γ)) (wlo : Wt Q₀ κ lo)
    (whi : Wt Q₀ κ hi) : HasCores N C Y ℓ Q₀ κ 0 ℓ' ℓ' lo hi :=
  ⟨0, fun _ => hi, fun _ => lo, fun _ => Γ, isCores_zero (by linarith) col, rfl, rfl, h, h,
    le_rfl, fun _ _ => ⟨whi, wlo⟩⟩

/-- One core. -/
theorem hasCores_single {α β : ℝ} {Γ Γ' : Set (Sp 2)} (h : α < β)
    (hc : IsMove N C Γ Y α β ∨ IsEvent Γ Γ' Y α β)
    (hev : ∀ s Q, IsEventAt Γ Γ' Y α β s Q → 2 * s = α + β)
    (col0 : ∀ x : Sp 3, x 2 = α → (x ∈ Y ↔ hor x ∈ Γ))
    (col1 : ∀ x : Sp 3, x 2 = β → (x ∈ Y ↔ hor x ∈ Γ')) (wα : Wt Q₀ κ α) (wβ : Wt Q₀ κ β) :
    HasCores N C Y ℓ Q₀ κ 1 0 0 α β := by
  refine ⟨1, _, _, _, isCores_single h hc hev col0 col1, if_pos rfl, if_neg one_ne_zero, ?_, ?_,
    le_rfl, fun k _ => ?_⟩
  · rw [if_pos rfl, add_zero]
  · rw [if_neg one_ne_zero, add_zero]
  · constructor <;> split_ifs <;> assumption

/-- **Two chains on adjacent height intervals give one chain.** -/
theorem HasCores.append {M₁ M₂ : ℕ} {ℓ₀ ℓ₁ ℓ₀' ℓ₁' lo mid hi : ℝ}
    (h₁ : HasCores N C Y ℓ Q₀ κ M₁ ℓ₀ ℓ₁ lo mid) (h₂ : HasCores N C Y ℓ Q₀ κ M₂ ℓ₀' ℓ₁' mid hi)
    (hℓ : ℓ ≤ ℓ₁ + ℓ₀') (h0 : 0 ≤ ℓ₀') (h1 : 0 ≤ ℓ₁) :
    HasCores N C Y ℓ Q₀ κ (M₁ + M₂) ℓ₀ ℓ₁' lo hi := by
  obtain ⟨K₁, u₁, w₁, Γ₁, c₁, a1, a2, a3, a4, a5, a6⟩ := h₁
  obtain ⟨K₂, u₂, w₂, Γ₂, c₂, b1, b2, b3, b4, b5, b6⟩ := h₂
  have hj : w₁ K₁ + ℓ ≤ u₂ 0 := by linarith
  refine ⟨K₁ + K₂, _, _, _, c₁.append c₂ (a2.trans b1.symm) hj, ?_, ?_, ?_, ?_, by omega,
    fun k hk => ?_⟩
  · rw [if_pos (Nat.zero_le K₁)]; exact a1
  · rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact b2
  · rcases Nat.eq_zero_or_pos K₁ with rfl | c
    · rw [if_neg (lt_irrefl 0), Nat.sub_zero]; linarith
    · rw [if_pos c]; exact a3
  · rcases Nat.eq_zero_or_pos K₂ with rfl | c
    · rw [Nat.add_zero, if_pos le_rfl]; linarith [c₂.col_le 0 le_rfl]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact b4
  · constructor
    · split_ifs with c
      exacts [(a6 k (by omega)).1, (b6 _ (by omega)).1]
    · split_ifs with c
      exacts [(a6 k c).2, (b6 _ (by omega)).2]

/-- **A displacement is one core.** -/
theorem IsMove.hasCores {α β : ℝ} {Γ : Set (Sp 2)} (h : IsMove N C Γ Y α β) (hΓ : Γ ⊆ C)
    (hC : C ⊆ closure (interior C)) (hΓi : interior Γ = ∅)
    (hαβ : α < β) (wα : Wt Q₀ κ α) (wβ : Wt Q₀ κ β) : HasCores N C Y ℓ Q₀ κ 1 0 0 α β := by
  refine hasCores_single (Γ' := {p | lifted β p ∈ Y}) hαβ (Or.inl h)
    (fun s Q e => (h.not_event hΓ hC hΓi e).elim) (fun x hx => ?_) (fun x hx => ?_) wα wβ
  · obtain ⟨G, -, g2, g3, g4⟩ := h
    have e : x ∈ Y ↔ x ∈ G '' wall Γ α β := by
      rw [← g4]; exact ⟨fun k => ⟨k, hx.ge, by linarith⟩, fun k => k.1⟩
    rw [e]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyC : y ∈ wall C α β := ⟨hΓ hy.1, hy.2⟩
      have := g3 y hyC (by rw [← g2 y hyC]; exact hx)
      rw [this]; exact hy.1
    · intro k
      have hxw : x ∈ wall Γ α β := ⟨k, hx.ge, by linarith⟩
      exact ⟨x, hxw, g3 x ⟨hΓ k, hxw.2⟩ hx⟩
  · change x ∈ Y ↔ lifted β (hor x) ∈ Y
    rw [lifted_hor hx]

/-- **The chain of a floor with separated events.** -/
theorem IsSepFloor.hasCores {Γ Γ' : Set (Sp 2)} {X : Set (Sp 3)} {wt k₁ : ℕ} {α s β : ℝ} {m : ℕ}
    {Q : ℕ → Set (Sp 2)} {ε : ℝ} {e : Sp 2 → ℝ} (h : IsSepFloor Γ Γ' X Q₀ wt α s β m Q ε e)
    (hY : ∀ y : Sp 3, α ≤ y 2 → y 2 ≤ β → (y ∈ Y ↔ y ∈ lft e α β '' X))
    (hℓ : ℓ ≤ ε / (2 * (m + 1))) (hQ₀ : 1 ≤ Q₀) (wα : Wt Q₀ k₁ α) (ws : Wt Q₀ k₁ s)
    (wβ : Wt Q₀ k₁ β) (hκ : k₁ + 2 * wt + 7 ≤ κ) : HasCores N C Y ℓ Q₀ κ m ε ε α β := by
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have k0 := wα.pos
  have w1 : Wt Q₀ 1 (1 / ((m : ℝ) + 1)) := by
    refine Wt.of_ratio 1 ((m : ℤ) + 1) (by positivity) ?_ ?_ ?_
    · push_cast; exact h.card
    · push_cast; rw [abs_one]; exact hQ₀
    · push_cast; field_simp
  have w4 : Wt Q₀ (wt + 6) (ε / (4 * ((m : ℝ) + 1))) := by
    have e1 : ε / (4 * ((m : ℝ) + 1)) = ε * (1 / (2 * 2) * (1 / ((m : ℝ) + 1))) := by
      field_simp; ring
    rw [e1]
    exact (h.wt.mul ((((Wt.one hQ₀).div ((Wt.two hQ₀).mul (Wt.two hQ₀))).mul w1))).mono hQ₀
      (by omega)
  have wr : ∀ j : ℕ, j ≤ m → Wt Q₀ 1 ((j : ℝ) / ((m : ℝ) + 1)) := fun j hj => by
    refine Wt.of_ratio (j : ℤ) ((m : ℤ) + 1) (by positivity) ?_ ?_ ?_
    · push_cast; exact h.card
    · push_cast
      rw [abs_of_nonneg (Nat.cast_nonneg j)]
      have : (j : ℝ) ≤ m := by exact_mod_cast hj
      linarith [h.card]
    · push_cast; field_simp
  refine ⟨m, _, _, _, h.isCores hY hℓ, sepW_zero α s ε m, sepU_last s ε β m, h.first_col,
    h.last_col, le_rfl, fun j hj => ⟨?_, ?_⟩⟩
  · rw [sepU]
    split_ifs with c
    · have := wr (j + 1) c
      push_cast at this
      exact ((ws.add (h.wt.mul this)).sub w4).mono hQ₀ (by omega)
    · exact wβ.mono hQ₀ (by omega)
  · rw [sepW]
    split_ifs with c
    · exact wα.mono hQ₀ (by omega)
    · exact ((ws.add (h.wt.mul (wr j hj))).add w4).mono hQ₀ (by omega)

/-- **The chain of a stack of windows.** There is one core between two consecutive windows. -/
theorem HasCores.tower (ℓ0 : 0 ≤ ℓ) {M : ℕ} {α β : ℕ → ℝ} :
    ∀ n : ℕ, (∀ i ≤ n, HasCores N C Y ℓ Q₀ κ M ℓ ℓ (α i) (β i)) →
      (∀ i < n, HasCores N C Y ℓ Q₀ κ 1 0 0 (β i) (α (i + 1))) →
      HasCores N C Y ℓ Q₀ κ ((n + 1) * (M + 1)) ℓ ℓ (α 0) (β n) := by
  intro n
  induction n with
  | zero => exact fun hw _ => (hw 0 le_rfl).mono (by omega) le_rfl le_rfl
  | succ n ih =>
    intro hw hb
    have h1 := ih (fun i hi => hw i (by omega)) (fun i hi => hb i (by omega))
    have h2 := (h1.append (hb n (Nat.lt_succ_self n)) (by linarith) le_rfl ℓ0).append
      (hw (n + 1) le_rfl) (by linarith) ℓ0 le_rfl
    exact h2.mono (by ring_nf; omega) le_rfl le_rfl

end DetCofPos.Alexander
