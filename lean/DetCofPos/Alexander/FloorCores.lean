import DetCofPos.Alexander.FloorLift
import DetCofPos.Alexander.Cores

/-!
# The cores of a floor with separated events

Let `Y` be, between the heights `α` and `β`, the image of a floor by the vertical displacement
(`IsSepFloor`). The events are at the heights `t j = s + (j + 1) d`, for `j < m`, with
`d = ε / (m + 1)`. The core `j` is `[t j - d / 4, t j + d / 4]`. The columns are the intervals
between the cores, and the two intervals from `α` to the first core and from the last core to `β`.

* `sepU`, `sepW`: the heights of the columns.
* `IsSepFloor.isCores`: the surface `Y` is a chain of `m` cores, each of which is an event.
* `IsSepFloor.first_col`, `IsSepFloor.last_col`: the first and the last columns have a height at
  least `ε`.
* `Wt.le_of_pos`: a positive rational number of weight `k` is at least `2 / (2 Q) ^ k`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- A positive rational number of weight `k` is at least `2 / (2 Q) ^ k`. -/
theorem Wt.le_of_pos {Q x : ℝ} {k : ℕ} (h : Wt Q k x) (hx : 0 < x) : 2 / (2 * Q) ^ k ≤ x := by
  obtain ⟨p, q, q0, hq, -, e⟩ := h
  have q0' : (0 : ℝ) < q := by exact_mod_cast q0
  have p0 : (0 : ℝ) < p := by rw [← e]; exact mul_pos q0' hx
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (by exact_mod_cast p0 : (0 : ℤ) < p)
  have A0 : (0 : ℝ) < (2 * Q) ^ k / 2 := lt_of_lt_of_le q0' hq
  have h2 : (2 : ℝ) / (2 * Q) ^ k = 1 / ((2 * Q) ^ k / 2) := by rw [one_div_div]
  rw [h2, div_le_iff₀ A0]
  have := mul_le_mul_of_nonneg_left hq hx.le
  linarith

/-- The top of the column `j`: the bottom of the core `j`, or `β` for the last column. -/
noncomputable def sepU (s ε β : ℝ) (m j : ℕ) : ℝ :=
  if j < m then s + ε * ((j + 1) / (m + 1)) - ε / (4 * (m + 1)) else β

/-- The bottom of the column `j`: the top of the core `j - 1`, or `α` for the first column. -/
noncomputable def sepW (α s ε : ℝ) (m j : ℕ) : ℝ :=
  if j = 0 then α else s + ε * (j / (m + 1)) + ε / (4 * (m + 1))

theorem sepW_zero (α s ε : ℝ) (m : ℕ) : sepW α s ε m 0 = α := by rw [sepW, if_pos rfl]

theorem sepU_last (s ε β : ℝ) (m : ℕ) : sepU s ε β m m = β := by
  rw [sepU, if_neg (lt_irrefl m)]

section

variable {N ℓ : ℝ} {C : Set (Sp 2)} {Γ Γ' : Set (Sp 2)} {X Y : Set (Sp 3)} {Q₀ : ℝ} {wt : ℕ}
  {α s β : ℝ} {m : ℕ} {Q : ℕ → Set (Sp 2)} {ε : ℝ} {e : Sp 2 → ℝ}

/-- The first column has a height at least `ε`. -/
theorem IsSepFloor.first_col (h : IsSepFloor Γ Γ' X Q₀ wt α s β m Q ε e) :
    α + ε ≤ sepU s ε β m 0 := by
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 := h.le
  have h2 := h.le'
  have h3 := h.pos
  rcases Nat.eq_zero_or_pos m with rfl | m1
  · rw [sepU_last]; linarith
  · rw [sepU, if_pos m1]
    have e1 : ε * ((((0 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) - ε / (4 * ((m : ℝ) + 1)) =
        3 / 4 * (ε / ((m : ℝ) + 1)) := by
      rw [Nat.cast_zero]; field_simp; ring
    have := div_pos h3 m0
    linarith

/-- The last column has a height at least `ε`. -/
theorem IsSepFloor.last_col (h : IsSepFloor Γ Γ' X Q₀ wt α s β m Q ε e) :
    sepW α s ε m m + ε ≤ β := by
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 := h.le
  have h2 := h.le'
  have h3 := h.pos
  rcases Nat.eq_zero_or_pos m with rfl | m1
  · rw [sepW_zero]; linarith
  · rw [sepW, if_neg (by omega)]
    have e1 : ε * ((m : ℝ) / ((m : ℝ) + 1)) + ε / (4 * ((m : ℝ) + 1)) =
        ε - 3 / 4 * (ε / ((m : ℝ) + 1)) := by
      field_simp; ring
    have := div_pos h3 m0
    linarith

/-- **The cores of a floor with separated events.** -/
theorem IsSepFloor.isCores (h : IsSepFloor Γ Γ' X Q₀ wt α s β m Q ε e)
    (hY : ∀ y : Sp 3, α ≤ y 2 → y 2 ≤ β → (y ∈ Y ↔ y ∈ lft e α β '' X))
    (hℓ : ℓ ≤ ε / (2 * (m + 1))) :
    IsCores N C Y ℓ m (sepU s ε β m) (sepW α s ε m) (mid Γ Γ' Q) := by
  have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ε / ((m : ℝ) + 1) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; exact div_pos h.pos m0
  have md : ((m : ℝ) + 1) * d = ε := by rw [hd]; field_simp
  have hℓ' : ℓ ≤ d / 2 := by
    have : ε / (2 * ((m : ℝ) + 1)) = d / 2 := by rw [hd]; field_simp
    linarith
  have uj : ∀ j < m, sepU s ε β m j = s + ((j : ℝ) + 1) * d - d / 4 := fun j hj => by
    rw [sepU, if_pos hj, hd]; field_simp
  have wj : ∀ j : ℕ, 0 < j → sepW α s ε m j = s + (j : ℝ) * d + d / 4 := fun j hj => by
    rw [sepW, if_neg (by omega), hd]; field_simp
  have um := sepU_last s ε β m
  have w0 := sepW_zero α s ε m
  have hαs : α < s := h.floor.low
  have ε0 := h.pos
  have ε1 := h.le
  have ε2 := h.le'
  have cast : ∀ i j : ℕ, i < j → (i : ℝ) + 1 ≤ j := fun i j hij => by exact_mod_cast hij
  have mono : ∀ i j : ℕ, i < j → ((i : ℝ) + 1) * d ≤ (j : ℝ) * d := fun i j hij =>
    mul_le_mul_of_nonneg_right (cast i j hij) d0.le
  have jd : ∀ j : ℕ, 0 ≤ (j : ℝ) * d := fun j => mul_nonneg (Nat.cast_nonneg j) d0.le
  -- the heights of the events
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun j : ℕ => s + ε * (((j : ℝ) + 1) / ((m : ℝ) + 1)) :=
    ⟨_, rfl⟩
  have ti : ∀ i : ℕ, t i = s + ((i : ℝ) + 1) * d := fun i => by rw [ht, hd]; field_simp
  have he : ∀ i < m, ∀ p ∈ Q i, e p = t i - s := fun i hi p hp => by
    rw [h.eq i hi p hp, ht]; ring
  have hf : IsFloor Γ Γ' m Q X α s β t := by rw [ht]; exact h.floor
  -- the columns
  have αle : ∀ j ≤ m, α ≤ sepW α s ε m j := fun j _ => by
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [w0]
    · rw [wj j j0]; linarith [jd j]
  have leβ : ∀ j ≤ m, sepU s ε β m j ≤ β := fun j hj => by
    rcases hj.eq_or_lt with hjm | hjm
    · rw [hjm, um]
    · rw [uj j hjm]
      have := mono j m hjm
      nlinarith
  have wu : ∀ j ≤ m, sepW α s ε m j ≤ sepU s ε β m j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · rw [w0]
      rcases Nat.eq_zero_or_pos m with m1 | m1
      · rw [m1] at um ⊢; rw [um]; linarith
      · have := uj 0 m1
        rw [Nat.cast_zero] at this
        rw [this]; linarith
    · rcases hj.eq_or_lt with hjm | hjm
      · rw [hjm, um, wj m (hjm ▸ j0)]; nlinarith
      · rw [uj j hjm, wj j j0]; linarith
  -- the events
  have evj : ∀ j < m, IsEventAt (mid Γ Γ' Q j) (mid Γ Γ' Q (j + 1)) Y (sepU s ε β m j)
      (sepW α s ε m (j + 1)) (t j) (Q j) := by
    intro j hj
    have eu := uj j hj
    have ew := wj (j + 1) (by omega)
    push_cast at ew
    have au : α ≤ sepU s ε β m j := (αle j hj.le).trans (wu j hj.le)
    have wb : sepW α s ε m (j + 1) ≤ β := (wu (j + 1) hj).trans (leβ (j + 1) hj)
    have ev := hf.event he hj (α' := sepU s ε β m j) (β' := sepW α s ε m (j + 1)) au wb
      (by rw [eu, ti]; linarith) (by rw [ew, ti]; linarith)
      (fun i hi => by
        have := mono i j hi
        rw [eu, ti]; linarith)
      (fun i _ hji => by
        have := mono j i hji
        rw [ew, ti]; linarith)
    obtain ⟨v1, v2, v3, v4, v5⟩ := ev
    refine ⟨v1, v2, ?_, v4, v5⟩
    rw [← v3]
    ext x
    constructor
    · rintro ⟨hx, b1, b2⟩
      exact ⟨(hY x (au.trans b1) (b2.trans wb)).1 hx, b1, b2⟩
    · rintro ⟨hx, b1, b2⟩
      exact ⟨(hY x (au.trans b1) (b2.trans wb)).2 hx, b1, b2⟩
  refine ⟨wu, fun j j0 hj => ?_, fun j hj => ?_, fun j hj x h1 h2 => ?_,
    fun j hj => Or.inr ⟨t j, Q j, evj j hj⟩, fun j hj s' Q' hev => ?_⟩
  · rw [uj j hj, wj j j0]; linarith
  · rw [uj j hj, wj (j + 1) (by omega)]; push_cast; linarith
  · have a1 := (αle j hj).trans h1
    have a2 := h2.trans (leβ j hj)
    rw [hY x a1 a2]
    refine hf.level he hj a1 a2 (fun i hi => ?_) fun i hi hji => ?_
    · rw [wj j (by omega)] at h1
      have := mono i j hi
      rw [ti]; linarith
    · have hjm : j < m := by omega
      rw [uj j hjm] at h2
      have : ((j : ℝ) + 1) * d ≤ ((i : ℝ) + 1) * d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hji) d0.le
      rw [ti]; linarith
  · have ew := wj (j + 1) (by omega)
    push_cast at ew
    rw [hev.height_eq (evj j hj), uj j hj, ew, ti]
    ring

end

end DetCofPos.Alexander
