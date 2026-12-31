import DetCofPos.Alexander.Lift
import DetCofPos.Alexander.RatWt

/-!
# Vertical displacements in several zones

The maps `lft (e k) (α k) (β k)`, for `k < K`, act in the zones `α k ≤ z ≤ β k`. The zones are
ordered: `β i ≤ α j` if `i < j`. The map `mlft K e α β` is `lft (e k) (α k) (β k)` in the zone
`k`, and the identity outside the zones.

* `lft_self`: a displacement in an empty zone is the identity.
* `mlft_eq`, `mlft_fix`: the values of the map.
* `mlft_two_mem_iff`: the map preserves each zone.
* `mem_mlft_image_zone`, `mem_mlft_image_fix`: the image of a set, in a zone and outside the
  zones.
* `mlft_isDist`: the distortion is at most `1 + K * D`, and the number of rational pieces at most
  `1 + K * n`. The constants are added and not multiplied, because the maps are glued and not
  composed.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

open Classical in
/-- The vertical displacements `lft (e k) (α k) (β k)`, for `k < K`. -/
noncomputable def mlft (K : ℕ) (e : ℕ → Sp 2 → ℝ) (α β : ℕ → ℝ) (x : Sp 3) : Sp 3 :=
  if h : ∃ k < K, α k ≤ x 2 ∧ x 2 ≤ β k then lft (e h.choose) (α h.choose) (β h.choose) x else x

/-- A displacement in an empty zone is the identity. -/
theorem lft_self (e : Sp 2 → ℝ) (a : ℝ) : lft e a a = id := by
  funext x
  rcases le_total (x 2) a with c | c
  exacts [lft_low c, lft_high c]

theorem isDist_id_wall {C : Set (Sp 2)} (cC : IsCompact C) (vC : Convex ℝ C) (lo hi : ℝ) :
    IsDist 1 id (wall C lo hi) (wall C lo hi) := by
  have c1 : IsCells 1 (wall C lo hi) := ⟨Unit, inferInstance, fun _ => wall C lo hi, by simp,
    iUnion_const _, fun _ => ⟨isCompact_wall cC lo hi, convex_wall vC lo hi⟩⟩
  exact c1.id le_rfl

variable {K : ℕ} {e : ℕ → Sp 2 → ℝ} {α β : ℕ → ℝ} {x y : Sp 3}

theorem mlft_eq (hz : ∀ i j, i < j → j < K → β i ≤ α j) {k : ℕ} (hk : k < K) (h1 : α k ≤ x 2)
    (h2 : x 2 ≤ β k) : mlft K e α β x = lft (e k) (α k) (β k) x := by
  have h : ∃ k < K, α k ≤ x 2 ∧ x 2 ≤ β k := ⟨k, hk, h1, h2⟩
  unfold mlft
  rw [dif_pos h]
  obtain ⟨hk', h1', h2'⟩ := h.choose_spec
  rcases lt_trichotomy h.choose k with c | c | c
  · have := hz _ _ c hk
    rw [lft_high (by linarith), lft_low (by linarith)]
  · rw [c]
  · have := hz _ _ c hk'
    rw [lft_low (by linarith), lft_high (by linarith)]

/-- The map is the identity outside the open zones. -/
theorem mlft_fix (h : ∀ k < K, x 2 ≤ α k ∨ β k ≤ x 2) : mlft K e α β x = x := by
  unfold mlft
  split_ifs with h'
  · obtain ⟨hk', h1', h2'⟩ := h'.choose_spec
    rcases h _ hk' with c | c
    · exact lft_low c
    · exact lft_high c
  · rfl

theorem hor_mlft : hor (mlft K e α β x) = hor x := by
  unfold mlft
  split_ifs
  · exact hor_lft x
  · rfl

/-- The map preserves each zone. -/
theorem mlft_two_mem_iff (hz : ∀ i j, i < j → j < K → β i ≤ α j) {k : ℕ} (hk : k < K) :
    α k ≤ mlft K e α β x 2 ∧ mlft K e α β x 2 ≤ β k ↔ α k ≤ x 2 ∧ x 2 ≤ β k := by
  constructor
  · intro hy
    by_contra hx
    by_cases h' : ∃ k' < K, α k' ≤ x 2 ∧ x 2 ≤ β k'
    · obtain ⟨k', hk', h1, h2⟩ := h'
      rw [mlft_eq hz hk' h1 h2, lft_two] at hy
      have m := lh_mem (E := e k' (hor x)) (le_refl (α k')) (le_refl (β k')) h1 h2
      have inj := (lh_strictMono (α k') (β k') (e k' (hor x))).injective
      rcases lt_trichotomy k' k with c | c | c
      · have := hz _ _ c hk
        have e1 : lh (α k') (β k') (e k' (hor x)) (x 2) = β k' := by linarith [hy.1, m.2]
        have e2 : x 2 = β k' := inj (e1.trans (lh_high le_rfl).symm)
        exact hx ⟨by linarith, by linarith [hy.2]⟩
      · subst c; exact hx ⟨h1, h2⟩
      · have := hz _ _ c hk'
        have e1 : lh (α k') (β k') (e k' (hor x)) (x 2) = α k' := by linarith [hy.2, m.1]
        have e2 : x 2 = α k' := inj (e1.trans (lh_low le_rfl).symm)
        exact hx ⟨by linarith [hy.1], by linarith⟩
    · rw [mlft_fix fun k' hk' => by
        by_contra c
        push Not at c
        exact h' ⟨k', hk', c.1.le, c.2.le⟩] at hy
      exact hx hy
  · rintro ⟨h1, h2⟩
    rw [mlft_eq hz hk h1 h2, lft_two]
    exact lh_mem le_rfl le_rfl h1 h2

/-- The image of a set, in a zone. -/
theorem mem_mlft_image_zone (hz : ∀ i j, i < j → j < K → β i ≤ α j) {X : Set (Sp 3)} {k : ℕ}
    (hk : k < K) (h1 : α k ≤ y 2) (h2 : y 2 ≤ β k) :
    y ∈ mlft K e α β '' X ↔ y ∈ lft (e k) (α k) (β k) '' X := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k1, k2⟩ := (mlft_two_mem_iff hz hk).1 ⟨h1, h2⟩
    exact ⟨x, hx, (mlft_eq hz hk k1 k2).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : α k ≤ x 2 ∧ x 2 ≤ β k := by
      by_contra c
      rw [not_and_or, not_le, not_le] at c
      rcases c with c | c
      · rw [lft_low c.le] at h1; linarith
      · rw [lft_high c.le] at h2; linarith
    exact ⟨x, hx, mlft_eq hz hk hx'.1 hx'.2⟩

/-- The image of a set, outside the open zones. -/
theorem mem_mlft_image_fix (hz : ∀ i j, i < j → j < K → β i ≤ α j) {X : Set (Sp 3)}
    (hy : ∀ k < K, y 2 ≤ α k ∨ β k ≤ y 2) : y ∈ mlft K e α β '' X ↔ y ∈ X := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h' : ∃ k' < K, α k' ≤ x 2 ∧ x 2 ≤ β k'
    · obtain ⟨k', hk', h1, h2⟩ := h'
      have m := (mlft_two_mem_iff (e := e) hz hk').2 ⟨h1, h2⟩
      have e0 := mlft_eq (e := e) hz hk' h1 h2
      have inj := (lh_strictMono (α k') (β k') (e k' (hor x))).injective
      have e1 : mlft K e α β x 2 = lh (α k') (β k') (e k' (hor x)) (x 2) := by rw [e0, lft_two]
      rcases hy k' hk' with c | c
      · have e2 : x 2 = α k' := inj ((e1.symm.trans (le_antisymm c m.1)).trans
          (lh_low le_rfl).symm)
        rw [e0, lft_low e2.le]; exact hx
      · have e2 : x 2 = β k' := inj ((e1.symm.trans (le_antisymm m.2 c)).trans
          (lh_high le_rfl).symm)
        rw [e0, lft_high e2.ge]; exact hx
    · rw [mlft_fix fun k' hk' => by
        by_contra c
        push Not at c
        exact h' ⟨k', hk', c.1.le, c.2.le⟩]
      exact hx
  · exact fun h => ⟨y, h, mlft_fix hy⟩

theorem mlft_succ_low (hz : ∀ i j, i < j → j < K + 1 → β i ≤ α j) (hx : x 2 ≤ α K) :
    mlft (K + 1) e α β x = mlft K e α β x := by
  have hz' : ∀ i j, i < j → j < K → β i ≤ α j := fun i j hij hj => hz i j hij (by omega)
  by_cases h' : ∃ k < K, α k ≤ x 2 ∧ x 2 ≤ β k
  · obtain ⟨k, hk, h1, h2⟩ := h'
    rw [mlft_eq hz (by omega : k < K + 1) h1 h2, mlft_eq hz' hk h1 h2]
  · have f : ∀ k < K, x 2 ≤ α k ∨ β k ≤ x 2 := fun k hk => by
      by_contra c
      push Not at c
      exact h' ⟨k, hk, c.1.le, c.2.le⟩
    rw [mlft_fix f, mlft_fix fun k hk => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      exacts [f k c, Or.inl hx]]

theorem mlft_succ_high (hz : ∀ i j, i < j → j < K + 1 → β i ≤ α j) (hαβ : α K ≤ β K)
    (hx : α K ≤ x 2) : mlft (K + 1) e α β x = lft (e K) (α K) (β K) x := by
  rcases le_or_gt (x 2) (β K) with c | c
  · exact mlft_eq hz (Nat.lt_succ_self K) hx c
  · rw [lft_high c.le]
    refine mlft_fix fun k hk => Or.inr ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c' | rfl
    · linarith [hz k K c' (Nat.lt_succ_self K)]
    · exact c.le

/-- **The distortion and the rational pieces of the map.** The constants are added. -/
theorem mlft_isDist {C : Set (Sp 2)} {D Q n : ℝ} {w : ℕ} (hQ : 1 ≤ Q) (hw : 1 ≤ w)
    (cC : IsCompact C) (vC : Convex ℝ C) (e : ℕ → Sp 2 → ℝ) (α β : ℕ → ℝ) :
    ∀ K : ℕ, (∀ k < K, α k ≤ β k) → (∀ i j, i < j → j < K → β i ≤ α j) →
      (∀ k < K, ∀ lo hi : ℝ, lo ≤ α k → β k ≤ hi →
        IsDist D (lft (e k) (α k) (β k)) (wall C lo hi) (wall C lo hi) ∧
        IsRatPW Q w n (lft (e k) (α k) (β k)) (wall C lo hi)) →
      ∀ lo hi : ℝ, (∀ k < K, lo ≤ α k) → (∀ k < K, β k ≤ hi) → lo ≤ hi →
        IsDist (1 + K * D) (mlft K e α β) (wall C lo hi) (wall C lo hi) ∧
        IsRatPW Q w (1 + K * n) (mlft K e α β) (wall C lo hi) := by
  intro K
  induction K with
  | zero =>
    intro _ _ _ lo hi _ _ _
    have e0 : EqOn id (mlft 0 e α β) (wall C lo hi) := fun x _ =>
      (mlft_fix fun k hk => absurd hk (Nat.not_lt_zero k)).symm
    refine ⟨?_, ?_⟩
    · have := (isDist_id_wall cC vC lo hi).congr e0
      simpa using this
    · have := ((isRatPW_id hQ (wall C lo hi)).mono hQ hw le_rfl subset_rfl).congr e0.symm
      simpa using this
  | succ K ih =>
    intro hαβ hz hd lo hi hlo hhi _
    have hz' : ∀ i j, i < j → j < K → β i ≤ α j := fun i j hij hj => hz i j hij (by omega)
    have a1 : lo ≤ α K := hlo K (Nat.lt_succ_self K)
    have a2 : β K ≤ hi := hhi K (Nat.lt_succ_self K)
    have a3 : α K ≤ β K := hαβ K (Nat.lt_succ_self K)
    obtain ⟨l1, l2⟩ := ih (fun k hk => hαβ k (by omega)) hz' (fun k hk => hd k (by omega)) lo (α K)
      (fun k hk => hlo k (by omega)) (fun k hk => hz k K hk (Nat.lt_succ_self K)) a1
    obtain ⟨u1, u2⟩ := hd K (Nat.lt_succ_self K) (α K) hi le_rfl a2
    have el : EqOn (mlft K e α β) (mlft (K + 1) e α β) (wall C lo (α K)) := fun x hx =>
      (mlft_succ_low hz hx.2.2).symm
    have eu : EqOn (lft (e K) (α K) (β K)) (mlft (K + 1) e α β) (wall C (α K) hi) := fun x hx =>
      (mlft_succ_high hz a3 hx.2.1).symm
    have u : wall C lo (α K) ∪ wall C (α K) hi = wall C lo hi := by
      ext x
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        exacts [⟨h1, h2, by linarith⟩, ⟨h1, by linarith, h3⟩]
      · rintro ⟨h1, h2, h3⟩
        exact (le_total (x 2) (α K)).imp (fun c => ⟨h1, h2, c⟩) fun c => ⟨h1, c, h3⟩
    refine ⟨?_, ?_⟩
    · have := (l1.congr el).union (u1.congr eu) (by
        rintro y ⟨hy, hy'⟩
        refine ⟨y, ⟨hy, hy'⟩, ?_⟩
        rw [mlft_succ_low hz hy.2.2]
        exact mlft_fix fun k hk => Or.inr
          ((hz k K hk (Nat.lt_succ_self K)).trans hy'.2.1))
      rw [u] at this
      have c : 1 + (K : ℝ) * D + D = 1 + ((K + 1 : ℕ) : ℝ) * D := by push_cast; ring
      rwa [c] at this
    · have := (l2.congr el.symm).union (u2.congr eu.symm)
        (isCompact_wall cC _ _).isClosed (isCompact_wall cC _ _).isClosed
      rw [u] at this
      have c : 1 + (K : ℝ) * n + n = 1 + ((K + 1 : ℕ) : ℝ) * n := by push_cast; ring
      rwa [c] at this

end DetCofPos.Alexander
