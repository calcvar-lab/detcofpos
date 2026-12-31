import DetCofPos.Alexander.Straighten

/-!
# The map of Step 3, below and above the stack of windows

The map of `straighten` is extended to a higher slab, as in Step 3 of Section 4 of [Alex]: it is the
identity below the first window, and above the last window it is the vertical extension of its
value at the top. The boxes of the first and of the last window are then in the interior of the
domain, as Step 4 needs.

* `IsTower.straighten_ext`: the extended map, with the properties of `straighten`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {S : Set (Sp 3)} {T T' : ℕ → SimplicialComplex ℝ (Sp 3)} {N R₀ δ r : ℝ} {c : Sp 2}
  {v : ℕ → Sp 3} {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {n : ℕ}

/-- **The map of Step 3 on a higher slab.** It is the identity below the first window, and vertical
above the last one. -/
theorem IsTower.straighten_ext (h : IsTower S T T' N R₀ δ c r v q r' a b n) {lo hi : ℝ}
    (hlo : lo ≤ a 0) (hhi : b n ≤ hi) : ∃ H : Sp 3 → Sp 3,
    IsDist (1 + 2 * ((n + 1) * (winConst N R₀ δ + bandC' N R₀ δ))) H
      (wall (closedBall c r) lo hi) (wall (closedBall c r) lo hi) ∧
    (∀ x ∈ wall (closedBall c r) lo hi, H x 2 = x 2) ∧
    (∀ x ∈ wall (closedBall c r) lo (a 0), H x = x) ∧
    (∀ i ≤ n, IsWinMap (T i) c r (v i) (q i) (r' i) (a i) (b i) H ∧
      IsDist (winConst N R₀ δ) H (wall (closedBall c r) (a i) (b i))
        (wall (closedBall c r) (a i) (b i))) ∧
    (∀ i < n, IsBand (closedBall c r)
      (H '' (S ∩ wall (closedBall c r) (b i) (a (i + 1)))) (b i) (a (i + 1))
      ((a (i + 1) - b i) / 4) (bandC' N R₀ δ)) ∧
    (∃ u : Sp 2 → Sp 2, ∀ x ∈ wall (closedBall c r) (b n) hi, H x = vext u x) ∧
    ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → RatTower Q k T T' c r v q r' a b n →
      IsRatPW Q (towW k) ((n + 1) * towN N + N * 15625 + 1) H (wall (closedBall c r) lo hi) := by
  obtain ⟨H, H1, H2, H3, H4, H5, H6⟩ := straighten h
  have ab : a 0 ≤ b n := (h.bottom_le n le_rfl).trans (h.win n le_rfl).lt.le
  have mem : ∀ {p α β z}, p ∈ closedBall c r → z ∈ Icc α β →
      emb (pt p z) ∈ wall (closedBall c r) α β := fun hp hz => ⟨by rw [hor_emb]; exact hp, hz⟩
  -- the identity below
  have cells : IsCells 1 (wall (closedBall c r) lo (a 0)) :=
    ⟨Unit, inferInstance, fun _ => _, by simp, iUnion_const _, fun _ =>
      ⟨isCompact_wall (isCompact_closedBall _ _) _ _, convex_wall (convex_closedBall _ _) _ _⟩⟩
  obtain ⟨φ, p1, p2, p3, p4⟩ := stack_two (cells.id le_rfl) H1 (fun _ _ => rfl) H2 hlo ab
    fun p hp => (H3 _ (mem hp ⟨le_rfl, ab⟩) rfl).symm
  -- the vertical extension above
  have hu := (H1.slice H2 ⟨ab, le_rfl⟩).prod (b n) hi
  obtain ⟨ψ, s1, s2, s3, s4⟩ := stack_two p1 hu p2 (fun _ _ => rfl) (hlo.trans ab) hhi
    fun p hp => by
      rw [p4 (mem hp ⟨ab, le_rfl⟩)]
      have e : vext (sliceMap H (b n)) (emb (pt p (b n))) =
          emb (pt (sliceMap H (b n) p) (b n)) := by
        unfold vext; rw [hor_emb]; rfl
      rw [e]
      exact sp3_ext (hor_emb (pt (sliceMap H (b n) p) (b n))).symm (H2 _ (mem hp ⟨ab, le_rfl⟩))
  have eH : EqOn ψ H (wall (closedBall c r) (a 0) (b n)) := fun x hx =>
    (s3 ⟨hx.1, hlo.trans hx.2.1, hx.2.2⟩).trans (p4 hx)
  refine ⟨ψ, s1.mono (le_of_eq (by ring)), s2, fun x hx => ?_, fun i hi => ?_, fun i hi => ?_,
    ⟨sliceMap H (b n), fun x hx => s4 hx⟩, fun Q k hQ rt => ?_⟩
  · exact (s3 ⟨hx.1, hx.2.1, hx.2.2.trans ab⟩).trans (p3 hx)
  · have sub : wall (closedBall c r) (a i) (b i) ⊆ wall (closedBall c r) (a 0) (b n) :=
      fun x hx => ⟨hx.1, (h.bottom_le i hi).trans hx.2.1, hx.2.2.trans (h.le_top n le_rfl i hi)⟩
    exact ⟨(H4 i hi).1.congr (h.win i hi) (eH.mono sub), (H4 i hi).2.congr (eH.mono sub).symm⟩
  · have sub : S ∩ wall (closedBall c r) (b i) (a (i + 1)) ⊆
        wall (closedBall c r) (a 0) (b n) := fun x hx => by
      have h1 := h.bottom_le i (by omega)
      have h2 := (h.win i (by omega)).lt
      have h3 := (h.win (i + 1) (by omega)).lt
      have h4 := h.le_top n le_rfl (i + 1) (by omega)
      exact ⟨hx.2.1, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    rw [(eH.mono sub).image_eq]; exact H5 i hi
  · obtain ⟨hw, hgl⟩ := H6 Q k hQ rt
    have hW := winW_le_towW k
    have clw := fun α β => (isCompact_wall (isCompact_closedBall c r) α β).isClosed
    have r1 : IsRatPW Q (towW k) 1 ψ (wall (closedBall c r) lo (a 0)) :=
      ((isRatPW_id hQ _).congr fun x hx =>
        (s3 ⟨hx.1, hx.2.1, hx.2.2.trans ab⟩).trans (p3 hx)).mono hQ (by omega) le_rfl subset_rfl
    have r2 : IsRatPW Q (towW k) ((n + 1) * towN N) ψ (wall (closedBall c r) (a 0) (b n)) :=
      hgl.congr eH
    have r3 : IsRatPW Q (towW k) (N * 15625) ψ (wall (closedBall c r) (b n) hi) :=
      (((hw n le_rfl).vslice (rt.wb n le_rfl) (A' := wall (closedBall c r) (b n) hi)
        (fun x hx => ⟨by rw [hor_lev]; exact hx.1, (h.win n le_rfl).lt.le, le_rfl⟩) hQ).congr
        fun x hx => s4 hx).mono hQ hW le_rfl subset_rfl
    refine (((r2.union r3 (clw _ _) (clw _ _)).union r1 ((clw _ _).union (clw _ _))
      (clw _ _)).mono hQ le_rfl le_rfl fun x hx => ?_)
    rcases le_total (x 2) (a 0) with k1 | k1
    · exact Or.inr ⟨hx.1, hx.2.1, k1⟩
    · rcases le_total (x 2) (b n) with k2 | k2
      · exact Or.inl (Or.inl ⟨hx.1, k1, k2⟩)
      · exact Or.inl (Or.inr ⟨hx.1, k2, hx.2.2⟩)

end DetCofPos.Alexander
