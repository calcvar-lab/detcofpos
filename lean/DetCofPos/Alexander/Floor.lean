import DetCofPos.Alexander.Section
import DetCofPos.Alexander.VertexCut

/-!
# The surface after the removal of a vertex

The assumptions `IsFloor` of Step 5 are proved for the surface given by Step 4 in Section 4 of
[Alex]. Let `S` bound the ball `V`. The surface is `(S \ box) ∪ (V ∩ boundary of the box)`, for a
box `D × [lo, hi]`. In the window, `S` is vertical outside the box.

* `IsSides.section`: the section of `V` at the height `s` satisfies `IsSection`, if `S` is vertical
  between two heights `a < b` with `s ∈ [a, b]`.
* `removed S V D lo hi`: the new surface. `removed_eq`: it is the surface of `remove_vertices`.
* `exists_floor_top`, `exists_floor_bot`: the floors at the heights `hi` and `lo`.

Two assumptions remain. At the boundary of `D`, one arm of the curve enters `D` and the other one
leaves it (`cross`), and `S` is vertical near the box. The first one is a
general position assumption on `D`. They are deduced from Step 3 in `WindowFloor`, for a
sphere in general position.
-/

open Set Metric Filter Topology Geometry

namespace DetCofPos.Alexander

variable {S V : Set (Sp 3)} {Γ D : Set (Sp 2)} {a b s lo hi α β : ℝ}

/-- The section at the height `s`. -/
def sect (V : Set (Sp 3)) (s : ℝ) : Set (Sp 2) := lifted s ⁻¹' V

/-- A vertical segment that is in `S`, or that does not meet `S`, does not cross `S`. -/
theorem IsSides.vertical (h : IsSides S V) {p : Sp 2}
    (hv : ∀ z ∈ Icc a b, lifted z p ∈ S ↔ p ∈ Γ) {z z' : ℝ} (hz : z ∈ Icc a b)
    (hz' : z' ∈ Icc a b) (hV : lifted z p ∈ V) : lifted z' p ∈ V := by
  by_cases hp : p ∈ Γ
  · exact h.sub ((hv z' hz').2 hp)
  have hc : IsPreconnected ((fun t => lifted t p) '' Icc a b) :=
    isPreconnected_Icc.image _
      (continuous_embpt.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine h.inn hc (disjoint_left.2 ?_) (mem_image_of_mem _ hz) hV (mem_image_of_mem _ hz')
  rintro _ ⟨t, ht, rfl⟩ k
  exact hp ((hv t ht).1 k)

/-- **The section of a ball whose boundary is vertical.** -/
theorem IsSides.section {T S : SimplicialComplex ℝ (Sp 3)} (hT : T.faces.Finite)
    (σ : IsSphCx T S) (h : IsSides S.space V) (hab : a < b)
    (hv : ∀ x : Sp 3, a ≤ x 2 → x 2 ≤ b → (x ∈ S.space ↔ hor x ∈ Γ)) (hs : s ∈ Icc a b)
    (hD : IsCompact D) (hDc : Convex ℝ D) (hDi : (interior D).Nonempty)
    (cross : ∀ p ∈ Γ, p ∈ frontier D → ∃ d d' : Sp 2, TwoArm Γ p d d' ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, p + r • d ∈ interior D) ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, p + r • d' ∉ D) :
    IsSection (sect V s) Γ D := by
  have cS := (isCompact_space (hT.subset σ.sub)).isClosed
  have cV := h.compact.isClosed
  have hv' : ∀ p, ∀ z ∈ Icc a b, lifted z p ∈ S.space ↔ p ∈ Γ := fun p z hz => by
    rw [hv _ hz.1 hz.2, hor_lifted]
  obtain ⟨m, hm1, hm2⟩ := exists_between hab
  have hm : m ∈ Icc a b := ⟨hm1.le, hm2.le⟩
  have eq : ∀ p, ∀ z ∈ Icc a b, lifted z p ∈ V ↔ p ∈ sect V s := fun p z hz =>
    ⟨h.vertical (hv' p) hz hs, h.vertical (hv' p) hs hz⟩
  -- a point of `Γ` is a limit of the traces of the sets near `S`
  have lim : ∀ (A : Set (Sp 3)) (Z : Set (Sp 2)), S.space ⊆ closure A →
      (∀ x ∈ A, a < x 2 → x 2 < b → hor x ∈ Z) → Γ ⊆ closure Z := by
    intro A Z hA hZ p hp
    rw [mem_closure_iff_nhds]
    intro N hN
    have h1 : lifted m p ∈ closure A := hA ((hv' p m hm).2 hp)
    have h2 : hor ⁻¹' N ∩ {x : Sp 3 | x 2 ∈ Ioo a b} ∈ 𝓝 (lifted m p) :=
      inter_mem (hor.continuous.continuousAt.preimage_mem_nhds (by rwa [hor_lifted]))
        ((continuous_apply 2).continuousAt.preimage_mem_nhds (Ioo_mem_nhds hm1 hm2))
    obtain ⟨x, hx, hxA⟩ := mem_closure_iff_nhds.1 h1 _ h2
    exact ⟨hor x, hx.1, hZ x hxA hx.2.1 hx.2.2⟩
  have back : ∀ x : Sp 3, a < x 2 → x 2 < b → (x ∈ V ↔ hor x ∈ sect V s) := fun x h1 h2 => by
    rw [← eq _ (x 2) ⟨h1.le, h2.le⟩, lifted_hor rfl]
  refine ⟨cV.preimage continuous_lifted, ?_, fun p hp => h.sub ((hv' p s hs).2 hp), ?_, ?_, ?_,
    fun p hp => exists_twoArm hT σ hab (fun z h1 h2 => hv z h1.le h2.le) hp, hD, hDc, hDi, cross⟩
  · have : Γ = lifted s ⁻¹' S.space := by ext p; exact (hv' p s hs).symm
    rw [this]; exact cS.preimage continuous_lifted
  · have : sect V s \ Γ = lifted m ⁻¹' (interior V ∩ S.spaceᶜ) := by
      ext p
      rw [Set.mem_sdiff, ← eq p m hm, ← hv' p m hm]
      exact ⟨fun k => ⟨h.int k, k.2⟩, fun k => ⟨interior_subset k.1, k.2⟩⟩
    rw [this]
    exact (isOpen_interior.inter cS.isOpen_compl).preimage continuous_lifted
  · exact lim _ _ h.near_in fun x hx h1 h2 =>
      ⟨(back x h1 h2).1 hx.1, fun k => hx.2 ((hv x h1.le h2.le).2 k)⟩
  · exact lim _ _ h.near_out fun x hx h1 h2 k => hx ((back x h1 h2).2 k)

/-! ### The new surface -/

/-- The surface after the removal of the box `D × [lo, hi]`. -/
def removed (S V : Set (Sp 3)) (D : Set (Sp 2)) (lo hi : ℝ) : Set (Sp 3) :=
  (S \ wall D lo hi) ∪ (V ∩ {x ∈ wall D lo hi | x 2 = lo ∨ x 2 = hi ∨ hor x ∈ frontier D})

/-- **The floor at the top of the box.** -/
theorem exists_floor_top (h : IsSides S V) (hS : IsSection (sect V hi) Γ D) (h1 : lo < α)
    (h2 : α < hi) (hw : ∀ x : Sp 3, lo ≤ x 2 → x 2 ≤ hi → hor x ∉ interior D →
      (x ∈ S ↔ hor x ∈ Γ))
    (hv : ∀ x : Sp 3, hi ≤ x 2 → x 2 ≤ β → (x ∈ S ↔ hor x ∈ Γ)) :
    ∃ (r : ℕ) (Q : ℕ → Set (Sp 2)), ∀ t : ℕ → ℝ, (∀ i < r, hi ≤ t i) →
      (∀ i < r, t i - hi ≤ hi - α) → (∀ i < r, 2 * (t i - hi) ≤ β - hi) →
      (∀ i < r, ∀ j < r, i < j → t i < t j) →
      IsFloor (cut (sect V hi) Γ D) Γ r Q (removed S V D lo hi) α hi β t := by
  obtain ⟨r, Q, sp, -, sub, cov⟩ := hS.exists_split
  refine ⟨r, Q, fun t t1 t2 t3 t4 => ⟨sp, fun x x1 x2 => ?_, h2, t1, t2, t3, t4⟩⟩
  have hDc := hS.compact.isClosed
  have hV : ∀ x : Sp 3, lo ≤ x 2 → x 2 ≤ hi → hor x ∉ interior D →
      (x ∈ V ↔ hor x ∈ sect V hi) := fun x k1 k2 k3 => by
    have hv' : ∀ z ∈ Icc lo hi, lifted z (hor x) ∈ S ↔ hor x ∈ Γ := fun z hz => by
      rw [hw _ hz.1 hz.2 (by rwa [hor_lifted]), hor_lifted]
    have hh : hi ∈ Icc lo hi := ⟨(h1.trans h2).le, le_rfl⟩
    conv_lhs => rw [← lifted_hor (x := x) rfl]
    exact ⟨h.vertical hv' ⟨k1, k2⟩ hh, h.vertical hv' hh ⟨k1, k2⟩⟩
  have hVs : ∀ x : Sp 3, x 2 = hi → (x ∈ V ↔ hor x ∈ sect V hi) := fun x k => by
    change _ ↔ lifted hi (hor x) ∈ V; rw [lifted_hor k]
  constructor
  · rintro (⟨k1, k2⟩ | ⟨k1, ⟨k2, k3, k4⟩, k5⟩)
    · rcases le_total (x 2) hi with k | k
      · have k3 : hor x ∉ D := fun k3 => k2 ⟨k3, by linarith, k⟩
        exact Or.inl ⟨Or.inl ⟨(hw x (by linarith) k fun k' => k3 (interior_subset k')).1 k1, k3⟩, k⟩
      · exact Or.inr (Or.inr ⟨(hv x k x2).1 k1, k⟩)
    · rcases k5 with k5 | k5 | k5
      · linarith
      · rcases cov (hor x) ⟨(hVs x k5).1 k1, k2⟩ with ⟨i, hi', k⟩ | ⟨k, -⟩
        · exact Or.inr (Or.inl ⟨i, hi', k, k5⟩)
        · exact Or.inr (Or.inr ⟨k, k5.ge⟩)
      · exact Or.inl ⟨Or.inr ⟨(hV x k3 k4 k5.2).1 k1, k5⟩, k4⟩
  · rintro (⟨k | k, k'⟩ | ⟨i, hi', k, k'⟩ | ⟨k, k'⟩)
    · exact Or.inl ⟨(hw x (by linarith) k' fun k3 => k.2 (interior_subset k3)).2 k.1,
        fun k3 => k.2 k3.1⟩
    · exact Or.inr ⟨(hV x (by linarith) k' k.2.2).2 k.1,
        ⟨hDc.frontier_subset k.2, by linarith, k'⟩, Or.inr (Or.inr k.2)⟩
    · obtain ⟨k1, k2⟩ := sub i hi' k
      exact Or.inr ⟨(hVs x k').2 k1, ⟨k2, by linarith, k'.le⟩, Or.inr (Or.inl k')⟩
    · have k1 := (hv x k' x2).2 k
      by_cases k2 : x ∈ wall D lo hi
      · exact Or.inr ⟨h.sub k1, k2, Or.inr (Or.inl (le_antisymm k2.2.2 k'))⟩
      · exact Or.inl ⟨k1, k2⟩

/-- **The floor at the bottom of the box.** -/
theorem exists_floor_bot (h : IsSides S V) (hS : IsSection (sect V lo) Γ D) (h1 : α < lo)
    (h2 : β < hi) (h3 : lo < hi) (hw : ∀ x : Sp 3, lo ≤ x 2 → x 2 ≤ hi → hor x ∉ interior D →
      (x ∈ S ↔ hor x ∈ Γ))
    (hv : ∀ x : Sp 3, α ≤ x 2 → x 2 ≤ lo → (x ∈ S ↔ hor x ∈ Γ)) :
    ∃ (r : ℕ) (Q : ℕ → Set (Sp 2)), ∀ t : ℕ → ℝ, (∀ i < r, lo ≤ t i) →
      (∀ i < r, t i - lo ≤ lo - α) → (∀ i < r, 2 * (t i - lo) ≤ β - lo) →
      (∀ i < r, ∀ j < r, i < j → t i < t j) →
      IsFloor Γ (cut (sect V lo) Γ D) r Q (removed S V D lo hi) α lo β t := by
  obtain ⟨r, Q, -, sp, sub, cov⟩ := hS.exists_split
  refine ⟨r, Q, fun t t1 t2 t3 t4 => ⟨sp, fun x x1 x2 => ?_, h1, t1, t2, t3, t4⟩⟩
  have hDc := hS.compact.isClosed
  have hV : ∀ x : Sp 3, lo ≤ x 2 → x 2 ≤ hi → hor x ∉ interior D →
      (x ∈ V ↔ hor x ∈ sect V lo) := fun x k1 k2 k3 => by
    have hv' : ∀ z ∈ Icc lo hi, lifted z (hor x) ∈ S ↔ hor x ∈ Γ := fun z hz => by
      rw [hw _ hz.1 hz.2 (by rwa [hor_lifted]), hor_lifted]
    have hh : lo ∈ Icc lo hi := ⟨le_rfl, h3.le⟩
    conv_lhs => rw [← lifted_hor (x := x) rfl]
    exact ⟨h.vertical hv' ⟨k1, k2⟩ hh, h.vertical hv' hh ⟨k1, k2⟩⟩
  have hVs : ∀ x : Sp 3, x 2 = lo → (x ∈ V ↔ hor x ∈ sect V lo) := fun x k => by
    change _ ↔ lifted lo (hor x) ∈ V; rw [lifted_hor k]
  constructor
  · rintro (⟨k1, k2⟩ | ⟨k1, ⟨k2, k3, k4⟩, k5⟩)
    · rcases le_total (x 2) lo with k | k
      · exact Or.inl ⟨(hv x x1 k).1 k1, k⟩
      · have k3 : hor x ∉ D := fun k3 => k2 ⟨k3, k, by linarith⟩
        exact Or.inr (Or.inr ⟨Or.inl ⟨(hw x k (by linarith) fun k' => k3 (interior_subset k')).1 k1,
          k3⟩, k⟩)
    · rcases k5 with k5 | k5 | k5
      · rcases cov (hor x) ⟨(hVs x k5).1 k1, k2⟩ with ⟨i, hi', k⟩ | ⟨k, -⟩
        · exact Or.inr (Or.inl ⟨i, hi', k, k5⟩)
        · exact Or.inl ⟨k, k5.le⟩
      · linarith
      · exact Or.inr (Or.inr ⟨Or.inr ⟨(hV x k3 k4 k5.2).1 k1, k5⟩, k3⟩)
  · rintro (⟨k, k'⟩ | ⟨i, hi', k, k'⟩ | ⟨k | k, k'⟩)
    · have k1 := (hv x x1 k').2 k
      by_cases k2 : x ∈ wall D lo hi
      · exact Or.inr ⟨h.sub k1, k2, Or.inl (le_antisymm k' k2.2.1)⟩
      · exact Or.inl ⟨k1, k2⟩
    · obtain ⟨k1, k2⟩ := sub i hi' k
      exact Or.inr ⟨(hVs x k').2 k1, ⟨k2, k'.ge, by linarith⟩, Or.inl k'⟩
    · exact Or.inl ⟨(hw x k' (by linarith) fun k3 => k.2 (interior_subset k3)).2 k.1,
        fun k3 => k.2 k3.1⟩
    · exact Or.inr ⟨(hV x k' (by linarith) k.2.2).2 k.1,
        ⟨hDc.frontier_subset k.2, k', by linarith⟩, Or.inr (Or.inr k.2)⟩

/-- Near the box, `removed` is the surface of `remove_vertices`. -/
theorem removed_eq {o ρ : Sp 3} {r : ℝ} (hr : 0 < r) (h0 : ρ 0 = r) (h1 : ρ 1 = r) :
    removed S V (closedBall (hor o) r) (o 2 - ρ 2) (o 2 + ρ 2) =
      (S \ box o ρ Finset.univ) ∪ (V ∩ boxBd o ρ) := by
  have hD : ∀ x : Sp 3, hor x ∈ closedBall (hor o) r ↔ |x 0 - o 0| ≤ r ∧ |x 1 - o 1| ≤ r := by
    intro x
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr.le, Fin.forall_fin_two]; rfl
  have hB : ∀ x : Sp 3, hor x ∈ ball (hor o) r ↔ |x 0 - o 0| < r ∧ |x 1 - o 1| < r := by
    intro x
    rw [mem_ball_iff_norm, pi_norm_lt_iff hr, Fin.forall_fin_two]; rfl
  have hb : box o ρ Finset.univ = wall (closedBall (hor o) r) (o 2 - ρ 2) (o 2 + ρ 2) := by
    ext x
    have : x ∈ box o ρ Finset.univ ↔ ∀ k, |x k - o k| ≤ ρ k :=
      ⟨fun h k => h.1 k (Finset.mem_univ k), fun h => ⟨fun k _ => h k,
        fun k hk => absurd (Finset.mem_univ k) hk⟩⟩
    rw [this, Fin.forall_fin_succ, Fin.forall_fin_two]
    change (|x 0 - o 0| ≤ ρ 0 ∧ |x 1 - o 1| ≤ ρ 1 ∧ |x 2 - o 2| ≤ ρ 2) ↔
      (hor x ∈ _ ∧ _ ≤ x 2 ∧ x 2 ≤ _)
    rw [hD, h0, h1, and_assoc, abs_le (a := x 2 - o 2)]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor <;> rintro ⟨k, k'⟩ <;> constructor <;> linarith
  have st : sg true = 1 := by simp [sg]
  have sf : sg false = -1 := by simp [sg]
  have hbd : boxBd o ρ = {x ∈ wall (closedBall (hor o) r) (o 2 - ρ 2) (o 2 + ρ 2) |
      x 2 = o 2 - ρ 2 ∨ x 2 = o 2 + ρ 2 ∨ hor x ∈ frontier (closedBall (hor o) r)} := by
    ext x
    have fr : x ∈ wall (closedBall (hor o) r) (o 2 - ρ 2) (o 2 + ρ 2) →
        (hor x ∈ frontier (closedBall (hor o) r) ↔
          |x 0 - o 0| = r ∨ |x 1 - o 1| = r) := fun hx => by
      obtain ⟨k0, k1⟩ := (hD x).1 hx.1
      rw [isClosed_closedBall.frontier_eq, interior_closedBall _ hr.ne', Set.mem_sdiff,
        and_iff_right hx.1, hB, not_and_or, not_lt, not_lt]
      exact or_congr ⟨fun k => le_antisymm k0 k, fun k => k.ge⟩
        ⟨fun k => le_antisymm k1 k, fun k => k.ge⟩
    have ab : ∀ {u w ρ : ℝ}, 0 < ρ → (|u - w| = ρ ↔ u = w + ρ ∨ u = w - ρ) := fun hρ => by
      rw [abs_eq hρ.le]
      constructor <;> rintro (k | k)
      exacts [Or.inl (by linarith), Or.inr (by linarith), Or.inl (by linarith),
        Or.inr (by linarith)]
    constructor
    · rintro ⟨k, ε, hx, e⟩
      rw [hb] at hx
      refine ⟨hx, ?_⟩
      have e' : x k = o k + ρ k ∨ x k = o k - ρ k := by
        cases ε
        · exact Or.inr (by rw [e, sf]; ring)
        · exact Or.inl (by rw [e, st, one_mul])
      fin_cases k
      · exact Or.inr (Or.inr ((fr hx).2 (Or.inl ((ab hr).2 (h0 ▸ e')))))
      · exact Or.inr (Or.inr ((fr hx).2 (Or.inr ((ab hr).2 (h1 ▸ e')))))
      · exact e'.elim (fun k => Or.inr (Or.inl k)) Or.inl
    · rintro ⟨hx, k⟩
      have mk : ∀ k : Fin 3, (x k = o k + ρ k ∨ x k = o k - ρ k) → x ∈ boxBd o ρ := by
        intro k e
        rcases e with e | e
        · exact ⟨k, true, hb ▸ hx, by rw [e, st, one_mul]⟩
        · exact ⟨k, false, hb ▸ hx, by rw [e, sf]; ring⟩
      rcases k with k | k | k
      · exact mk 2 (Or.inr k)
      · exact mk 2 (Or.inl k)
      · rcases (fr hx).1 k with k | k
        · exact mk 0 (h0.symm ▸ (ab hr).1 k)
        · exact mk 1 (h1.symm ▸ (ab hr).1 k)
  rw [hb, hbd]; rfl

end DetCofPos.Alexander
