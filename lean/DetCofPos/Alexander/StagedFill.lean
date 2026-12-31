import DetCofPos.Alexander.Staged
import DetCofPos.Alexander.Move

/-!
# Staged spheres are filled

Proposition 3.2 of [Alex].

* `Staging.AdaptedEvents`: the discs `D(γ) × {s i}` at the height of an event are subcomplexes of
  `T`. This is the only condition for step 2. It replaces the condition of the note on the balls of
  step 2.
* `Staging.IsStaged.slab_iff`: the surface after the cuts, between two consecutive levels.
* `Staging.IsStaged.event_final`, `Staging.IsStaged.move_final`: the final spheres are filled. The
  bound depends on the number of cylinders with a lid of the sphere.
* `staged_fill`: **Proposition 3.2 of [Alex]**. The distortion is at most `exp (160001800 * N ^ 3)`,
  where `N` is at least the number of simplices of `T`.

The note bounds each final sphere by `exp (C * m ^ 2)`. Here this bound is multiplied by the number
of cylinders with a lid of the sphere in the exponent. The sum of these numbers is at most `2 * m`,
so the total bound is still cubic.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T R : SimplicialComplex ℝ (Sp 3)} {N R₀ : ℝ}

namespace Staging

variable {σ : Staging} {C : Set (Sp 2)} {X : Set (Sp 3)}

/-- The discs `D(γ) × {s}` at the height `s` of an event are subcomplexes of `T`, in the interior of
`T.space`. -/
def AdaptedEvents (σ : Staging) (T : SimplicialComplex ℝ (Sp 3)) (S : Set (Sp 3)) : Prop :=
  ∀ i < σ.n, ∀ s Q, IsEventAt (σ.curves i) (σ.curves (i + 1)) S (σ.z i + σ.η)
    (σ.z (i + 1) - σ.η) s Q → ∀ P, P ∈ σ.discs i ∨ P ∈ σ.discs (i + 1) →
      HasDisc T P s ∧ flat P s ⊆ interior T.space

/-- The surface after the cuts. -/
def cutSurface (σ : Staging) (S : Set (Sp 3)) : Set (Sp 3) :=
  (S \ ⋃ p ∈ σ.idx, (σ.band p).gap) ∪ ⋃ p ∈ σ.idx, (σ.band p).lids

theorem mem_cutSurface {x : Sp 3} : x ∈ σ.cutSurface X ↔
    (x ∈ X ∧ ∀ p ∈ σ.idx, x ∉ (σ.band p).gap) ∨ ∃ p ∈ σ.idx, x ∈ (σ.band p).lids := by
  simp only [cutSurface, mem_union, mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]

/-- The heights of the lids: above the level `i` (`false`) and below it (`true`). -/
noncomputable def lidh (σ : Staging) (b : Bool) (i : ℕ) (P : Set (Sp 2)) : ℝ :=
  if b then σ.z i - σ.width i P else σ.z i + σ.width i P

theorem width_half (hη : 0 < σ.η) (i : ℕ) (P : Set (Sp 2)) : 2 * σ.width i P ≤ σ.η := by
  unfold width
  have : (0 : ℝ) ≤ σ.depth i P := Nat.cast_nonneg _
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

/-- **The surface after the cuts between two consecutive levels.** -/
theorem IsStaged.slab_iff (h : σ.IsStaged N C X) {i : ℕ} (hi : i < σ.n) {x : Sp 3}
    (h1 : σ.z i < x 2) (h2 : x 2 < σ.z (i + 1)) : x ∈ σ.cutSurface X ↔
      (∃ P ∈ σ.discs i, hor x ∈ frontier P ∧ σ.lidh false i P ≤ x 2 ∧ x 2 ≤ σ.z i + σ.η) ∨
      (∃ P ∈ σ.discs i, x ∈ flat P (σ.lidh false i P)) ∨
      (x ∈ X ∧ σ.z i + σ.η ≤ x 2 ∧ x 2 ≤ σ.z (i + 1) - σ.η) ∨
      (∃ P ∈ σ.discs (i + 1), hor x ∈ frontier P ∧ σ.z (i + 1) - σ.η ≤ x 2 ∧
        x 2 ≤ σ.lidh true (i + 1) P) ∨
      ∃ P ∈ σ.discs (i + 1), x ∈ flat P (σ.lidh true (i + 1) P) := by
  have hη := h.eta_pos
  have lf : ∀ i P, σ.lidh false i P = σ.z i + σ.width i P := fun i P => rfl
  have lt : ∀ i P, σ.lidh true i P = σ.z i - σ.width i P := fun i P => rfl
  simp only [lf, lt]
  -- the levels near the height of `x`
  have two : ∀ j ≤ σ.n, σ.z j - σ.η < x 2 → x 2 < σ.z j + σ.η → j = i ∨ j = i + 1 := by
    intro j hj a b
    by_contra! k
    rcases lt_or_ge j i with k' | k'
    · have := h.far k' hi.le; linarith
    · have := h.far (by omega : i + 1 < j) hj; linarith
  rw [mem_cutSurface]
  constructor
  · rintro (⟨hx, hg⟩ | ⟨⟨j, P⟩, hp, hx⟩)
    · rcases le_total (x 2) (σ.z i + σ.η) with k | k
      · obtain ⟨P, hP, hxP⟩ := (h.level i hi.le x (by linarith) k).1 hx
        have w := width_pos hη i P
        refine Or.inl ⟨P, hP, hxP, ?_, k⟩
        by_contra k'
        refine hg ⟨i, P⟩ (mem_idx.2 ⟨hi.le, hP⟩) ⟨hxP, ?_, not_le.1 k'⟩
        change σ.z i - σ.width i P < x 2; linarith
      rcases le_total (σ.z (i + 1) - σ.η) (x 2) with k' | k'
      · obtain ⟨P, hP, hxP⟩ := (h.level (i + 1) hi x k' (by linarith)).1 hx
        have w := width_pos hη (i + 1) P
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨P, hP, hxP, k', ?_⟩)))
        by_contra k''
        refine hg ⟨i + 1, P⟩ (mem_idx.2 ⟨hi, hP⟩) ⟨hxP, not_le.1 k'', ?_⟩
        change x 2 < σ.z (i + 1) + σ.width (i + 1) P; linarith
      · exact Or.inr (Or.inr (Or.inl ⟨hx, k, k'⟩))
    · obtain ⟨hp1, hp2⟩ := mem_idx.1 hp
      obtain ⟨a1, a2⟩ := lids_height hη hx
      obtain ⟨b1, b2⟩ := h.near ⟨j, P⟩ a1 a2
      have w := width_pos hη j P
      have hx1 : hor x ∈ P := hx.1
      have hx2 : x 2 = σ.z j - σ.width j P ∨ x 2 = σ.z j + σ.width j P := hx.2
      rcases two j hp1 b1 b2 with rfl | rfl
      · exact Or.inr (Or.inl ⟨P, hp2, hx1, hx2.resolve_left fun k => by linarith⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨P, hp2, hx1, hx2.resolve_right fun k => by
          linarith⟩)))
  · have noGap : ∀ j ≤ σ.n, ∀ P ∈ σ.discs j, hor x ∈ frontier P →
        σ.z j - σ.η ≤ x 2 → x 2 ≤ σ.z j + σ.η → σ.width j P ≤ |x 2 - σ.z j| →
          ∀ p ∈ σ.idx, x ∉ (σ.band p).gap := by
      rintro j hj P hP hxP a1 a2 a3 ⟨j', P'⟩ hp ⟨hg1, hg2, hg3⟩
      obtain ⟨hp1, hp2⟩ := mem_idx.1 hp
      obtain ⟨b1, b2⟩ := h.near ⟨j', P'⟩ hg2.le hg3.le
      obtain rfl := h.level_unique hj hp1 a1 a2 b1.le b2.le
      have e : P' = P := by
        by_contra k
        exact disjoint_left.1 (h.disj j hj P' hp2 P hP k) hg1 hxP
      subst e
      have hg2 : σ.z j - σ.width j P' < x 2 := hg2
      have hg3 : x 2 < σ.z j + σ.width j P' := hg3
      exact absurd (abs_lt.2 ⟨by linarith, by linarith⟩) (not_lt.2 a3)
    rintro (⟨P, hP, hxP, a, b⟩ | ⟨P, hP, hxP, a⟩ | ⟨hx, a, b⟩ | ⟨P, hP, hxP, a, b⟩ |
      ⟨P, hP, hxP, a⟩)
    · have w := width_pos hη i P
      refine Or.inl ⟨(h.level i hi.le x (by linarith) b).2 ⟨P, hP, hxP⟩,
        noGap i hi.le P hP hxP (by linarith) b ?_⟩
      rw [abs_of_pos (by linarith)]; linarith
    · exact Or.inr ⟨⟨i, P⟩, mem_idx.2 ⟨hi.le, hP⟩, hxP, Or.inr a⟩
    · refine Or.inl ⟨hx, ?_⟩
      rintro ⟨j, P⟩ hp ⟨-, hg2, hg3⟩
      obtain ⟨hp1, -⟩ := mem_idx.1 hp
      obtain ⟨b1, b2⟩ := h.near ⟨j, P⟩ hg2.le hg3.le
      have b1 : σ.z j - σ.η < x 2 := b1
      have b2 : x 2 < σ.z j + σ.η := b2
      rcases two j hp1 b1 b2 with rfl | rfl <;> linarith
    · have w := width_pos hη (i + 1) P
      refine Or.inl ⟨(h.level (i + 1) hi x a (by linarith)).2 ⟨P, hP, hxP⟩,
        noGap (i + 1) hi P hP hxP a (by linarith) ?_⟩
      rw [abs_of_neg (by linarith)]; linarith
    · exact Or.inr ⟨⟨i + 1, P⟩, mem_idx.2 ⟨hi, hP⟩, hxP, Or.inl a⟩

theorem isClosed_curves (i : ℕ) : IsClosed (σ.curves i) := by
  have e : σ.curves i = ⋃ P ∈ σ.discs i, frontier P := by
    ext x; simp only [curves, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [e]; exact isClosed_biUnion_finset fun _ _ => isClosed_frontier

/-- The lid with index `c`: a curve and a side of its level. -/
noncomputable def lid (σ : Staging) (c : Bool × ((_ : ℕ) × Set (Sp 2))) : Set (Sp 3) :=
  flat c.2.2 (σ.lidh c.1 c.2.1 c.2.2)

/-- **The final spheres of an event are filled.** -/
theorem IsStaged.event_final (h : σ.IsStaged N C X) (g : Good T N R₀) (ha : σ.Adapted T) {i : ℕ}
    (hi : i < σ.n) {s : ℝ} {Q : Set (Sp 2)}
    (he : IsEventAt (σ.curves i) (σ.curves (i + 1)) X (σ.z i + σ.η) (σ.z (i + 1) - σ.η) s Q)
    (hb : ∀ P, P ∈ σ.discs i ∨ P ∈ σ.discs (i + 1) → HasDisc T P s ∧ flat P s ⊆ interior T.space)
    (τ : IsSphCx T R) (hRi : R.space ⊆ interior T.space) (hRX : R.space ⊆ σ.cutSurface X)
    (hsl : ∀ x ∈ R.space, σ.z i < x 2 ∧ x 2 < σ.z (i + 1))
    (hcomp : ∀ A : Set (Sp 3), IsPreconnected A → A ⊆ σ.cutSurface X → (∃ x ∈ A, x ∈ R.space) →
      A ⊆ R.space) :
    ∃ W : Finset (Bool × ((_ : ℕ) × Set (Sp 2))), W.Nonempty ∧
      (∀ c ∈ W, c.2 ∈ σ.idx ∧ σ.lid c ⊆ R.space) ∧
      Filled (Dbl ℝ) (bdConst N) (cutConst N ^ W.card) (Alexander.inside R.space) R.space := by
  classical
  obtain ⟨⟨hs1, hs2⟩, hQ, hX, hQd, hΓ⟩ := he
  have hη := h.eta_pos
  set F : Bool → Finset (Set (Sp 2)) := fun b => if b then σ.discs (i + 1) else σ.discs i with hF
  set t : Bool → Set (Sp 2) → ℝ := fun b => if b then σ.lidh true (i + 1) else σ.lidh false i
    with ht
  have t0 : ∀ P, t false P = σ.z i + σ.width i P := fun P => rfl
  have t1 : ∀ P, t true P = σ.z (i + 1) - σ.width (i + 1) P := fun P => rfl
  have w0 : ∀ P, 0 < σ.width i P ∧ σ.width i P < σ.η := fun P => ⟨width_pos hη i P, width_lt hη i P⟩
  have w1 : ∀ P, 0 < σ.width (i + 1) P ∧ σ.width (i + 1) P < σ.η := fun P =>
    ⟨width_pos hη (i + 1) P, width_lt hη (i + 1) P⟩
  have ht0 : ∀ P, t false P < s := fun P => by rw [t0]; linarith [w0 P]
  have ht1 : ∀ P, s < t true P := fun P => by rw [t1]; linarith [w1 P]
  -- the surface is made of the cylinders with a lid and of `Q × {s}`
  have mid : ∀ x : Sp 3, (x ∈ X ∧ σ.z i + σ.η ≤ x 2 ∧ x 2 ≤ σ.z (i + 1) - σ.η) ↔
      (hor x ∈ σ.curves i ∧ σ.z i + σ.η ≤ x 2 ∧ x 2 ≤ s) ∨ (hor x ∈ Q ∧ x 2 = s) ∨
        (hor x ∈ σ.curves (i + 1) ∧ s ≤ x 2 ∧ x 2 ≤ σ.z (i + 1) - σ.η) := fun x => by
    have := Set.ext_iff.1 hX x
    rw [mem_union, mem_union] at this
    exact this.trans or_assoc
  have c0 : ∀ P x, x ∈ cup s P (t false P) ↔
      (hor x ∈ frontier P ∧ t false P ≤ x 2 ∧ x 2 ≤ s) ∨ x ∈ flat P (t false P) := fun P x => by
    unfold cup
    rw [min_eq_right (ht0 P).le, max_eq_left (ht0 P).le]; rfl
  have c1 : ∀ P x, x ∈ cup s P (t true P) ↔
      (hor x ∈ frontier P ∧ s ≤ x 2 ∧ x 2 ≤ t true P) ∨ x ∈ flat P (t true P) := fun P x => by
    unfold cup
    rw [min_eq_left (ht1 P).le, max_eq_right (ht1 P).le]; rfl
  have key : ∀ x : Sp 3, σ.z i < x 2 → x 2 < σ.z (i + 1) → (x ∈ σ.cutSurface X ↔
      x ∈ flat Q s ∨ ∃ b, ∃ P ∈ F b, x ∈ cup s P (t b P)) := by
    intro x h1 h2
    rw [h.slab_iff hi h1 h2, mid x, Bool.exists_bool]
    simp only [c0, c1]
    constructor
    · rintro (⟨P, hP, a, b, c⟩ | ⟨P, hP, a⟩ | (⟨⟨P, hP, a⟩, b, c⟩ | a | ⟨⟨P, hP, a⟩, b, c⟩) |
        ⟨P, hP, a, b, c⟩ | ⟨P, hP, a⟩)
      · exact Or.inr (Or.inl ⟨P, hP, Or.inl ⟨a, b, by linarith⟩⟩)
      · exact Or.inr (Or.inl ⟨P, hP, Or.inr a⟩)
      · exact Or.inr (Or.inl ⟨P, hP, Or.inl ⟨a, by rw [t0]; linarith [w0 P], c⟩⟩)
      · exact Or.inl a
      · exact Or.inr (Or.inr ⟨P, hP, Or.inl ⟨a, b, by rw [t1]; linarith [w1 P]⟩⟩)
      · exact Or.inr (Or.inr ⟨P, hP, Or.inl ⟨a, by linarith, c⟩⟩)
      · exact Or.inr (Or.inr ⟨P, hP, Or.inr a⟩)
    · rintro (a | ⟨P, hP, ⟨a, b, c⟩ | a⟩ | ⟨P, hP, ⟨a, b, c⟩ | a⟩)
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl a))))
      · rcases le_total (x 2) (σ.z i + σ.η) with k | k
        · exact Or.inl ⟨P, hP, a, b, k⟩
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨⟨P, hP, a⟩, k, c⟩)))
      · exact Or.inr (Or.inl ⟨P, hP, a⟩)
      · rcases le_total (σ.z (i + 1) - σ.η) (x 2) with k | k
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨P, hP, a, k, c⟩)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨⟨P, hP, a⟩, b, k⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨P, hP, a⟩)))
  have heights : ∀ x : Sp 3, (x ∈ flat Q s ∨ ∃ b, ∃ P ∈ F b, x ∈ cup s P (t b P)) →
      σ.z i < x 2 ∧ x 2 < σ.z (i + 1) := by
    rintro x (a | ⟨_ | _, P, -, a⟩)
    · rw [a.2]; constructor <;> linarith
    · have k1 := w0 P
      have k2 := t0 P
      rcases (c0 P x).1 a with ⟨-, b, c⟩ | ⟨-, b⟩ <;> constructor <;> linarith
    · have k1 := w1 P
      have k2 := t1 P
      rcases (c1 P x).1 a with ⟨-, b, c⟩ | ⟨-, b⟩ <;> constructor <;> linarith
  have lev : ∀ b, ∃ j ≤ σ.n, F b = σ.discs j := by
    rintro (_ | _)
    exacts [⟨i, hi.le, rfl⟩, ⟨i + 1, hi, rfl⟩]
  have hd : ∀ b, ∀ P ∈ F b, IsPlaneDisc P := fun b P hP => by
    obtain ⟨j, hj, e⟩ := lev b
    exact h.disc j hj P (e ▸ hP)
  have disc : ∀ b, ∀ P ∈ F b, P ∈ σ.discs i ∨ P ∈ σ.discs (i + 1) := by
    rintro (_ | _) P hP
    exacts [Or.inl hP, Or.inr hP]
  have sub1 : σ.curves (i + 1) ⊆ σ.curves i ∪ frontier Q := by
    rw [hΓ]
    exact closure_minimal (union_subset (sdiff_subset.trans subset_union_left)
      (sdiff_subset.trans subset_union_right)) ((isClosed_curves i).union isClosed_frontier)
  have sub0 : σ.curves i ⊆ σ.curves (i + 1) ∪ frontier Q := fun x hx => by
    by_cases k : x ∈ frontier Q
    · exact Or.inr k
    · exact Or.inl (hΓ ▸ subset_closure (Or.inl ⟨hx, k⟩))
  obtain ⟨W, hW, hW1, fill⟩ := event_fill g (s := s) (F := F) (t := t) (Q := Q) (fun P _ => ht0 P)
    (fun P _ => ht1 P) hd (fun b => by
      obtain ⟨j, hj, e⟩ := lev b
      rw [e]; exact h.disj j hj)
    (by
      rintro (_ | _) P hP P' hP' hPP
      · have k := width_anti hη (depth_lt (hd _ P hP) hP hPP)
        rw [abs_of_neg (by linarith [ht0 P]), abs_of_neg (by linarith [ht0 P']), t0, t0]
        linarith
      · have k := width_anti hη (depth_lt (hd _ P hP) hP hPP)
        rw [abs_of_pos (by linarith [ht1 P]), abs_of_pos (by linarith [ht1 P']), t1, t1]
        linarith) hQ
    (by
      rintro (_ | _) P hP
      · exact hQd.mono_right fun x hx => Or.inl ⟨P, hP, hx⟩
      · exact hQd.mono_right fun x hx => Or.inr ⟨P, hP, hx⟩)
    (by
      rintro (_ | _) P hP x hx
      · exact (sub0 ⟨P, hP, hx⟩).symm.imp (fun k => hQ.frontier_sub k) id
      · exact (sub1 ⟨P, hP, hx⟩).symm.imp (fun k => hQ.frontier_sub k) id)
    (fun b P hP => (hb P (disc b P hP)).1)
    (by
      rintro (_ | _) P hP
      · exact (ha ⟨i, P⟩ (mem_idx.2 ⟨hi.le, hP⟩)).top
      · exact (ha ⟨i + 1, P⟩ (mem_idx.2 ⟨hi, hP⟩)).bot)
    (fun b P hP => (hb P (disc b P hP)).2) τ hRi
    (fun x hx => (key x (hsl x hx).1 (hsl x hx).2).1 (hRX hx))
    (fun A hA hAY hne => hcomp A hA (fun x hx => by
      obtain ⟨k1, k2⟩ := heights x (hAY x hx)
      exact (key x k1 k2).2 (hAY x hx)) hne)
  -- the lids
  set f : Bool × Set (Sp 2) → Bool × ((_ : ℕ) × Set (Sp 2)) :=
    fun c => (c.1, ⟨if c.1 then i + 1 else i, c.2⟩) with hf
  have finj : Function.Injective f := by
    rintro ⟨b, P⟩ ⟨b', P'⟩ e
    have e1 : b = b' := congrArg (fun c : Bool × ((_ : ℕ) × Set (Sp 2)) => c.1) e
    have e2 : P = P' := congrArg (fun c : Bool × ((_ : ℕ) × Set (Sp 2)) => c.2.2) e
    rw [e1, e2]
  refine ⟨W.image f, hW.image f, fun c hc => ?_, by rwa [Finset.card_image_of_injective _ finj]⟩
  obtain ⟨⟨b, P⟩, hc', rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨k1, k2⟩ := hW1 _ hc'
  cases b
  · exact ⟨mem_idx.2 ⟨hi.le, k1⟩, fun x hx => k2 (Or.inr hx)⟩
  · exact ⟨mem_idx.2 ⟨hi, k1⟩, fun x hx => k2 (Or.inr hx)⟩

theorem Adapted.hasDisc (ha : σ.Adapted T) {i : ℕ} {P : Set (Sp 2)}
    (hp : (⟨i, P⟩ : (_ : ℕ) × Set (Sp 2)) ∈ σ.idx) : HasDisc T P (σ.lidh false i P) := by
  have h := (ha ⟨i, P⟩ hp).top
  exact h

/-- The half-thickness of a cylinder of `T` is at least `1 / (2 * R₀)`. -/
theorem IsStaged.width_lower (h : σ.IsStaged N C X) (g : Good T N R₀) (ha : σ.Adapted T)
    {p : (_ : ℕ) × Set (Sp 2)} (hp : p ∈ σ.idx) : 1 ≤ 2 * R₀ * σ.width p.1 p.2 := by
  have hb := ha p hp
  obtain ⟨U, _, dU, hU, -⟩ := hb.top
  obtain ⟨V, _, dV, hV, -⟩ := hb.bot
  obtain ⟨w, hw⟩ := hb.disc.nonempty
  have w0 := width_pos h.eta_pos p.1 p.2
  have e : (σ.band p).hi - (σ.band p).lo = 2 * σ.width p.1 p.2 := by
    change σ.z p.1 + σ.width p.1 p.2 - (σ.z p.1 - σ.width p.1 p.2) = _; ring
  have := le_height g.fin g.one_le' g.ctrl dV.sub dU.sub (x := w) (by
    rw [hU, hV, disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    exact hb.lt.ne (h1.symm.trans h2)) hb.lt.le (fun t ht => interior_subset (hb.int
      ⟨by rw [hor_emb]; exact hw, ht⟩)) (by rw [hV]; exact ⟨by rw [hor_emb]; exact hw, rfl⟩)
      (by rw [hU]; exact ⟨by rw [hor_emb]; exact hw, rfl⟩)
  rw [e] at this
  linarith

/-- **The final spheres of a displacement are filled.** -/
theorem IsStaged.move_final (h : σ.IsStaged N C X) (g : Good T N R₀) (ha : σ.Adapted T) {i : ℕ}
    (hi : i < σ.n)
    (hm : IsMove N C (σ.curves i) X (σ.z i + σ.η) (σ.z (i + 1) - σ.η))
    (τ : IsSphCx T R) (hRi : R.space ⊆ interior T.space) (hRX : R.space ⊆ σ.cutSurface X)
    (hsl : ∀ x ∈ R.space, σ.z i < x 2 ∧ x 2 < σ.z (i + 1))
    (hcomp : ∀ A : Set (Sp 3), IsPreconnected A → A ⊆ σ.cutSurface X → (∃ x ∈ A, x ∈ R.space) →
      A ⊆ R.space) :
    ∃ W : Finset (Bool × ((_ : ℕ) × Set (Sp 2))), W.Nonempty ∧
      (∀ c ∈ W, c.2 ∈ σ.idx ∧ σ.lid c ⊆ R.space) ∧
      Filled (Dbl ℝ) (bdConst N) (cutConst N ^ W.card) (Alexander.inside R.space) R.space := by
  classical
  obtain ⟨c, r, hr, rfl⟩ := h.square
  obtain ⟨G, hG, hh, hid, hX⟩ := hm
  have hη := h.eta_pos
  have hgap := h.gap i hi
  set lo := σ.z i + σ.η with hlo
  set hi' := σ.z (i + 1) - σ.η with hhi
  have hlh : lo < hi' := by linarith
  set C := closedBall c r with hC
  -- the curves are in the interior of the square
  have inC : ∀ j ≤ σ.n, ∀ p ∈ σ.curves j, p ∈ interior C := fun j hj p hp => by
    have := h.inside (emb (pt p (σ.z j))) ((h.level j hj _ (by
      change σ.z j - σ.η ≤ σ.z j; linarith) (by change σ.z j ≤ σ.z j + σ.η; linarith)).2
      (by rw [hor_emb]; exact hp))
    rwa [hor_emb] at this
  set φ : Sp 2 → Sp 2 := fun p => hor (G (emb (pt p hi'))) with hφ
  have onW : ∀ p ∈ C, emb (pt p hi') ∈ wall C lo hi' := fun p hp =>
    ⟨by rw [hor_emb]; exact hp, hlh.le, le_rfl⟩
  have cφ : ContinuousOn φ C := hor.continuous.comp_continuousOn (hG.contOn.comp
    (continuous_embpt.comp (continuous_id.prodMk continuous_const)).continuousOn onW)
  have φinj : ∀ p ∈ C, ∀ q ∈ C, φ p = φ q → p = q := by
    intro p hp q hq e
    have e1 := hG.inj (onW p hp) (onW q hq) (sp3_ext e ((hh _ (onW p hp)).trans
      (hh _ (onW q hq)).symm))
    have := congrArg hor e1
    rwa [hor_emb, hor_emb] at this
  have wallC : ∀ y ∈ wall (σ.curves i) lo hi', y ∈ wall C lo hi' := fun y hy =>
    ⟨interior_subset (inC i hi.le _ hy.1), hy.2⟩
  have GX : ∀ y ∈ wall (σ.curves i) lo hi', G y ∈ X := fun y hy =>
    (hX.symm ▸ mem_image_of_mem G hy : G y ∈ {x ∈ X | lo ≤ x 2 ∧ x 2 ≤ hi'}).1
  have φmap : ∀ p ∈ σ.curves i, φ p ∈ σ.curves (i + 1) := by
    intro p hp
    have hy : emb (pt p hi') ∈ wall (σ.curves i) lo hi' :=
      ⟨by rw [hor_emb]; exact hp, hlh.le, le_rfl⟩
    have h2 : G (emb (pt p hi')) 2 = hi' := hh _ (wallC _ hy)
    exact (h.level (i + 1) hi _ (by rw [h2]) (by rw [h2]; linarith)).1 (GX _ hy)
  have φsurj : ∀ q ∈ σ.curves (i + 1), ∃ p ∈ σ.curves i, φ p = q := by
    intro q hq
    have hy : emb (pt q hi') ∈ X := (h.level (i + 1) hi _ (le_refl hi') (by
      change hi' ≤ _; linarith)).2 (by rw [hor_emb]; exact hq)
    obtain ⟨y, hy, e⟩ := hX.subset (⟨hy, hlh.le, le_rfl⟩ : emb (pt q hi') ∈
      {x ∈ X | lo ≤ x 2 ∧ x 2 ≤ hi'})
    have h2 : y 2 = hi' := by rw [← hh y (wallC y hy), e]; rfl
    refine ⟨hor y, hy.1, ?_⟩
    have e2 : emb (pt (hor y) hi') = y := by rw [← h2]; exact emb_hor y
    change hor (G (emb (pt (hor y) hi'))) = q
    rw [e2, e, hor_emb]; rfl
  have frC : ∀ P ∈ σ.discs i, frontier P ⊆ C := fun P hP p hp =>
    interior_subset (inC i hi.le p ⟨P, hP, hp⟩)
  -- the curves of the two levels correspond to each other
  have pair : ∀ P ∈ σ.discs i, ∃ P' ∈ σ.discs (i + 1), (∀ p ∈ frontier P, φ p ∈ frontier P') ∧
      ∀ q ∈ frontier P', ∃ p ∈ frontier P, φ p = q := by
    intro P hP
    have dP := h.disc i hi.le P hP
    obtain ⟨p, hp⟩ := dP.frontier_nonempty
    obtain ⟨P', hP', hpP'⟩ := φmap p ⟨P, hP, hp⟩
    have dP' := h.disc (i + 1) hi P' hP'
    refine ⟨P', hP', fun q hq => ?_, fun q hq => ?_⟩
    · exact conn_in_one (F := σ.discs (i + 1)) (f := fun P : Set (Sp 2) => frontier P)
        (fun _ _ => isClosed_frontier) (h.disj (i + 1) hi)
        (dP.curve.image φ (cφ.mono (frC P hP))) (by
          rintro _ ⟨q, hq, rfl⟩; exact φmap q ⟨P, hP, hq⟩) ⟨p, hp, rfl⟩ hP' hpP' ⟨q, hq, rfl⟩
    · exact conn_in_one (F := σ.discs i) (f := fun P : Set (Sp 2) => φ '' frontier P)
        (fun P hP => ((h.disc i hi.le P hP).isCompact.of_isClosed_subset isClosed_frontier
          (h.disc i hi.le P hP).frontier_sub |>.image_of_continuousOn
            (cφ.mono (frC P hP))).isClosed)
        (fun P₁ h₁ P₂ h₂ hne => disjoint_left.2 (by
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
          obtain rfl := φinj b (frC P₂ h₂ hb) a (frC P₁ h₁ ha) e
          exact disjoint_left.1 (h.disj i hi.le P₁ h₁ P₂ h₂ hne) ha hb)) dP'.curve (fun q hq => by
          obtain ⟨p, ⟨P₁, h₁, hp⟩, e⟩ := φsurj q ⟨P', hP', hq⟩
          exact ⟨P₁, h₁, p, hp, e⟩) hpP' hP ⟨p, hp, rfl⟩ hq
  choose! m hm1 hm2 hm3 using pair
  have mall : ∀ P' ∈ σ.discs (i + 1), ∃ P ∈ σ.discs i, m P = P' := by
    intro P' hP'
    obtain ⟨q, hq⟩ := (h.disc (i + 1) hi P' hP').frontier_nonempty
    obtain ⟨p, ⟨P, hP, hp⟩, e⟩ := φsurj q ⟨P', hP', hq⟩
    refine ⟨P, hP, ?_⟩
    by_contra k
    exact disjoint_left.1 (h.disj (i + 1) hi _ (hm1 P hP) P' hP' k) (hm2 P hP p hp) (e ▸ hq)
  -- the tubes
  set M := ext G lo hi' with hM
  set α : Set (Sp 2) → ℝ := fun P => σ.lidh false i P with hα
  set β : Set (Sp 2) → ℝ := fun P => σ.lidh true (i + 1) (m P) with hβ
  have eα : ∀ P, α P = σ.z i + σ.width i P := fun P => rfl
  have eβ : ∀ P, β P = σ.z (i + 1) - σ.width (i + 1) (m P) := fun P => rfl
  have hα1 : ∀ P, σ.z i < α P ∧ α P < lo := fun P => by
    rw [eα]; constructor <;> linarith [width_pos hη i P, width_lt hη i P]
  have hβ1 : ∀ P, hi' < β P ∧ β P < σ.z (i + 1) := fun P => by
    rw [eβ]; constructor <;> linarith [width_pos hη (i + 1) (m P), width_lt hη (i + 1) (m P)]
  have Mlow : ∀ {y : Sp 3}, y 2 ≤ lo → M y = y := fun hy => ext_low hy
  have Mtop : ∀ {y : Sp 3}, hor y ∈ C → hi' ≤ y 2 → M y = emb (pt (φ (hor y)) (y 2)) :=
    fun h1 h2 => ext_top hh hlh h1 h2
  set tube : Set (Sp 2) → Set (Sp 3) := fun P =>
    (flat P (α P) ∪ M '' wall (frontier P) (α P) (β P)) ∪ flat (m P) (β P) with htube
  have lat : ∀ P ∈ σ.discs i, ∀ y ∈ wall (frontier P) (α P) (β P), M y ∈ σ.cutSurface X ∧
      hor (M y) ∈ interior C := by
    rintro P hP y ⟨h1, h2, h3⟩
    have hyC := frC P hP h1
    have e2 : M y 2 = y 2 := (ext_height hG hh hid hlh hyC).1
    have a1 := hα1 P
    have b1 := hβ1 P
    rw [h.slab_iff hi (by rw [e2]; linarith) (by rw [e2]; linarith)]
    rcases le_total (y 2) lo with k | k
    · rw [Mlow k]
      exact ⟨Or.inl ⟨P, hP, h1, h2, k⟩, inC i hi.le _ ⟨P, hP, h1⟩⟩
    rcases le_total (y 2) hi' with k' | k'
    · have hy : y ∈ wall (σ.curves i) lo hi' := ⟨⟨P, hP, h1⟩, k, k'⟩
      have e : M y = G y := ext_mid hid (wallC y hy)
      rw [e2, e]
      exact ⟨Or.inr (Or.inr (Or.inl ⟨GX y hy, k, k'⟩)), h.inside _ (GX y hy)⟩
    · rw [e2, Mtop hyC k', hor_emb]
      have h4 := hm2 P hP _ h1
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨m P, hm1 P hP, h4, k', h3⟩))),
        inC (i + 1) hi _ ⟨m P, hm1 P hP, h4⟩⟩
  have tubeX : ∀ P ∈ σ.discs i, tube P ⊆ σ.cutSurface X := by
    rintro P hP x ((hx | ⟨y, hy, rfl⟩) | hx)
    · have a1 := hα1 P
      have e : x 2 = α P := hx.2
      exact (h.slab_iff hi (by linarith) (by linarith)).2 (Or.inr (Or.inl ⟨P, hP, hx⟩))
    · exact (lat P hP y hy).1
    · have b1 := hβ1 P
      have e : x 2 = β P := hx.2
      exact (h.slab_iff hi (by linarith) (by linarith)).2
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨m P, hm1 P hP, hx⟩))))
  have tubeC : ∀ P ∈ σ.discs i, IsPreconnected (tube P) := by
    intro P hP
    have dP := h.disc i hi.le P hP
    have dP' := h.disc (i + 1) hi _ (hm1 P hP)
    have a1 := hα1 P
    have b1 := hβ1 P
    have hαβ : α P ≤ β P := by linarith
    have cM : ContinuousOn M (wall C (α P) (β P)) :=
      (ext_isDist hG hh hid a1.2 hlh b1.1 subset_rfl le_rfl ⟨Unit, inferInstance, fun _ => C,
        by simp, iUnion_const _, fun _ => ⟨isCompact_closedBall c r, convex_closedBall c r⟩⟩).contOn
    have c2 : IsPreconnected (M '' wall (frontier P) (α P) (β P)) :=
      (isPreconnected_product dP.curve isPreconnected_Icc).image _
        (cM.mono fun y hy => ⟨frC P hP hy.1, hy.2⟩)
    obtain ⟨w, hw⟩ := dP.frontier_nonempty
    have hwC : hor (emb (pt w (β P))) ∈ C := by rw [hor_emb]; exact frC P hP hw
    refine IsPreconnected.union (emb (pt (φ w) (β P))) (Or.inr ⟨emb (pt w (β P)),
      ⟨by rw [hor_emb]; exact hw, hαβ, le_rfl⟩, ?_⟩)
      ⟨by rw [hor_emb]; exact dP'.frontier_sub (hm2 P hP w hw), rfl⟩
      (IsPreconnected.union (emb (pt w (α P))) ⟨by rw [hor_emb]; exact dP.frontier_sub hw, rfl⟩
        ⟨emb (pt w (α P)), ⟨by rw [hor_emb]; exact hw, le_rfl, hαβ⟩, Mlow a1.2.le⟩
        (isPreconnected_product dP.isPreconnected isPreconnected_singleton) c2)
      (isPreconnected_product dP'.isPreconnected isPreconnected_singleton)
    rw [Mtop hwC b1.1.le, hor_emb]; rfl
  -- a tube that meets `R`
  obtain ⟨x, hx⟩ := τ.nonempty g.fin
  obtain ⟨P, hP, hxP⟩ : ∃ P ∈ σ.discs i, x ∈ tube P := by
    obtain ⟨h1, h2⟩ := hsl x hx
    rcases (h.slab_iff hi h1 h2).1 (hRX hx) with ⟨P, hP, a, b, k⟩ | ⟨P, hP, a⟩ | a |
      ⟨P', hP', a, b, k⟩ | ⟨P', hP', a⟩
    · exact ⟨P, hP, Or.inl (Or.inr ⟨x, ⟨a, b, by linarith [hβ1 P]⟩, Mlow k⟩)⟩
    · exact ⟨P, hP, Or.inl (Or.inl a)⟩
    · obtain ⟨y, hy, rfl⟩ := hX.subset a
      obtain ⟨P, hP, hyP⟩ := hy.1
      exact ⟨P, hP, Or.inl (Or.inr ⟨y, ⟨hyP, by linarith [hα1 P, hy.2.1],
        by linarith [hβ1 P, hy.2.2]⟩, ext_mid hid (wallC y hy)⟩)⟩
    · obtain ⟨P, hP, rfl⟩ := mall P' hP'
      obtain ⟨p, hp, e⟩ := hm3 P hP _ a
      refine ⟨P, hP, Or.inl (Or.inr ⟨emb (pt p (x 2)), ⟨by rw [hor_emb]; exact hp, ?_, k⟩, ?_⟩)⟩
      · change α P ≤ x 2; linarith [hα1 P]
      · rw [Mtop (y := emb (pt p (x 2))) (by rw [hor_emb]; exact frC P hP hp) b, hor_emb]
        exact sp3_ext (by rw [hor_emb]; exact e) rfl
    · obtain ⟨P, hP, rfl⟩ := mall P' hP'
      exact ⟨P, hP, Or.inr a⟩
  have hR := hcomp _ (tubeC P hP) (tubeX P hP) ⟨x, hxP, hx⟩
  have hidx : (⟨i, P⟩ : (_ : ℕ) × Set (Sp 2)) ∈ σ.idx := mem_idx.2 ⟨hi.le, hP⟩
  have kw : 1 ≤ 2 * R₀ * σ.width i P := width_lower h g ha (p := ⟨i, P⟩) hidx
  have a1 := hα1 P
  have b1 := hβ1 P
  refine ⟨{(false, ⟨i, P⟩)}, Finset.singleton_nonempty _, fun c hc => ?_, ?_⟩
  · rw [Finset.mem_singleton.1 hc]
    exact ⟨hidx, fun x hx => hR (Or.inl (Or.inl hx))⟩
  · have htop : HasDisc T P (α P) := by
      change HasDisc T P (σ.lidh false i P)
      exact ha.hasDisc hidx
    have hlow : 1 ≤ 2 * R₀ * (β P - α P) := by
      have k1 := kw
      have k2 := width_half hη i P
      have k3 : σ.width i P ≤ β P - α P := by rw [eα]; linarith
      have k4 : 0 ≤ 2 * R₀ := by linarith [g.one_le']
      exact le_trans k1 (mul_le_mul_of_nonneg_left k3 k4)
    have hwC : ∀ x ∈ M '' wall (frontier P) (α P) (β P), hor x ∈ interior C := by
      rintro _ ⟨y, hy, rfl⟩; exact (lat P hP y hy).2
    have fill := tube_fill g τ hRi hr hG hh hid a1.2 hlh b1.1 (h.disc i hi.le P hP)
      (h.disc (i + 1) hi _ (hm1 P hP)) (fun p hp => inC i hi.le p ⟨P, hP, hp⟩) (hm2 P hP)
      htop hlow (fun x hx => hR (Or.inl (Or.inl hx))) (fun x hx => hR (Or.inr hx))
      (fun x hx => hR (Or.inl (Or.inr hx))) hwC
    rw [Finset.card_singleton, pow_one]
    exact fill.mono le_rfl (le_cutConst N)

end Staging

open Staging

/-- **Proposition 3.2 of [Alex].** A staged sphere is filled, with a distortion at most
`exp (160001800 * N ^ 3)`. -/
theorem staged_fill {σ : Staging} {C : Set (Sp 2)} {S : SimplicialComplex ℝ (Sp 3)}
    (g : Good T N R₀) (hS : IsSphCx T S) (hSi : S.space ⊆ interior T.space)
    (h : σ.IsStaged N C S.space) (ha : σ.Adapted T) (hb : σ.AdaptedEvents T S.space) :
    Filled (Dbl ℝ) (bdConst N) (Real.exp (160001800 * N ^ 3)) (inside S.space) S.space := by
  classical
  obtain ⟨hk, G, -, hG, hsl, hfill⟩ := staged_cut g.fin g.compl g.one_le g.card g.one_le' g.le_exp
    g.ctrl hS hSi h ha
  have hη := h.eta_pos
  have int : σ.cutSurface S.space ⊆ interior T.space := by
    intro x hx
    rcases mem_cutSurface.1 hx with ⟨hx, -⟩ | ⟨p, hp, hx⟩
    · exact hSi hx
    · exact (ha p hp).int ⟨hx.1, lids_height hη hx⟩
  -- the bound for each final sphere
  have each : ∀ R ∈ G, ∃ W : Finset (Bool × ((_ : ℕ) × Set (Sp 2))),
      (∀ c ∈ W, c.2 ∈ σ.idx ∧ σ.lid c ⊆ R.space) ∧
        Filled (Dbl ℝ) (bdConst N) (cutConst N ^ W.card) (inside R.space) R.space := by
    intro R hR
    have hRX : R.space ⊆ σ.cutSurface S.space := fun x hx => (hG.union x).2 ⟨R, hR, hx⟩
    obtain ⟨i, hi, hs⟩ := hsl R hR
    have hcomp : ∀ A : Set (Sp 3), IsPreconnected A → A ⊆ σ.cutSurface S.space →
        (∃ x ∈ A, x ∈ R.space) → A ⊆ R.space := fun A hA hAX hne => hG.comp g.fin hR hA hAX hne
    rcases h.stage i hi with hm | ⟨s, Q, he⟩
    · obtain ⟨W, -, h1, h2⟩ :=
        h.move_final g ha hi hm (hG.sph R hR) (hRX.trans int) hRX hs hcomp
      exact ⟨W, h1, h2⟩
    · obtain ⟨W, -, h1, h2⟩ :=
        h.event_final g ha hi he (hb i hi s Q he) (hG.sph R hR) (hRX.trans int) hRX hs hcomp
      exact ⟨W, h1, h2⟩
  choose! W hW1 hW2 using each
  -- the lids are all different
  have count : ∑ R ∈ G, (W R).card ≤ 2 * σ.idx.card := by
    rw [← Finset.card_biUnion]
    · calc (G.biUnion W).card ≤ ((Finset.univ : Finset Bool) ×ˢ σ.idx).card := by
            refine Finset.card_le_card fun c hc => ?_
            obtain ⟨R, hR, hc⟩ := Finset.mem_biUnion.1 hc
            exact Finset.mem_product.2 ⟨Finset.mem_univ _, (hW1 R hR c hc).1⟩
        _ = 2 * σ.idx.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    · intro R hR R' hR' hne
      refine Finset.disjoint_left.2 fun c hc hc' => ?_
      obtain ⟨h1, h2⟩ := hW1 R hR c hc
      obtain ⟨-, h3⟩ := hW1 R' hR' c hc'
      obtain ⟨p, hp⟩ := (ha _ h1).disc.nonempty
      have hx : emb (pt p (σ.lidh c.1 c.2.1 c.2.2)) ∈ σ.lid c := ⟨by rw [hor_emb]; exact hp, rfl⟩
      exact disjoint_left.1 (hG.disj R hR R' hR' hne) (h2 hx) (h3 hx)
  refine (hfill (fun R => cutConst N ^ (W R).card) hW2).mono le_rfl ?_
  have hN0 : 0 ≤ N := zero_le_one.trans g.one_le
  have hkN : (σ.idx.card : ℝ) ≤ N := (Nat.cast_le.2 hk).trans g.card
  have hmN : ((∑ R ∈ G, (W R).card : ℕ) : ℝ) ≤ 2 * N :=
    (Nat.cast_le.2 count).trans (by push_cast; linarith)
  have e : bandConst N = Real.exp (80000600 * N ^ 2) := by
    unfold bandConst thetaConst
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [Finset.prod_pow_eq_pow_sum, e, cutConst_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_le_exp]
  calc (σ.idx.card : ℝ) * (80000600 * N ^ 2) +
        ((∑ R ∈ G, (W R).card : ℕ) : ℝ) * (40000600 * N ^ 2)
      ≤ N * (80000600 * N ^ 2) + 2 * N * (40000600 * N ^ 2) := by gcongr
    _ = _ := by ring

end DetCofPos.Alexander
