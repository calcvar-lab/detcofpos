import Mathlib

/-!
# Distortion of piecewise affine homeomorphisms

First part of Section 2 of [Alex], the note `alexander_quantitatif.tex`. `IsDist R f A B` says that
`f` maps `A` bijectively onto `B`, and that `A` is a union of at most `R` compact convex sets on
which `f` is affine and `R`-bi-Lipschitz.

Two differences with the note. The pieces are compact convex sets, not necessarily polytopes: the
intersection and the image of two pieces are then pieces without further proof. The metric is the
norm of the ambient space, not the metric of unit simplices. The passage from one to the other, for
an `m`-controlled complex, is not in this file.

* `IsDist.comp`, `IsDist.symm`, `IsDist.union`, `IsDist.glue`: the rules of calculus.
* `IsCells n A`: `A` is a union of at most `n` compact convex sets.
-/

open Set

namespace DetCofPos.Alexander

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is affine on `Q`. -/
def AffOn (f : E → F) (Q : Set E) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) = a • f x + b • f y

/-- `Q` is a piece of `f` with constant `R`. -/
structure IsPiece (R : ℝ) (f : E → F) (Q : Set E) : Prop where
  compact : IsCompact Q
  convex : Convex ℝ Q
  aff : AffOn f Q
  le : ∀ x ∈ Q, ∀ y ∈ Q, ‖f x - f y‖ ≤ R * ‖x - y‖
  ge : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ R * ‖f x - f y‖

/-- `f` is a piecewise affine bijection from `A` onto `B`, of distortion at most `R`. -/
structure IsDist (R : ℝ) (f : E → F) (A : Set E) (B : Set F) : Prop where
  one_le : 1 ≤ R
  inj : InjOn f A
  image : f '' A = B
  pieces : ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Set E), (Fintype.card ι : ℝ) ≤ R ∧
    ⋃ i, Q i = A ∧ ∀ i, IsPiece R f (Q i)

/-- `A` is a union of at most `n` compact convex sets. -/
def IsCells (n : ℝ) (A : Set E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Set E), (Fintype.card ι : ℝ) ≤ n ∧
    ⋃ i, Q i = A ∧ ∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i)

theorem IsPiece.continuousOn {R : ℝ} {f : E → F} {Q : Set E} (h : IsPiece R f Q) :
    ContinuousOn f Q :=
  (LipschitzOnWith.of_dist_le_mul (K := R.toNNReal) fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (h.le x hx y hy).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal R) (norm_nonneg _))).continuousOn

theorem IsPiece.mono {R R' : ℝ} {f : E → F} {Q : Set E} (h : IsPiece R f Q) (hR : R ≤ R') :
    IsPiece R' f Q :=
  ⟨h.compact, h.convex, h.aff,
    fun x hx y hy => (h.le x hx y hy).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _)),
    fun x hx y hy => (h.ge x hx y hy).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))⟩

theorem IsPiece.congr {R : ℝ} {f g : E → F} {Q : Set E} (h : IsPiece R f Q) (hfg : EqOn f g Q) :
    IsPiece R g Q := by
  refine ⟨h.compact, h.convex, fun x hx y hy a b ha hb hab => ?_, fun x hx y hy => ?_,
    fun x hx y hy => ?_⟩
  · rw [← hfg (h.convex hx hy ha hb hab), ← hfg hx, ← hfg hy, h.aff x hx y hy a b ha hb hab]
  · rw [← hfg hx, ← hfg hy]; exact h.le x hx y hy
  · rw [← hfg hx, ← hfg hy]; exact h.ge x hx y hy

namespace IsDist

variable {R R' : ℝ} {f : E → F} {g : F → G} {A A' : Set E} {B B' : Set F} {C : Set G}

theorem pos (h : IsDist R f A B) : 0 < R := one_pos.trans_le h.one_le

theorem mapsTo (h : IsDist R f A B) : MapsTo f A B := fun _ hx => h.image ▸ mem_image_of_mem f hx

theorem mono (h : IsDist R f A B) (hR : R ≤ R') : IsDist R' f A B := by
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := h.pieces
  exact ⟨h.one_le.trans hR, h.inj, h.image, ι, i, Q, hn.trans hR, hQ, fun i => (hp i).mono hR⟩

theorem congr {f' : E → F} (h : IsDist R f A B) (hf : EqOn f f' A) : IsDist R f' A B := by
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := h.pieces
  exact ⟨h.one_le, h.inj.congr hf, hf.image_eq ▸ h.image, ι, i, Q, hn, hQ,
    fun i => (hp i).congr (hf.mono (hQ ▸ subset_iUnion Q i))⟩

/-- The distortion of a composition is at most the product of the distortions. -/
theorem comp (hg : IsDist R' g B C) (hf : IsDist R f A B) : IsDist (R' * R) (g ∘ f) A C := by
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := hf.pieces
  obtain ⟨κ, k, K, hm, hK, hq⟩ := hg.pieces
  have hR := hf.pos
  have hR' := hg.pos
  refine ⟨one_le_mul_of_one_le_of_one_le hg.one_le hf.one_le, hg.inj.comp hf.inj hf.mapsTo,
    by rw [image_comp, hf.image, hg.image], ι × κ, inferInstance,
    fun p => Q p.1 ∩ f ⁻¹' K p.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, mul_comm]
    exact mul_le_mul hm hn (Nat.cast_nonneg _) hR'.le
  · ext x
    simp only [mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨a, b, ha, -⟩
      exact hQ ▸ mem_iUnion_of_mem a ha
    · intro hx
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hQ.symm ▸ hx : x ∈ ⋃ i, Q i)
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hK.symm ▸ hf.mapsTo hx : f x ∈ ⋃ i, K i)
      exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (hp a).compact.of_isClosed_subset
        ((hp a).continuousOn.preimage_isClosed_of_isClosed (hp a).compact.isClosed
          (hq b).compact.isClosed) inter_subset_left
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
      refine ⟨(hp a).convex hx hy hs ht hst, ?_⟩
      rw [mem_preimage, (hp a).aff x hx y hy s t hs ht hst]
      exact (hq b).convex hx' hy' hs ht hst
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
      simp only [Function.comp]
      rw [(hp a).aff x hx y hy s t hs ht hst, (hq b).aff _ hx' _ hy' s t hs ht hst]
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      calc ‖g (f x) - g (f y)‖ ≤ R' * ‖f x - f y‖ := (hq b).le _ hx' _ hy'
        _ ≤ R' * (R * ‖x - y‖) := mul_le_mul_of_nonneg_left ((hp a).le x hx y hy) hR'.le
        _ = R' * R * ‖x - y‖ := by ring
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      calc ‖x - y‖ ≤ R * ‖f x - f y‖ := (hp a).ge x hx y hy
        _ ≤ R * (R' * ‖g (f x) - g (f y)‖) :=
          mul_le_mul_of_nonneg_left ((hq b).ge _ hx' _ hy') hR.le
        _ = R' * R * ‖g (f x) - g (f y)‖ := by ring

/-- The inverse has the same distortion. -/
theorem symm (h : IsDist R f A B) :
    ∃ f' : F → E, IsDist R f' B A ∧ LeftInvOn f' f A ∧ RightInvOn f' f B := by
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := h.pieces
  have hinv : LeftInvOn (Function.invFunOn f A) f A := h.inj.leftInvOn_invFunOn
  have hr : RightInvOn (Function.invFunOn f A) f B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := h.image.symm ▸ hy
    rw [hinv hx]
  have hsub : ∀ i, Q i ⊆ A := fun i => hQ ▸ subset_iUnion Q i
  refine ⟨_, ⟨h.one_le, hr.injOn, ?_, ι, i, fun i => f '' Q i, hn, ?_, fun i => ?_⟩, hinv, hr⟩
  · rw [← h.image]; exact hinv.image_image
  · rw [← image_iUnion, hQ, h.image]
  · refine ⟨(hp i).compact.image_of_continuousOn (hp i).continuousOn, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
      exact ⟨_, (hp i).convex hx hy hs ht hst, (hp i).aff x hx y hy s t hs ht hst⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
      rw [← (hp i).aff x hx y hy s t hs ht hst, hinv (hsub i ((hp i).convex hx hy hs ht hst)),
        hinv (hsub i hx), hinv (hsub i hy)]
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hinv (hsub i hx), hinv (hsub i hy)]; exact (hp i).ge x hx y hy
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [hinv (hsub i hx), hinv (hsub i hy)]; exact (hp i).le x hx y hy

/-- Union of two pieces of the same map. -/
theorem union (h : IsDist R f A B) (h' : IsDist R' f A' B') (hBB : B ∩ B' ⊆ f '' (A ∩ A')) :
    IsDist (R + R') f (A ∪ A') (B ∪ B') := by
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := h.pieces
  obtain ⟨κ, k, K, hm, hK, hq⟩ := h'.pieces
  have h1 := h.one_le
  have h2 := h'.one_le
  have key : ∀ x ∈ A, ∀ y ∈ A', f x = f y → x = y := by
    intro x hx y hy hxy
    obtain ⟨z, ⟨hz, hz'⟩, hzx⟩ := hBB ⟨h.mapsTo hx, hxy ▸ h'.mapsTo hy⟩
    rw [← h.inj hz hx hzx]
    exact h'.inj hz' hy (hzx.trans hxy)
  refine ⟨by linarith, ?_, by rw [image_union, h.image, h'.image], ι ⊕ κ, inferInstance,
    Sum.elim Q K, ?_, ?_, ?_⟩
  · rintro x (hx | hx) y (hy | hy) hxy
    · exact h.inj hx hy hxy
    · exact key x hx y hy hxy
    · exact (key y hy x hx hxy.symm).symm
    · exact h'.inj hx hy hxy
  · rw [Fintype.card_sum, Nat.cast_add]; exact add_le_add hn hm
  · rw [iUnion_sum]; simp only [Sum.elim_inl, Sum.elim_inr, hQ, hK]
  · rintro (a | b)
    · exact (hp a).mono (by linarith)
    · exact (hq b).mono (by linarith)

/-- Two maps that agree on the common part are glued. -/
theorem glue {f' : E → F} (h : IsDist R f A B) (h' : IsDist R' f' A' B')
    (hf : EqOn f f' (A ∩ A')) (hBB : B ∩ B' ⊆ f '' (A ∩ A')) :
    ∃ φ : E → F, IsDist (R + R') φ (A ∪ A') (B ∪ B') ∧ EqOn φ f A ∧ EqOn φ f' A' := by
  classical
  have h1 : EqOn (A.piecewise f f') f A := piecewise_eqOn A f f'
  have h2 : EqOn (A.piecewise f f') f' A' := by
    intro x hx
    by_cases hA : x ∈ A
    · rw [h1 hA]; exact hf ⟨hA, hx⟩
    · exact piecewise_eq_of_notMem A f f' hA
  refine ⟨_, (h.congr h1.symm).union (h'.congr h2.symm) ?_, h1, h2⟩
  rwa [(h1.mono inter_subset_left).image_eq]

/-- The image of the domain is a union of compact convex sets, and so is the domain. -/
theorem isCells (h : IsDist R f A B) : IsCells R A := by
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := h.pieces
  exact ⟨ι, i, Q, hn, hQ, fun i => ⟨(hp i).compact, (hp i).convex⟩⟩

end IsDist

/-- The identity. -/
theorem IsCells.id {n : ℝ} {A : Set E} (h : IsCells n A) (hn : 1 ≤ n) : IsDist n id A A := by
  obtain ⟨ι, i, Q, hc, hQ, hp⟩ := h
  exact ⟨hn, injOn_id _, image_id _, ι, i, Q, hc, hQ, fun i => ⟨(hp i).1, (hp i).2,
    fun _ _ _ _ _ _ _ _ _ => rfl, fun x _ y _ => le_mul_of_one_le_left (norm_nonneg _) hn,
    fun x _ y _ => le_mul_of_one_le_left (norm_nonneg _) hn⟩⟩

end DetCofPos.Alexander
