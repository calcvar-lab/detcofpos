import DetCofPos.Alexander.BdChart
import DetCofPos.Alexander.Move

/-!
# The image of the inside of a sphere

* `IsSides.image_eq`: an injective continuous map on the ball bounded by a sphere sends it onto the
  ball bounded by the image sphere. The proof uses the invariance of domain.
* `Filled.back`: a bound for `B` of the image of a triangulated sphere by a homeomorphism `H` of the
  box, with a bounded distortion, gives a bound for `B` of the sphere, in the form used in
  Proposition 2.6 of [Alex].
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {S V S' V' : Set (Sp 3)}

/-- The sphere is the frontier of the ball. -/
theorem IsSides.eq_frontier (h : IsSides S V) : S = frontier V := by
  have cV := h.compact.isClosed
  refine subset_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · rw [frontier_eq_closure_inter_closure, cV.closure_eq]
    exact ⟨h.sub hx, h.near_out hx⟩
  · by_contra hxS
    exact hx.2 (h.int ⟨cV.frontier_subset hx, hxS⟩)

/-- **The image of the ball bounded by a sphere.** -/
theorem IsSides.image_eq {g : Sp 3 → Sp 3} (h : IsSides S V) (h' : IsSides S' V')
    (hc : ContinuousOn g V) (hi : InjOn g V) (hS : g '' S = S') : g '' V = V' := by
  have eU : V \ S = interior V := by rw [h.eq_frontier, self_sdiff_frontier]
  have eU' : V' \ S' = interior V' := by rw [h'.eq_frontier, self_sdiff_frontier]
  have oW : IsOpen (g '' (V \ S)) :=
    eU ▸ isOpen_image_three isOpen_interior (hc.mono interior_subset) (hi.mono interior_subset)
  have cGV : IsClosed (g '' V) := (h.compact.image_of_continuousOn hc).isClosed
  have eW : g '' (V \ S) = g '' V \ S' := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxV, hxS⟩, rfl⟩
      refine ⟨mem_image_of_mem g hxV, ?_⟩
      rw [← hS]
      rintro ⟨s, hs, e⟩
      exact hxS (hi (h.sub hs) hxV e ▸ hs)
    · rintro ⟨⟨x, hxV, rfl⟩, hy⟩
      exact ⟨x, ⟨hxV, fun hxS => hy (hS ▸ mem_image_of_mem g hxS)⟩, rfl⟩
  -- a connected set outside the image sphere that meets the image of the open ball is in it
  have key : ∀ Z : Set (Sp 3), IsPreconnected Z → Z ⊆ S'ᶜ → (Z ∩ g '' (V \ S)).Nonempty →
      Z ⊆ g '' (V \ S) := by
    intro Z hZ hZS hne
    refine hZ.subset_left_of_subset_union oW cGV.isOpen_compl ?_ ?_ hne
    · exact Set.disjoint_left.2 fun y hy hy' => hy' (image_mono sdiff_subset hy)
    · intro z hz
      by_cases hzV : z ∈ g '' V
      · exact Or.inl (eW ▸ ⟨hzV, hZS hz⟩)
      · exact Or.inr hzV
  -- the image of the open ball does not meet the outside
  have out : ∀ y ∈ g '' (V \ S), y ∈ V' := by
    intro y hy
    by_contra hy'
    have sub := key V'ᶜ h'.outer (compl_subset_compl.2 h'.sub) ⟨y, hy', hy⟩
    have bV' : Bornology.IsBounded V'ᶜ :=
      (h.compact.image_of_continuousOn hc).isBounded.subset (sub.trans (image_mono sdiff_subset))
    have : Bornology.IsBounded (univ : Set (Sp 3)) := by
      rw [← union_compl_self V']; exact h'.compact.isBounded.union bV'
    exact NormedSpace.unbounded_univ ℝ (Sp 3) this
  have W_sub : g '' (V \ S) ⊆ V' \ S' := fun y hy =>
    ⟨out y hy, (eW ▸ hy : y ∈ g '' V \ S').2⟩
  by_cases hne : (V \ S).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have sub := key (V' \ S') h'.inner (fun y hy => hy.2)
      ⟨g x, W_sub (mem_image_of_mem g hx), mem_image_of_mem g hx⟩
    have eq : g '' (V \ S) = V' \ S' := subset_antisymm W_sub sub
    calc g '' V = g '' (V \ S) ∪ g '' S := by rw [← image_union, sdiff_union_of_subset h.sub]
      _ = V' \ S' ∪ S' := by rw [eq, hS]
      _ = V' := sdiff_union_of_subset h'.sub
  · rw [not_nonempty_iff_eq_empty] at hne
    have S0 : S = ∅ := by
      have := h.near_in
      rw [hne, closure_empty] at this
      exact subset_empty_iff.1 this
    have V0 : V = ∅ := by
      have := sdiff_union_of_subset h.sub
      rw [hne, S0, union_empty] at this
      exact this.symm
    have S'0 : S' = ∅ := by rw [← hS, S0, image_empty]
    have V'o : IsOpen V' := by
      have e : V' = interior V' := by rw [← eU', S'0, sdiff_empty]
      rw [e]; exact isOpen_interior
    rcases isClopen_iff.1 ⟨h'.compact.isClosed, V'o⟩ with e | e
    · rw [V0, image_empty, e]
    · exfalso
      exact NormedSpace.unbounded_univ ℝ (Sp 3) (e ▸ h'.compact.isBounded)

/-- **A bound for the image of a sphere gives a bound for the sphere.** The map `H` is a
homeomorphism of the set `A`, which is the space of the two triangulations. -/
theorem Filled.back {T T₂ S S₂ : SimplicialComplex ℝ (Sp 3)} {N R₀ N₂ R₂ R Pb Lc : ℝ}
    {A : Set (Sp 3)} {H : Sp 3 → Sp 3} (g : Good T N R₀) (σ : IsSphCx T S)
    (hSi : S.space ⊆ interior T.space) (g₂ : Good T₂ N₂ R₂) (σ₂ : IsSphCx T₂ S₂)
    (hS₂i : S₂.space ⊆ interior T₂.space) (hT : T.space = A) (hT₂ : T₂.space = A)
    (hH : IsDist R H A A) (hS₂ : S₂.space = H '' S.space)
    (f : Filled (Dbl ℝ) Pb Lc (inside S₂.space) S₂.space) :
    Filled (Dbl ℝ) (bdConst N) (3 * (bdConst N * (Lc * (R * N₂) * 8)) * (Lc * (R * N₂)))
      (inside S.space) S.space := by
  obtain ⟨K, -, k2, k3⟩ := σ.exists_region g.fin g.compl hSi
  obtain ⟨K₂, l1, l2, l3⟩ := σ₂.exists_region g₂.fin g₂.compl hS₂i
  obtain ⟨G, hG, hGH, -⟩ := hH.symm
  have hSA : S.space ⊆ A := hT ▸ hSi.trans interior_subset
  have sub₂ : K₂.space ⊆ A := hT₂ ▸ space_mono l1
  have eS : G '' S₂.space = S.space := by
    rw [hS₂]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hGH (hSA hx)]; exact hx
    · intro hy
      exact ⟨H y, ⟨y, hy, rfl⟩, hGH (hSA hy)⟩
  have eV : G '' K₂.space = K.space :=
    l3.image_eq k3 (hG.contOn.mono sub₂) (hG.inj.mono sub₂) eS
  have cells : IsCells N₂ K₂.space := by
    obtain ⟨ι, i, C, c1, c2, -⟩ := isCells_faces (g₂.fin.subset l1) (fun _ => True) id
      ((Nat.cast_le.2 (ncard_le_ncard l1 g₂.fin)).trans g₂.card)
    exact ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset (Sp 3)) : Set (Sp 3)), c1,
      c2.trans space_eq.symm,
      fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩
  have dG : IsDist (R * N₂) G K₂.space K.space := eV ▸ hG.restrict sub₂ cells g₂.one_le
  have f' := (l2.symm ▸ f : Filled (Dbl ℝ) Pb Lc K₂.space S₂.space).image dG
  rw [eS, k2] at f'
  exact f'.to_bdConst σ g

end DetCofPos.Alexander
