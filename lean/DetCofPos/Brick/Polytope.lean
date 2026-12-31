import DetCofPos.Common.Sobolev

/-!
# Pieces that are polytopes

* `exists_vertices`: a compact intersection of finitely many half-spaces is the convex hull of a
  finite set.
* `exists_poly_pieces`: if a map is affine on each set of a finite cover of a polytope with nonempty
  interior by compact convex sets, then it is affine on each set of a cover by at most as many
  polytopes.
-/

open Set Topology

namespace DetCofPos.Brick

/-- The intersection of finitely many half-spaces. -/
def polyH (H : Set ((Sp 3 →L[ℝ] ℝ) × ℝ)) : Set (Sp 3) := {x | ∀ h ∈ H, h.1 x ≤ h.2}

theorem convex_polyH (H : Set ((Sp 3 →L[ℝ] ℝ) × ℝ)) : Convex ℝ (polyH H) := by
  intro x hx y hy a b ha hb hab h hh
  have h1 := mul_le_mul_of_nonneg_left (hx h hh) ha
  have h2 := mul_le_mul_of_nonneg_left (hy h hh) hb
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc _ ≤ a * h.2 + b * h.2 := add_le_add h1 h2
    _ = h.2 := by rw [← add_mul, hab, one_mul]

/-- **A compact intersection of finitely many half-spaces is a polytope.** -/
theorem exists_vertices {H : Set ((Sp 3 →L[ℝ] ℝ) × ℝ)} (hH : H.Finite)
    (hc : IsCompact (polyH H)) : ∃ V : Finset (Sp 3), polyH H = convexHull ℝ (V : Set (Sp 3)) := by
  classical
  -- an extreme point is given by the constraints that are equalities
  have inj : InjOn (fun x : Sp 3 => {h ∈ H | h.1 x = h.2}) ((polyH H).extremePoints ℝ) := by
    intro x hx y hy hxy
    by_contra hne
    have act : ∀ h ∈ H, h.1 x = h.2 → h.1 y = h.2 := fun h hh e =>
      ((Set.ext_iff.1 hxy h).1 ⟨hh, e⟩).2
    -- a step beyond `x`
    have step : ∀ h ∈ H, ∀ᶠ ε : ℝ in 𝓝[>] 0, h.1 (x + ε • (x - y)) ≤ h.2 := by
      intro h hh
      by_cases e : h.1 x = h.2
      · refine Filter.Eventually.of_forall fun ε => ?_
        rw [map_add, map_smul, map_sub, e, act h hh e, sub_self, smul_zero, add_zero]
      · have hlt : h.1 (x + (0 : ℝ) • (x - y)) < h.2 := by
          rw [zero_smul, add_zero]; exact lt_of_le_of_ne (hx.1 h hh) e
        have hcont : Continuous fun ε : ℝ => h.1 (x + ε • (x - y)) := by fun_prop
        exact nhdsWithin_le_nhds
          ((hcont.tendsto 0).eventually (gt_mem_nhds hlt) |>.mono fun _ h => h.le)
    obtain ⟨ε, h1, h2⟩ := (((Filter.eventually_all_finite hH).2 step).and
      self_mem_nhdsWithin).exists
    have h2 : 0 < ε := h2
    have h3 : x ∈ openSegment ℝ (x + ε • (x - y)) y := by
      refine ⟨1 / (1 + ε), ε / (1 + ε), by positivity, by positivity, by field_simp, ?_⟩
      have h4 : (1 + ε) ≠ 0 := by positivity
      apply smul_right_injective _ h4
      simp only [smul_add, smul_smul]
      field_simp
      module
    have h4 := (mem_extremePoints.1 hx).2 _ h1 _ hy.1 h3
    exact hne h4.2.symm
  have hfin : ((polyH H).extremePoints ℝ).Finite :=
    Finite.of_injOn (t := 𝒫 H) (fun x _ => sep_subset _ _) inj hH.finite_subsets
  refine ⟨hfin.toFinset, ?_⟩
  rw [hfin.coe_toFinset, ← (hfin.isCompact_convexHull ℝ).isClosed.closure_eq]
  exact (closure_convexHull_extremePoints hc (convex_polyH H)).symm

/-- **Convex pieces can be replaced by polytopes.** -/
theorem exists_poly_pieces {ι : Type*} {I : Finset ι} {Q : ι → Set (Sp 3)} {g : Sp 3 → Sp 3}
    {F : ι → Sp 3 →ᵃ[ℝ] Sp 3} (hQc : ∀ i ∈ I, IsCompact (Q i)) (hQ : ∀ i ∈ I, Convex ℝ (Q i))
    (hF : ∀ i ∈ I, EqOn g (F i) (Q i)) {H : Set ((Sp 3 →L[ℝ] ℝ) × ℝ)} (hH : H.Finite)
    (hc : IsCompact (polyH H)) (hi : (interior (polyH H)).Nonempty)
    (hcov : polyH H ⊆ ⋃ i ∈ I, Q i) :
    ∃ J ⊆ I, ∃ P : ι → Set (Sp 3), (∀ i ∈ J, ∃ V : Finset (Sp 3), P i = convexHull ℝ (V : Set _)) ∧
      ⋃ i ∈ J, P i = polyH H ∧ ∀ i ∈ J, EqOn g (F i) (P i) := by
  classical
  set T := polyH H with hT
  have hTc : Convex ℝ T := convex_polyH H
  have hTcl : IsClosed T := hc.isClosed
  let R : ι → Set (Sp 3) := fun i => Q i ∩ T
  have hR : ∀ i ∈ I, Convex ℝ (R i) := fun i h => (hQ i h).inter hTc
  have hRcl : ∀ i ∈ I, IsClosed (R i) := fun i h => (hQc i h).isClosed.inter hTcl
  set J := I.filter fun i => (interior (R i)).Nonempty with hJ
  have hJI : J ⊆ I := Finset.filter_subset _ _
  have reg : ∀ S : Set (Sp 3), Convex ℝ S → IsClosed S → (interior S).Nonempty →
      closure (interior S) = S := fun S h1 h2 h3 => by
    rw [h1.closure_interior_eq_closure_of_nonempty_interior h3, h2.closure_eq]
  -- the thin pieces are not needed
  have cov : T ⊆ ⋃ i ∈ J, R i := by
    have hcl : IsClosed (⋃ i ∈ J, R i) :=
      J.finite_toSet.isClosed_biUnion fun i h => hRcl i (hJI h)
    have thin : ∀ K : Finset ι, (∀ i ∈ K, i ∈ I ∧ interior (R i) = ∅) →
        interior (⋃ i ∈ K, R i) = ∅ := by
      intro K
      induction K using Finset.induction_on with
      | empty => simp
      | insert a K _ ih =>
        intro h
        rw [Finset.set_biUnion_insert, interior_union_isClosed_of_interior_empty
          (hRcl a (h a (Finset.mem_insert_self _ _)).1)
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))]
        exact (h a (Finset.mem_insert_self _ _)).2
    have h1 : T ⊆ (⋃ i ∈ J, R i) ∪ ⋃ i ∈ I \ J, R i := fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
      by_cases h : i ∈ J
      · exact Or.inl (mem_iUnion₂.2 ⟨i, h, hxi, hx⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_sdiff.2 ⟨hi, h⟩, hxi, hx⟩)
    have h2 := interior_mono h1
    rw [interior_union_isClosed_of_interior_empty hcl (thin _ fun i hi => by
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hi
      exact ⟨h3, not_nonempty_iff_eq_empty.1 fun h => h4 (Finset.mem_filter.2 ⟨h3, h⟩)⟩)] at h2
    calc T = closure (interior T) := (reg T hTc hTcl hi).symm
      _ ⊆ _ := closure_minimal (h2.trans interior_subset) hcl
  -- the separating planes
  have sep : ∀ i j, ∃ h : (Sp 3 →L[ℝ] ℝ) × ℝ, i ∈ J → j ∈ J → F i ≠ F j →
      (∀ x ∈ R i, h.1 x ≤ h.2) ∧ ∀ x ∈ interior (R j), h.2 < h.1 x := by
    intro i j
    by_cases hij : i ∈ J ∧ j ∈ J ∧ F i ≠ F j
    swap
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hij⟩
    obtain ⟨h1, h2, h3⟩ := hij
    have hd : Disjoint (interior (R i)) (interior (R j)) := by
      by_contra hd
      obtain ⟨x, hx⟩ := not_disjoint_iff_nonempty_inter.1 hd
      refine h3 (AffineMap.ext_on
        ((isOpen_interior.inter isOpen_interior).affineSpan_eq_top ⟨x, hx⟩) fun y hy => ?_)
      rw [← hF i (hJI h1) (interior_subset hy.1).1, ← hF j (hJI h2) (interior_subset hy.2).1]
    obtain ⟨f, u, k1, k2⟩ := geometric_hahn_banach_open_open (hR i (hJI h1)).interior
      isOpen_interior (hR j (hJI h2)).interior isOpen_interior hd
    refine ⟨(f, u), fun _ _ _ => ⟨fun x hx => ?_, k2⟩⟩
    rw [← reg _ (hR i (hJI h1)) (hRcl i (hJI h1)) (Finset.mem_filter.1 h1).2] at hx
    exact closure_minimal (fun y hy => (k1 y hy).le : interior (R i) ⊆ {x | f x ≤ u})
      (isClosed_le f.continuous continuous_const) hx
  choose h hh using sep
  let G : ι → Set ((Sp 3 →L[ℝ] ℝ) × ℝ) := fun i => H ∪ (h i) '' {j | j ∈ J ∧ F i ≠ F j}
  have hGf : ∀ i, (G i).Finite := fun i =>
    hH.union ((J.finite_toSet.subset fun j hj => hj.1).image _)
  have hGT : ∀ i, polyH (G i) ⊆ T := fun i x hx k hk => hx k (Or.inl hk)
  have hGcl : ∀ i, IsClosed (polyH (G i)) := fun i => by
    have : polyH (G i) = ⋂ k ∈ G i, {x | k.1 x ≤ k.2} := by ext x; simp [polyH]
    rw [this]
    exact isClosed_biInter fun k _ => isClosed_le k.1.continuous continuous_const
  have hRG : ∀ i ∈ J, R i ⊆ polyH (G i) := by
    rintro i hi x hx k (hk | ⟨j, ⟨hj, hne⟩, rfl⟩)
    · exact hx.2 k hk
    · exact (hh i j hi hj hne).1 x hx
  refine ⟨J, hJI, fun i => polyH (G i), fun i _ =>
    exists_vertices (hGf i) (hc.of_isClosed_subset (hGcl i) (hGT i)), ?_, fun i hi => ?_⟩
  · refine Subset.antisymm (iUnion₂_subset fun i _ => hGT i) fun x hx => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (cov hx)
    exact mem_iUnion₂.2 ⟨i, hi, hRG i hi hxi⟩
  · -- the map on the polytope
    set W := ⋃ k ∈ J.filter (fun k => F k = F i), R k with hW
    have hWcl : IsClosed W := (Finset.finite_toSet _).isClosed_biUnion fun k hk =>
      hRcl k (hJI (Finset.mem_filter.1 hk).1)
    have h1 : interior (polyH (G i)) ⊆ W := by
      by_contra hcon
      obtain ⟨x, hx, hxW⟩ := not_subset.1 hcon
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (cov (hGT i (interior_subset hx)))
      have hne : F i ≠ F j := fun e =>
        hxW (mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hj, e.symm⟩, hxj⟩)
      rw [← reg _ (hR j (hJI hj)) (hRcl j (hJI hj)) (Finset.mem_filter.1 hj).2] at hxj
      obtain ⟨y, hy, hyj⟩ := mem_closure_iff.1 hxj _ isOpen_interior hx
      exact absurd ((interior_subset hy) (h i j) (Or.inr ⟨j, ⟨hj, hne⟩, rfl⟩))
        (not_le.2 ((hh i j hi hj hne).2 y hyj))
    have h2 : (interior (polyH (G i))).Nonempty :=
      (Finset.mem_filter.1 hi).2.mono (interior_mono (hRG i hi))
    intro x hx
    have hx : x ∈ polyH (G i) := hx
    rw [← reg _ (convex_polyH _) (hGcl i) h2] at hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (closure_minimal h1 hWcl hx)
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
    rw [hF k (hJI k1) hxk.1, k2]

end DetCofPos.Brick
