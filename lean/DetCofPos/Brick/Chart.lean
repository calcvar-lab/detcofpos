import DetCofPos.Brick.Map
import DetCofPos.Brick.Solid
import DetCofPos.Annulus.Ball

/-!
# The boundary of the bricks and the surface of the Kuhn triangulation

`dmap` maps the boundary of the union of the bricks of `A` onto the surface `surfCx A n`:
`image_bdy`. The boundary is a finite union of triangles: `bdy_triangles`. A bi-Lipschitz bijection
of the space commutes with `inner`: `inner_image`.
-/

open Set Metric Topology Geometry

namespace DetCofPos.Brick

variable {A : Finset Lat} {n : ℕ} {p : Sp 3}

/-- The boundary is the union of the simplices of the chains of mixed cliques. -/
theorem mem_bdy_iff : p ∈ bdy A ↔ ∃ c : Finset (Finset Lat), c.Nonempty ∧ (∀ s ∈ c, Mixed A s) ∧
    Alexander.IsChainF c ∧ p ∈ cellQ c := by
  constructor
  · intro hp
    obtain ⟨c, a, h⟩ := exists_rep p
    exact ⟨c, h.nonempty, fun s hs => (mem_bdy.1 hp).mono (h.idx_mem.2 s hs) (h.clq s hs).1,
      h.chain, h.mem_cellQ⟩
  · rintro ⟨c, -, h1, h2, h3⟩
    obtain ⟨a, a0, a1, rfl⟩ := mem_hull_image.1 h3
    have hc : IsCh c := ⟨h2, fun s hs => ⟨(h1 s hs).1, mixed_nonempty (h1 s hs)⟩⟩
    exact mem_bdy.2 (h1 _ (Finset.mem_filter.1 (hc.exists_isRep a0 a1).1.idx_mem.1).1)

/-- The solid is the union of the simplices of the chains of cliques that meet `A`. -/
theorem mem_sol_iff : p ∈ sol A ↔ ∃ c : Finset (Finset Lat), c.Nonempty ∧ IsCh c ∧
    (∀ s ∈ c, ∃ x ∈ s, x ∈ A) ∧ p ∈ cellQ c := by
  constructor
  · intro hp
    obtain ⟨c, a, h⟩ := exists_rep p
    obtain ⟨x, hx, hxA⟩ := mem_sol.1 hp
    exact ⟨c, h.nonempty, h.isCh, fun s hs => ⟨x, h.idx_mem.2 s hs hx, hxA⟩, h.mem_cellQ⟩
  · rintro ⟨c, -, h1, h2, h3⟩
    obtain ⟨a, a0, a1, rfl⟩ := mem_hull_image.1 h3
    exact mem_sol.2 (h2 _ (Finset.mem_filter.1 (h1.exists_isRep a0 a1).1.idx_mem.1).1)

/-- **The boundary is mapped onto the surface.** -/
theorem image_bdy (hbox : BoxNbd A n) : dmap '' bdy A = (surfCx A n).space := by
  classical
  ext y
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨c, h0, h1, h2, h3⟩ := mem_bdy_iff.1 hp
    have hc : IsCh c := ⟨h2, fun s hs => ⟨(h1 s hs).1, mixed_nonempty (h1 s hs)⟩⟩
    refine ⟨c.image bpt, (mem_surfCx hbox).2 ⟨c, h0, h1, h2, rfl⟩, ?_⟩
    rw [Finset.coe_image]
    exact hc.image_cellQ.subset (mem_image_of_mem _ h3)
  · rintro ⟨t, ht, hy⟩
    obtain ⟨c, h0, h1, h2, rfl⟩ := (mem_surfCx hbox).1 ht
    have hc : IsCh c := ⟨h2, fun s hs => ⟨(h1 s hs).1, mixed_nonempty (h1 s hs)⟩⟩
    rw [Finset.coe_image] at hy
    obtain ⟨p, hp, rfl⟩ := hc.image_cellQ.symm.subset hy
    exact ⟨p, mem_bdy_iff.2 ⟨c, h0, h1, h2, hp⟩, rfl⟩

theorem boxNbd_of_abs {M : ℕ} (hA : ∀ x ∈ A, ∀ i, |x i| ≤ M) (hn : M + 1 ≤ n) : BoxNbd A n := by
  intro x hx y hy i
  have h1 := abs_le.1 (hA x hx i)
  rw [abs_le]
  rcases hy with h | h <;> rcases h i with h | h <;> constructor <;> omega

/-- The chains of cliques that meet `A` are at most as many as the simplices of the cube. -/
theorem exists_chains (hbox : BoxNbd A n) : ∃ J : Finset (Finset (Finset Lat)),
    J.card ≤ (cubeCx n).faces.ncard ∧ (∀ c ∈ J, IsCh c) ∧ sol A = ⋃ c ∈ J, cellQ c := by
  classical
  have hfl : ∀ c, IsCh c → (∀ s ∈ c, ∃ x ∈ s, x ∈ A) → IsFlag n c := fun c h1 h2 =>
    ⟨h1.1, fun s hs => ⟨(h1.2 s hs).2, (h1.2 s hs).1, fun y hy => by
      obtain ⟨x, hx, hxA⟩ := h2 s hs
      exact hbox x hxA y ((h1.2 s hs).1 y hy x hx)⟩⟩
  have hfin : (cubeCx n).faces.Finite := Alexander.sdCx_finite (Alexander.boxCx_finite n)
  set J : Set (Finset (Finset Lat)) :=
    {c | c.Nonempty ∧ IsCh c ∧ ∀ s ∈ c, ∃ x ∈ s, x ∈ A} with hJ
  have hm : MapsTo (fun c : Finset (Finset Lat) => c.image bpt) J (cubeCx n).faces :=
    fun c hc => by
      have := hfl c hc.2.1 hc.2.2
      exact chain_mem hc.1 (fun s hs => this.cpt_mem hs) this.1
  have hi : InjOn (fun c : Finset (Finset Lat) => c.image bpt) J := fun c hc d hd e => by
    have h1 := hfl c hc.2.1 hc.2.2
    have h2 := hfl d hd.2.1 hd.2.2
    exact Finset.Subset.antisymm (h1.subset_of_image h2 (Finset.Subset.antisymm_iff.1 e).1)
      (h2.subset_of_image h1 (Finset.Subset.antisymm_iff.1 e).2)
  have hJf : J.Finite := Finite.of_injOn hm hi hfin
  refine ⟨hJf.toFinset, ?_, fun c hc => (hJf.mem_toFinset.1 hc).2.1, ?_⟩
  · rw [← ncard_eq_toFinset_card J hJf]
    exact ncard_le_ncard_of_injOn _ hm hi hfin
  · ext p
    rw [mem_sol_iff]
    simp only [mem_iUnion₂, hJf.mem_toFinset, hJ, mem_ofPred_eq, exists_prop, and_assoc]

/-- **The boundary is a finite union of triangles.** -/
theorem bdy_triangles (A : Finset Lat) : ∃ 𝒯 : Finset (Finset (Sp 3)),
    (∀ t ∈ 𝒯, t.card = 3 ∧ AffineIndependent ℝ ((↑) : t → Sp 3)) ∧
      bdy A = ⋃ t ∈ 𝒯, convexHull ℝ (t : Set (Sp 3)) := by
  classical
  set F : Finset (Finset (Finset Lat)) := ((mxS A 2 ×ˢ mxS A 3 ×ˢ mxS A 4).filter
    fun q => q.1 ⊆ q.2.1 ∧ q.2.1 ⊆ q.2.2).image fun q => {q.1, q.2.1, q.2.2} with hF
  have hFm : ∀ c ∈ F, c.card = 3 ∧ (∀ s ∈ c, Mixed A s) ∧ Alexander.IsChainF c := by
    intro c hc
    obtain ⟨⟨v, e, f⟩, hq, rfl⟩ := Finset.mem_image.1 hc
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hv, he, hf⟩, h1, h2⟩ := hq
    obtain ⟨v1, v2⟩ := mem_mxS.1 hv
    obtain ⟨e1, e2⟩ := mem_mxS.1 he
    obtain ⟨f1, f2⟩ := mem_mxS.1 hf
    refine ⟨Finset.card_eq_three.2 ⟨v, e, f, ?_, ?_, ?_, rfl⟩, fun s hs => ?_, fun s hs t ht => ?_⟩
    · rintro rfl; omega
    · rintro rfl; omega
    · rintro rfl; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
        first
          | exact Or.inl subset_rfl
          | exact Or.inl h1
          | exact Or.inl h2
          | exact Or.inr h1
          | exact Or.inr h2
          | exact Or.inl (h1.trans h2)
          | exact Or.inr (h1.trans h2)
  have inj : ∀ c ∈ F, ∀ s ∈ c, ∀ t ∈ c, qpt s = qpt t → s = t := fun c hc s hs t ht e => by
    rw [← idx_mixed ((hFm c hc).2.1 s hs), e, idx_mixed ((hFm c hc).2.1 t ht)]
  refine ⟨F.image fun c => c.image qpt, fun t ht => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨h1, h2, h3⟩ := hFm c hc
    refine ⟨by rw [Finset.card_image_of_injOn (inj c hc), h1], ?_⟩
    refine Alexander.affineIndependent_of_combo fun w e0 e1 v hv => ?_
    rw [Finset.sum_image (inj c hc)] at e0 e1
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
    exact IsCh.qpt_indep (c := c) ⟨h3, fun s hs => ⟨(h2 s hs).1, mixed_nonempty (h2 s hs)⟩⟩
      (w := fun s => w (qpt s)) e0 e1 s hs
  · ext p
    simp only [mem_iUnion₂, Finset.exists_mem_image, exists_prop, Finset.coe_image]
    rw [mem_bdy_iff]
    constructor
    · rintro ⟨c, h0, h1, h2, h3⟩
      obtain ⟨v, hv, e, he, f, hf, h4, h5, h6⟩ := exists_flag h0 h1 h2
      refine ⟨{v, e, f}, Finset.mem_image.2 ⟨(v, e, f), ?_, rfl⟩,
        convexHull_mono (image_mono (Finset.coe_subset.2 h6)) h3⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hv, he, hf⟩, h4, h5⟩
    · rintro ⟨c, hc, hp⟩
      obtain ⟨h1, h2, h3⟩ := hFm c hc
      exact ⟨c, Finset.card_pos.1 (by omega), h2, h3, hp⟩

/-! ### Bi-Lipschitz bijections of the space -/

/-- A bi-Lipschitz bijection of the space commutes with `inner`. -/
theorem inner_image {L : ℝ} (hL : 1 ≤ L) {f : Sp 3 → Sp 3} (hf : BiLip L f univ)
    (hs : Function.Surjective f) (S : Set (Sp 3)) : inner (f '' S) = f '' inner S := by
  have hi : Function.Injective f := fun x y h => hf.injOn hL (mem_univ x) (mem_univ y) h
  have hc : Continuous f := continuousOn_univ.1 hf.continuousOn
  let e : Sp 3 ≃ Sp 3 := Equiv.ofBijective f ⟨hi, hs⟩
  have hL0 : 0 < L := by linarith
  have two : ∀ v : Sp 3, eN v ≤ 2 * ‖v‖ := fun v => eN_le_two_of_abs fun i => norm_le_pi_norm v i
  have hc' : Continuous e.symm := by
    have : LipschitzWith (L * 2).toNNReal e.symm := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      have h1 := (hf (e.symm x) (mem_univ _) (e.symm y) (mem_univ _)).1
      have e1 : ∀ x, f (e.symm x) = x := e.apply_symm_apply
      rw [e1, e1, inv_mul_le_iff₀ hL0] at h1
      calc ‖e.symm x - e.symm y‖ ≤ eN (e.symm x - e.symm y) := norm_le_eN _
        _ ≤ L * eN (x - y) := h1
        _ ≤ L * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left (two _) hL0.le
        _ = _ := by ring
    exact this.continuous
  let H : Sp 3 ≃ₜ Sp 3 := ⟨e, hc, hc'⟩
  have hb : ∀ B : Set (Sp 3), Bornology.IsBounded (f '' B) ↔ Bornology.IsBounded B := by
    intro B
    constructor
    · intro h
      have := h.closure.isCompact_closure.image hc'
      refine this.isBounded.subset fun x hx => ⟨f x, subset_closure (subset_closure
        (mem_image_of_mem f hx)), e.symm_apply_apply x⟩
    · intro h
      exact (h.isCompact_closure.image hc).isBounded.subset (image_mono subset_closure)
  have hcompl : (f '' S)ᶜ = f '' Sᶜ := (image_compl_eq ⟨hi, hs⟩).symm
  ext y
  obtain ⟨x, rfl⟩ := hs y
  rw [hi.mem_set_image]
  simp only [inner, mem_ofPred_eq, hcompl, hi.mem_set_image]
  refine and_congr_right fun hx => ?_
  have h1 : connectedComponentIn (f '' Sᶜ) (f x) = f '' connectedComponentIn Sᶜ x :=
    (H.image_connectedComponentIn hx).symm
  rw [h1, hb]

/-- The dilations. -/
theorem biLip_smul {c L : ℝ} (hc : 0 < c) (h1 : c ≤ L) (h2 : c⁻¹ ≤ L) :
    BiLip L (fun x => c • x) univ := by
  intro x _ y _
  rw [← smul_sub, eN_smul, abs_of_pos hc]
  have hL : 0 < L := hc.trans_le h1
  exact ⟨mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hc h2) (eN_nonneg _),
    mul_le_mul_of_nonneg_right h1 (eN_nonneg _)⟩

end DetCofPos.Brick
