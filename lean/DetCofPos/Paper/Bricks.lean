import DetCofPos.Brick.Chart
import DetCofPos.Brick.Cocycle
import DetCofPos.Brick.Polytope
import DetCofPos.Paper.Chart

/-!
# The sphere made of bricks, and its chart

* `prop_sphere` : `prop:sphere` of the article.
* `lem_alex` : `lem:alex` of the article.

The proofs are not those of the article. The map `Brick.dmap` is a bi-Lipschitz bijection of the
space, with an absolute constant, which maps the boundary of the union of the bricks onto a surface
of the Kuhn triangulation. The chart of this surface is given by `exists_alexander`.
-/

open Set Function Metric Topology Geometry

namespace DetCofPos.Paper

open DetCofPos DetCofPos.Brick
open DetCofPos.Alexander (mapCx mapCx_space)

/-- The centre `Ψ (x)` of the brick of `x`. -/
noncomputable def brickPt (x : Lat) : Sp 3 :=
  ![(x 0 : ℝ) - x 1 / 3 - x 2 / 3, (x 1 : ℝ) - x 2 / 2, x 2]

/-- The brick `b (x) = Ψ (x) + [-1/2, 1/2]³`. -/
def brick (x : Lat) : Set (Sp 3) := {p | ∀ i, |p i - brickPt x i| ≤ 1 / 2}

/-- The union of the bricks of `A`. -/
def bricks (A : Finset Lat) : Set (Sp 3) := ⋃ x ∈ A, brick x

/-- `D` is the union of at most `L` polytopes on which `f` is affine. A polytope is the convex hull
of a finite set. -/
def PolytopeCover (L : ℝ) (D : Set (Sp 3)) (f : Sp 3 → Sp 3) : Prop :=
  ∃ I : Finset (Set (Sp 3)), (I.card : ℝ) ≤ L ∧
    (∀ C ∈ I, ∃ V : Finset (Sp 3), C = convexHull ℝ (V : Set (Sp 3))) ∧
    ⋃ C ∈ I, C = D ∧ ∀ C ∈ I, ∃ B : Sp 3 →ᵃ[ℝ] Sp 3, EqOn f B C

theorem PathConn.latConn {N : Set Lat} (h : PathConn N) : LatConn N := by
  intro s hs x hx y hy
  induction h x hx y hy with
  | refl => rfl
  | tail _ h1 ih => exact (ih h1.1).trans (hs _ h1.1 _ h1.2.1 h1.2.2)

/-! ### The scale -/

theorem ctr_eq (x : Lat) (i : Fin 3) : (ctr x i : ℝ) = 6 * brickPt x i := by
  fin_cases i
  · simp only [Fin.zero_eta, ctr_zero, brickPt, Matrix.cons_val]; push_cast; ring
  · simp only [Fin.mk_one, ctr_one, brickPt, Matrix.cons_val]; push_cast; ring
  · simp only [Fin.reduceFinMk, ctr_two, brickPt, Matrix.cons_val]; push_cast; ring

theorem mem_brick {x : Lat} {p : Sp 3} : p ∈ brick x ↔ (6 : ℝ) • p ∈ brk x := by
  refine forall_congr' fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, ctr_eq, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  constructor <;> intro h <;> linarith

theorem mem_bricks {A : Finset Lat} {p : Sp 3} : p ∈ bricks A ↔ (6 : ℝ) • p ∈ sol A := by
  simp only [bricks, sol, mem_iUnion₂, mem_brick]

/-- The dilation by `6`. -/
noncomputable def six : Sp 3 ≃ₜ Sp 3 := Homeomorph.smulOfNeZero (6 : ℝ) (by norm_num)

theorem six_apply (p : Sp 3) : six p = (6 : ℝ) • p := rfl

theorem bricks_eq (A : Finset Lat) : bricks A = six ⁻¹' sol A := by
  ext p; exact mem_bricks

theorem mem_frontier_bricks {A : Finset Lat} {p : Sp 3} :
    p ∈ frontier (bricks A) ↔ (6 : ℝ) • p ∈ bdy A := by
  rw [bricks_eq, ← six.preimage_frontier]; rfl

/-- The map from the bricks onto the ball bounded by the surface, at the scale `1 / N`. -/
noncomputable def brickMap (N : ℕ) (p : Sp 3) : Sp 3 := (N : ℝ)⁻¹ • dmap ((6 : ℝ) • p)

theorem brickMap_surj {N : ℕ} (hN : 0 < N) : Surjective (brickMap N) := by
  have n0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  intro y
  obtain ⟨q, hq⟩ := dmap_surj ((N : ℝ) • y)
  refine ⟨(6 : ℝ)⁻¹ • q, ?_⟩
  rw [brickMap, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul, hq, smul_smul,
    inv_mul_cancel₀ n0, one_smul]

theorem brickMap_biLip {R : ℝ} (hR : 1 ≤ R) (h : BiLip R dmap univ) {N : ℕ} (hN : 0 < N) :
    BiLip (N * (R * 6)) (brickMap N) univ := by
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : BiLip 6 (fun x : Sp 3 => (6 : ℝ) • x) univ :=
    biLip_smul (by norm_num) le_rfl (by norm_num)
  have h2 : BiLip (N : ℝ) (fun x : Sp 3 => (N : ℝ)⁻¹ • x) univ :=
    biLip_smul (by positivity) ((inv_le_one_of_one_le₀ n1).trans n1) (by rw [inv_inv])
  have h3 : BiLip (R * 6) (dmap ∘ fun x : Sp 3 => (6 : ℝ) • x) univ :=
    h.comp hR h1 (mapsTo_univ _ _)
  have h4 : BiLip (N * (R * 6)) ((fun x : Sp 3 => (N : ℝ)⁻¹ • x) ∘
      (dmap ∘ fun x : Sp 3 => (6 : ℝ) • x)) univ := h2.comp n1 h3 (mapsTo_univ _ _)
  have e : brickMap N = (fun x : Sp 3 => (N : ℝ)⁻¹ • x) ∘ (dmap ∘ fun x : Sp 3 => (6 : ℝ) • x) :=
    funext fun _ => rfl
  rw [e]; exact h4

/-- The surface of the Kuhn triangulation, at the scale `1 / N`. -/
theorem exists_surface {A : Finset Lat} {M N : ℕ} (hA : ∀ x ∈ A, ∀ i, |x i| ≤ M) (hN : 0 < N)
    (hMN : M + 1 ≤ N) (hne : A.Nonempty) (h1 : LatConn (A : Set Lat)) (h2 : LatConn (A : Set Lat)ᶜ)
    (hH : ∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) :
    ∃ S : SimplicialComplex ℝ (Sp 3), Alexander.IsSphCx (kuhnSub N hN) S ∧ S.space ⊆ ball 0 2 ∧
      S.space = brickMap N '' frontier (bricks A) := by
  classical
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hbox : BoxNbd A (2 * N) := boxNbd_of_abs hA (by omega)
  have hbox' : BoxNbd A N := boxNbd_of_abs hA hMN
  set D : Sp 3 ≃ₗ[ℝ] Sp 3 := LinearEquiv.smulOfNeZero ℝ (Sp 3) (N : ℝ) n0.ne' with hD
  refine ⟨mapCx D (surfCx A (2 * N)),
    Alexander.isSphCx_mapCx (isSphCx_surfCx hbox hne h1 h2 hH) D, fun x hx => ?_, ?_⟩
  · rw [mapCx_space] at hx
    have hx : (N : ℝ) • x ∈ (surfCx A (2 * N)).space := hx
    rw [← image_bdy hbox, image_bdy hbox'] at hx
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    have h3 : (N : ℝ) • x ∈ (cubeCx N).space := SimplicialComplex.mem_space_iff.2 ⟨t, ht.1, hxt⟩
    rw [cubeCx_space_eq hN, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg n0.le] at h3
    rw [mem_ball_zero_iff]
    have : ‖x‖ ≤ 1 := by
      by_contra h
      have := mul_lt_mul_of_pos_left (not_le.1 h) n0
      linarith
    linarith
  · ext x
    rw [mapCx_space]
    change (N : ℝ) • x ∈ (surfCx A (2 * N)).space ↔ _
    rw [← image_bdy hbox]
    constructor
    · rintro ⟨q, hq, e⟩
      have e6 : (6 : ℝ) • (6 : ℝ)⁻¹ • q = q := by
        rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
      refine ⟨(6 : ℝ)⁻¹ • q, mem_frontier_bricks.2 (by rwa [e6]), ?_⟩
      rw [brickMap, e6, e, smul_smul, inv_mul_cancel₀ n0.ne', one_smul]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(6 : ℝ) • p, mem_frontier_bricks.1 hp, ?_⟩
      rw [brickMap, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]

/-- **The region bounded by the boundary of the bricks.** -/
theorem union_inner_eq {A : Finset Lat} (h : bdy A ∪ inner (bdy A) = sol A) :
    frontier (bricks A) ∪ inner (frontier (bricks A)) = bricks A := by
  have h6 : BiLip 6 (fun x : Sp 3 => (6 : ℝ) • x) univ :=
    biLip_smul (by norm_num) le_rfl (by norm_num)
  have e : six '' frontier (bricks A) = bdy A := by
    rw [bricks_eq, ← six.preimage_frontier, image_preimage_eq _ six.surjective]; rfl
  have h1 : inner (bdy A) = six '' inner (frontier (bricks A)) := by
    rw [← e]; exact inner_image (by norm_num) h6 six.surjective _
  apply six.injective.image_injective
  rw [image_union, e, ← h1, h, bricks_eq, image_preimage_eq _ six.surjective]

theorem inner_union_eq {A : Finset Lat}
    (h : frontier (bricks A) ∪ inner (frontier (bricks A)) = bricks A) :
    bdy A ∪ inner (bdy A) = sol A := by
  have h6 : BiLip 6 (fun x : Sp 3 => (6 : ℝ) • x) univ :=
    biLip_smul (by norm_num) le_rfl (by norm_num)
  have e : six '' frontier (bricks A) = bdy A := by
    rw [bricks_eq, ← six.preimage_frontier, image_preimage_eq _ six.surjective]; rfl
  have h1 : inner (bdy A) = six '' inner (frontier (bricks A)) := by
    rw [← e]; exact inner_image (by norm_num) h6 six.surjective _
  rw [h1, ← e, ← image_union, h, bricks_eq, image_preimage_eq _ six.surjective]

/-! ### The pieces -/

/-- A brick is an intersection of half-spaces. -/
theorem brick_polyH (x : Lat) : ∃ H : Set ((Sp 3 →L[ℝ] ℝ) × ℝ), H.Finite ∧ brick x = polyH H := by
  refine ⟨range (fun i : Fin 3 => (ContinuousLinearMap.proj i, brickPt x i + 1 / 2)) ∪
    range fun i : Fin 3 => (-ContinuousLinearMap.proj i, -brickPt x i + 1 / 2),
    (finite_range _).union (finite_range _), ?_⟩
  ext p
  constructor
  · rintro hp _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have := (abs_le.1 (hp i)).2
      change p i ≤ brickPt x i + 1 / 2; linarith
    · have := (abs_le.1 (hp i)).1
      change -p i ≤ -brickPt x i + 1 / 2; linarith
  · intro hp i
    have h1 : p i ≤ brickPt x i + 1 / 2 := hp _ (Or.inl ⟨i, rfl⟩)
    have h2 : -p i ≤ -brickPt x i + 1 / 2 := hp _ (Or.inr ⟨i, rfl⟩)
    rw [abs_le]; constructor <;> linarith

theorem isCompact_brick (x : Lat) : IsCompact (brick x) := by
  have : brick x = six ⁻¹' brk x := by ext p; exact mem_brick
  rw [this]; exact six.isCompact_preimage.2 (isCompact_brk x)

theorem interior_brick (x : Lat) : (interior (brick x)).Nonempty := by
  refine ⟨brickPt x, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
    (ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)) fun p hp i => ?_)⟩
  exact ((dist_pi_lt_iff (by norm_num)).1 hp i).le

/-- The pieces of the composition, on one brick. -/
theorem exists_brick_pieces {A : Finset Lat} {N : ℕ} {J : Finset (Finset (Finset Lat))}
    (hJ : ∀ c ∈ J, IsCh c) (hJA : sol A = ⋃ c ∈ J, cellQ c) {f : Sp 3 → Sp 3} {L : ℝ}
    (hf : AffineCover L (brickMap N '' bricks A) f) :
    PolytopeCover (A.card * (J.card * L)) (bricks A) (f ∘ brickMap N) := by
  classical
  obtain ⟨I, i1, i2, i3, i4⟩ := hf
  -- the map is affine on a cell
  have aff : ∀ c, ∃ B : Sp 3 →ᵃ[ℝ] Sp 3, c ∈ J → ∀ p,
      (6 : ℝ) • p ∈ cellQ c → brickMap N p = B p := by
    intro c
    by_cases hc : c ∈ J
    swap
    · exact ⟨AffineMap.id ℝ _, fun h => absurd h hc⟩
    obtain ⟨m, v, hm⟩ := (hJ c hc).affOn.exists_linear (convex_convexHull ℝ _)
    refine ⟨((N : ℝ)⁻¹ • m.comp ((6 : ℝ) • LinearMap.id)).toAffineMap +
      AffineMap.const ℝ (Sp 3) ((N : ℝ)⁻¹ • v), fun _ p hp => ?_⟩
    change (N : ℝ)⁻¹ • dmap ((6 : ℝ) • p) = (N : ℝ)⁻¹ • m ((6 : ℝ) • p) + (N : ℝ)⁻¹ • v
    rw [hm _ hp, smul_add]
  choose B hB using aff
  have aff' : ∀ C, ∃ B : Sp 3 →ᵃ[ℝ] Sp 3, C ∈ I → EqOn f B C := fun C => by
    by_cases hC : C ∈ I
    · obtain ⟨B, hB⟩ := i4 C hC; exact ⟨B, fun _ => hB⟩
    · exact ⟨AffineMap.id ℝ _, fun h => absurd h hC⟩
  choose B' hB' using aff'
  let Q : Finset (Finset Lat) × Set (Sp 3) → Set (Sp 3) := fun q =>
    {p | (6 : ℝ) • p ∈ cellQ q.1 ∧ B q.1 p ∈ q.2}
  let F : Finset (Finset Lat) × Set (Sp 3) → Sp 3 →ᵃ[ℝ] Sp 3 := fun q => (B' q.2).comp (B q.1)
  have one : ∀ x ∈ A, ∃ P : Finset (Set (Sp 3)), P.card ≤ (J ×ˢ I).card ∧
      (∀ C ∈ P, ∃ V : Finset (Sp 3), C = convexHull ℝ (V : Set (Sp 3))) ∧
      ⋃ C ∈ P, C = brick x ∧ ∀ C ∈ P, ∃ B : Sp 3 →ᵃ[ℝ] Sp 3, EqOn (f ∘ brickMap N) B C := by
    intro x hx
    obtain ⟨H, hH, eH⟩ := brick_polyH x
    have hcp := isCompact_brick x
    have hin := interior_brick x
    rw [eH] at hcp hin
    have q1 : ∀ q ∈ J ×ˢ I, IsCompact (Q q) := fun q hq => by
      obtain ⟨-, h2⟩ := Finset.mem_product.1 hq
      have k1 : IsCompact (six ⁻¹' cellQ q.1) := six.isCompact_preimage.2 (isCompact_cellQ q.1)
      have k2 : IsClosed (B q.1 ⁻¹' q.2) :=
        (i2 _ h2).1.isClosed.preimage (B q.1).continuous_of_finiteDimensional
      exact k1.inter_right k2
    have q2 : ∀ q ∈ J ×ˢ I, Convex ℝ (Q q) := fun q hq => by
      obtain ⟨-, h2⟩ := Finset.mem_product.1 hq
      have k1 : Convex ℝ {p : Sp 3 | (6 : ℝ) • p ∈ cellQ q.1} :=
        (convex_convexHull ℝ (qpt '' (q.1 : Set (Finset Lat)))).is_linear_preimage
          (f := fun p : Sp 3 => (6 : ℝ) • p) (IsLinearMap.isLinearMap_smul 6)
      exact k1.inter ((i2 _ h2).2.affine_preimage (B q.1))
    have q3 : ∀ q ∈ J ×ˢ I, EqOn (f ∘ brickMap N) (F q) (Q q) := fun q hq p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
      have e := hB q.1 h1 p hp.1
      change f (brickMap N p) = B' q.2 (B q.1 p)
      rw [e]; exact hB' q.2 h2 hp.2
    have q4 : polyH H ⊆ ⋃ q ∈ J ×ˢ I, Q q := fun p hp => by
      rw [← eH] at hp
      have hpU : p ∈ bricks A := mem_iUnion₂.2 ⟨x, hx, hp⟩
      obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 (hJA ▸ mem_bricks.1 hpU)
      obtain ⟨C, hC, hpC⟩ := mem_iUnion₂.1 (i3.symm.subset (mem_image_of_mem (brickMap N) hpU))
      refine mem_iUnion₂.2 ⟨(c, C), Finset.mem_product.2 ⟨hc, hC⟩, hpc, ?_⟩
      rw [← hB c hc p hpc]; exact hpC
    obtain ⟨K, hK, P, p1, p2, p3⟩ := exists_poly_pieces q1 q2 q3 hH hcp hin q4
    refine ⟨K.image P, Finset.card_image_le.trans (Finset.card_le_card hK), fun C hC => ?_, ?_,
      fun C hC => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hC; exact p1 q hq
    · rw [Finset.set_biUnion_finset_image, p2, eH]
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hC; exact ⟨F q, p3 q hq⟩
  choose! P p1 p2 p3 p4 using one
  refine ⟨A.biUnion P, ?_, fun C hC => ?_, ?_, fun C hC => ?_⟩
  · have h1 : (A.biUnion P).card ≤ A.card * (J ×ˢ I).card :=
      Finset.card_biUnion_le_card_mul _ _ _ p1
    rw [Finset.card_product] at h1
    calc ((A.biUnion P).card : ℝ) ≤ A.card * (J.card * I.card) := by exact_mod_cast h1
      _ ≤ _ := by gcongr
  · obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.1 hC; exact p2 x hx C h
  · rw [Finset.set_biUnion_biUnion]
    exact iUnion₂_congr fun x hx => p3 x hx
  · obtain ⟨x, hx, h⟩ := Finset.mem_biUnion.1 hC; exact p4 x hx C h

/-! ### The chart -/

theorem exists_brick_chart : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ 1 ≤ e ∧ ∀ (M : ℕ) (A : Finset Lat), 1 ≤ M →
    (∀ x ∈ A, ∀ i, |x i| ≤ M) → A.Nonempty → LatConn (A : Set Lat) → LatConn (A : Set Lat)ᶜ →
    (∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) →
    ∃ g : Sp 3 → Sp 3, BiLip (Real.exp (C * (M : ℝ) ^ e)) g (bricks A) ∧
      g '' bricks A = {y | tetN y ≤ 1} ∧ g '' frontier (bricks A) = {y | tetN y = 1} ∧
      PolytopeCover (Real.exp (C * (M : ℝ) ^ e)) (bricks A) g := by
  classical
  obtain ⟨C, e, hC, he, alex⟩ := exists_alexander
  obtain ⟨R, hR, hd⟩ := exists_biLip
  obtain ⟨k, hk⟩ := exists_kuhn_card
  set K : ℝ := 729 * k + 6 * R with hKdef
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hK : 1 ≤ K := by rw [hKdef]; linarith
  refine ⟨(K + 6 + C) * 2 ^ e, e, ?_, he, fun M A hM hA hne h1 h2 hH => ?_⟩
  · have : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    nlinarith
  set N := M + 1 with hN
  have hN0 : 0 < N := by omega
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  obtain ⟨S, s1, s2, s3⟩ := exists_surface hA hN0 le_rfl hne h1 h2 hH
  obtain ⟨f, f1, f2, f3, f4⟩ := alex N hN0 S s1 s2
  have hθ := brickMap_biLip hR hd hN0
  have hθ1 : (1 : ℝ) ≤ N * (R * 6) := one_le_mul_of_one_le_of_one_le n1 (by linarith)
  have hU := union_inner_eq (bdy_union_inner h2)
  have im : S.space ∪ inner S.space = brickMap N '' bricks A := by
    rw [s3, inner_image hθ1 hθ (brickMap_surj hN0), ← image_union, hU]
  rw [im] at f1 f2 f4
  set E := Real.exp (C * (N : ℝ) ^ e) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  -- the cost
  have cost : ∀ t : ℝ, t ≤ K * (N : ℝ) ^ 6 * E →
      t ≤ Real.exp ((K + 6 + C) * 2 ^ e * (M : ℝ) ^ e) := by
    intro t ht
    have m1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have e1 : K ≤ Real.exp K := by have := Real.add_one_le_exp K; linarith
    have e2 : (N : ℝ) ≤ Real.exp N := by have := Real.add_one_le_exp (N : ℝ); linarith
    have e3 : (N : ℝ) ≤ (N : ℝ) ^ e := le_self_pow₀ n1 (by omega)
    have e4 : (1 : ℝ) ≤ (N : ℝ) ^ e := one_le_pow₀ n1
    have e5 : (N : ℝ) ^ e ≤ 2 ^ e * (M : ℝ) ^ e := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ e
      rw [hN]; push_cast; linarith
    calc t ≤ K * (N : ℝ) ^ 6 * E := ht
      _ ≤ Real.exp K * Real.exp N ^ 6 * E := by gcongr
      _ = Real.exp (K + 6 * N + C * (N : ℝ) ^ e) := by
          rw [hE, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; norm_num
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have h3 : K + 6 * N + C * (N : ℝ) ^ e ≤ (K + 6 + C) * (N : ℝ) ^ e := by nlinarith
          have h4 := mul_le_mul_of_nonneg_left e5 (by linarith : 0 ≤ K + 6 + C)
          rw [mul_assoc]; exact h3.trans h4
  obtain ⟨J, j1, j2, j3⟩ := exists_chains (boxNbd_of_abs hA (le_refl (M + 1)))
  have n6 : (N : ℝ) ≤ (N : ℝ) ^ 6 := le_self_pow₀ n1 (by norm_num)
  refine ⟨f ∘ brickMap N, ?_, ?_, ?_, ?_⟩
  · refine (f1.comp hE1 (hθ.subset (subset_univ _)) (mapsTo_image _ _)).mono
      (one_le_mul_of_one_le_of_one_le hE1 hθ1) (cost _ ?_)
    calc E * (N * (R * 6)) = (6 * R) * N * E := by ring
      _ ≤ K * (N : ℝ) ^ 6 * E := by
          gcongr; rw [hKdef]; linarith
  · rw [image_comp]; exact f2
  · rw [image_comp, ← s3]; exact f3
  · obtain ⟨I, i1, i2, i3, i4⟩ := exists_brick_pieces j2 j3 f4
    refine ⟨I, i1.trans (cost _ ?_), i2, i3, i4⟩
    have c1 : (A.card : ℝ) ≤ (3 * N) ^ 3 := by
      have : A ⊆ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) M := fun x hx =>
        Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA x hx i))
      have h3 := Finset.card_le_card this
      have h4 : (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(M : ℤ)) M).card =
          (2 * M + 1) ^ 3 := by
        simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        congr 1; omega
      rw [h4] at h3
      exact_mod_cast h3.trans (Nat.pow_le_pow_left (by omega) 3)
    have c2 : (J.card : ℝ) ≤ k * (3 * N) ^ 3 := by
      have h3 := j1.trans (hk N)
      exact_mod_cast h3.trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega) 3))
    calc (A.card : ℝ) * (J.card * E) ≤ (3 * N) ^ 3 * (k * (3 * N) ^ 3 * E) := by gcongr
      _ = 729 * k * (N : ℝ) ^ 6 * E := by ring
      _ ≤ K * (N : ℝ) ^ 6 * E := by gcongr; rw [hKdef]; linarith

/-! ### The two statements -/

/-- The boundary of the bricks is a finite union of triangles. -/
theorem frontier_triangles (A : Finset Lat) : ∃ 𝒯 : Finset (Finset (Sp 3)),
    (∀ t ∈ 𝒯, t.card = 3 ∧ AffineIndependent ℝ ((↑) : t → Sp 3)) ∧
      frontier (bricks A) = ⋃ t ∈ 𝒯, convexHull ℝ (t : Set (Sp 3)) := by
  classical
  obtain ⟨𝒯, h1, h2⟩ := bdy_triangles A
  have h6 : (6 : ℝ)⁻¹ ≠ 0 := by norm_num
  let e : Sp 3 ≃ₗ[ℝ] Sp 3 := LinearEquiv.smulOfNeZero ℝ (Sp 3) (6 : ℝ)⁻¹ h6
  refine ⟨𝒯.image fun t => t.map e.toEquiv.toEmbedding, fun t ht => ?_, ?_⟩
  · obtain ⟨t, h3, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨by rw [Finset.card_map]; exact (h1 t h3).1, ?_⟩
    refine Alexander.affineIndependent_of_combo fun w e0 e1 v hv => ?_
    rw [Finset.sum_map] at e0 e1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
    have e2 : ∑ x ∈ t, w (e x) • x = 0 := by
      apply e.injective
      rw [map_sum, map_zero]
      simp only [map_smul]; exact e1
    have k1 := affineIndependent_iff.1 (h1 t h3).2 Finset.univ (fun x => w (e x))
      (by rw [Finset.sum_coe_sort t fun x => w (e x)]; exact e0)
      (by rw [Finset.sum_coe_sort t fun x => w (e x) • x]; exact e2) ⟨u, hu⟩ (Finset.mem_univ _)
    exact k1
  · have e3 : frontier (bricks A) = e '' bdy A := by
      ext p
      rw [mem_frontier_bricks]
      constructor
      · intro hp
        exact ⟨_, hp, by change (6 : ℝ)⁻¹ • (6 : ℝ) • p = p; rw [smul_smul]; norm_num⟩
      · rintro ⟨q, hq, rfl⟩
        change (6 : ℝ) • (6 : ℝ)⁻¹ • q ∈ _
        rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]; exact hq
    rw [e3, h2, image_iUnion₂, Finset.set_biUnion_finset_image]
    refine iUnion₂_congr fun t _ => ?_
    rw [Finset.coe_map]
    exact e.toLinearMap.image_convexHull (t : Set (Sp 3))

theorem isCompact_frontier_bricks (A : Finset Lat) : IsCompact (frontier (bricks A)) := by
  have : frontier (bricks A) = six ⁻¹' bdy A := by ext p; exact mem_frontier_bricks
  rw [this]
  exact six.isCompact_preimage.2 ((isCompact_sol A).of_isClosed_subset (isClosed_bdy A)
    (bdy_subset A))

theorem frontier_subset_bricks (A : Finset Lat) : frontier (bricks A) ⊆ bricks A := fun _ hp =>
  mem_bricks.2 (bdy_subset A (mem_frontier_bricks.1 hp))

/-- **`prop:sphere`.** If `A` is finite and nonempty, if `A` and its complement are connected and if
every cocycle on `A` has a potential, then the boundary of the union `U` of the bricks of `A` is a
polyhedral sphere `P`, and `D (P) = P ∪ inner P` is `U`. -/
theorem prop_sphere {A : Finset Lat} (hne : A.Nonempty) (h1 : PathConn (A : Set Lat))
    (h2 : PathConn (A : Set Lat)ᶜ) (hH : ∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) :
    IsPolySphere (frontier (bricks A)) ∧
      frontier (bricks A) ∪ inner (frontier (bricks A)) = bricks A := by
  obtain ⟨C, e, hC, -, H⟩ := exists_brick_chart
  obtain ⟨M, hM, hA⟩ := exists_inBox A
  obtain ⟨g, g1, -, g3, -⟩ := H M A hM hA hne h1.latConn h2.latConn hH
  exact ⟨⟨frontier_triangles A, homeo_sph (Real.one_le_exp (by positivity))
    (isCompact_frontier_bricks A) (g1.subset (frontier_subset_bricks A)) g3⟩,
    union_inner_eq (bdy_union_inner h2.latConn)⟩

theorem isPreconnected_sph (r : ℝ) : IsPreconnected (sph r) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ)
  have h : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) r) :=
    isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 r
  have e1 : sph r = e '' sphere (0 : EuclideanSpace ℝ (Fin 3)) r := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.toLp 2 x, mem_sphere_zero_iff_norm.2 hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact mem_sphere_zero_iff_norm.1 hy
  rw [e1]; exact h.image _ e.continuous.continuousOn

/-- **`lem:alex`.** Let `M ≥ 1` and let `A` be a set of points of the lattice in `[-M, M]³`. Assume
that the boundary of the union `U` of the bricks of `A` is a polyhedral sphere `P` with `D (P) = U`.
Then `U` has a chart onto `K = {y | tetN y ≤ 1}`, which maps `P` onto the boundary of `K`, with a
bi-Lipschitz constant and a number of affine pieces at most `exp (C M ^ e)`. The pieces are
polytopes. -/
theorem lem_alex : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ 1 ≤ e ∧ ∀ (M : ℕ) (A : Finset Lat), 1 ≤ M →
    (∀ x ∈ A, ∀ i, |x i| ≤ M) → IsPolySphere (frontier (bricks A)) →
    frontier (bricks A) ∪ inner (frontier (bricks A)) = bricks A →
    ∃ g : Sp 3 → Sp 3, BiLip (Real.exp (C * (M : ℝ) ^ e)) g (bricks A) ∧
      g '' bricks A = {y | tetN y ≤ 1} ∧ g '' frontier (bricks A) = {y | tetN y = 1} ∧
      PolytopeCover (Real.exp (C * (M : ℝ) ^ e)) (bricks A) g := by
  classical
  obtain ⟨C, e, hC, he, H⟩ := exists_brick_chart
  refine ⟨C, e, hC, he, fun M A hM hA hS hD => ?_⟩
  obtain ⟨-, ⟨φ⟩⟩ := hS
  -- the parametrization of the boundary
  let f : Sp 3 → Sp 3 := fun x => if h : x ∈ sph 1 then (6 : ℝ) • (φ.symm ⟨x, h⟩ : Sp 3) else 0
  have hf : ∀ x (h : x ∈ sph 1), f x = (6 : ℝ) • (φ.symm ⟨x, h⟩ : Sp 3) := fun x h => dif_pos h
  have hfc : ContinuousOn f (sph 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : sph 1 => (6 : ℝ) • (φ.symm x : Sp 3) := by fun_prop
    exact this.congr fun x => (hf x x.2).symm
  have hfi : InjOn f (sph 1) := fun x hx y hy h => by
    rw [hf x hx, hf y hy] at h
    have := φ.symm.injective (Subtype.ext (smul_right_injective _ (by norm_num : (6 : ℝ) ≠ 0) h))
    exact congrArg Subtype.val this
  have him : f '' sph 1 = bdy A := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hf x hx]; exact mem_frontier_bricks.1 (φ.symm ⟨x, hx⟩).2
    · intro hp
      have e6 : (6 : ℝ) • (6 : ℝ)⁻¹ • p = p := by
        rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
      have hq : (6 : ℝ)⁻¹ • p ∈ frontier (bricks A) := mem_frontier_bricks.2 (by rwa [e6])
      refine ⟨φ ⟨_, hq⟩, (φ ⟨_, hq⟩).2, ?_⟩
      rw [hf _ (φ ⟨_, hq⟩).2, Subtype.coe_eta, φ.symm_apply_apply]; exact e6
  have hne : A.Nonempty := by
    have h1 : (![1, 0, 0] : Sp 3) ∈ sph 1 := by
      have h2 := eN_sq (![1, 0, 0] : Sp 3)
      simp only [Matrix.cons_val] at h2
      have h3 := eN_nonneg (![1, 0, 0] : Sp 3)
      change eN _ = 1
      nlinarith
    obtain ⟨-, ⟨a, -, ha⟩, -⟩ := mem_bdy.1 (him.subset (mem_image_of_mem f h1))
    exact ⟨a, ha⟩
  exact H M A hM hA hne
    (latConn_of_bdy (him ▸ (isPreconnected_sph 1).image f hfc))
    (latConn_compl (inner_union_eq hD)) (coc_of_sphere hfc hfi him)

end DetCofPos.Paper
