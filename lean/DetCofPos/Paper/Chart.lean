import DetCofPos.Paper.Ring
import DetCofPos.Paper.Net

/-!
# The polyhedral sphere and its chart

* `exists_chart` : `prop:chart` of the article.
* `exists_alexander` : the chart of a sphere of the Kuhn triangulation. It is used for `prop:chart`, and in
  `DetCofPos/Paper/Bricks.lean` for `lem:alex`.
-/

open Set Function Metric Topology Geometry

namespace DetCofPos.Paper

open DetCofPos
open DetCofPos.Alexander (mapCx mapCx_space mapCx_finite boxCx_finite)

/-- A finite complex in which every simplex is in a triangle is a union of triangles. -/
theorem exists_triangles {P : Set (Sp 3)} (h : ∃ S : SimplicialComplex ℝ (Sp 3),
    S.faces.Finite ∧ S.space = P ∧ ∀ s ∈ S.faces, ∃ t ∈ S.faces, t.card = 3 ∧ s ⊆ t) :
    ∃ 𝒯 : Finset (Finset (Sp 3)), (∀ t ∈ 𝒯, t.card = 3 ∧
      AffineIndependent ℝ ((↑) : t → Sp 3)) ∧ P = ⋃ t ∈ 𝒯, convexHull ℝ (t : Set (Sp 3)) := by
  classical
  obtain ⟨S, hS, rfl, h⟩ := h
  refine ⟨hS.toFinset.filter fun t => t.card = 3, fun t ht => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact ⟨h2, S.indep (hS.mem_toFinset.1 h1)⟩
  · ext x
    rw [SimplicialComplex.mem_space_iff, mem_iUnion₂]
    constructor
    · rintro ⟨s, hs, hx⟩
      obtain ⟨t, ht, h3, hst⟩ := h s hs
      exact ⟨t, Finset.mem_filter.2 ⟨hS.mem_toFinset.2 ht, h3⟩,
        convexHull_mono (Finset.coe_subset.2 hst) hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, hS.mem_toFinset.1 (Finset.mem_filter.1 ht).1, hx⟩

/-- The central projection of the boundary of the tetrahedron onto the unit sphere. -/
theorem homeo_sph {L : ℝ} (hL : 1 ≤ L) {P : Set (Sp 3)} (hP : IsCompact P) {f : Sp 3 → Sp 3}
    (hf : BiLip L f P) (him : f '' P = {y | tetN y = 1}) : Nonempty (P ≃ₜ sph 1) := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  have h1 : ∀ x ∈ P, tetN (f x) = 1 := fun x hx => him.subset (mem_image_of_mem f hx)
  have h0 : ∀ x ∈ P, 0 < eN (f x) := fun x hx => by
    refine eN_pos fun h => ?_
    have h2 := h1 x hx
    have h3 := isGauge_tetN.smul 0 le_rfl (f x)
    rw [zero_smul, zero_mul, ← h] at h3
    rw [h3] at h2
    exact zero_ne_one h2
  let g : Sp 3 → Sp 3 := fun x => (eN (f x))⁻¹ • f x
  have hb : BijOn g P (sph 1) := by
    refine ⟨fun x hx => ?_, fun x hx y hy e => hf.injOn hL hx hy ?_, fun y hy => ?_⟩
    · change eN _ = 1
      rw [eN_smul, abs_of_pos (inv_pos.2 (h0 x hx)), inv_mul_cancel₀ (h0 x hx).ne']
    · have e' : (eN (f x))⁻¹ • f x = (eN (f y))⁻¹ • f y := e
      have h2 := congrArg tetN e'
      rw [isGauge_tetN.smul _ (inv_pos.2 (h0 x hx)).le, isGauge_tetN.smul _
        (inv_pos.2 (h0 y hy)).le, h1 x hx, h1 y hy, mul_one, mul_one] at h2
      rw [h2] at e'
      exact smul_right_injective _ (inv_pos.2 (h0 y hy)).ne' e'
    · have h2 : eN y = 1 := hy
      have h3 : 0 < tetN y := by have := isGauge_tetN.lower y; rw [h2] at this; linarith
      obtain ⟨x, hx, e⟩ := him.symm.subset (show (tetN y)⁻¹ • y ∈ {y | tetN y = 1} by
        change tetN _ = 1
        rw [isGauge_tetN.smul _ (inv_pos.2 h3).le, inv_mul_cancel₀ h3.ne'])
      refine ⟨x, hx, ?_⟩
      simp only [g]
      rw [e, eN_smul, h2, mul_one, abs_of_pos (inv_pos.2 h3), smul_smul,
        inv_mul_cancel₀ (inv_pos.2 h3).ne', one_smul]
  have hc : ContinuousOn g P :=
    ((continuous_eN.comp_continuousOn hf.continuousOn).inv₀ fun x hx => (h0 x hx).ne').smul
      hf.continuousOn
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hb.equiv g)
    (ContinuousOn.mapsToRestrict hc hb.mapsTo)⟩

theorem _root_.DetCofPos.IsBallChart.image_sphere {L : ℝ} {P G : Set (Sp 3)} {f : Sp 3 → Sp 3}
    (h : IsBallChart L P G f) : f '' P = {y | tetN y = 1} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (h.sphere x (h.sub (Or.inl hx))).2 hx
  · intro hy
    have hy' : tetN y = 1 := hy
    obtain ⟨x, hx, rfl⟩ := h.image.symm.subset (show tetN y ≤ 2 by rw [hy']; norm_num)
    exact ⟨x, (h.sphere x hx).1 hy', rfl⟩

theorem _root_.DetCofPos.IsBallChart.image_ball {L : ℝ} {P G : Set (Sp 3)} {f : Sp 3 → Sp 3}
    (h : IsBallChart L P G f) : f '' (P ∪ inner P) = {y | tetN y ≤ 1} := by
  ext y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact ((h.sphere x (h.sub (Or.inl hx))).2 hx).le
    · exact ((h.inside x (h.sub (Or.inr hx))).2 hx).le
  · intro hy
    have hy' : tetN y ≤ 1 := hy
    obtain ⟨x, hx, rfl⟩ := h.image.symm.subset (show tetN y ≤ 2 by linarith)
    rcases hy'.lt_or_eq with h1 | h1
    · exact ⟨x, Or.inr ((h.inside x hx).1 h1), rfl⟩
    · exact ⟨x, Or.inl ((h.sphere x hx).1 h1), rfl⟩

/-- **`prop:chart`.** The neighbourhood `N_ε (F)` is `⋃ y ∈ F, ball y ε`. -/
theorem exists_chart : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ 1 ≤ e ∧ ∀ (n w : ℕ) (F : Set (Sp 3)),
    GridSphere n w F → ∃ (P G : Set (Sp 3)) (f : Sp 3 → Sp 3), IsPolySphere P ∧
      IsChart (Real.exp (C * ((3 * (115 * w + 15) * n : ℕ) : ℝ) ^ e)) P G f ∧
      (0 : Sp 3) ∈ inner P ∧
      P ∪ (G \ (P ∪ inner P)) ⊆ ⋃ y ∈ F, ball y (2 / (n : ℝ)) := by
  obtain ⟨C, a, hC, H⟩ := exists_grid_chart_near
  refine ⟨C, a + 1, hC, by omega, fun n w F h => ?_⟩
  obtain ⟨g, hg, hi, hF⟩ := h.sphere
  have hn : (100 : ℝ) ≤ n := by exact_mod_cast h.hn
  have hnn := h.pos
  have hM : (1 : ℝ) ≤ ((3 * (115 * w + 15) * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hle : Real.exp (C * ((3 * (115 * w + 15) * n : ℕ) : ℝ) ^ a) ≤
      Real.exp (C * ((3 * (115 * w + 15) * n : ℕ) : ℝ) ^ (a + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by omega)) (by linarith))
  have h1 : (1 : ℝ) ≤ Real.exp (C * ((3 * (115 * w + 15) * n : ℕ) : ℝ) ^ a) :=
    Real.one_le_exp (by positivity)
  have ez : (fun l => (((0 : Lat) l : ℤ) : ℝ) / (n : ℝ)) = 0 := by funext l; simp
  obtain ⟨P, G, f, p1, p2, p3, p4, p5, p6, I, i1, i2, i3, i4⟩ := H h.top one_pos hg hi hF
    (fun y hy z hz => by
      have h2 : ‖y‖ ≤ 0.9 := (norm_le_eN y).trans (h.size y hy).2.le
      have h3 : (2 : ℝ) / n ≤ 2 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h4 := norm_add_le (z - y) y
      rw [sub_add_cancel] at h4
      norm_num at h2 h3 hz h4 ⊢; linarith) (v := 0) (by rw [ez]; exact h.zero)
  rw [ez] at p3
  rw [h.top_F] at p2 p4
  have cP : IsCompact P := p5.compact.of_isClosed_subset p1 (subset_union_left.trans p5.sub)
  refine ⟨P, G, f, ⟨exists_triangles p6, homeo_sph h1 cP
    (p5.biLip.subset (subset_union_left.trans p5.sub)) p5.image_sphere⟩,
    ⟨p5.compact, p5.sub, p5.biLip.mono h1 hle, p5.image, p5.image_ball, p5.image_sphere,
      I, i1.trans hle, i2, i3, i4⟩, p3, union_subset p2 ?_⟩
  rintro x ⟨hx, hx'⟩
  exact (p4 hx).resolve_left hx'

/-- The barycentric subdivision of the Kuhn triangulation of `[-2, 2]³` of mesh `1 / M`. -/
noncomputable def kuhnSub (M : ℕ) (hM : 0 < M) : SimplicialComplex ℝ (Sp 3) :=
  mapCx (LinearEquiv.smulOfNeZero ℝ (Sp 3) (M : ℝ) (by exact_mod_cast hM.ne')) (cubeCx (2 * M))

/-- **The chart of a sphere of the Kuhn triangulation.** The hypothesis `IsSphCx` says that `S` is a
subcomplex of the subdivision and that it is the union of two triangulated closed discs which meet exactly in their common boundary.
The set `{y | tetN y ≤ 1}` is `K`. -/
theorem exists_alexander : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧ 1 ≤ e ∧ ∀ (M : ℕ) (hM : 0 < M)
    (S : SimplicialComplex ℝ (Sp 3)), Alexander.IsSphCx (kuhnSub M hM) S → S.space ⊆ ball 0 2 →
    ∃ g : Sp 3 → Sp 3, BiLip (Real.exp (C * (M : ℝ) ^ e)) g (S.space ∪ inner S.space) ∧
      g '' (S.space ∪ inner S.space) = {y | tetN y ≤ 1} ∧ g '' S.space = {y | tetN y = 1} ∧
      AffineCover (Real.exp (C * (M : ℝ) ^ e)) (S.space ∪ inner S.space) g := by
  classical
  obtain ⟨C, a, hC, chart⟩ := Alexander.exists_sphCx_chart
  obtain ⟨Λ, hΛ, hU⟩ := exists_kuhn_metric
  obtain ⟨c, hcard⟩ := exists_kuhn_card
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set C₁ : ℝ := 125 * c + Λ with hC₁
  have hC1 : 1 ≤ C₁ := by linarith
  refine ⟨64 + 2 * C₁ + C * C₁ ^ a, 3 * (a + 1), ?_, by omega, fun M hM S σ hS => ?_⟩
  · have : 0 ≤ C * C₁ ^ a := by positivity
    linarith
  have m1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have m0 : (0 : ℝ) < M := by linarith
  have hN : 0 < 2 * M := by omega
  set D : Sp 3 ≃ₗ[ℝ] Sp 3 := LinearEquiv.smulOfNeZero ℝ (Sp 3) (M : ℝ) m0.ne' with hD
  set T := mapCx D (cubeCx (2 * M)) with hT
  have hTf : T.faces.Finite := mapCx_finite D (Alexander.sdCx_finite (Alexander.boxCx_finite _))
  have eT : T.space = closedBall 0 2 := by
    ext x
    rw [hT, mapCx_space, Alexander.sdCx_space, boxCx_space' hN]
    change (M : ℝ) • x ∈ _ ↔ _
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg m0.le]
    push_cast
    rw [mul_comm (2 : ℝ), mul_le_mul_iff_right₀ m0]
  have hconv : Convex ℝ T.space := by rw [eT]; exact convex_closedBall _ _
  have hUT : ∀ s ∈ T.faces, UnitComparable s (Λ * M) := by
    intro s hs
    have e : s = (s.map D.toEquiv.toEmbedding).image fun x => (M : ℝ)⁻¹ • x + 0 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_map, add_zero]
      constructor
      · intro hx
        refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
        change (M : ℝ)⁻¹ • (M : ℝ) • x = x
        rw [smul_smul, inv_mul_cancel₀ m0.ne', one_smul]
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        change (M : ℝ)⁻¹ • (M : ℝ) • y ∈ s
        rwa [smul_smul, inv_mul_cancel₀ m0.ne', one_smul]
    rw [e]
    refine ((hU (2 * M)).2 _ hs).affine (by linarith) (inv_pos.2 m0) ?_ ?_ 0
    · rw [mul_assoc, mul_inv_cancel₀ m0.ne', mul_one]
    · gcongr; exact (inv_le_one_of_one_le₀ m1).trans m1
  set X : ℝ := C₁ * (M : ℝ) ^ 3 with hX
  have m3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ m1
  have m13 : (M : ℝ) ≤ (M : ℝ) ^ 3 := le_self_pow₀ m1 (by norm_num)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hC1 m3
  have hΛM : 1 ≤ Λ * M := one_le_mul_of_one_le_of_one_le hΛ m1
  have hΛX : Λ * M ≤ X := by
    rw [hX]; exact mul_le_mul (by linarith) m13 m0.le (by linarith)
  have hnum : (numTetra T : ℝ) ≤ X := by
    have k1 : numTetra T ≤ c * (2 * (2 * M) + 1) ^ 3 := by
      refine (ncard_le_ncard (fun s hs => hs.1) hTf).trans ?_
      rw [hT, Alexander.mapCx_ncard]; exact hcard _
    calc (numTetra T : ℝ) ≤ c * (2 * (2 * M) + 1) ^ 3 := by exact_mod_cast k1
      _ ≤ c * (5 * M) ^ 3 := by gcongr; linarith
      _ = 125 * c * (M : ℝ) ^ 3 := by ring
      _ ≤ _ := by
        rw [hX]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨g, hg⟩ := chart T S X (Λ * M) hX1 hΛM hΛX hTf eT hnum hUT σ hS
  obtain ⟨Q, q1, q2, q3⟩ := σ.exists_region hTf (by
    change IsPreconnected T.spaceᶜ
    rw [eT]; exact (Alexander.isSides_cube two_pos).outer) (by
    change S.space ⊆ interior T.space
    rw [eT, interior_closedBall _ two_ne_zero]; exact hS)
  have hE : IsUnionOfFaces T (S.space ∪ inner S.space) := by
    intro x hx
    have hx' : x ∈ Q.space := by rw [q2]; exact hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx'
    refine ⟨s, q1 hs, hxs, fun y hy => ?_⟩
    have := Q.convexHull_subset_space hs hy
    rw [q2] at this; exact this
  have b := Alexander.biLip_of_dist hTf hconv hΛM hUT hE hg
  set R := Real.exp (C * X ^ a) with hR
  have hR1 : 1 ≤ R := hg.one_le
  -- the cost
  have h64 : 1 ≤ 64 * (Λ * M) ^ 2 := by linarith [one_le_pow₀ hΛM (n := 2)]
  have cost : 64 * (Λ * M) ^ 2 * R ≤
      Real.exp ((64 + 2 * C₁ + C * C₁ ^ a) * (M : ℝ) ^ (3 * (a + 1))) := by
    have e1 : (64 : ℝ) ≤ Real.exp 64 := by have := Real.add_one_le_exp (64 : ℝ); linarith
    have e2 : X ≤ Real.exp X := by have := Real.add_one_le_exp X; linarith
    have n1 : 1 ≤ (M : ℝ) ^ (3 * (a + 1)) := one_le_pow₀ m1
    have n2 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ (3 * (a + 1)) := pow_le_pow_right₀ m1 (by omega)
    have n3 : X ^ a ≤ C₁ ^ a * (M : ℝ) ^ (3 * (a + 1)) := by
      rw [hX, mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m1 (by omega)) (by positivity)
    calc 64 * (Λ * M) ^ 2 * R ≤ 64 * X ^ 2 * R := by gcongr
      _ ≤ Real.exp 64 * Real.exp X ^ 2 * R := by gcongr
      _ = Real.exp (64 + 2 * X + C * X ^ a) := by
          rw [hR, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; norm_num
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          have k1 := mul_le_mul_of_nonneg_left n2 (by linarith : 0 ≤ C₁)
          have k2 := mul_le_mul_of_nonneg_left n3 (by linarith : 0 ≤ C)
          rw [hX]
          rw [hX] at k2
          nlinarith
  have hR' : R ≤ 64 * (Λ * M) ^ 2 * R := le_mul_of_one_le_left (by linarith) h64
  have b' : BiLip (64 * (Λ * M) ^ 2 * R) (fun x => g x - tetC) (S.space ∪ inner S.space) :=
    fun x hx y hy => by simp only [sub_sub_sub_cancel_right]; exact b x hx y hy
  have hb1 := one_le_mul_of_one_le_of_one_le h64 hR1
  have him : (fun x => g x - tetC) '' (S.space ∪ inner S.space) = {y | tetN y ≤ 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact mem_tetD_iff.1 (hg.image.subset (mem_image_of_mem g hx))
    · intro hy
      obtain ⟨x, hx, e⟩ := hg.image.symm.subset
        (mem_tetD_iff.2 (by rw [add_sub_cancel_right]; exact hy) : y + tetC ∈ tetD)
      exact ⟨x, hx, by simp only [e, add_sub_cancel_right]⟩
  refine ⟨fun x => g x - tetC, b'.mono hb1 cost, him, ?_, ?_⟩
  · -- the boundary
    have hc : IsCompact (S.space ∪ inner S.space) := by
      have := q3.compact; rw [q2] at this; exact this
    have hfr : ∀ x ∈ S.space ∪ inner S.space,
        (x ∈ interior (S.space ∪ inner S.space) ↔ x ∉ S.space) := fun x hx => by
      have h1 := q3.int; have h2 := q3.near_out
      rw [q2] at h1 h2
      refine ⟨fun h3 h4 => ?_, fun h3 => h1 ⟨hx, h3⟩⟩
      have h5 := h2 h4
      rw [closure_compl] at h5
      exact h5 h3
    have key : ∀ x ∈ S.space ∪ inner S.space, (tetN (g x - tetC) = 1 ↔ x ∈ S.space) := by
      intro x hx
      have h1 := image_frontier hc b'.continuousOn (b'.injOn hb1) him hx
      rw [isGauge_tetN.interior_le one_pos, hfr x hx] at h1
      have h2 : tetN (g x - tetC) ≤ 1 := him.subset (mem_image_of_mem _ hx)
      constructor
      · intro h3; by_contra h4
        exact absurd h3 (h1.2 h4 : tetN (g x - tetC) < 1).ne
      · intro h3
        exact le_antisymm h2 (not_lt.1 fun h4 => h1.1 h4 h3)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (key x (Or.inl hx)).2 hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := him.symm.subset (show y ∈ {y | tetN y ≤ 1} from le_of_eq hy)
      exact ⟨x, (key x hx).1 hy, rfl⟩
  · obtain ⟨ι, _, Q', hι, hQ, hp⟩ := hg.pieces
    refine ⟨Finset.univ.image Q', ?_, fun D hD => ?_, ?_, fun D hD => ?_⟩
    · have h1 : ((Finset.univ.image Q').card : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast Finset.card_image_le
      exact ((h1.trans hι).trans hR').trans cost
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
      exact ⟨(hp i).compact, (hp i).convex⟩
    · rw [← hQ]; ext x; simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
      obtain ⟨m, v, hm⟩ := (hp i).aff.exists_linear (hp i).convex
      refine ⟨m.toAffineMap + AffineMap.const ℝ (Sp 3) (v - tetC), fun x hx => ?_⟩
      change g x - tetC = m x + (v - tetC)
      rw [hm x hx]; abel

end DetCofPos.Paper
