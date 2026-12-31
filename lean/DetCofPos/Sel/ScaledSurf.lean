import DetCofPos.Sel.ChartSel
import DetCofPos.Sel.SurfSide
import DetCofPos.Alexander.HypG
import DetCofPos.Alexander.Shear

/-!
# The surface at the scale `1/M`, its collar and its chart

`exists_scaled_chart`: let `A` be a finite set of lattice points in the interior of the cube
`[-2M, 2M]³`, connected, with a connected complement and without first cohomology. Let `P` be the
surface of `A`, divided by `M`. If the simplices with vertices on both sides, divided by `M`, are
in the interior of `K₀`, then the ball bounded by `P`, with an outer collar in `K₀`, has a chart of
cost at most `exp (C M ^ a)`. The constants `C` and `a` are absolute.

This is the main part of step (B6) of the proof without the theorem of Bing.
-/

open Set Metric Geometry Topology

namespace DetCofPos

open Alexander (boxCx boxCx_finite boxCx_space latPt mapCx mapCx_space mapCx_finite IsSphCx)

/-- The bounded side after a homothety. -/
theorem mem_inner_smul {c : ℝ} (hc : c ≠ 0) {S : Set (Sp 3)} {x : Sp 3} :
    x ∈ inner {y | c • y ∈ S} ↔ c • x ∈ inner S := by
  let h : Sp 3 ≃ₜ Sp 3 := Homeomorph.smulOfNeZero c hc
  have e : h '' {y | c • y ∈ S}ᶜ = Sᶜ := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      exact ⟨h.symm y, fun h' => hy (by
        have h2 : h (h.symm y) ∈ S := h'
        rwa [h.apply_symm_apply] at h2), h.apply_symm_apply y⟩
  have key : x ∈ {y | c • y ∈ S}ᶜ →
      (Bornology.IsBounded (connectedComponentIn {y | c • y ∈ S}ᶜ x) ↔
        Bornology.IsBounded (connectedComponentIn Sᶜ (c • x))) := by
    intro hx
    have h1 := h.image_connectedComponentIn hx
    rw [e] at h1
    change h '' _ = connectedComponentIn Sᶜ (c • x) at h1
    rw [← h1]
    constructor
    · intro hb; exact hb.smul₀ c
    · intro hb
      have h2 := hb.smul₀ c⁻¹
      refine h2.subset fun y hy => ⟨c • y, ⟨y, hy, rfl⟩, ?_⟩
      change c⁻¹ • c • y = y
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (key h1).1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (key h1).2 h2⟩⟩

theorem mem_outer_smul {c : ℝ} (hc : c ≠ 0) {S : Set (Sp 3)} {x : Sp 3} (h : c • x ∈ outer S) :
    x ∈ outer {y | c • y ∈ S} :=
  ⟨h.1, fun hb => h.2 ((mem_inner_smul hc).1 ⟨h.1, hb⟩).2⟩

variable {A : Finset Lat}

/-- A simplex that contains a point of the surface has vertices on both sides. -/
theorem surf_face {n : ℕ} (hbox : BoxNbd A n) {x : Sp 3} (hx : x ∈ (surfCx A n).space)
    {s : Finset (Sp 3)} (hs : s ∈ (boxCx n).faces) (hxs : x ∈ convexHull ℝ (s : Set (Sp 3))) :
    (∃ p ∈ A, latPt p ∈ s) ∧ ∃ q ∉ A, latPt q ∈ s := by
  classical
  obtain ⟨hxK, he⟩ := (mem_surf_iff hbox).1 hx
  have q := quarter_le (A := ptS A) (sub_boxV n) hxK
  have mem : ∀ {v : Sp 3} {r : ℝ}, 0 < r → coord (boxCx n) x v = r → v ∈ s := fun hr e => by
    by_contra h
    rw [coord_eq_zero hs hxs h] at e; exact hr.ne e
  have pA : 0 < mxA (boxCx n) (boxV n) (ptS A) x := by linarith
  have pB : 0 < mxB (boxCx n) (boxV n) (ptS A) x := by linarith
  obtain ⟨v, hv, ev⟩ := exists_mxc pA
  obtain ⟨w, hw, ew⟩ := exists_mxc pB
  obtain ⟨hv1, z, hz, rfl⟩ := Finset.mem_filter.1 hv
  obtain ⟨z', -, rfl⟩ := exists_of_boxV (Finset.mem_filter.1 hw).1
  exact ⟨⟨z, hz, mem pA ev⟩, z', fun h => (Finset.mem_filter.1 hw).2 (mem_ptS.2 h), mem pB ew⟩

/-- **The chart of the ball bounded by the surface at the scale `1/M`.** -/
theorem exists_scaled_chart : ∃ (C : ℝ) (a : ℕ), 1 ≤ C ∧ ∀ (M : ℕ) (A : Finset Lat)
    (K₀ : Set (Sp 3)), 0 < M → BoxNbd A (2 * M) → A.Nonempty → LatConn (A : Set Lat) →
    LatConn (A : Set Lat)ᶜ → (∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) →
    K₀ ⊆ ball 0 2 →
    (∀ s ∈ (boxCx (2 * M)).faces, (∃ p ∈ A, latPt p ∈ s) → (∃ q ∉ A, latPt q ∈ s) →
      ∀ x : Sp 3, (M : ℝ) • x ∈ convexHull ℝ (s : Set (Sp 3)) → x ∈ interior K₀) →
    ∃ (P G : Set (Sp 3)) (f : Sp 3 → Sp 3), IsClosed P ∧ P ⊆ interior K₀ ∧
      (∀ p ∈ A, ((M : ℝ)⁻¹ • latPt p) ∈ inner P) ∧ G ⊆ P ∪ inner P ∪ K₀ ∧
      IsBallChart (Real.exp (C * (M : ℝ) ^ a)) P G f ∧
      (∃ S : SimplicialComplex ℝ (Sp 3), S.faces.Finite ∧ S.space = P ∧
        ∀ s ∈ S.faces, ∃ t ∈ S.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∃ I : Finset (Set (Sp 3)), (I.card : ℝ) ≤ Real.exp (C * (M : ℝ) ^ a) ∧
        (∀ C ∈ I, IsCompact C ∧ Convex ℝ C) ∧ ⋃ C ∈ I, C = P ∪ inner P ∧
        ∀ C ∈ I, ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn f A C) := by
  classical
  obtain ⟨C, a, hC, chart⟩ := Alexander.exists_sphCx_chart
  obtain ⟨Λ, hΛ, hU⟩ := exists_kuhn_metric
  obtain ⟨c, hcard⟩ := exists_kuhn_card
  set C₁ : ℝ := 125 * c + 20000 * Λ ^ 3 with hC₁
  have hΛ3 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ
  have hΛ13 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ (by norm_num)
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hC1 : 1 ≤ C₁ := by linarith
  have hA : 0 ≤ C * C₁ ^ a := by positivity
  refine ⟨66560 + 10 * C₁ + 5 * (C * C₁ ^ a), 3 * (a + 1), by linarith,
    fun M A K₀ hM hbox hne h1 h2 hH hK₀ near => ?_⟩
  have m1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have m0 : (0 : ℝ) < M := by linarith
  have hN : 0 < 2 * M := by omega
  set P : Set (Sp 3) := {x | (M : ℝ) • x ∈ (surfCx A (2 * M)).space} with hP
  set D : Sp 3 ≃ₗ[ℝ] Sp 3 := LinearEquiv.smulOfNeZero ℝ (Sp 3) (M : ℝ) m0.ne' with hD
  have hDx : ∀ x, D x = (M : ℝ) • x := fun x => rfl
  set T := mapCx D (cubeCx (2 * M)) with hT
  set R := mapCx D (surfCx A (2 * M)) with hR
  have eR : R.space = P := by ext x; exact mapCx_space D _ x
  -- the complex
  have hTf : T.faces.Finite := mapCx_finite D (Alexander.sdCx_finite (boxCx_finite _))
  have eB : ∀ x : Sp 3, (M : ℝ) • x ∈ (boxCx (2 * M)).space ↔ x ∈ closedBall (0 : Sp 3) 2 := by
    intro x
    rw [boxCx_space' hN, mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg m0.le]
    push_cast
    rw [mul_comm (2 : ℝ), mul_le_mul_iff_right₀ m0]
  have eT : T.space = closedBall 0 2 := by
    ext x
    rw [hT, mapCx_space, Alexander.sdCx_space]; exact eB x
  have hconv : Convex ℝ T.space := by rw [eT]; exact convex_closedBall _ _
  have σ : IsSphCx T R := Alexander.isSphCx_mapCx (isSphCx_surfCx hbox hne h1 h2 hH) D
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
  -- the constants
  set X : ℝ := C₁ * (M : ℝ) ^ 3 with hX
  have m3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ m1
  have m13 : (M : ℝ) ≤ (M : ℝ) ^ 3 := le_self_pow₀ m1 (by norm_num)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hC1 m3
  have hΛM : 1 ≤ Λ * M := one_le_mul_of_one_le_of_one_le hΛ m1
  have hΛX : Λ * M ≤ X := by
    rw [hX]; exact mul_le_mul (by linarith) m13 m0.le (by linarith)
  have hJX : 20000 * Λ ^ 3 * M ≤ X := by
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
  -- the position of the surface
  have face : ∀ x ∈ P, ∃ s ∈ (boxCx (2 * M)).faces, (M : ℝ) • x ∈ convexHull ℝ (s : Set (Sp 3)) ∧
      ∀ y : Sp 3, (M : ℝ) • y ∈ convexHull ℝ (s : Set (Sp 3)) → y ∈ interior K₀ := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 ((mem_surf_iff hbox).1 hx).1
    obtain ⟨p1, p2⟩ := surf_face hbox hx hs hxs
    exact ⟨s, hs, hxs, near s hs p1 p2⟩
  have hPK : P ⊆ interior K₀ := fun x hx => by
    obtain ⟨s, -, hxs, h⟩ := face x hx; exact h x hxs
  have hPb : R.space ⊆ ball 0 2 := by
    rw [eR]; exact hPK.trans (interior_subset.trans hK₀)
  -- the region
  obtain ⟨g, hg⟩ := chart T R X (Λ * M) hX1 hΛM hΛX hTf eT hnum hUT σ hPb
  obtain ⟨Q, q1, q2, q3⟩ := σ.exists_region hTf (by
    rw [eT]; exact (Alexander.isSides_cube two_pos).outer) (by
    rw [eT, interior_closedBall _ two_ne_zero]; exact hPb)
  rw [eR] at hg q2 q3
  have hE : IsUnionOfFaces T (P ∪ inner P) := by
    intro x hx
    have hx' : x ∈ Q.space := by rw [q2]; exact hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx'
    refine ⟨s, q1 hs, hxs, fun y hy => ?_⟩
    have := Q.convexHull_subset_space hs hy
    rw [q2] at this; exact this
  have cE : IsCompact (P ∪ inner P) := by
    have := q3.compact; rw [q2] at this; exact this
  have cP : IsClosed P := by
    rw [← eR]; exact (Alexander.isCompact_space (hTf.subset σ.sub)).isClosed
  -- the collar
  have hVb := sub_boxV (2 * M)
  have hKf := boxCx_finite (2 * M)
  have hKc : Convex ℝ (boxCx (2 * M)).space := by
    rw [boxCx_space' hN]; exact convex_closedBall _ _
  set J₀ := colJ (boxCx (2 * M)) (boxV (2 * M)) (ptS A) with hJ₀
  set J : Sp 3 × ℝ → Sp 3 := fun p => (M : ℝ)⁻¹ • J₀ ((M : ℝ) • p.1, p.2) with hJ
  have hMJ : ∀ p, (M : ℝ) • J p = J₀ ((M : ℝ) • p.1, p.2) := fun p => by
    simp only [hJ]; rw [smul_smul, mul_inv_cancel₀ m0.ne', one_smul]
  have ab : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → |t| ≤ 1 := fun ht => by
    rw [abs_of_nonneg ht.1]; exact ht.2
  have col : IsOuterCollar P K₀ J (20000 * Λ ^ 3 * M) := by
    refine ⟨fun x hx => ?_, fun x hx t ht => ?_, fun x hx t ht => ?_, fun x hx y hy s hs t ht => ?_⟩
    · have hx' := ((mem_surf_iff hbox).1 hx).1
      simp only [hJ, hJ₀]
      rw [colJ_zero hVb hx', smul_smul, inv_mul_cancel₀ m0.ne', one_smul]
    · obtain ⟨s, hs, hxs, h⟩ := face x hx
      refine h _ ?_
      rw [hMJ]; exact colJ_mem hVb hs hxs (ab ht)
    · obtain ⟨hx', he⟩ := (mem_surf_iff hbox).1 hx
      have ht' := ab ⟨ht.1.le, ht.2⟩
      refine mem_outer_smul m0.ne' ?_
      rw [hMJ]
      refine surf_outer hN hbox h2 fun _ => ?_
      rw [hJ₀, mxA_colJ hVb hx' ht', mxB_colJ hVb hx' ht', he]
      have q := quarter_le (A := ptS A) hVb hx'
      have d := (cden_mem (A := ptS A) hVb hx' ht').1
      refine mul_lt_mul_of_pos_left ?_ (by linarith)
      exact div_lt_div_of_pos_right (by linarith [ht.1]) (by linarith)
    · obtain ⟨hx', he⟩ := (mem_surf_iff hbox).1 hx
      obtain ⟨hy', he'⟩ := (mem_surf_iff hbox).1 hy
      have h := colJ_biLip (A := ptS A) hKf hKc hΛ (hU (2 * M)).1 hVb hx' hy' he he' (ab hs) (ab ht)
      rw [← hJ₀, ← hMJ (x, s), ← hMJ (y, t), ← smul_sub, ← smul_sub, eN_smul, eN_smul,
        abs_of_pos m0] at h
      have e0 := eN_nonneg (x - y)
      have t0 := abs_nonneg (s - t)
      have E0 := eN_nonneg (J (x, s) - J (y, t))
      have l0 : 0 < 20000 * Λ ^ 3 := by positivity
      obtain ⟨k1, k2⟩ := h
      rw [inv_mul_le_iff₀ l0] at k1
      have k3 : eN (x - y) + |s - t| ≤ M * eN (x - y) + |s - t| := by
        have := mul_le_mul_of_nonneg_right m1 e0; linarith
      constructor
      · rw [inv_mul_le_iff₀ (by positivity)]
        calc _ ≤ _ := k3
          _ ≤ _ := k1
          _ = _ := by ring
      · have k4 : eN (J (x, s) - J (y, t)) ≤ M * eN (J (x, s) - J (y, t)) :=
          le_mul_of_one_le_left E0 m1
        calc _ ≤ _ := k4.trans k2
          _ ≤ 20000 * Λ ^ 3 * (M * eN (x - y) + M * |s - t|) := by
              gcongr; exact le_mul_of_one_le_left t0 m1
          _ = _ := by ring
  -- the chart
  have b := Alexander.biLip_of_dist hTf hconv hΛM hUT hE hg
  set R' := Real.exp (C * X ^ a) with hR'
  have hR1 : 1 ≤ R' := hg.one_le
  set L := 2 * X ^ 2 * R' with hL
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX3 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have hXR : X ^ 2 ≤ X ^ 2 * R' := le_mul_of_one_le_right (by positivity) hR1
  have hRX : R' ≤ X ^ 2 * R' := le_mul_of_one_le_left (by positivity) hX3
  have hXL : X ≤ L := by rw [hL]; linarith
  have hL1 : 1 ≤ L := hX1.trans hXL
  have b' : BiLip (32 * L ^ 2) g (P ∪ inner P) := by
    refine b.mono (one_le_mul_of_one_le_of_one_le
      (by linarith [one_le_pow₀ hΛM (n := 2)]) hR1) ?_
    calc 64 * (Λ * M) ^ 2 * R' ≤ 64 * X ^ 2 * R' := by gcongr
      _ = 32 * L := by rw [hL]; ring
      _ ≤ 32 * L ^ 2 := by nlinarith
  have hl1 : 1 ≤ 20000 * Λ ^ 3 * M := one_le_mul_of_one_le_of_one_le (by linarith) m1
  have col' : IsOuterCollar P K₀ J L := ⟨col.zero, col.mem, col.pos, fun x hx y hy s hs t ht => by
    obtain ⟨k1, k2⟩ := col.lip x hx y hy s hs t ht
    have e0 : 0 ≤ eN (x - y) + |s - t| := add_nonneg (eN_nonneg _) (abs_nonneg _)
    exact ⟨le_trans (mul_le_mul_of_nonneg_right
      (inv_anti₀ (by linarith) (hJX.trans hXL)) e0) k1,
      k2.trans (mul_le_mul_of_nonneg_right (hJX.trans hXL) e0)⟩⟩
  obtain ⟨ι, _, Q', hι, hQ, hp⟩ := hg.pieces
  have hcardI : ((Finset.univ.image Q').card : ℝ) ≤ L := by
    have h1 : ((Finset.univ.image Q').card : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Finset.card_image_le
    have : R' ≤ L := by rw [hL]; linarith
    linarith
  have hcovI : ⋃ D ∈ Finset.univ.image Q', D = P ∪ inner P := by rw [← hQ]; ext x; simp
  have haffI : ∀ D ∈ Finset.univ.image Q', ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn g A D := fun D hD => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨m, v, hm⟩ := (hp i).aff.exists_linear (hp i).convex
    exact ⟨m.toAffineMap + AffineMap.const ℝ (Sp 3) v, fun x hx => hm x hx⟩
  obtain ⟨f, hf, hfg⟩ := exists_ballChart_col hL1 cP cE col' b' hg.image
    ⟨Finset.univ.image Q', hcardI, fun D hD => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
        exact (hp i).convex, hcovI, haffI⟩
  have cost : 2080 * L ^ 5 ≤ Real.exp ((66560 + 10 * C₁ + 5 * (C * C₁ ^ a)) *
      (M : ℝ) ^ (3 * (a + 1))) := by
    -- the cost
    have e1 : (66560 : ℝ) ≤ Real.exp 66560 := by have := Real.add_one_le_exp (66560 : ℝ); linarith
    have e2 : X ≤ Real.exp X := by have := Real.add_one_le_exp X; linarith
    have n1 : 1 ≤ (M : ℝ) ^ (3 * (a + 1)) := one_le_pow₀ m1
    have n2 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ (3 * (a + 1)) := pow_le_pow_right₀ m1 (by omega)
    have n3 : X ^ a ≤ C₁ ^ a * (M : ℝ) ^ (3 * (a + 1)) := by
      rw [hX, mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m1 (by omega)) (by positivity)
    calc 2080 * L ^ 5 = 66560 * X ^ 10 * R' ^ 5 := by rw [hL]; ring
      _ ≤ Real.exp 66560 * Real.exp X ^ 10 * R' ^ 5 := by gcongr
      _ = Real.exp (66560 + 10 * X + 5 * (C * X ^ a)) := by
          rw [hR', ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          norm_num
      _ ≤ Real.exp ((66560 + 10 * C₁ + 5 * (C * C₁ ^ a)) * (M : ℝ) ^ (3 * (a + 1))) := by
          refine Real.exp_le_exp.2 ?_
          have k1 := mul_le_mul_of_nonneg_left n2 (by linarith : 0 ≤ C₁)
          have k2 := mul_le_mul_of_nonneg_left n3 (by linarith : 0 ≤ C)
          rw [hX]
          rw [hX] at k2
          nlinarith
  refine ⟨P, _, f, cP, hPK, fun p hpA => ?_, ?_, IsBallChart.mono
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hL1)) hf cost,
    ⟨R, hTf.subset σ.sub, eR, fun s hs => σ.exists_tri hTf hs⟩, Finset.univ.image Q',
    (hcardI.trans ?_).trans cost, fun D hD => ?_, hcovI, fun D hD => ?_⟩
  · -- the points of `A`
    refine (mem_inner_smul m0.ne').2 ?_
    rw [smul_smul, mul_inv_cancel₀ m0.ne', one_smul]
    have hs : ({latPt p} : Finset (Sp 3)) ∈ (boxCx (2 * M)).faces := Alexander.mem_boxCx.2
      ⟨{p}, Finset.singleton_nonempty _, fun a ha b hb => by
        rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact Or.inl (Step.refl p),
        fun a ha => by
          rw [Finset.mem_singleton.1 ha]; exact hbox p hpA p (Or.inl (Step.refl p)), by simp⟩
    have hpK : latPt p ∈ (boxCx (2 * M)).space :=
      (boxCx (2 * M)).convexHull_subset_space hs (subset_convexHull ℝ _ (by simp))
    have hpA' : latPt p ∈ ptS A := mem_ptS.2 hpA
    refine surf_inner hN hbox hpK (lt_of_le_of_lt (b := 0) (mxc_le le_rfl fun v hv => ?_) ?_)
    · rw [coord_ne hs fun h => (Finset.mem_filter.1 hv).2 (by rw [h]; exact hpA')]
    · refine zero_lt_one.trans_le ?_
      rw [← coord_self hs]
      exact coord_le_mxc (Finset.mem_filter.2 ⟨hVb _ hs (by simp), hpA'⟩) _
  · refine union_subset subset_union_left ?_
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact Or.inr (interior_subset (col.mem x hx t ht))
  · nlinarith [le_self_pow₀ hL1 (n := 5) (by norm_num)]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hD
    exact ⟨(hp i).compact, (hp i).convex⟩
  · obtain ⟨A', hA'⟩ := haffI D hD
    refine ⟨A' - AffineMap.const ℝ (Sp 3) tetC, fun x hx => ?_⟩
    rw [hfg x (hcovI ▸ mem_iUnion₂.2 ⟨D, hD, hx⟩), hA' hx]
    rfl

end DetCofPos
