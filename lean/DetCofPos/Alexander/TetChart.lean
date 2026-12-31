import DetCofPos.Alexander.RatApprox
import DetCofPos.Alexander.PolyExp

/-!
# Charts of polyhedral balls on the regular tetrahedron

* `exists_tet_chart`: the regular tetrahedron `tetD` has a piecewise affine chart on the unit ball
  of `Dbl (Dbl ℝ)`.
* `ncard_faces_le`: in a triangulated convex body, the number of simplices is at most sixteen times
  the number of tetrahedra.
* `exists_sphCx_chart`, `exists_sphere_chart`: the ball bounded by a polyhedral sphere, in a
  triangulated cube with at most `X` tetrahedra and with metric constant at most `X`, has a chart on
  `tetD` of distortion at most `exp (C X ^ a)`. The constants `C` and `a` are absolute. In the first
  statement, the sphere is given as a subcomplex.
* `biLip_of_dist`: such a chart is bi-Lipschitz for the Euclidean distance.
-/

open Set Metric Geometry Function

namespace DetCofPos.Alexander

variable {T S : SimplicialComplex ℝ (Sp 3)}

/-! ### The chart of the tetrahedron -/

/-- The ball bounded by the boundary of a convex body is this body. -/
theorem IsSides.eq {A V V' : Set (Sp 3)} (h : IsSides A V) (h' : IsSides A V') : V = V' := by
  have := h.image_eq h' (g := id) continuousOn_id (injOn_id _) (image_id _)
  rwa [image_id] at this

theorem exists_tet_chart :
    ∃ (c : ℝ) (h : Sp 3 → Dbl (Dbl ℝ)), IsDist c h tetD (closedBall 0 1) := by
  have cF : ∀ y ∈ convexHull ℝ (tetF 0 : Set (Sp 3)), ∃ s ∈ range tetF,
      y ∈ convexHull ℝ (s : Set (Sp 3)) ∧ convexHull ℝ (s : Set (Sp 3)) ⊆
        convexHull ℝ (tetF 0 : Set (Sp 3)) := fun y hy => ⟨_, ⟨0, rfl⟩, hy, subset_rfl⟩
  have cR : ∀ y ∈ tetRest, ∃ s ∈ range tetF, y ∈ convexHull ℝ (s : Set (Sp 3)) ∧
      convexHull ℝ (s : Set (Sp 3)) ⊆ tetRest := by
    rintro y ⟨hy, i, hi, h⟩
    refine ⟨_, ⟨i, rfl⟩, ?_, ?_⟩
    · rw [hull_tetF]; exact ⟨hy, h⟩
    · rw [hull_tetF]; exact fun z hz => ⟨hz.1, i, hi, hz.2⟩
  have ind : ∀ s ∈ range tetF, AffineIndependent ℝ ((↑) : s → Sp 3) := by
    rintro _ ⟨i, rfl⟩; exact indep_tetF i
  have bdd : ∀ s ∈ range tetF, convexHull ℝ (s : Set (Sp 3)) ⊆ tetD := by
    rintro _ ⟨i, rfl⟩; rw [hull_tetF]; exact fun x hx => hx.1
  obtain ⟨r, hr0, hr⟩ := isCompact_tetD.isBounded.subset_ball_lt 0 (0 : Sp 3)
  obtain ⟨T, t1, t3, t2⟩ := exists_common r (finite_range tetF) ind fun s hs => by
    rw [abs_of_pos hr0]; exact ((bdd s hs).trans hr).trans ball_subset_closedBall
  rw [abs_of_pos hr0] at t3
  obtain ⟨F, f1, f2⟩ := t2 _ cF
  obtain ⟨D, d1, d2⟩ := t2 _ cR
  obtain ⟨B, dF, dD, hB⟩ := tetra_discs t1 f1 d1 f2 d2
  have σ := isSphCx_join dF dD hB
  have eS : (joinCx T F D).space = frontier tetD := by
    rw [space_of_iff fun _ => mem_joinCx f1 d1, f2, d2, frontier_eq]
  have hS : (joinCx T F D).space ⊆ ball 0 r := by
    rw [eS]; exact isCompact_tetD.isClosed.frontier_subset.trans hr
  obtain ⟨R₀, hR, hC⟩ := exists_ctrl t1
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (((2 * (3 * R₀ * (r + 1))) ^ simpW 1 / 2) ^ 4))
  obtain ⟨B', hB'⟩ := exists_nat_ge ((2 * (3 * R₀ * (r + 1))) ^ 1 / 2)
  obtain ⟨p, -, -, f, hf, -⟩ := filled_of_ctrl hr0 hR t1 t3 hC σ hS (M := M) (B := B')
    (by exact_mod_cast (le_max_left _ _).trans hM) ((le_max_right _ _).trans hM) hB'
  obtain ⟨K, -, k2, k3⟩ := σ.exists_region t1 (t3 ▸ (isSides_cube hr0).outer)
    (by rw [t3, interior_closedBall _ hr0.ne']; exact hS)
  rw [eS] at k3
  rw [← k2, k3.eq (isSides_convex isCompact_tetD (convex_convexHull ℝ _) interior_tetD_nonempty)]
    at hf
  exact ⟨_, f, hf⟩

/-! ### The number of simplices -/

/-- In a triangulated convex body, each simplex is a face of a tetrahedron. -/
theorem exists_tetra_of_convex (hT : T.faces.Finite) (hc : Convex ℝ T.space)
    (hi : (interior T.space).Nonempty) {s : Finset (Sp 3)} (hs : s ∈ T.faces) :
    ∃ u ∈ T.faces, u.card = 4 ∧ s ⊆ u := by
  have f4 : {u ∈ T.faces | u.card = 4}.Finite := hT.subset fun _ h => h.1
  let Y : Set (Sp 3) := ⋃ u ∈ {u ∈ T.faces | u.card = 4}, convexHull ℝ (u : Set (Sp 3))
  have cY : IsClosed Y := f4.isClosed_biUnion fun u _ =>
    ((Finset.finite_toSet u).isCompact_convexHull ℝ).isClosed
  have h1 : interior T.space ⊆ Y := by
    by_contra k
    obtain ⟨x, hx, hxY⟩ := not_subset.1 k
    obtain ⟨z, hz, u, hu, h4, hzu, -⟩ := exists_open_tetra hT
      (isOpen_interior.sdiff cY) ⟨x, hx, hxY⟩ (sdiff_subset.trans interior_subset)
    exact hz.2 (mem_biUnion (show u ∈ {u ∈ T.faces | u.card = 4} from ⟨hu, h4⟩) hzu)
  have h2 : T.space ⊆ Y := by
    refine subset_closure.trans ?_
    rw [← hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact closure_minimal h1 cY
  obtain ⟨u, ⟨hu, h4⟩, hb⟩ := mem_iUnion₂.1 (h2 (bar_mem_space hs))
  exact ⟨u, hu, h4, subset_of_pos hu hb (bar_openAt hs subset_rfl).2⟩

theorem ncard_faces_le (hT : T.faces.Finite) (hc : Convex ℝ T.space)
    (hi : (interior T.space).Nonempty) : T.faces.ncard ≤ numTetra T * 16 := by
  classical
  have f4 : {u ∈ T.faces | u.card = 4}.Finite := hT.subset fun _ h => h.1
  have sub : T.faces ⊆ ↑(f4.toFinset.biUnion Finset.powerset) := fun s hs => by
    obtain ⟨u, hu, h4, hsu⟩ := exists_tetra_of_convex hT hc hi hs
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨u, f4.mem_toFinset.2 ⟨hu, h4⟩, Finset.mem_powerset.2 hsu⟩)
  refine (ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset, numTetra, ncard_eq_toFinset_card _ f4]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun u hu => ?_
  rw [Finset.card_powerset, (f4.mem_toFinset.1 hu).2]
  norm_num

/-! ### The bound -/

/-- **The chart of the ball bounded by a triangulated sphere**, with a bound `exp (C X ^ a)`. The
sphere is given as a subcomplex, the union of two discs with the same boundary. -/
theorem exists_sphCx_chart : ∃ (C : ℝ) (a : ℕ), 1 ≤ C ∧
    ∀ (T S : SimplicialComplex ℝ (Sp 3)) (X Λ : ℝ), 1 ≤ X → 1 ≤ Λ → Λ ≤ X →
      T.faces.Finite → T.space = closedBall 0 2 → (numTetra T : ℝ) ≤ X →
      (∀ s ∈ T.faces, UnitComparable s Λ) → IsSphCx T S → S.space ⊆ ball 0 2 →
      ∃ g, IsDist (Real.exp (C * X ^ a)) g (S.space ∪ inner S.space) tetD := by
  obtain ⟨c, h, hh⟩ := exists_tet_chart
  obtain ⟨C₀, a₀, hC₀, bound⟩ := exists_shearBound_le
  obtain ⟨w, hw⟩ : ∃ w, w = simpW 1 := ⟨_, rfl⟩
  have w1 : 1 ≤ w := by rw [hw, simpW]; omega
  have c1 := hh.one_le
  refine ⟨C₀ * (288 ^ (4 * w)) ^ a₀ + 32 + c, 4 * w * a₀ + 1, ?_, ?_⟩
  · have : 0 ≤ C₀ * ((288 : ℝ) ^ (4 * w)) ^ a₀ := by positivity
    linarith
  intro T S X Λ hX hΛ hΛX hT eT hN hU σ hPi
  have X0 : 0 < X := by linarith
  have hC : ∀ s ∈ T.faces, Ctrl T (16 * X) s := by
    refine fun s hs => ctrl_of_unitComparable X0 hs fun v v' x x' h1 h2 => ?_
    have h3 := hU s hs v v' x x' h1 h2
    have h0 : 0 ≤ simplexDist s v v' := Real.sqrt_nonneg _
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hΛX) h0).trans h3.1,
      h3.2.trans (mul_le_mul_of_nonneg_right hΛX h0)⟩
  -- the constants
  have e : 3 * (16 * X) * (2 + 1) = 144 * X := by ring
  have q1 : (1 : ℝ) ≤ 288 * X := by linarith
  have qw : 288 * X ≤ (288 * X) ^ (4 * w) := le_self_pow₀ q1 (by omega)
  have q4 : (1 : ℝ) ≤ (288 * X) ^ (4 * w) := one_le_pow₀ q1
  have hMr : ((2 * (3 * (16 * X) * (2 + 1))) ^ simpW 1 / 2) ^ 4 = (288 * X) ^ (4 * w) / 16 := by
    rw [e, ← hw, show 2 * (144 * X) = 288 * X by ring, div_pow, ← pow_mul, mul_comm w 4]
    norm_num
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈(288 * X) ^ (4 * w) / 16⌉₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈144 * X⌉₊ := ⟨_, rfl⟩
  have M1 : (288 * X) ^ (4 * w) / 16 ≤ M := hM ▸ Nat.le_ceil _
  have M2 : (M : ℝ) ≤ (288 * X) ^ (4 * w) := by
    have := (Nat.ceil_lt_add_one (a := (288 * X) ^ (4 * w) / 16) (by positivity)).le
    rw [← hM] at this; linarith
  have M3 : 1 ≤ M := hM ▸ Nat.one_le_ceil_iff.2 (by positivity)
  have B1 : 144 * X ≤ B := hB ▸ Nat.le_ceil _
  have B2 : (B : ℝ) ≤ (288 * X) ^ (4 * w) := by
    have := (Nat.ceil_lt_add_one (a := 144 * X) (by positivity)).le
    rw [← hB] at this; linarith
  obtain ⟨p, hp, -, f, hf, -⟩ := filled_of_ctrl two_pos (by linarith : (1 : ℝ) ≤ 16 * X) hT eT hC σ
    hPi (M := M) (B := B) M3 (hMr ▸ M1)
    (by rw [e, pow_one]; linarith)
  -- the number of simplices
  have N1 : (T.faces.ncard : ℝ) ≤ 16 * X := by
    have h1 := ncard_faces_le hT (eT ▸ convex_closedBall _ _) (by
      rw [eT, interior_closedBall _ two_ne_zero]; exact nonempty_ball.2 two_pos)
    have h2 : (T.faces.ncard : ℝ) ≤ numTetra T * 16 := by exact_mod_cast h1
    linarith
  have p1 : (p : ℝ) ≤ (288 * X) ^ (4 * w) := by
    have h1 : p ≤ T.faces.ncard := hp.trans (ncard_le_ncard σ.sub hT)
    have h2 : (p : ℝ) ≤ T.faces.ncard := by exact_mod_cast h1
    linarith
  have b := bound M B p _ q4 M2 B2 p1
  obtain ⟨k, hk, -⟩ := hh.symm
  refine ⟨k ∘ f, (hk.comp hf).mono ?_⟩
  have s0 : 0 ≤ shearBound M B p := by
    have h1 := hf.one_le
    have h2 : 0 < max 2 (T.faces.ncard : ℝ) := lt_max_of_lt_left two_pos
    by_contra k
    have := mul_neg_of_neg_of_pos (not_le.1 k) h2
    linarith
  have m1 : max 2 (T.faces.ncard : ℝ) ≤ Real.exp (32 * X) := by
    have := Real.add_one_le_exp (32 * X)
    exact max_le (by linarith) (by linarith)
  have m2 : c ≤ Real.exp c := by have := Real.add_one_le_exp c; linarith
  have x1 : X ^ (4 * w * a₀) ≤ X ^ (4 * w * a₀ + 1) := pow_le_pow_right₀ hX (by omega)
  have x2 : X ≤ X ^ (4 * w * a₀ + 1) := le_self_pow₀ hX (by omega)
  have x3 : 1 ≤ X ^ (4 * w * a₀ + 1) := one_le_pow₀ hX
  calc c * (shearBound M B p * max 2 (T.faces.ncard : ℝ))
      ≤ Real.exp c * (Real.exp (C₀ * ((288 * X) ^ (4 * w)) ^ a₀) * Real.exp (32 * X)) := by
        gcongr
    _ = Real.exp (c + (C₀ * ((288 * X) ^ (4 * w)) ^ a₀ + 32 * X)) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have e1 : ((288 * X) ^ (4 * w)) ^ a₀ = ((288 : ℝ) ^ (4 * w)) ^ a₀ * X ^ (4 * w * a₀) := by
          rw [mul_pow, mul_pow, ← pow_mul X]
        rw [e1]
        have k0 : 0 ≤ C₀ * ((288 : ℝ) ^ (4 * w)) ^ a₀ := by positivity
        have k1 := mul_le_mul_of_nonneg_left x1 k0
        have k2 := mul_le_mul_of_nonneg_left x3 (by linarith : 0 ≤ c)
        linarith

/-- **The chart of the ball bounded by a polyhedral sphere**, with a bound `exp (C X ^ a)`. -/
theorem exists_sphere_chart : ∃ (C : ℝ) (a : ℕ), 1 ≤ C ∧
    ∀ (T : SimplicialComplex ℝ (Sp 3)) (P : Set (Sp 3)) (X Λ : ℝ), 1 ≤ X → 1 ≤ Λ → Λ ≤ X →
      T.faces.Finite → T.space = closedBall 0 2 → (numTetra T : ℝ) ≤ X →
      (∀ s ∈ T.faces, UnitComparable s Λ) → IsPLSphere P → P ⊆ ball 0 2 → IsUnionOfFaces T P →
      ∃ g, IsDist (Real.exp (C * X ^ a)) g (P ∪ inner P) tetD := by
  obtain ⟨C, a, hC, chart⟩ := exists_sphCx_chart
  refine ⟨C, a, hC, fun T P X Λ hX hΛ hΛX hT eT hN hU hP hPi hPT => ?_⟩
  have eP := restrict_space hPT
  have σ : IsSphCx T (restrict T P) := IsPLSphere.isSphCx (eP.symm ▸ hP) hT fun _ hs => hs.1
  have h := chart T (restrict T P) X Λ hX hΛ hΛX hT eT hN hU σ (eP.symm ▸ hPi)
  rwa [eP] at h

/-! ### The Euclidean distance -/

/-- **A chart of small distortion is bi-Lipschitz.** `E` is a union of simplices of a triangulated
convex body, and the image is convex. -/
theorem biLip_of_dist {K : SimplicialComplex ℝ (Sp 3)} {Λ R : ℝ} (hfin : K.faces.Finite)
    (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ) (hU : ∀ s ∈ K.faces, UnitComparable s Λ)
    {E : Set (Sp 3)} (hE : IsUnionOfFaces K E) {g : Sp 3 → Sp 3} (hg : IsDist R g E tetD) :
    BiLip (64 * Λ ^ 2 * R) g E := by
  have hR := hg.one_le
  have hΛ0 : 0 < Λ := by linarith
  have two : ∀ v : Sp 3, eN v ≤ 2 * ‖v‖ := fun v => eN_le_two_of_abs fun i => norm_le_pi_norm v i
  have hEK : E ⊆ K.space := fun x hx => by
    obtain ⟨s, hs, h1, -⟩ := hE x hx
    exact K.convexHull_subset_space hs h1
  have hR1 : R ≤ Λ ^ 2 * R := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hΛ)
  intro x hx y hy
  constructor
  · -- the inverse map is Lipschitz on the tetrahedron
    obtain ⟨k, hk, kl, -⟩ := hg.symm
    obtain ⟨ι, _, Q, -, hQ, hp⟩ := hk.pieces
    have h := lip_of_cover (X := Sp 3) (I := (univ : Set ι)) finite_univ (C := Q)
      (fun i _ => (hp i).compact.isClosed) (convex_convexHull ℝ _ : Convex ℝ tetD)
      (by rw [biUnion_univ]; exact hQ.symm.subset) (F := k) (L := R) (by linarith)
      (fun i _ u hu v hv => by
        rw [dist_eq_norm]
        exact ((hp i).le u hu.1 v hv.1).trans
          (mul_le_mul_of_nonneg_left (norm_le_eN _) (by linarith)))
      (hg.mapsTo hx) (hg.mapsTo hy)
    rw [dist_eq_norm, kl hx, kl hy] at h
    rw [inv_mul_le_iff₀ (by positivity)]
    calc eN (x - y) ≤ 2 * ‖x - y‖ := two _
      _ ≤ 2 * (R * eN (g x - g y)) := by gcongr
      _ = 2 * R * eN (g x - g y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (eN_nonneg _)
  · -- on one simplex
    have one : ∀ s ∈ K.faces, convexHull ℝ (s : Set (Sp 3)) ⊆ E →
        ∀ u ∈ convexHull ℝ (s : Set (Sp 3)), ∀ v ∈ convexHull ℝ (s : Set (Sp 3)),
          eN (g u - g v) ≤ 2 * R * eN (u - v) := by
      intro s _ hsE u hu v hv
      obtain ⟨ι, _, Q, -, hQ, hp⟩ := hg.pieces
      have h := lip_of_cover (X := Sp 3) (I := (univ : Set ι)) finite_univ (C := Q)
        (fun i _ => (hp i).compact.isClosed) (convex_convexHull ℝ (s : Set (Sp 3)))
        (by rw [biUnion_univ, hQ]; exact hsE) (F := g) (L := R) (by linarith)
        (fun i _ u hu v hv => by
          rw [dist_eq_norm]
          exact ((hp i).le u hu.1 v hv.1).trans
            (mul_le_mul_of_nonneg_left (norm_le_eN _) (by linarith))) hu hv
      rw [dist_eq_norm] at h
      calc _ ≤ 2 * ‖g u - g v‖ := two _
        _ ≤ 2 * (R * eN (u - v)) := by gcongr
        _ = _ := by ring
    by_cases h : 8 * Λ * eN (x - y) < 1
    · obtain ⟨s, hs, t, ht, w, z, hsp, htp, b1, b2, b3, b4, d1, d2⟩ :=
        exists_commonWeights hfin hconv hΛ hU (hEK hx) (hEK hy) h
      have mem : ∀ {x : Sp 3} {s : Finset (Sp 3)}, (∀ v ∈ s, 0 < coord K x v) → x ∈ E →
          convexHull ℝ (s : Set (Sp 3)) ⊆ E := by
        intro x s hsp hxE
        obtain ⟨r, hr, hxr, hrE⟩ := hE x hxE
        have hsr : s ⊆ r := fun v hv => by
          by_contra h; exact (hsp v hv).ne' (coord_eq_zero hr hxr h)
        exact (convexHull_mono (Finset.coe_subset.2 hsr)).trans hrE
      have k1 := one s hs (mem hsp hx) x b1.mem z b2.mem
      have k2 := one t ht (mem htp hy) z b3.mem y b4.mem
      have k3 := (hU s hs _ _ _ _ b1 b2).2
      have k4 := (hU t ht _ _ _ _ b3 b4).2
      calc eN (g x - g y) ≤ eN (g x - g z) + eN (g z - g y) := eN_sub_le _ _ _
        _ ≤ 2 * R * (Λ * (16 * Λ * eN (x - y))) + 2 * R * (Λ * (16 * Λ * eN (x - y))) := by
            refine add_le_add (k1.trans ?_) (k2.trans ?_)
            · exact mul_le_mul_of_nonneg_left (k3.trans (by gcongr)) (by linarith)
            · exact mul_le_mul_of_nonneg_left (k4.trans (by gcongr)) (by linarith)
        _ = _ := by ring
    · push Not at h
      have hE0 := eN_nonneg (x - y)
      calc eN (g x - g y) ≤ 2 := eN_sub_le_of_mem_tetD (hg.mapsTo hx) (hg.mapsTo hy)
        _ ≤ 2 * (8 * Λ * eN (x - y)) := by linarith
        _ = 16 * (Λ * 1 * 1) * eN (x - y) := by ring
        _ ≤ 64 * (Λ * Λ * R) * eN (x - y) := by gcongr; norm_num
        _ = _ := by ring

end DetCofPos.Alexander
