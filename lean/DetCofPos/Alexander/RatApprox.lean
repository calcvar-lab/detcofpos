import DetCofPos.Alexander.PLSphere
import DetCofPos.Alexander.ShearFill
import DetCofPos.Alexander.Unit
import DetCofPos.Alexander.SidesImage

/-!
# A sphere with arbitrary vertices

`filled_of_ctrl`: the bound of `shear_filled` for a triangulated sphere with arbitrary real
vertices, in a controlled triangulation of a cube. The vertices of the sphere are moved to rational
points by a small Lipschitz perturbation of the identity, which is affine on each simplex.
-/

open Set Metric Geometry Function

namespace DetCofPos.Alexander

variable {T S : SimplicialComplex ℝ (Sp 3)}

/-! ### A cube and its boundary -/

/-- The boundary of a convex body has two sides. -/
theorem isSides_convex {C : Set (Sp 3)} (kC : IsCompact C) (vC : Convex ℝ C)
    (hC : (interior C).Nonempty) : IsSides (frontier C) C := by
  have e : C \ frontier C = interior C := self_sdiff_frontier C
  have h := vC.closure_interior_eq_closure_of_nonempty_interior hC
  refine ⟨kC, kC.isClosed.frontier_subset, e.subset, ?_, ?_, ?_,
    isPreconnected_compl_of_convex kC vC⟩
  · rw [e, h]; exact frontier_subset_closure
  · rw [frontier_eq_closure_inter_closure]; exact inter_subset_right
  · rw [e]; exact vC.interior.isPreconnected

theorem isSides_cube {r : ℝ} (hr : 0 < r) :
    IsSides (sphere (0 : Sp 3) r) (closedBall 0 r) := by
  rw [← frontier_closedBall _ hr.ne']
  refine isSides_convex (isCompact_closedBall _ _) (convex_closedBall _ _) ?_
  rw [interior_closedBall _ hr.ne']
  exact nonempty_ball.2 hr

/-! ### Moving the vertices -/

/-- The displacement with the value `u v` at the vertex `v`. -/
noncomputable def disp (T : SimplicialComplex ℝ (Sp 3)) (V : Finset (Sp 3)) (u : Sp 3 → Sp 3)
    (x : Sp 3) : Sp 3 := ∑ v ∈ V, coord T x v • u v

variable {V : Finset (Sp 3)} {u : Sp 3 → Sp 3} {R₀ ε : ℝ}

theorem disp_eq (hV : ∀ s ∈ T.faces, s ⊆ V) {s : Finset (Sp 3)} (hs : s ∈ T.faces) {x : Sp 3}
    (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) : disp T V u x = ∑ v ∈ s, coord T x v • u v :=
  (Finset.sum_subset (hV s hs) fun v _ hv => by rw [coord_eq_zero hs hx hv, zero_smul]).symm

theorem disp_vertex (hV : ∀ s ∈ T.faces, s ⊆ V) {v : Sp 3} (hv : {v} ∈ T.faces) :
    disp T V u v = u v := by
  have h : v ∈ convexHull ℝ (({v} : Finset (Sp 3)) : Set (Sp 3)) :=
    subset_convexHull ℝ _ (by simp)
  have h1 := (coord_weight hv h).sum
  rw [Finset.sum_singleton] at h1
  rw [disp_eq hV hv h, Finset.sum_singleton, h1, one_smul]

theorem disp_affOn (hV : ∀ s ∈ T.faces, s ⊆ V) {s : Finset (Sp 3)} (hs : s ∈ T.faces) :
    AffOn (fun x => x + disp T V u x) (convexHull ℝ (s : Set (Sp 3))) := by
  intro x hx y hy a b ha hb hab
  have hz := (convex_convexHull ℝ (s : Set (Sp 3))) hx hy ha hb hab
  dsimp only
  rw [disp_eq hV hs hz, disp_eq hV hs hx, disp_eq hV hs hy, smul_add, smul_add, Finset.smul_sum,
    Finset.smul_sum]
  have : ∑ v ∈ s, coord T (a • x + b • y) v • u v =
      ∑ v ∈ s, a • coord T x v • u v + ∑ v ∈ s, b • coord T y v • u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [coord_affine hs hx hy ha hb hab, add_smul, mul_smul, mul_smul]
  rw [this]; abel

/-- The displacement is Lipschitz. -/
theorem disp_lip (hT : T.faces.Finite) (hc : Convex ℝ T.space) (hV : ∀ s ∈ T.faces, s ⊆ V)
    (hR : 0 ≤ R₀) (hC : ∀ s ∈ T.faces, Ctrl T R₀ s) (hε : 0 ≤ ε) (hu : ∀ v, ‖u v‖ ≤ ε) {x y : Sp 3}
    (hx : x ∈ T.space) (hy : y ∈ T.space) :
    ‖disp T V u x - disp T V u y‖ ≤ 2 * (R₀ * ε) * ‖x - y‖ := by
  have h := lip_of_cover (X := Sp 3) hT (C := fun s => convexHull ℝ (s : Set (Sp 3)))
    (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed) hc (subset_refl T.space)
    (F := disp T V u) (L := R₀ * ε) (by positivity) (by
      intro s hs x hx y hy
      rw [dist_eq_norm, disp_eq hV hs hx.1, disp_eq hV hs hy.1, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ v ∈ s, |coord T x v - coord T y v| * ε := by
            refine norm_sum_le_of_le _ fun v _ => ?_
            rw [← sub_smul, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hu v) (abs_nonneg _)
        _ = (∑ v ∈ s, |coord T x v - coord T y v|) * ε := (Finset.sum_mul _ _ _).symm
        _ ≤ (R₀ * ‖x - y‖) * ε :=
            mul_le_mul_of_nonneg_right (hC s hs x hx.1 y hy.1).2 hε
        _ ≤ (R₀ * eN (x - y)) * ε := by gcongr; exact norm_le_eN _
        _ = _ := by ring) hx hy
  rw [dist_eq_norm] at h
  have h5 : eN (x - y) ≤ 2 * ‖x - y‖ := eN_le_two_of_abs fun i => norm_le_pi_norm (x - y) i
  calc _ ≤ _ := h
    _ ≤ R₀ * ε * (2 * ‖x - y‖) := by gcongr
    _ = _ := by ring

/-- The displacement vanishes on the boundary of the cube, if it vanishes at the vertices of this
boundary. -/
theorem disp_sphere {r : ℝ} (eT : T.space = closedBall 0 r) (hV : ∀ s ∈ T.faces, s ⊆ V)
    (hu : ∀ v, ‖v‖ = r → u v = 0) {x : Sp 3} (hx : ‖x‖ = r) : disp T V u x = 0 := by
  have hxT : x ∈ T.space := eT ▸ mem_closedBall_zero_iff.2 hx.le
  obtain ⟨s, hs, hw, hp⟩ := exists_carrier hxT
  have hxs := hw.mem
  rw [disp_eq hV hs hxs]
  have le : ∀ v ∈ s, ‖v‖ ≤ r := fun v hv => mem_closedBall_zero_iff.1 (eT ▸
    T.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [hu v ?_, smul_zero]
  refine le_antisymm (le v hv) (not_lt.1 fun hlt => ?_)
  have : ‖x‖ < r := by
    calc ‖x‖ = ‖∑ v ∈ s, coord T x v • v‖ := by rw [hw.bary]
      _ ≤ ∑ v ∈ s, coord T x v * ‖v‖ := norm_sum_le_of_le _ fun v _ => by
          rw [norm_smul, Real.norm_of_nonneg (hw.nonneg v)]
      _ < ∑ v ∈ s, coord T x v * r := Finset.sum_lt_sum
          (fun v hv => mul_le_mul_of_nonneg_left (le v hv) (hw.nonneg v))
          ⟨v, hv, mul_lt_mul_of_pos_left hlt ((hp v).2 hv)⟩
      _ = r := by rw [← Finset.sum_mul, hw.sum, one_mul]
  exact this.ne hx

/-! ### The bound -/

/-- **The bound for a triangulated sphere with arbitrary vertices** in a controlled triangulation of
a cube. -/
theorem filled_of_ctrl {r : ℝ} (hr : 0 < r) (hR : 1 ≤ R₀) (hT : T.faces.Finite)
    (eT : T.space = closedBall 0 r) (hC : ∀ s ∈ T.faces, Ctrl T R₀ s) (σ : IsSphCx T S)
    (hS : S.space ⊆ ball 0 r) {M B : ℕ} (hM : 1 ≤ M)
    (hMq : ((2 * (3 * R₀ * (r + 1))) ^ simpW 1 / 2) ^ 4 ≤ M)
    (hBq : (2 * (3 * R₀ * (r + 1))) ^ 1 / 2 ≤ B) :
    ∃ p ≤ S.faces.ncard, Filled (Dbl ℝ) (shearBound M B p * max 2 (T.faces.ncard : ℝ) * 8)
      (shearBound M B p * max 2 (T.faces.ncard : ℝ)) (inside S.space) S.space := by
  classical
  set V : Finset (Sp 3) := hT.toFinset.biUnion id with hVdef
  have hV : ∀ s ∈ T.faces, s ⊆ V := fun s hs v hv =>
    Finset.mem_biUnion.2 ⟨s, hT.mem_toFinset.2 hs, hv⟩
  have vx : ∀ X : SimplicialComplex ℝ (Sp 3), ∀ s ∈ X.faces, ∀ v ∈ s, {v} ∈ X.faces :=
    fun X s hs v hv => X.down_closed hs (Finset.singleton_subset_iff.2 hv) ⟨v, by simp⟩
  -- the rational approximation of the vertices
  obtain ⟨q, q1, q2⟩ : ∃ q : ℕ, 2 * R₀ ≤ q ∧ (q : ℝ) ≤ 3 * R₀ :=
    ⟨⌈2 * R₀⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
  have q0 : (0 : ℝ) < q := by linarith
  let u : Sp 3 → Sp 3 := fun v =>
    if v ∈ S.space then fun l => (round (q * v l) : ℝ) / q - v l else 0
  have hu : ∀ v, ‖u v‖ ≤ 1 / (2 * q) := by
    intro v
    simp only [u]
    split_ifs
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
      have h := abs_sub_round ((q : ℝ) * v l)
      rw [abs_sub_comm] at h
      have e : (round ((q : ℝ) * v l) : ℝ) / q - v l = (round ((q : ℝ) * v l) - q * v l) / q := by
        field_simp
      rw [Real.norm_eq_abs, e, abs_div, abs_of_pos q0, div_le_div_iff₀ q0 (by positivity)]
      nlinarith
    · rw [norm_zero]; positivity
  have hu0 : ∀ v, ‖v‖ = r → u v = 0 := fun v hv => if_neg fun h =>
    (mem_ball_zero_iff.1 (hS h)).ne hv
  set f : Sp 3 → Sp 3 := fun x => x + disp T V u x with hf
  have fV : ∀ v, {v} ∈ T.faces → v ∈ S.space → ∀ l, f v l = (round ((q : ℝ) * v l) : ℝ) / q := by
    intro v hv hvS l
    simp only [hf]
    rw [disp_vertex hV hv]
    simp only [u, if_pos hvS, Pi.add_apply]; ring
  -- the estimates
  have cT : Convex ℝ T.space := eT ▸ convex_closedBall _ _
  have lip : ∀ x ∈ T.space, ∀ y ∈ T.space,
      ‖disp T V u x - disp T V u y‖ ≤ 1 / 2 * ‖x - y‖ := fun x hx y hy => by
    refine (disp_lip hT cT hV (by linarith) hC (by positivity) hu hx hy).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [show 2 * (R₀ * (1 / (2 * (q : ℝ)))) = R₀ / q by field_simp, div_le_iff₀ q0]
    linarith
  have fsub : ∀ x y, f x - f y = (x - y) + (disp T V u x - disp T V u y) := fun x y => by
    simp only [hf]; abel
  have up : ∀ x ∈ T.space, ∀ y ∈ T.space, ‖f x - f y‖ ≤ 2 * ‖x - y‖ := fun x hx y hy => by
    rw [fsub]
    have := lip x hx y hy
    have := norm_add_le (x - y) (disp T V u x - disp T V u y)
    have := norm_nonneg (x - y)
    linarith
  have lo : ∀ x ∈ T.space, ∀ y ∈ T.space, ‖x - y‖ ≤ 2 * ‖f x - f y‖ := fun x hx y hy => by
    have h1 := lip x hx y hy
    have h2 := norm_sub_le (f x - f y) (disp T V u x - disp T V u y)
    rw [fsub x y, add_sub_cancel_right, ← fsub x y] at h2
    linarith
  have hc : ContinuousOn f T.space :=
    (LipschitzOnWith.of_dist_le_mul (K := 2) fun x hx y hy => by
      rw [dist_eq_norm, dist_eq_norm]; exact up x hx y hy).continuousOn
  have hi : InjOn f T.space := fun x hx y hy e => by
    have := lo x hx y hy
    rw [e, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have haff : ∀ s ∈ T.faces, AffOn f (convexHull ℝ (s : Set (Sp 3))) := fun s hs =>
    disp_affOn hV hs
  -- the image of the cube
  have fs : ∀ x, ‖x‖ = r → f x = x := fun x hx => by
    simp only [hf]; rw [disp_sphere eT hV hu0 hx, add_zero]
  have fT : f '' T.space = closedBall 0 r := by
    rw [eT] at hc hi ⊢
    refine (isSides_cube hr).image_eq (isSides_cube hr) hc hi ?_
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [fs x (mem_sphere_zero_iff_norm.1 hx)]; exact hx
    · exact fun hy => ⟨y, hy, fs y (mem_sphere_zero_iff_norm.1 hy)⟩
  have ST : S.space ⊆ T.space := space_mono σ.sub
  have TsS : IsPreconnected T.spaceᶜ := eT ▸ (isSides_cube hr).outer
  -- the image of the sphere
  let T₀ := imgCx T f hi haff
  have eT₀ : T₀.space = closedBall 0 r := (imgCx_space (hi := hi) (ha := haff)).trans fT
  have fT₀ : T₀.faces.Finite := imgCx_finite hT
  have inv : ∀ x ∈ T.space, invFunOn f T.space (f x) = x := fun x hx =>
    hi.leftInvOn_invFunOn hx
  obtain ⟨P, π, eP⟩ := σ.image hT fT₀ (H := f) (G := invFunOn f T.space) (hc.mono ST)
    ((continuousOn_of_leftInv (isCompact_space hT) hc inv).mono (image_mono ST))
    (fun x hx => inv x (ST hx)) fun K hK => by
      have hKT := hK.trans σ.sub
      refine ⟨imgCx K f (hi.mono (space_mono hKT)) fun s hs => haff s (hKT hs), ?_, imgCx_space⟩
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hKT hs, rfl⟩
  have back : ∀ s ∈ P.faces, ∃ t ∈ S.faces, t.image f = s := by
    intro s hs
    obtain ⟨t, ht, e₀⟩ := π.sub hs
    refine ⟨t, mem_of_bar σ.sub ht ?_, by
      rw [← e₀]; congr; exact Subsingleton.elim _ _⟩
    have hb := bar_mem (T.nonempty_of_mem_faces ht)
    have h1 : f (bar t) ∈ f '' S.space := by
      rw [← eP]
      refine P.convexHull_subset_space hs ?_
      rw [← e₀, (haff t ht).hull_image]
      exact mem_image_of_mem f hb
    obtain ⟨x, hx, e⟩ := h1
    rwa [← hi (ST hx) (T.convexHull_subset_space ht hb) e]
  have card : P.faces.ncard ≤ S.faces.ncard := by
    have fS := hT.subset σ.sub
    refine (ncard_le_ncard (t := (fun t : Finset (Sp 3) => t.image f) '' S.faces) ?_
      (fS.image _)).trans (ncard_image_le fS)
    intro s hs
    obtain ⟨t, ht, e⟩ := back s hs
    exact ⟨t, ht, e⟩
  -- the interior
  have fin : ∀ x ∈ ball (0 : Sp 3) r, f x ∈ ball (0 : Sp 3) r := by
    intro x hx
    have hxT : x ∈ T.space := eT ▸ ball_subset_closedBall hx
    have h1 := mem_closedBall_zero_iff.1 (fT.subset (mem_image_of_mem f hxT))
    refine mem_ball_zero_iff.2 (lt_of_le_of_ne h1 fun h => ?_)
    have h2 : f x ∈ T.space := eT ▸ mem_closedBall_zero_iff.2 h1
    have h3 := hi h2 hxT (fs (f x) h)
    rw [h3] at h
    exact (mem_ball_zero_iff.1 hx).ne h
  have hPi : P.space ⊆ interior T₀.space := by
    rw [eT₀, interior_closedBall _ hr.ne', eP]
    rintro _ ⟨x, hx, rfl⟩
    exact fin x (hS hx)
  have hQ : 3 * R₀ ≤ 3 * R₀ * (r + 1) := by nlinarith
  have wP : ∀ s ∈ P.faces, ∀ w ∈ s, ∀ l, Wt (3 * R₀ * (r + 1)) 1 (w l) := by
    intro s hs w hw l
    obtain ⟨t, ht, rfl⟩ := back s hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have hvS : v ∈ S.space := S.convexHull_subset_space ht (subset_convexHull ℝ _ hv)
    have hvl : |v l| ≤ r := (norm_le_pi_norm v l).trans (mem_ball_zero_iff.1 (hS hvS)).le
    refine Wt.of_ratio (round ((q : ℝ) * v l)) q (by exact_mod_cast q0)
      (by exact_mod_cast q2.trans hQ) ?_ ?_
    · have h := abs_sub_round ((q : ℝ) * v l)
      rw [abs_sub_comm] at h
      have h2 := abs_sub_abs_le_abs_sub (round ((q : ℝ) * v l) : ℝ) (q * v l)
      have h3 : |(q : ℝ) * v l| ≤ 3 * R₀ * r := by
        rw [abs_mul, abs_of_pos q0]
        exact mul_le_mul q2 hvl (abs_nonneg _) (by linarith)
      nlinarith
    · rw [fV v (vx T t (σ.sub ht) v hv) hvS l]; push_cast; field_simp
  have F := shear_filled (k := 1) (by nlinarith) fT₀
    (by rw [eT₀]; exact (isSides_cube hr).outer) π hPi wP hM hMq hBq
  refine ⟨_, card, ?_⟩
  -- back to the given sphere
  obtain ⟨K, k1, k2, k3⟩ := σ.exists_region hT TsS
    (by rw [eT, interior_closedBall _ hr.ne']; exact hS)
  obtain ⟨K', -, l2, l3⟩ := π.exists_region fT₀ (by rw [eT₀]; exact (isSides_cube hr).outer) hPi
  have KT := space_mono k1
  have fK : f '' inside S.space = inside P.space := by
    rw [← k2, ← l2]
    exact k3.image_eq l3 (hc.mono KT) (hi.mono KT) eP.symm
  have D : IsDist (max 2 T.faces.ncard) f (inside S.space) (inside P.space) := by
    have fK' := hT.subset k1
    have : Fintype K.faces := fK'.fintype
    refine ⟨le_max_of_le_left (by norm_num), hi.mono (k2 ▸ KT), fK, ?_⟩
    obtain ⟨e⟩ : Nonempty (K.faces ≃ Fin (Fintype.card K.faces)) := ⟨Fintype.equivFin _⟩
    refine ⟨Fin (Fintype.card K.faces), inferInstance,
      fun i => convexHull ℝ ((e.symm i).1 : Set (Sp 3)), ?_, ?_, fun i => ?_⟩
    · refine le_max_of_le_right ?_
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact_mod_cast ncard_le_ncard k1 hT
    · rw [← k2, e.symm.surjective.iUnion_comp fun s : K.faces =>
        convexHull ℝ ((s : Finset (Sp 3)) : Set (Sp 3)), iUnion_coe_set]
      rfl
    · have hs := k1 (e.symm i).2
      have sT := T.convexHull_subset_space hs
      refine ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _, haff _ hs,
        fun x hx y hy => (up x (sT hx) y (sT hy)).trans ?_,
        fun x hx y hy => (lo x (sT hx) y (sT hy)).trans ?_⟩ <;>
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  obtain ⟨k, hk, kl, -⟩ := D.symm
  have G := F.image hk
  have e : k '' P.space = S.space := by
    rw [eP, image_image]
    refine (image_congr fun x hx => ?_).trans (image_id _)
    exact kl (Or.inl hx)
  rwa [e] at G

end DetCofPos.Alexander
