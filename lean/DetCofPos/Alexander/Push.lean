import DetCofPos.Alexander.Star

/-!
# Pushing a disc into a triangulated ball

`K` is a finite simplicial complex, `F` a subcomplex. `lens A B f` is `A × {0}` together with the
region under the graph of `f` on `B`.

* `isPW_beta`: a sum of functions `beta K σ` is piecewise affine, with a number of pieces that does
  not depend on the number of terms. The simplices have at most four vertices.
* `exists_push_vertex`: if `link K σ` has a chart (`LinkChart`), then `K.space` is homeomorphic to
  `lens K.space F.space f`, where `f` is `beta K σ`. The map is `x ↦ (x, f x)` on `F` and
  `x ↦ (x, 0)` where `f` vanishes.
* `exists_push`: the same for the sum of the functions `beta K σ`, where `σ` is in a finite set `S`.
  The constant is `(∏ σ ∈ S, pushConst κ (P σ) R n) * n`, where `P σ` is the distortion of the chart
  of `link K σ`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- `A × {0}` and the region under the graph of `f` on `B`. -/
def lens (A B : Set E) (f : E → ℝ) : Set (Dbl E) := (fun x => pt x 0) '' A ∪ under B f

theorem IsPW.mono {n n' R R' : ℝ} {u : E → ℝ} {B : Set E} (h : IsPW n R u B) (hn : n ≤ n')
    (hR : R ≤ R') : IsPW n' R' u B := by
  obtain ⟨ι, i, Q, c, u, p⟩ := h
  exact ⟨ι, i, Q, c.trans hn, u, fun i => ⟨(p i).1, (p i).2.1, (p i).2.2.1, fun x hx y hy =>
    ((p i).2.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))⟩⟩

/-- The function `c (1 - ‖w‖)` on the unit ball. -/
theorem isPW_norm {κ c : ℝ} (hW : IsPolyNorm κ W) (hc : 0 ≤ c) :
    IsPW κ c (fun w : W => c * (1 - ‖w‖)) (closedBall 0 1) := by
  obtain ⟨-, ι, i, K, hn, hK, hp⟩ := hW
  refine ⟨ι, i, K, hn, hK, fun i => ⟨(hp i).1, (hp i).2.1, ?_, ?_⟩⟩
  · intro x hx y hy a b ha hb hab
    have := (hp i).2.2 x hx y hy a b ha hb hab
    dsimp only at this ⊢
    rw [this]
    simp only [smul_eq_mul]
    linear_combination -c * hab
  · intro x _ y _
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, show 1 - ‖x‖ - (1 - ‖y‖) = ‖y‖ - ‖x‖ by ring,
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hc

variable {K F : SimplicialComplex ℝ E} {σ : Finset E} {P R n κ₀ : ℝ} {κ : E → W}

/-- The order of the four coordinates `c`, encoded by `b`. -/
def OrdBy (b : Fin 4 × Fin 4 → Bool) (c : Fin 4 → ℝ) : Prop :=
  ∀ p q, if b (p, q) then c p ≤ c q else c q ≤ c p

/-- **A sum of functions `beta`**, on a union of faces. The number of pieces does not depend on the
number of terms: a face is cut according to the order of its coordinates. -/
theorem isPW_beta (hK : K.faces.Finite) (h4 : ∀ s ∈ K.faces, s.card ≤ 4) (hR : 0 ≤ R)
    (hc : ∀ s ∈ K.faces, Ctrl K R s) (hF : F.faces ⊆ K.faces) (hn : (K.faces.ncard : ℝ) ≤ n)
    (S : Finset (Finset E)) (hS : ∀ σ ∈ S, σ.Nonempty) (p : Finset E → Prop) :
    IsPW (65536 * n) (S.card * (4 * R)) (fun x => ∑ σ ∈ S, beta K σ x)
      {x | ∃ s ∈ F.faces, p s ∧ x ∈ convexHull ℝ (s : Set E)} := by
  classical
  obtain ⟨ι, i, C, c, u, q⟩ := isCells_faces hK (fun s => s ∈ F.faces ∧ p s) id hn
  have henum : ∀ i, ∃ g : Fin 4 → E, (∀ k, g k ∈ C i) ∧ ∀ v ∈ C i, ∃ k, g k = v := by
    intro i
    obtain ⟨v₀, hv₀⟩ := K.nonempty_of_mem_faces (q i).1
    have hcard := h4 _ (q i).1
    refine ⟨fun k => if h : k.1 < (C i).card then ((C i).equivFin.symm ⟨k.1, h⟩).1 else v₀,
      fun k => ?_, fun v hv => ?_⟩
    · dsimp only
      split_ifs with h
      · exact ((C i).equivFin.symm ⟨k.1, h⟩).2
      · exact hv₀
    · have h1 := ((C i).equivFin ⟨v, hv⟩).2
      refine ⟨⟨((C i).equivFin ⟨v, hv⟩).1, by omega⟩, ?_⟩
      dsimp only
      rw [dif_pos h1]
      simp
  choose g hg hg' using henum
  -- the cells
  set Z : ι × (Fin 4 × Fin 4 → Bool) → Set E := fun j =>
    {x ∈ convexHull ℝ (C j.1 : Set E) | OrdBy j.2 fun k => coord K x (g j.1 k)} with hZ
  have hcont : ∀ j, ∀ k, ContinuousOn (fun x => coord K x (g j k)) (convexHull ℝ (C j : Set E)) :=
    fun j k => continuousOn_coord_hull (q j).1 _
  have hcpt : ∀ j : ι, IsCompact (convexHull ℝ (C j : Set E)) := fun j =>
    (Finset.finite_toSet _).isCompact_convexHull ℝ
  refine ⟨ι × (Fin 4 × Fin 4 → Bool), inferInstance, Z, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    have : (Fintype.card (Fin 4 × Fin 4 → Bool) : ℝ) = 65536 := by
      rw [Fintype.card_fun]; norm_num
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_left c (by norm_num)
  · refine Subset.antisymm ?_ ?_
    · refine iUnion_subset fun j x hx => ?_
      exact ⟨_, (q j.1).2.1, (q j.1).2.2, hx.1⟩
    · rintro x ⟨s, hs, hps, hx⟩
      have h1 : x ∈ ⋃ i, convexHull ℝ ((id (C i) : Finset E) : Set E) := by
        rw [u]; exact ⟨s, hF hs, ⟨hs, hps⟩, hx⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      refine mem_iUnion.2 ⟨(j, fun k => decide (coord K x (g j k.1) ≤ coord K x (g j k.2))),
        hj, fun k l => ?_⟩
      by_cases h : coord K x (g j k) ≤ coord K x (g j l)
      · simp [h]
      · simp [h, (not_le.1 h).le]
  · rintro ⟨j, b⟩
    have hjK := (q j).1
    -- two points of a cell have a common smallest coordinate
    have hmin : ∀ σ : Finset E, σ.Nonempty → σ ⊆ C j → ∀ x ∈ Z (j, b), ∀ y ∈ Z (j, b),
        ∃ v ∈ σ, (∀ w ∈ σ, coord K x v ≤ coord K x w) ∧ ∀ w ∈ σ, coord K y v ≤ coord K y w := by
      intro σ hσ hσC x hx y hy
      obtain ⟨v, hv, hvm⟩ := Finset.exists_min_image σ (coord K x) hσ
      obtain ⟨w, hw, hwm⟩ := Finset.exists_min_image σ (coord K y) hσ
      obtain ⟨k, rfl⟩ := hg' j v (hσC hv)
      obtain ⟨l, rfl⟩ := hg' j w (hσC hw)
      have h1 := hx.2 k l
      have h2 := hy.2 k l
      dsimp only at h1 h2
      by_cases hb : b (k, l)
      · rw [if_pos hb] at h1 h2
        exact ⟨_, hv, hvm, fun z hz => h2.trans (hwm z hz)⟩
      · rw [if_neg hb] at h1 h2
        exact ⟨_, hw, fun z hz => h1.trans (hvm z hz), hwm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hcl : ∀ k l, IsClosed {x ∈ convexHull ℝ (C j : Set E) |
          if b (k, l) then coord K x (g j k) ≤ coord K x (g j l)
          else coord K x (g j l) ≤ coord K x (g j k)} := by
        intro k l
        by_cases hb : b (k, l)
        · simp only [hb, if_true]
          exact (hcpt j).isClosed.isClosed_le (hcont j k) (hcont j l)
        · simp only [hb, Bool.false_eq_true, if_false]
          exact (hcpt j).isClosed.isClosed_le (hcont j l) (hcont j k)
      have e : Z (j, b) = convexHull ℝ (C j : Set E) ∩ ⋂ k, ⋂ l,
          {x ∈ convexHull ℝ (C j : Set E) | if b (k, l) then coord K x (g j k) ≤ coord K x (g j l)
          else coord K x (g j l) ≤ coord K x (g j k)} := by
        ext x
        simp only [mem_inter_iff, mem_iInter]
        exact ⟨fun h => ⟨h.1, fun k l => ⟨h.1, h.2 k l⟩⟩, fun h => ⟨h.1, fun k l => (h.2 k l).2⟩⟩
      rw [e]
      exact (hcpt j).inter_right (isClosed_iInter fun k => isClosed_iInter fun l => hcl k l)
    · rintro x hx y hy a a' ha ha' haa
      refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha ha' haa, fun k l => ?_⟩
      have h1 := hx.2 k l
      have h2 := hy.2 k l
      dsimp only at h1 h2 ⊢
      rw [coord_combo hjK hx.1 hy.1 ha ha' haa, coord_combo hjK hx.1 hy.1 ha ha' haa]
      by_cases hb : b (k, l)
      · rw [if_pos hb] at h1 h2 ⊢
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 ha')
      · rw [if_neg hb] at h1 h2 ⊢
        exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 ha')
    · intro x hx y hy a a' ha ha' haa
      dsimp only
      rw [smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hxy := convex_convexHull ℝ _ hx.1 hy.1 ha ha' haa
      by_cases hσC : σ ⊆ C j
      · obtain ⟨v, hv, h1, h2⟩ := hmin σ (hS σ hσ) hσC x hx y hy
        have h3 : ∀ w, coord K (a • x + a' • y) w = a * coord K x w + a' * coord K y w := fun w =>
          coord_combo hjK hx.1 hy.1 ha ha' haa w
        rw [beta_eq hv h1, beta_eq hv h2, beta_eq hv fun w hw => ?_, h3]
        · ring
        · rw [h3, h3]
          exact add_le_add (mul_le_mul_of_nonneg_left (h1 w hw) ha)
            (mul_le_mul_of_nonneg_left (h2 w hw) ha')
      · rw [beta_zero_of_not_subset hjK hxy hσC, beta_zero_of_not_subset hjK hx.1 hσC,
          beta_zero_of_not_subset hjK hy.1 hσC]
        ring
    · intro x hx y hy
      dsimp only
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (4 * R * ‖x - y‖) fun σ _ => ?_).trans_eq ?_
      · refine (beta_lip (hc _ hjK) hjK hx.1 hy.1).trans ?_
        have : ((C j).card : ℝ) ≤ 4 := by exact_mod_cast h4 _ hjK
        gcongr
      · rw [nsmul_eq_mul]; ring

theorem space_eq : F.space = {x | ∃ s ∈ F.faces, True ∧ x ∈ convexHull ℝ (s : Set E)} := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  simp

theorem space_mono (hF : F.faces ⊆ K.faces) : F.space ⊆ K.space := fun x hx => by
  obtain ⟨s, hs, h⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact SimplicialComplex.mem_space_iff.2 ⟨s, hF hs, h⟩

/-- The constant of one push. -/
noncomputable def pushOne (κ P R n : ℝ) : ℝ := 2425 * κ ^ 3 * P ^ 2 * R ^ 5 * n ^ 5

/-- **The push across one simplex.** -/
theorem exists_push_vertex [Nontrivial W] (hW : IsPolyNorm κ₀ W) (hK : K.faces.Finite)
    (hF : F.faces ⊆ K.faces) (hR : 1 ≤ R) (hc : ∀ s ∈ K.faces, Ctrl K R s)
    (hn : (K.faces.ncard : ℝ) ≤ n) (hn1 : 1 ≤ n) (hσF : σ ∈ F.faces)
    (hβ : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
      |beta K σ x - beta K σ y| ≤ R * ‖x - y‖)
    (hu : IsPW n R (fun x => beta K σ x) (star F σ)) (h : LinkChart K F σ P κ) :
    ∃ θ : E → Dbl E, IsDist (pushOne κ₀ P R n) θ K.space
        (lens K.space F.space fun x => beta K σ x) ∧
      (∀ x ∈ F.space, θ x = pt x (beta K σ x)) ∧
      ∀ x ∈ K.space, beta K σ x = 0 → θ x = pt x 0 := by
  have hσ := hF hσF
  have hP := h.dist.one_le
  have hκ : 1 ≤ κ₀ := by linarith [hW.1]
  have hne := h.nonempty
  have hneF : (link F σ).Nonempty := by
    obtain ⟨z, hz⟩ := NormedSpace.sphere_nonempty (x := (0 : W)).2 zero_le_one
    rw [← h.bdry] at hz
    exact hz.imp fun _ h => h.1
  have hFfin : F.faces.Finite := hK.subset hF
  have hFn : (F.faces.ncard : ℝ) ≤ n := le_trans (by exact_mod_cast ncard_le_ncard hF hK) hn
  set D := 5 * P * R ^ 2 * n with hD
  have hs := star_chart hK hR hc hn hn1 hσ hβ h
  rw [← hD] at hs
  have hD1 := hs.one_le
  have hstar : star F σ ⊆ star K σ := star_mono hF
  -- the star in `F`
  have hgr : starMap K σ κ '' star F σ = graph W 1 := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨r, ⟨r0, r1⟩, k, hk, rfl⟩ := (mem_star_iff hσF hneF).1 hx
      rw [starMap_join hσ κ (link_mono hF hk) r0 r1]
      have h1 : ‖κ k‖ = 1 := mem_sphere_zero_iff_norm.1 (h.bdry ▸ mem_image_of_mem κ hk)
      have h2 : ‖r • κ k‖ = r := by rw [norm_smul, h1, mul_one, Real.norm_of_nonneg r0]
      exact ⟨by rw [pt_fst, h2]; exact r1, by rw [pt_fst, pt_snd, h2, one_mul]⟩
    · rintro ⟨h1, h2⟩
      have h0 := norm_nonneg q.fst
      obtain ⟨k, hk, e⟩ : ∃ k ∈ link F σ, ‖q.fst‖ • κ k = q.fst := by
        rcases h0.eq_or_lt with h3 | h3
        · obtain ⟨k, hk⟩ := hneF
          exact ⟨k, hk, by rw [← h3, zero_smul, norm_eq_zero.1 h3.symm]⟩
        · have h4 : ‖q.fst‖⁻¹ • q.fst ∈ sphere (0 : W) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h3.ne']
          rw [← h.bdry] at h4
          obtain ⟨k, hk, e⟩ := h4
          exact ⟨k, hk, by rw [e, smul_smul, mul_inv_cancel₀ h3.ne', one_smul]⟩
      refine ⟨_, (mem_star_iff hσF hneF).2 ⟨_, ⟨h0, h1⟩, k, hk, rfl⟩, ?_⟩
      rw [starMap_join hσ κ (link_mono hF hk) h0 h1]
      exact dbl_ext e (by rw [pt_snd, h2, one_mul])
  have hht : ∀ x ∈ star F σ, beta K σ x = 1 - ‖(starMap K σ κ x).fst‖ := fun x hx => by
    have h1 : starMap K σ κ x ∈ graph W 1 := hgr ▸ mem_image_of_mem _ hx
    have h2 : beta K σ x = (starMap K σ κ x).snd := rfl
    rw [h2, h1.2, one_mul]
  -- the chart of the star in `F` onto the disc
  have hp : IsDist (κ₀ * (D * n)) (fun x => (starMap K σ κ x).fst) (star F σ) (closedBall 0 1) := by
    have h1 := hs.restrict hstar (isCells_star hFfin hFn) hn1
    rw [hgr] at h1
    obtain ⟨g, hg, hgl, -⟩ := (lift_isDist hW (σ := 1) (by norm_num)).symm
    refine (hg.comp h1).congr fun x hx => ?_
    have h2 : starMap K σ κ x ∈ graph W 1 := hgr ▸ mem_image_of_mem _ hx
    have h3 : starMap K σ κ x = lift 1 (starMap K σ κ x).fst := dbl_ext rfl h2.2
    change g (starMap K σ κ x) = _
    rw [h3]
    exact hgl (mem_closedBall_zero_iff.2 h2.1)
  have ho := hp.over hu hu (fun x _ => beta_nonneg K σ x) hn1 hR
  -- the chart of the enlarged star
  obtain ⟨g₀, hg₀, hg₀l, -⟩ := ((isCells_star (σ := σ) hK hn).zero hn1).symm
  have h1 := hs.comp hg₀
  have e1 : ∀ x ∈ star K σ, (starMap K σ κ ∘ g₀) (pt x 0) = starMap K σ κ x := fun x hx =>
    congrArg (starMap K σ κ) (hg₀l hx)
  obtain ⟨Φ, hΦ, p₁, p₂⟩ := h1.glue ho (by
    rintro _ ⟨⟨x, hx, rfl⟩, h2⟩
    have h2 : x ∈ star F σ := h2.1
    dsimp only
    rw [e1 x hx]
    exact dbl_ext rfl (by change beta K σ x = beta K σ x + 0; ring)) (by
    rintro q ⟨⟨hq, -⟩, y, ⟨hy, hy0, hy1⟩, rfl⟩
    have hq : ‖(starMap K σ κ y.fst).fst‖ + |beta K σ y.fst + y.snd| ≤ 1 := hq
    rw [abs_of_nonneg (add_nonneg (beta_nonneg _ _ _) hy0), hht _ hy] at hq
    have h3 : y.snd = 0 := by linarith
    refine ⟨pt y.fst 0, ⟨mem_image_of_mem _ (hstar hy), hy, le_rfl, beta_nonneg _ _ _⟩, ?_⟩
    rw [e1 _ (hstar hy)]
    exact dbl_ext rfl (by
      change beta K σ y.fst = beta K σ y.fst + y.snd
      rw [h3, add_zero]))
  have himg : half W 1 ∪ (fun q : Dbl E => pt (starMap K σ κ q.fst).fst (beta K σ q.fst + q.snd))
      '' under (star F σ) (fun x => beta K σ x) =
      under (closedBall 0 1) fun z : W => 2 * (1 - ‖z‖) := by
    ext q
    constructor
    · rintro (⟨h2, h3⟩ | ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩)
      · rw [one_mul] at h3
        rw [abs_of_nonneg h3] at h2
        exact ⟨mem_closedBall_zero_iff.2 (by linarith), h3, by linarith⟩
      · have h4 := hht _ hy
        refine ⟨hp.mapsTo hy, add_nonneg (beta_nonneg _ _ _) hy0, ?_⟩
        change beta K σ y.fst + y.snd ≤ 2 * (1 - ‖(starMap K σ κ y.fst).fst‖)
        linarith
    · rintro ⟨h2, h3, h4⟩
      have h5 := mem_closedBall_zero_iff.1 h2
      rcases le_total q.snd (1 - ‖q.fst‖) with h6 | h6
      · exact Or.inl ⟨by rw [abs_of_nonneg h3]; linarith, by linarith⟩
      · right
        rw [← hp.image] at h2
        obtain ⟨x, hx, e⟩ := h2
        have h7 := hht x hx
        have e : (starMap K σ κ x).fst = q.fst := e
        rw [e] at h7
        refine ⟨pt x (q.snd - (1 - ‖q.fst‖)), ⟨hx, ?_, ?_⟩, dbl_ext e ?_⟩
        · change 0 ≤ q.snd - (1 - ‖q.fst‖); linarith
        · change q.snd - (1 - ‖q.fst‖) ≤ beta K σ x; linarith
        · change beta K σ x + (q.snd - (1 - ‖q.fst‖)) = q.snd; linarith
  rw [himg] at hΦ
  have hhalf : half W 1 = under (closedBall 0 1) fun z : W => 1 * (1 - ‖z‖) := by
    ext q
    constructor
    · rintro ⟨h2, h3⟩
      rw [one_mul] at h3
      rw [abs_of_nonneg h3] at h2
      exact ⟨mem_closedBall_zero_iff.2 (by linarith), h3, by linarith⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨by rw [abs_of_nonneg h3]; linarith, by linarith⟩
  have hball : ∀ z ∈ closedBall (0 : W) 1, 0 ≤ 1 - ‖z‖ := fun z hz => by
    linarith [mem_closedBall_zero_iff.1 hz]
  obtain ⟨T, hT, t₀, t₁⟩ := squash (M := 2) ((isPW_norm hW zero_le_one).mono le_rfl one_le_two)
    (isPW_norm hW zero_le_two) hκ one_le_two one_le_two
    (fun z hz => by linarith [hball z hz]) (fun z hz => by linarith [hball z hz])
    (fun z hz => by linarith [hball z hz])
  rw [← hhalf] at hT
  obtain ⟨Ψ, hΨ, hΨl, -⟩ := hΦ.symm
  have hθ := hΨ.comp (hT.comp hs)
  -- the values on `F` and on the link
  have v₁ : ∀ x ∈ star F σ, (Ψ ∘ T ∘ starMap K σ κ) x = pt x (beta K σ x) := by
    intro x hx
    have hm : pt x (beta K σ x) ∈ under (star F σ) fun x => beta K σ x :=
      ⟨hx, beta_nonneg _ _ _, le_rfl⟩
    have h2 : starMap K σ κ x = pt (starMap K σ κ x).fst (1 * (1 - ‖(starMap K σ κ x).fst‖)) :=
      dbl_ext rfl (by rw [pt_snd, one_mul, ← hht x hx]; rfl)
    change Ψ (T (starMap K σ κ x)) = _
    rw [h2, t₁ _ (hp.mapsTo hx), ← hΨl (Or.inr hm), p₂ hm]
    refine congrArg Ψ (dbl_ext rfl ?_)
    change 2 * (1 - ‖(starMap K σ κ x).fst‖) = beta K σ x + beta K σ x
    rw [← hht x hx]; ring
  have v₂ : ∀ x ∈ link K σ, (Ψ ∘ T ∘ starMap K σ κ) x = pt x 0 := by
    intro x hx
    have hxs := link_subset_star hx
    have hm : pt x 0 ∈ (fun x => pt x 0) '' star K σ := mem_image_of_mem (fun x => pt x (0 : ℝ)) hxs
    have h2 : starMap K σ κ x = pt (starMap K σ κ x).fst 0 := dbl_ext rfl (beta_link hx)
    have h3 : (starMap K σ κ x).fst ∈ closedBall (0 : W) 1 := by
      have := (hs.mapsTo hxs).1
      rw [mem_closedBall_zero_iff]
      linarith [abs_nonneg (starMap K σ κ x).snd]
    change Ψ (T (starMap K σ κ x)) = _
    rw [h2, t₀ _ h3, ← h2, ← e1 x hxs, ← p₁ hm]
    exact hΨl (Or.inl hm)
  -- the rest of the complex
  obtain ⟨ι, i, C, c, u, q⟩ := isCells_faces hK (fun s => ¬ σ ⊆ s) id hn
  have hY : IsCells n {x | ∃ s ∈ K.faces, ¬ σ ⊆ s ∧ x ∈ convexHull ℝ ((id s : Finset E) : Set E)} :=
    ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset E) : Set E), c, u,
      fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩
  set Y := {x | ∃ s ∈ K.faces, ¬ σ ⊆ s ∧ x ∈ convexHull ℝ ((id s : Finset E) : Set E)} with hYdef
  have hY0 : ∀ x ∈ Y, beta K σ x = 0 := fun x ⟨s, hs, hw, hx⟩ => beta_zero_of_not_subset hs hx hw
  have hU : star K σ ∪ Y = K.space := by
    ext x
    rw [SimplicialComplex.mem_space_iff]
    constructor
    · rintro (⟨s, hs, _, hx⟩ | ⟨s, hs, _, hx⟩) <;> exact ⟨s, hs, hx⟩
    · rintro ⟨s, hs, hx⟩
      by_cases hw : σ ⊆ s
      · exact Or.inl ⟨s, hs, hw, hx⟩
      · exact Or.inr ⟨s, hs, hw, hx⟩
  obtain ⟨θ, hθ', q₁, q₂⟩ := hθ.glue (hY.zero hn1)
    (fun x hx => v₂ x (mem_link_of_beta hσ hne hx.1 (hY0 x hx.2))) (by
      rintro _ ⟨hq, x, hx, rfl⟩
      have hxs : x ∈ star K σ := by
        rcases hq with ⟨y, hy, e⟩ | hq
        · have e : y = x := by
            have h1 := congrArg (fun q : Dbl E => q.fst) e
            exact h1
          exact e ▸ hy
        · exact hstar hq.1
      exact ⟨x, ⟨hxs, hx⟩, v₂ x (mem_link_of_beta hσ hne hxs (hY0 x hx))⟩)
  have hFv : ∀ x ∈ K.space, beta K σ x = 0 → θ x = pt x 0 := by
    intro x hx h0
    rcases hU.symm ▸ hx with h1 | h1
    · rw [q₁ h1]; exact v₂ x (mem_link_of_beta hσ hne h1 h0)
    · exact q₂ h1
  refine ⟨θ, ?_, ?_, hFv⟩
  · have e : (fun x => pt x 0) '' star K σ ∪ under (star F σ) (fun x => beta K σ x) ∪
        (fun x => pt x 0) '' Y = lens K.space F.space fun x => beta K σ x := by
      rw [lens, ← hU, image_union]
      ext q
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr ⟨star_subset h1.1, h1.2⟩
        · exact Or.inl (Or.inr h1)
      · rintro ((h1 | h1) | ⟨h1, h2, h3⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h1
        · by_cases h0 : beta K σ q.fst = 0
          · have h4 : q = pt q.fst 0 := dbl_ext rfl (le_antisymm (h0 ▸ h3) h2)
            rcases hU.symm ▸ space_mono hF h1 with h5 | h5
            · exact Or.inl (Or.inl ⟨_, h5, h4.symm⟩)
            · exact Or.inr ⟨_, h5, h4.symm⟩
          · exact Or.inl (Or.inr ⟨mem_star_of_beta hF h1 h0, h2, h3⟩)
    rw [hU, e] at hθ'
    refine hθ'.mono ?_
    have hD0 : 0 < D := by linarith
    have hn3 : 1 ≤ n ^ 3 := one_le_pow₀ hn1
    have k1 : D * n + 3 * (κ₀ * (D * n)) * R * n ^ 2 ≤ 4 * (κ₀ * D * R * n ^ 3) := by
      have : D * n * 1 ≤ D * n * (κ₀ * R * n ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hκ hR)
          (one_le_pow₀ hn1)
      nlinarith
    have k2 : n ≤ κ₀ ^ 3 * D ^ 2 * R * n ^ 3 := by
      calc n = 1 * 1 * 1 * n ^ 1 := by ring
        _ ≤ κ₀ ^ 3 * D ^ 2 * R * n ^ 3 := by
          gcongr
          · exact one_le_pow₀ hκ
          · exact one_le_pow₀ hD1
          · norm_num
    calc (D * n + 3 * (κ₀ * (D * n)) * R * n ^ 2) * (6 * 2 * 2 * κ₀ ^ 2 * D) + n
        ≤ 4 * (κ₀ * D * R * n ^ 3) * (6 * 2 * 2 * κ₀ ^ 2 * D) + κ₀ ^ 3 * D ^ 2 * R * n ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right k1 (by positivity)) k2
      _ = pushOne κ₀ P R n := by rw [pushOne, hD]; ring
  · intro x hx
    by_cases h0 : beta K σ x = 0
    · rw [h0]; exact hFv x (space_mono hF hx) h0
    · have h1 := mem_star_of_beta hF hx h0
      rw [q₁ (hstar h1)]; exact v₁ x h1

/-- The factor of one push, in the induction. -/
noncomputable def pushConst (κ P R n : ℝ) : ℝ := 4 * R * n ^ 3 * pushOne κ P R n

/-- **The push across several simplices.** -/
theorem exists_push [Nontrivial W] (hW : IsPolyNorm κ₀ W) (hK : K.faces.Finite)
    (hF : F.faces ⊆ K.faces) (hR : 1 ≤ R) (hc : ∀ s ∈ K.faces, Ctrl K R s)
    (hn : (K.faces.ncard : ℝ) ≤ n) (hn1 : 1 ≤ n) (S : Finset (Finset E))
    (hSF : ∀ σ ∈ S, σ ∈ F.faces)
    (hβ : ∀ σ ∈ S, ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∀ y ∈ convexHull ℝ (s : Set E), |beta K σ x - beta K σ y| ≤ R * ‖x - y‖)
    (hpw : ∀ S' ⊆ S, ∀ p : Finset E → Prop, IsPW n R (fun x => ∑ σ ∈ S', beta K σ x)
      {x | ∃ s ∈ F.faces, p s ∧ x ∈ convexHull ℝ (s : Set E)})
    {P : Finset E → ℝ} (h : ∀ σ ∈ S, ∃ κ : E → W, LinkChart K F σ (P σ) κ) :
    ∃ H : E → Dbl E, IsDist ((∏ σ ∈ S, pushConst κ₀ (P σ) R n) * n) H K.space
        (lens K.space F.space fun x => ∑ σ ∈ S, beta K σ x) ∧
      (∀ x ∈ F.space, H x = pt x (∑ σ ∈ S, beta K σ x)) ∧
      ∀ x ∈ K.space, ∑ σ ∈ S, beta K σ x = 0 → H x = pt x 0 := by
  have hKc : IsCells n K.space := by
    obtain ⟨ι, i, C, c, u, q⟩ := isCells_faces hK (fun _ => True) id hn
    exact ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset E) : Set E), c,
      u.trans space_eq.symm,
      fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩
  have hFn : (F.faces.ncard : ℝ) ≤ n := le_trans (by exact_mod_cast ncard_le_ncard hF hK) hn
  have hFc : IsCells n F.space := by
    obtain ⟨ι, i, C, c, u, q⟩ := isCells_faces (hK.subset hF) (fun _ => True) id hFn
    exact ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset E) : Set E), c,
      u.trans space_eq.symm,
      fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun x => pt x 0, ?_, fun x _ => by simp, fun x _ _ => rfl⟩
    have e : lens K.space F.space (fun x => ∑ v ∈ (∅ : Finset (Finset E)), beta K v x) =
        (fun x => pt x 0) '' K.space := by
      refine union_eq_left.2 fun q ⟨h1, h2, h3⟩ => ⟨q.fst, space_mono hF h1, ?_⟩
      exact dbl_ext rfl (le_antisymm h2 (by simpa using h3))
    rw [e, Finset.prod_empty, one_mul]
    exact hKc.zero hn1
  | insert σ S hw ih =>
    obtain ⟨H, hH, H₁, H₂⟩ := ih (fun v hv => hSF v (Finset.mem_insert_of_mem hv))
      (fun v hv => hβ v (Finset.mem_insert_of_mem hv))
      (fun S' hS' => hpw S' (hS'.trans (Finset.subset_insert _ _)))
      fun v hv => h v (Finset.mem_insert_of_mem hv)
    obtain ⟨κ, hκ⟩ := h σ (Finset.mem_insert_self _ _)
    obtain ⟨θ, hθ, θ₁, θ₂⟩ := exists_push_vertex hW hK hF hR hc hn hn1
      (hSF σ (Finset.mem_insert_self _ _)) (hβ σ (Finset.mem_insert_self _ _)) (by
        have := hpw {σ} (by simp) fun s => σ ⊆ s
        simp only [Finset.sum_singleton] at this
        exact this) hκ
    set f : E → ℝ := fun x => ∑ σ ∈ S, beta K σ x with hf
    have f0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun v _ => beta_nonneg K v x
    have b0 : ∀ x, 0 ≤ beta K σ x := fun x => beta_nonneg K σ x
    have hsum : ∀ x, ∑ τ ∈ insert σ S, beta K τ x = f x + beta K σ x := fun x => by
      rw [Finset.sum_insert hw, add_comm]
    have pf : IsPW n R f F.space := by
      rw [space_eq]; exact hpw S (Finset.subset_insert _ _) _
    have pb : IsPW n R (fun x => beta K σ x) F.space := by
      have := hpw {σ} (by simp) fun _ => True
      rw [← space_eq] at this
      simpa only [Finset.sum_singleton] using this
    have ho := (hFc.id hn1).over pf pb (fun x _ => b0 x) hn1 hR
    obtain ⟨g₀, hg₀, hg₀l, -⟩ := (hKc.zero hn1).symm
    have h1 := hH.comp hg₀
    have e1 : ∀ x ∈ K.space, (H ∘ g₀) (pt x 0) = H x := fun x hx => congrArg H (hg₀l hx)
    have shift : ∀ q : Dbl E, (fun q : Dbl E => pt (id q.fst) (f q.fst + q.snd)) q =
        pt q.fst (f q.fst + q.snd) := fun _ => rfl
    obtain ⟨G, hG, g₁, g₂⟩ := h1.glue ho (by
      rintro _ ⟨⟨x, hx, rfl⟩, h2⟩
      have h2 : x ∈ F.space := h2.1
      dsimp only
      rw [e1 x hx, H₁ x h2]
      exact dbl_ext rfl (by change f x = f x + 0; ring)) (by
      rintro q ⟨hq, y, ⟨hy, hy0, hy1⟩, rfl⟩
      dsimp only [id] at hq ⊢
      have h3 : y.snd = 0 := by
        rcases hq with ⟨x, hx, e⟩ | ⟨-, -, h4⟩
        · have h5 : (0 : ℝ) = f y.fst + y.snd := by
            have h1 := congrArg (fun q : Dbl E => q.snd) e
            exact h1
          linarith [f0 y.fst]
        · have h4 : f y.fst + y.snd ≤ f y.fst := h4
          linarith
      have hyK := space_mono hF hy
      refine ⟨pt y.fst 0, ⟨mem_image_of_mem (fun x => pt x (0 : ℝ)) hyK, hy, le_rfl, b0 _⟩, ?_⟩
      rw [e1 _ hyK, H₁ _ hy, h3, add_zero])
    have himg : lens K.space F.space f ∪ (fun q : Dbl E => pt (id q.fst) (f q.fst + q.snd)) ''
        under F.space (fun x => beta K σ x) =
        lens K.space F.space fun x => ∑ τ ∈ insert σ S, beta K τ x := by
      simp only [hsum]
      ext q
      constructor
      · rintro ((h2 | ⟨h2, h3, h4⟩) | ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩)
        · exact Or.inl h2
        · exact Or.inr ⟨h2, h3, h4.trans (by linarith [b0 q.fst])⟩
        · exact Or.inr ⟨hy, add_nonneg (f0 _) hy0, by
            change f y.fst + y.snd ≤ f y.fst + beta K σ y.fst; linarith⟩
      · rintro (h2 | ⟨h2, h3, h4⟩)
        · exact Or.inl (Or.inl h2)
        · rcases le_total q.snd (f q.fst) with h5 | h5
          · exact Or.inl (Or.inr ⟨h2, h3, h5⟩)
          · refine Or.inr ⟨pt q.fst (q.snd - f q.fst), ⟨h2, ?_, ?_⟩, dbl_ext rfl ?_⟩
            · change 0 ≤ q.snd - f q.fst; linarith
            · change q.snd - f q.fst ≤ beta K σ q.fst; linarith
            · change f q.fst + (q.snd - f q.fst) = q.snd; ring
    rw [himg] at hG
    refine ⟨G ∘ θ, (hG.comp hθ).mono ?_, ?_, ?_⟩
    · set C := (∏ σ ∈ S, pushConst κ₀ (P σ) R n) * n with hC
      have hC1 : 1 ≤ C := hH.one_le
      have hp0 := hθ.pos
      have hn3 : n ≤ n ^ 3 := le_self_pow₀ hn1 (by norm_num)
      have k1 : C * n + 3 * n * R * n ^ 2 ≤ C * (4 * R * n ^ 3) := by
        have a1 : C * n ≤ C * (R * n ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact hn3.trans (le_mul_of_one_le_left (by positivity) hR)
        have a2 : 1 * (3 * n * R * n ^ 2) ≤ C * (3 * n * R * n ^ 2) :=
          mul_le_mul_of_nonneg_right hC1 (by positivity)
        nlinarith
      rw [Finset.prod_insert hw]
      calc _ ≤ C * (4 * R * n ^ 3) * pushOne κ₀ (P σ) R n :=
            mul_le_mul_of_nonneg_right k1 hp0.le
        _ = _ := by rw [hC, pushConst]; ring
    · intro x hx
      change G (θ x) = _
      have hm : pt x (beta K σ x) ∈ under F.space fun x => beta K σ x := ⟨hx, b0 x, le_rfl⟩
      rw [θ₁ x hx, g₂ hm, hsum]
      rfl
    · intro x hx h0
      rw [hsum] at h0
      have h2 : beta K σ x = 0 := by linarith [f0 x, b0 x]
      have h3 : f x = 0 := by linarith [f0 x, b0 x]
      change G (θ x) = _
      rw [θ₂ x hx h2, g₁ (mem_image_of_mem (fun x => pt x (0 : ℝ)) hx), e1 x hx]
      exact H₂ x hx h3

end DetCofPos.Alexander
