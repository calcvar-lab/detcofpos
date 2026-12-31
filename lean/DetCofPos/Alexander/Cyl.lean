import DetCofPos.Alexander.Prism

/-!
# Cylinders in a triangulation

Lemma 2.8 of [Alex]. `T` is a finite complex of `ℝ³` with at most `N` simplices.

* `emb`: the identification of `ℝ² × ℝ` with `ℝ³`.
* `cyl_fill_map`: the image of a cylinder `P × [α, β]` by a piecewise affine homeomorphism `G`,
  whose boundary consists of two discs of `T`, is `Filled` with the constant `exp (600 N ^ 2)`. The
  bounds on `G` and on the height are hypotheses.
* `height_le`, `le_height`: the height of a cylinder of `T` is controlled by `T`.
* `cyl_fill`: the case of a cylinder of `T`. No bound on the height is assumed.

That the lateral part and one basis form a triangulated disc of `T` is a hypothesis (`IsDiscCx`).
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- The identification of `ℝ² × ℝ` with `ℝ³`. -/
def emb (q : Dbl (Sp 2)) : Sp 3 := ![q.fst 0, q.fst 1, q.snd]

/-- The horizontal projection. -/
def hor : Sp 3 →L[ℝ] Sp 2 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]

theorem hor_emb (q : Dbl (Sp 2)) : hor (emb q) = q.fst := by
  ext i; fin_cases i <;> rfl

theorem emb_two (q : Dbl (Sp 2)) : emb q 2 = q.snd := rfl

theorem emb_affOn (Q : Set (Dbl (Sp 2))) : AffOn emb Q := by
  intro x _ y _ a b _ _ _
  ext i; fin_cases i <;> rfl

theorem emb_le (x y : Dbl (Sp 2)) : ‖emb x - emb y‖ ≤ ‖x - y‖ := by
  rw [norm_dbl_sub, pi_norm_le_iff_of_nonneg (by positivity)]
  have h := fun i => norm_le_pi_norm (x.fst - y.fst) i
  have h1 := abs_nonneg (x.snd - y.snd)
  have h2 := norm_nonneg (x.fst - y.fst)
  intro i
  fin_cases i
  · exact (h 0).trans (by linarith)
  · exact (h 1).trans (by linarith)
  · change |x.snd - y.snd| ≤ _; linarith

theorem fst_le (x y : Dbl (Sp 2)) : ‖x.fst - y.fst‖ ≤ ‖emb x - emb y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  have h := fun i => norm_le_pi_norm (emb x - emb y) i
  intro i
  fin_cases i
  · exact h 0
  · exact h 1

theorem le_emb (x y : Dbl (Sp 2)) : ‖x - y‖ ≤ 2 * ‖emb x - emb y‖ := by
  rw [norm_dbl_sub]
  have h : |x.snd - y.snd| ≤ ‖emb x - emb y‖ := norm_le_pi_norm (emb x - emb y) 2
  linarith [fst_le x y]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem IsCells.linear {n : ℝ} {A : Set E} (h : IsCells n A) (r : E →L[ℝ] F) :
    IsCells n (r '' A) := by
  obtain ⟨ι, i, Q, c, u, p⟩ := h
  refine ⟨ι, i, fun i => r '' Q i, c, by rw [← image_iUnion, u], fun i =>
    ⟨(p i).1.image r.continuous, ?_⟩⟩
  exact (p i).2.linear_image (r : E →ₗ[ℝ] F)

/-- The basis at height `α`. -/
theorem base_isDist {n : ℝ} {P : Set (Sp 2)} (α : ℝ) (h : IsCells n ((fun x => emb (pt x α)) '' P))
    (hn : 1 ≤ n) : IsDist n (fun x => emb (pt x α)) P ((fun x => emb (pt x α)) '' P) := by
  have h1 := h.linear hor
  have e : hor '' ((fun x => emb (pt x α)) '' P) = P := by
    rw [image_image]; simp only [hor_emb, pt_fst, image_id']
  rw [e] at h1
  have := h1.map (f := fun x => emb (pt x α)) hn le_rfl
    (fun x _ y _ a b _ _ hab => by
      ext i
      fin_cases i
      · rfl
      · rfl
      · change α = a * α + b * α
        rw [← add_mul, hab, one_mul])
    (fun x y => by
      refine (emb_le _ _).trans ?_
      rw [norm_dbl_sub]; simp)
    (fun x y => by simpa using fst_le (pt x α) (pt y α))
  rwa [one_mul] at this

variable {T K D F' B U U₀ U₁ : SimplicialComplex ℝ (Sp 3)} {N R α β : ℝ} {P c : Set (Sp 2)}

theorem exp_three : (8 : ℝ) ≤ Real.exp 3 := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := by gcongr
    _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num

/-- **Lemma 2.8 of [Alex], second part.** The image of a cylinder by `G`.
The disc `D` is the image of the section at height `γ`. -/
theorem cyl_fill_map (hT : T.faces.Finite) (dD : IsDiscCx T D B) (dF : IsDiscCx T F' B)
    (hFD : ∀ s ∈ F'.faces, s ∈ D.faces → s ∈ B.faces) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) (hcP : c ⊆ P) (hαβ : α < β)
    {γ : ℝ} (hγ : γ ∈ Icc α β)
    (hh1 : β - α ≤ 2 * Real.exp (3 * N ^ 2)) (hh2 : 2 ≤ Real.exp (3 * N ^ 2) * (β - α))
    {G : Sp 3 → Sp 3} {A : Set (Sp 3)}
    (hG : IsDist (Real.exp (4 * N ^ 2)) G (emb '' cyl P α β) A)
    (hD : D.space = G '' ((fun x => emb (pt x γ)) '' P))
    (hB : B.space = G '' ((fun x => emb (pt x γ)) '' c))
    (hS : F'.space ∪ D.space = G '' (emb '' bdCyl P c α β)) :
    Filled (Dbl ℝ) (bdConst N) (Real.exp (600 * N ^ 2)) A (F'.space ∪ D.space) := by
  obtain ⟨δ, h1, h2⟩ := dD.exists_chart hT hN1 hN hR hRN hc
  obtain ⟨δ', h3, h4⟩ := dF.exists_chart_ext hT hN1 hN hR hRN hc h2
  have hint : F'.space ∩ D.space = B.space := space_inter dF.sub dD.sub fun s =>
    ⟨fun h => ⟨dF.bdSub h, dD.bdSub h⟩, fun h => hFD s h.1 h.2⟩
  obtain ⟨θ, hθ, -⟩ := exists_sphereChart isPolyNorm_dbl h3 h1 hint h4
  -- the chart of the base
  set e : Sp 2 → Sp 3 := fun x => emb (pt x γ) with he
  set X := Real.exp (4 * N ^ 2) with hX
  have hX1 : 1 ≤ X := hG.one_le
  set Y := Real.exp (38 * N ^ 2) with hY
  have hY1 : 1 ≤ Y := h1.dist.one_le
  have hsub : e '' P ⊆ emb '' cyl P α β := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨pt x γ, ⟨hx, hγ⟩, rfl⟩
  have hXY : 1 ≤ X * Y := by nlinarith
  have cells : IsCells (X * Y) (e '' P) := by
    obtain ⟨k, hk, kl, -⟩ := hG.symm
    have h5 := hk.restrict (S := D.space) (hD ▸ (image_mono hsub).trans hG.image.subset)
      h1.dist.isCells hY1
    have h6 : k '' D.space = e '' P := by
      rw [hD]
      exact (kl.mono hsub).image_image
    rw [h6] at h5
    obtain ⟨g, hg, -⟩ := h5.symm
    exact hg.isCells
  have g1 := base_isDist γ cells hXY
  have g2 := hG.restrict hsub cells hXY
  rw [← hD] at g2
  have base : IsDiscChart (Y * (X * (X * Y)) * (X * Y)) c P ((δ ∘ G) ∘ e) := by
    refine ⟨hcP, (h1.dist.comp g2).comp g1, ?_⟩
    rw [image_comp, image_comp, ← hB, h1.bdry]
  -- the cylinder
  set M := Real.exp (3 * N ^ 2) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have f1 := cyl_filled base hαβ hM1 hh1 hh2
  set L := 8 * (Y * (X * (X * Y)) * (X * Y) * M) with hL
  obtain ⟨φ, f2, -⟩ := id f1.2
  have f3 := f2.isCells.map (f := emb) f2.one_le one_le_two
    (emb_affOn _) (fun x y => (emb_le x y).trans (by linarith [norm_nonneg (x - y)])) le_emb
  have f4 := (f1.image f3).image hG
  rw [← hS] at f4
  refine (f4.rebound hθ).mono le_rfl ?_
  have eL : L = 8 * Real.exp (129 * N ^ 2) := by
    rw [hL, hX, hY, hM, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    ring_nf
  have e8 := exp_three
  calc 3 * (2 * 4 * Y * (L * (2 * L) * X * 8)) * (L * (2 * L) * X)
      = 3 * 2 * 2 * 8 ^ 6 * (Y * X ^ 2 * Real.exp (129 * N ^ 2) ^ 4) := by rw [eL]; ring
    _ ≤ 8 * 8 * 8 ^ 6 * (Y * X ^ 2 * Real.exp (129 * N ^ 2) ^ 4) := by
        have : 0 < Y * X ^ 2 * Real.exp (129 * N ^ 2) ^ 4 := by positivity
        nlinarith
    _ = 8 ^ 8 * (Y * X ^ 2 * Real.exp (129 * N ^ 2) ^ 4) := by ring
    _ ≤ Real.exp 3 ^ 8 * (Y * X ^ 2 * Real.exp (129 * N ^ 2) ^ 4) := by gcongr
    _ = Real.exp (24 + (38 * N ^ 2 + 2 * (4 * N ^ 2) + 4 * (129 * N ^ 2))) := by
        rw [hX, hY, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_add,
          Real.exp_add, Real.exp_add]
        norm_num
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-! ### The height -/

/-- The height of a curve of `T` is bounded: each simplex has diameter at most `2 R`. -/
theorem height_le_path (hT : T.faces.Finite) (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) {x : ℝ → Sp 3}
    (hx2 : ∀ t ∈ Icc α β, x t 2 = t) (hx : ∀ t ∈ Icc α β, x t ∈ T.space) : β - α ≤ N * (2 * R) := by
  have h1 : Icc α β ⊆ ⋃ s ∈ hT.toFinset, {t | x t ∈ convexHull ℝ (s : Set (Sp 3)) ∧ x t 2 = t} := by
    intro t ht
    obtain ⟨s, hs, h⟩ := SimplicialComplex.mem_space_iff.1 (hx t ht)
    exact mem_biUnion (hT.mem_toFinset.2 hs) ⟨h, hx2 t ht⟩
  have h2 : ∀ s ∈ hT.toFinset, MeasureTheory.volume
      {t : ℝ | x t ∈ convexHull ℝ (s : Set (Sp 3)) ∧ x t 2 = t} ≤ ENNReal.ofReal (2 * R) := by
    intro s hs
    have hs := hT.mem_toFinset.1 hs
    refine (Real.volume_le_diam _).trans (ediam_le fun t ht t' ht' => ?_)
    obtain ⟨ht, e⟩ := ht
    obtain ⟨ht', e'⟩ := ht'
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : |t - t'| ≤ ‖x t - x t'‖ := by
      have h := norm_le_pi_norm (x t - x t') 2
      rwa [Pi.sub_apply, e, e'] at h
    have w := coord_weight hs ht
    have w' := coord_weight hs ht'
    have a2 : ∑ v ∈ s, |coord T (x t) v - coord T (x t') v| ≤ 2 := by
      calc _ ≤ ∑ v ∈ s, (coord T (x t) v + coord T (x t') v) :=
            Finset.sum_le_sum fun v _ => abs_le.2
              ⟨by linarith [w.nonneg v, w'.nonneg v], by linarith [w.nonneg v, w'.nonneg v]⟩
        _ = 2 := by rw [Finset.sum_add_distrib, w.sum, w'.sum]; norm_num
    rw [Real.dist_eq]
    have a3 := (hc s hs _ ht _ ht').1
    nlinarith
  have h3 := (MeasureTheory.measure_mono h1).trans
    ((MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum h2))
  rw [Real.volume_Icc, Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ hT,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right hN (by linarith))

/-- The height is bounded above. -/
theorem height_le (hT : T.faces.Finite) (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) {x : Sp 2}
    (hx : ∀ t ∈ Icc α β, emb (pt x t) ∈ T.space) : β - α ≤ N * (2 * R) :=
  height_le_path hT hN hR hc (fun _ _ => rfl) hx

/-- The height is bounded below: two disjoint subcomplexes are at distance at least `1 / R` along a
segment of `T`. -/
theorem le_height (hT : T.faces.Finite) (hR : 1 ≤ R) (hc : ∀ s ∈ T.faces, Ctrl T R s)
    (hD : D.faces ⊆ T.faces) (hU : U.faces ⊆ T.faces) (hDU : Disjoint D.space U.space) {x : Sp 2}
    (hαβ : α ≤ β) (hx : ∀ t ∈ Icc α β, emb (pt x t) ∈ T.space) (h0 : emb (pt x α) ∈ D.space)
    (h1 : emb (pt x β) ∈ U.space) : 1 ≤ R * (β - α) := by
  classical
  set V : Finset (Sp 3) := (hT.subset hU).toFinset.biUnion id with hV
  have memV : ∀ v, v ∈ V ↔ ∃ s ∈ U.faces, v ∈ s := fun v => by
    simp only [hV, Finset.mem_biUnion, Finite.mem_toFinset, id]
  set u : Sp 3 → ℝ := fun y => ∑ v ∈ V, coord T y v with hu
  have key : ∀ s ∈ T.faces, ∀ y ∈ convexHull ℝ (s : Set (Sp 3)),
      u y = ∑ v ∈ s with v ∈ V, coord T y v := by
    intro s hs y hy
    simp only [hu]
    rw [← Finset.sum_filter_add_sum_filter_not V (· ∈ s), Finset.sum_eq_zero (s := V.filter (· ∉ s))
      (fun v hv => coord_eq_zero hs hy (Finset.mem_filter.1 hv).2), add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp only [Finset.mem_filter]; exact and_comm
  have pw : IsPW (T.faces.ncard : ℝ) R u T.space := by
    obtain ⟨ι, i, C, a1, a2, a3⟩ := isCells_faces hT (fun _ => True) id le_rfl
    refine ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset (Sp 3)) : Set (Sp 3)), a1,
      a2.trans space_eq.symm, fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ,
        convex_convexHull ℝ _, ?_, ?_⟩⟩
    · intro y hy z hz a b ha hb hab
      simp only [hu, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => coord_combo (a3 i).1 hy hz ha hb hab v
    · intro y hy z hz
      rw [key _ (a3 i).1 y hy, key _ (a3 i).1 z hz, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hc _ (a3 i).1 y hy z hz).2)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => abs_nonneg _
  have u0 : u (emb (pt x α)) = 0 := by
    obtain ⟨s, hs, hy⟩ := SimplicialComplex.mem_space_iff.1 h0
    rw [key s (hD hs) _ hy]
    refine Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨hvs, hvV⟩ := Finset.mem_filter.1 hv
    obtain ⟨s', hs', hv'⟩ := (memV v).1 hvV
    exact absurd (SimplicialComplex.mem_space_iff.2 ⟨s', hs', subset_convexHull ℝ _ hv'⟩)
      (disjoint_left.1 hDU
        (SimplicialComplex.mem_space_iff.2 ⟨s, hs, subset_convexHull ℝ _ hvs⟩))
  have u1 : u (emb (pt x β)) = 1 := by
    obtain ⟨s, hs, hy⟩ := SimplicialComplex.mem_space_iff.1 h1
    rw [key s (hU hs) _ hy, Finset.filter_true_of_mem fun v hv => (memV v).2 ⟨s, hs, hv⟩]
    exact (coord_weight (hU hs) hy).sum
  have hconv : Convex ℝ ((fun t => emb (pt x t)) '' Icc α β) := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ a b ha hb hab
    refine ⟨_, convex_Icc α β ht ht' ha hb hab, ?_⟩
    ext i
    fin_cases i
    · change x 0 = a * x 0 + b * x 0; rw [← add_mul, hab, one_mul]
    · change x 1 = a * x 1 + b * x 1; rw [← add_mul, hab, one_mul]
    · rfl
  have := pw.lip hconv (by rintro _ ⟨t, ht, rfl⟩; exact hx t ht) _
    ⟨β, right_mem_Icc.2 hαβ, rfl⟩ _ ⟨α, left_mem_Icc.2 hαβ, rfl⟩
  rw [u0, u1] at this
  have h5 : ‖emb (pt x β) - emb (pt x α)‖ ≤ β - α := by
    refine (emb_le _ _).trans_eq ?_
    rw [norm_dbl_sub]
    simp only [pt_fst, pt_snd, sub_self, norm_zero, zero_add]
    exact abs_of_nonneg (by linarith)
  norm_num at this
  nlinarith

/-- **Lemma 2.8 of [Alex], first part.** A cylinder `P × [α, β]` of `T`, whose bases are the spaces
of the subcomplexes `U₀` and `U₁`. The disc `D` is one of the two bases. -/
theorem cyl_fill (hT : T.faces.Finite) (dD : IsDiscCx T D B) (dF : IsDiscCx T F' B)
    (hFD : ∀ s ∈ F'.faces, s ∈ D.faces → s ∈ B.faces) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) (hcP : c ⊆ P) (hαβ : α < β)
    {γ : ℝ} (hγ : γ ∈ Icc α β)
    (hK : K.faces ⊆ T.faces) (hU₀ : U₀.faces ⊆ T.faces) (hU₁ : U₁.faces ⊆ T.faces)
    (hKs : K.space = emb '' cyl P α β)
    (h₀ : U₀.space = (fun x => emb (pt x α)) '' P) (h₁ : U₁.space = (fun x => emb (pt x β)) '' P)
    (hD : D.space = (fun x => emb (pt x γ)) '' P) (hB : B.space = (fun x => emb (pt x γ)) '' c)
    (hS : F'.space ∪ D.space = emb '' bdCyl P c α β) :
    Filled (Dbl ℝ) (bdConst N) (Real.exp (600 * N ^ 2)) K.space (F'.space ∪ D.space) := by
  have hne : P.Nonempty := by
    obtain ⟨δ, h1, -⟩ := dD.exists_chart hT hN1 hN hR hRN hc
    have h2 : (δ '' D.space).Nonempty := by
      rw [h1.dist.image]; exact nonempty_closedBall.2 zero_le_one
    rw [hD] at h2
    exact h2.of_image.of_image
  obtain ⟨x, hx⟩ := hne
  have hseg : ∀ t ∈ Icc α β, emb (pt x t) ∈ T.space := fun t ht =>
    space_mono hK (hKs ▸ ⟨pt x t, ⟨hx, ht⟩, rfl⟩)
  have a1 := height_le hT hN hR hc hseg
  have a2 := le_height hT hR hc hU₀ hU₁ (by
    rw [h₀, h₁, disjoint_left]
    rintro _ ⟨y, -, rfl⟩ ⟨z, -, e⟩
    have e : β = α := congrFun e 2
    exact hαβ.ne' e) hαβ.le hseg (h₀ ▸ ⟨x, hx, rfl⟩) (h₁ ▸ ⟨x, hx, rfl⟩)
  have b1 : N ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
  have b2 : (2 : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
  have b3 : Real.exp N * Real.exp N ≤ Real.exp (3 * N ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hd : 0 < β - α := by linarith
  have cells : IsCells N K.space := by
    obtain ⟨ι, i, C, c1, c2, -⟩ := isCells_faces (hT.subset hK) (fun _ => True) id
      ((Nat.cast_le.2 (ncard_le_ncard hK hT)).trans hN)
    exact ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset (Sp 3)) : Set (Sp 3)), c1,
      c2.trans space_eq.symm,
      fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩
  refine cyl_fill_map hT dD dF hFD hN1 hN hR hRN hc hcP hαβ hγ ?_ ?_ (G := id)
    (hKs ▸ (cells.id hN1).mono (b1.trans (Real.exp_le_exp.2 (by nlinarith)))) (by simpa using hD)
    (by simpa using hB) (by simpa using hS)
  · calc β - α ≤ N * (2 * R) := a1
      _ ≤ Real.exp N * (2 * Real.exp N) := by gcongr
      _ ≤ _ := by linarith
  · calc (2 : ℝ) ≤ 2 * (R * (β - α)) := by linarith
      _ ≤ Real.exp N * (Real.exp N * (β - α)) := by gcongr
      _ = Real.exp N * Real.exp N * (β - α) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b3 hd.le

end DetCofPos.Alexander
