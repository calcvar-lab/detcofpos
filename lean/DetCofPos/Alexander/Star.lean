import DetCofPos.Alexander.Bary

/-!
# The chart of a star

`K` is a finite simplicial complex, `F` a subcomplex and `σ` a simplex. `LinkChart K F σ P κ` says
that `κ` is a chart of `link K σ` onto the unit ball of `W`, which sends `link F σ` onto the unit
sphere. For a triangulated ball `K` of dimension three and a disc `F` of its boundary, this is the
case of the simplices of `F` that are not in the boundary of `F`.

* `star_chart`: the chart of the star of `σ` onto a half ball, a cone with vertex `bar σ`. Its last
  coordinate is `beta K σ`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Restriction and affine maps -/

/-- The pieces of a map can be chosen in given cells. -/
theorem IsDist.refine {D n : ℝ} {f : E → G} {A S : Set E} {B : Set G} (h : IsDist D f A B)
    (hS : S ⊆ A) {ι : Type} [Fintype ι] {C : ι → Set E} (hn : (Fintype.card ι : ℝ) ≤ n)
    (hC : ⋃ i, C i = S) (hC' : ∀ i, IsCompact (C i) ∧ Convex ℝ (C i)) :
    ∃ (κ : Type) (_ : Fintype κ) (Q : κ → Set E), (Fintype.card κ : ℝ) ≤ D * n ∧
      ⋃ i, Q i = S ∧ ∀ i, IsPiece D f (Q i) ∧ ∃ j, Q i ⊆ C j := by
  obtain ⟨κ, i1, Q, c1, u1, p1⟩ := h.pieces
  refine ⟨κ × ι, inferInstance, fun i => Q i.1 ∩ C i.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul c1 hn (Nat.cast_nonneg _) h.pos.le
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, -, hx⟩; exact hC ▸ mem_iUnion_of_mem _ hx
    · intro hx
      obtain ⟨a, ha⟩ := mem_iUnion.1 (u1.symm ▸ hS hx : x ∈ ⋃ i, Q i)
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hC.symm ▸ hx : x ∈ ⋃ i, C i)
      exact ⟨(a, b), ha, hb⟩
  · rintro ⟨a, b⟩
    exact ⟨⟨(p1 a).compact.inter_right (hC' b).1.isClosed, (p1 a).convex.inter (hC' b).2,
      (p1 a).aff.mono inter_subset_left, fun x hx y hy => (p1 a).le x hx.1 y hy.1,
      fun x hx y hy => (p1 a).ge x hx.1 y hy.1⟩, b, inter_subset_right⟩

theorem IsDist.restrict {D n : ℝ} {f : E → G} {A S : Set E} {B : Set G} (h : IsDist D f A B)
    (hS : S ⊆ A) (hc : IsCells n S) (hn : 1 ≤ n) : IsDist (D * n) f S (f '' S) := by
  obtain ⟨ι, i, C, c, u, p⟩ := hc
  obtain ⟨κ, k, Q, c', u', p'⟩ := h.refine hS c u p
  have hD := h.one_le
  exact ⟨by nlinarith, h.inj.mono hS, rfl, κ, k, Q, c', u',
    fun i => (p' i).1.mono (le_mul_of_one_le_right (by linarith) hn)⟩

/-- A map that is affine and bi-Lipschitz on the whole space. -/
theorem IsCells.map {D n : ℝ} {f : E → G} {A : Set E} (h : IsCells n A) (hn : 1 ≤ n) (hD : 1 ≤ D)
    (ha : AffOn f univ) (h1 : ∀ x y, ‖f x - f y‖ ≤ D * ‖x - y‖)
    (h2 : ∀ x y, ‖x - y‖ ≤ D * ‖f x - f y‖) : IsDist (D * n) f A (f '' A) := by
  obtain ⟨ι, i, C, c, u, p⟩ := h
  have hDn : D ≤ D * n := le_mul_of_one_le_right (by linarith) hn
  refine ⟨by linarith, fun x _ y _ e => ?_, rfl, ι, i, C,
    c.trans (le_mul_of_one_le_left (by linarith) hD), u, fun i =>
      IsPiece.mono ⟨(p i).1, (p i).2, ha.mono (subset_univ _), fun x _ y _ => h1 x y,
        fun x _ y _ => h2 x y⟩ hDn⟩
  have := h2 x y
  rw [e, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- The inclusion `x ↦ (x, 0)`. -/
theorem IsCells.zero {n : ℝ} {A : Set E} (h : IsCells n A) (hn : 1 ≤ n) :
    IsDist n (fun x => pt x 0) A ((fun x => pt x 0) '' A) := by
  have := h.map (f := fun x : E => pt x 0) hn le_rfl
    (fun x _ y _ a b _ _ _ => dbl_ext rfl (by change (0 : ℝ) = a * 0 + b * 0; ring))
    (fun x y => by rw [norm_dbl_sub]; simp) (fun x y => by rw [norm_dbl_sub]; simp)
  rwa [one_mul] at this

/-! ### Stars and links -/

variable {K F : SimplicialComplex ℝ E} {σ : Finset E}

/-- `κ` is a chart of the link of `σ`, and the link in `F` is sent onto the sphere. -/
structure LinkChart (K F : SimplicialComplex ℝ E) (σ : Finset E) (P : ℝ) (κ : E → W) : Prop where
  dist : IsDist P κ (link K σ) (closedBall 0 1)
  bdry : κ '' link F σ = sphere 0 1

/-- The cone of `κ`. -/
noncomputable def starMap (K : SimplicialComplex ℝ E) (σ : Finset E) (κ : E → W) (x : E) : Dbl W :=
  pt ((1 - beta K σ x) • κ ((1 - beta K σ x)⁻¹ • (x - beta K σ x • bar σ))) (beta K σ x)

theorem starMap_join (hσ : σ ∈ K.faces) (κ : E → W) {k : E} (hk : k ∈ link K σ) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    starMap K σ κ ((1 - r) • bar σ + r • k) = pt (r • κ k) (1 - r) := by
  rw [starMap, beta_join hσ hk h0 h1]
  refine dbl_ext ?_ rfl
  change (1 - (1 - r)) • κ ((1 - (1 - r))⁻¹ • ((1 - r) • bar σ + r • k - (1 - r) • bar σ)) = r • κ k
  rw [sub_sub_cancel, add_sub_cancel_left]
  rcases h0.eq_or_lt with rfl | h0
  · simp
  · rw [smul_smul, inv_mul_cancel₀ h0.ne', one_smul]

/-- The cells of a subcomplex. -/
theorem isCells_faces (hK : K.faces.Finite) (p : Finset E → Prop) (g : Finset E → Finset E)
    {n : ℝ} (hn : (K.faces.ncard : ℝ) ≤ n) :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → Finset E), (Fintype.card ι : ℝ) ≤ n ∧
      (⋃ i, convexHull ℝ ((g (C i) : Finset E) : Set E)) =
        {x | ∃ s ∈ K.faces, p s ∧ x ∈ convexHull ℝ ((g s : Finset E) : Set E)} ∧
      ∀ i, C i ∈ K.faces ∧ p (C i) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset (Finset E), ∀ s, s ∈ A ↔ s ∈ K.faces ∧ p s :=
    ⟨hK.toFinset.filter p, fun s => by rw [Finset.mem_filter, hK.mem_toFinset]⟩
  refine ⟨Fin A.card, inferInstance, fun i => (A.equivFin.symm i).1, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]
    refine le_trans ?_ hn
    rw [ncard_eq_toFinset_card _ hK]
    exact_mod_cast Finset.card_le_card fun s hs => hK.mem_toFinset.2 ((hA s).1 hs).1
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      have := (hA _).1 (A.equivFin.symm i).2
      exact ⟨_, this.1, this.2, hi⟩
    · rintro ⟨s, hs, hp, hx⟩
      have : s ∈ A := (hA s).2 ⟨hs, hp⟩
      exact ⟨A.equivFin ⟨s, this⟩, by simpa using hx⟩
  · exact fun i => (hA _).1 (A.equivFin.symm i).2

theorem isCells_star (hK : K.faces.Finite) {n : ℝ} (hn : (K.faces.ncard : ℝ) ≤ n) :
    IsCells n (star K σ) := by
  obtain ⟨ι, i, C, c, u, -⟩ := isCells_faces hK (fun s => σ ⊆ s) id hn
  exact ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset E) : Set E), c, u,
    fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩

variable {P R n : ℝ} {κ : E → W}

theorem LinkChart.nonempty (h : LinkChart K F σ P κ) : (link K σ).Nonempty := by
  have h1 : (0 : W) ∈ closedBall (0 : W) 1 := by simp
  rw [← h.dist.image] at h1
  exact h1.imp fun _ h => h.1

/-- **The chart of the star**, onto the upper half ball. -/
theorem star_chart (hK : K.faces.Finite) (hR : 1 ≤ R) (hc : ∀ s ∈ K.faces, Ctrl K R s)
    (hn : (K.faces.ncard : ℝ) ≤ n) (hn1 : 1 ≤ n) (hσ : σ ∈ K.faces)
    (hβ : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ convexHull ℝ (s : Set E),
      |beta K σ x - beta K σ y| ≤ R * ‖x - y‖) (h : LinkChart K F σ P κ) :
    IsDist (5 * P * R ^ 2 * n) (starMap K σ κ) (star K σ) (half W 1) := by
  have hP := h.dist.one_le
  have hR2 : R ≤ R ^ 2 := le_self_pow₀ hR (by norm_num)
  have hκ1 : ∀ k ∈ link K σ, ‖κ k‖ ≤ 1 := fun k hk =>
    mem_closedBall_zero_iff.1 (h.dist.mapsTo hk)
  obtain ⟨ι, i, C, c, u, p⟩ := isCells_faces hK
    (fun t => ∃ s ∈ K.faces, σ ⊆ s ∧ t ⊆ s ∧ ¬ σ ⊆ t) id hn
  have u : ⋃ i, convexHull ℝ ((id (C i) : Finset E) : Set E) = link K σ := by
    refine u.trans ?_
    ext x
    exact ⟨fun ⟨t, ht, ⟨s, hs, h1, h2, h3⟩, hx⟩ => ⟨s, hs, h1, t, ht, h2, h3, hx⟩,
      fun ⟨s, hs, h1, t, ht, h2, h3, hx⟩ => ⟨t, ht, ⟨s, hs, h1, h2, h3⟩, hx⟩⟩
  obtain ⟨μ, m, Q, c', u', p'⟩ := h.dist.refine (S := link K σ) subset_rfl c u
    fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩
  have hQ : ∀ i, Q i ⊆ link K σ := fun i => u' ▸ subset_iUnion Q i
  have hPR : P ≤ P * R ^ 2 := le_mul_of_one_le_right (by linarith) (by linarith)
  have hPR0 : 1 ≤ P * R ^ 2 := by linarith
  refine ⟨by nlinarith, ?_, ?_, μ, m,
    fun i => (fun p : ℝ × E => (1 - p.1) • bar σ + p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ Q i), ?_, ?_, ?_⟩
  · intro x hx y hy e
    obtain ⟨r, ⟨r0, r1⟩, k, hk, rfl⟩ := (mem_star_iff hσ h.nonempty).1 hx
    obtain ⟨s, ⟨s0, s1⟩, l, hl, rfl⟩ := (mem_star_iff hσ h.nonempty).1 hy
    rw [starMap_join hσ κ hk r0 r1, starMap_join hσ κ hl s0 s1] at e
    have e1 : r • κ k = s • κ l := congrArg (fun q : Dbl W => q.fst) e
    have e2 : 1 - r = 1 - s := congrArg (fun q : Dbl W => q.snd) e
    have e3 : r = s := by linarith
    subst e3
    rcases r0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [h.dist.inj hk hl (smul_right_injective W h0.ne' e1)]
  · ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨r, ⟨r0, r1⟩, k, hk, rfl⟩ := (mem_star_iff hσ h.nonempty).1 hx
      rw [starMap_join hσ κ hk r0 r1]
      constructor
      · change ‖r • κ k‖ + |1 - r| ≤ 1
        rw [norm_smul, Real.norm_of_nonneg r0, abs_of_nonneg (by linarith)]
        nlinarith [hκ1 k hk]
      · change 0 ≤ 1 * (1 - r)
        linarith
    · rintro ⟨h1, h2⟩
      rw [one_mul] at h2
      rw [abs_of_nonneg h2] at h1
      have h3 := norm_nonneg q.fst
      have hr0 : 0 ≤ 1 - q.snd := by linarith
      rcases hr0.eq_or_lt with h4 | h4
      · obtain ⟨k, hk⟩ := h.nonempty
        have h5 : q.fst = 0 := norm_le_zero_iff.1 (by linarith)
        refine ⟨(1 - 0) • bar σ + (0 : ℝ) • k,
          (mem_star_iff hσ h.nonempty).2 ⟨0, ⟨le_rfl, zero_le_one⟩, k, hk, rfl⟩, ?_⟩
        rw [starMap_join hσ κ hk le_rfl zero_le_one]
        refine dbl_ext ?_ ?_
        · change (0 : ℝ) • κ k = q.fst
          rw [h5, zero_smul]
        · change 1 - 0 = q.snd
          linarith
      · have h5 : (1 - q.snd)⁻¹ • q.fst ∈ closedBall (0 : W) 1 := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0,
            inv_mul_le_iff₀ h4]
          linarith
        rw [← h.dist.image] at h5
        obtain ⟨k, hk, e⟩ := h5
        refine ⟨(1 - (1 - q.snd)) • bar σ + (1 - q.snd) • k,
          (mem_star_iff hσ h.nonempty).2 ⟨_, ⟨hr0, by linarith⟩, k, hk, rfl⟩, ?_⟩
        rw [starMap_join hσ κ hk hr0 (by linarith)]
        refine dbl_ext ?_ ?_
        · change (1 - q.snd) • κ k = q.fst
          rw [e, smul_smul, mul_inv_cancel₀ h4.ne', one_smul]
        · change 1 - (1 - q.snd) = q.snd
          ring
  · refine c'.trans ?_
    have : P * n ≤ P * R ^ 2 * n := mul_le_mul_of_nonneg_right hPR (by linarith)
    nlinarith
  · ext x
    rw [mem_iUnion, mem_star_iff hσ h.nonempty]
    constructor
    · rintro ⟨i, ⟨r, k⟩, ⟨hr, hk⟩, rfl⟩
      exact ⟨r, hr, k, hQ i hk, rfl⟩
    · rintro ⟨r, hr, k, hk, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (u'.symm ▸ hk : k ∈ ⋃ i, Q i)
      exact ⟨i, (r, k), ⟨hr, hi⟩, rfl⟩
  · intro i
    obtain ⟨hp, j, hj⟩ := p' i
    obtain ⟨-, s, hs, hσs, hts, -⟩ := p j
    have hwh : bar σ ∈ convexHull ℝ (s : Set E) :=
      hull_mono hσs (bar_mem (K.nonempty_of_mem_faces hσ))
    have hks : ∀ k ∈ Q i, k ∈ convexHull ℝ (s : Set E) := fun k hk => hull_mono hts (hj hk)
    have hjs : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k ∈ Q i, (1 - r) • bar σ + r • k ∈ convexHull ℝ (s : Set E) :=
      fun r hr k hk => convex_convexHull ℝ _ hwh (hks k hk) (by linarith [hr.2]) hr.1 (by ring)
    have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k ∈ Q i, ∀ r' ∈ Icc (0 : ℝ) 1, ∀ k' ∈ Q i, ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 → ∃ t ∈ Icc (0 : ℝ) 1, ∃ l ∈ Q i, t = a * r + b * r' ∧
          (a * r) • k + (b * r') • k' = t • l ∧
          (a * r) • κ k + (b * r') • κ k' = t • κ l := by
      rintro r ⟨r0, r1⟩ k hk r' ⟨r0', r1'⟩ k' hk' a b ha hb hab
      have har := mul_nonneg ha r0
      have hbr := mul_nonneg hb r0'
      have ht1 : a * r + b * r' ≤ 1 := by nlinarith
      rcases (add_nonneg har hbr).eq_or_lt with h0 | h0
      · have e1 : a * r = 0 := by linarith
        have e2 : b * r' = 0 := by linarith
        exact ⟨_, ⟨h0.le, ht1⟩, k, hk, rfl, by rw [e1, e2]; simp, by rw [e1, e2]; simp⟩
      · have ha' := div_nonneg har h0.le
        have hb' := div_nonneg hbr h0.le
        have hab' : a * r / (a * r + b * r') + b * r' / (a * r + b * r') = 1 := by
          rw [← add_div, div_self h0.ne']
        refine ⟨_, ⟨h0.le, ht1⟩, _, hp.convex hk hk' ha' hb' hab', rfl, ?_, ?_⟩
        · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
        · rw [hp.aff k hk k' hk' _ _ ha' hb' hab', smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
    have hcomb : ∀ (r r' a b : ℝ) (k k' : E), a + b = 1 →
        a • ((1 - r) • bar σ + r • k) + b • ((1 - r') • bar σ + r' • k') =
          (1 - (a * r + b * r')) • bar σ + ((a * r) • k + (b * r') • k') := by
      intro r r' a b k k' hab
      have : b = 1 - a := by linarith
      subst this; module
    have hbig : ∀ v : ℝ, 0 ≤ v → 5 * (P * R ^ 2) * v ≤ 5 * P * R ^ 2 * n * v := fun v hv => by
      have : 5 * (P * R ^ 2) * v * 1 ≤ 5 * (P * R ^ 2) * v * n :=
        mul_le_mul_of_nonneg_left hn1 (by positivity)
      linarith
    -- the distance of `bar σ` to a point of the link
    have hdiam : ∀ k ∈ Q i, ‖k - bar σ‖ ≤ 2 * R := by
      intro k hk
      refine ((hc s hs k (hks k hk) (bar σ) hwh).1).trans ?_
      have h1 : ∑ v ∈ s, |coord K k v - coord K (bar σ) v| ≤
          ∑ v ∈ s, (coord K k v + coord K (bar σ) v) :=
        Finset.sum_le_sum fun v _ => abs_le.2
          ⟨by linarith [coord_nonneg K k v], by linarith [coord_nonneg K (bar σ) v]⟩
      rw [Finset.sum_add_distrib, (coord_weight hs (hks k hk)).sum, (coord_weight hs hwh).sum] at h1
      nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (isCompact_Icc.prod hp.compact).image (by fun_prop)
    · rintro _ ⟨⟨r, k⟩, ⟨hr, hk⟩, rfl⟩ _ ⟨⟨r', k'⟩, ⟨hr', hk'⟩, rfl⟩ a b ha hb hab
      obtain ⟨t, ht, l, hl, e1, e2, -⟩ := key r hr k hk r' hr' k' hk' a b ha hb hab
      refine ⟨(t, l), ⟨ht, hl⟩, ?_⟩
      dsimp only
      rw [hcomb _ _ _ _ _ _ hab, e2, e1]
    · rintro _ ⟨⟨r, k⟩, ⟨hr, hk⟩, rfl⟩ _ ⟨⟨r', k'⟩, ⟨hr', hk'⟩, rfl⟩ a b ha hb hab
      obtain ⟨t, ht, l, hl, e1, e2, e3⟩ := key r hr k hk r' hr' k' hk' a b ha hb hab
      dsimp only at hr hk hr' hk' ⊢
      rw [hcomb _ _ _ _ _ _ hab, e2, ← e1, starMap_join hσ κ (hQ i hl) ht.1 ht.2,
        starMap_join hσ κ (hQ i hk) hr.1 hr.2, starMap_join hσ κ (hQ i hk') hr'.1 hr'.2]
      refine dbl_ext ?_ ?_
      · change t • κ l = a • r • κ k + b • r' • κ k'
        rw [← e3, smul_smul, smul_smul]
      · change 1 - t = a * (1 - r) + b * (1 - r')
        rw [e1]; linear_combination -hab
    all_goals
      rintro _ ⟨⟨r, k⟩, ⟨hr, hk⟩, rfl⟩ _ ⟨⟨r', k'⟩, ⟨hr', hk'⟩, rfl⟩
      dsimp only at hr hk hr' hk' ⊢
      rw [starMap_join hσ κ (hQ i hk) hr.1 hr.2, starMap_join hσ κ (hQ i hk') hr'.1 hr'.2,
        norm_dbl_sub]
      simp only [pt_fst, pt_snd]
      rw [show 1 - r - (1 - r') = r' - r by ring, abs_sub_comm r' r]
    · refine le_trans ?_ (hbig _ (norm_nonneg _))
      set x := (1 - r) • bar σ + r • k with hx
      set x' := (1 - r') • bar σ + r' • k' with hx'
      have a1 : |r - r'| ≤ R * ‖x - x'‖ := by
        have h1 := hβ s hs x (hjs r hr k hk) x' (hjs r' hr' k' hk')
        rwa [hx, hx', beta_join hσ (hQ i hk) hr.1 hr.2, beta_join hσ (hQ i hk') hr'.1 hr'.2,
          show 1 - r - (1 - r') = r' - r by ring, abs_sub_comm r' r, ← hx, ← hx'] at h1
      have a2 : r * ‖k - k'‖ ≤ ‖x - x'‖ + |r - r'| * (2 * R) := by
        have e : r • (k - k') = (x - x') - (r - r') • (k' - bar σ) := by rw [hx, hx']; module
        calc r * ‖k - k'‖ = ‖r • (k - k')‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1]
          _ ≤ ‖x - x'‖ + ‖(r - r') • (k' - bar σ)‖ := by rw [e]; exact norm_sub_le _ _
          _ ≤ _ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdiam k' hk') (abs_nonneg _))
      have a3 : ‖r • κ k - r' • κ k'‖ ≤ r * ‖κ k - κ k'‖ + |r - r'| := by
        have e : r • κ k - r' • κ k' = r • (κ k - κ k') + (r - r') • κ k' := by module
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1, Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (hκ1 k' (hQ i hk')))
      have a4 : r * ‖κ k - κ k'‖ ≤ P * (r * ‖k - k'‖) := by
        calc r * ‖κ k - κ k'‖ ≤ r * (P * ‖k - k'‖) :=
              mul_le_mul_of_nonneg_left (hp.le k hk k' hk') hr.1
          _ = _ := by ring
      set X := ‖x - x'‖
      have hX : 0 ≤ X := norm_nonneg _
      have a5 : r * ‖k - k'‖ ≤ X + 2 * R ^ 2 * X := by nlinarith
      have a6 : P * (r * ‖k - k'‖) ≤ P * (X + 2 * R ^ 2 * X) :=
        mul_le_mul_of_nonneg_left a5 (by linarith)
      have a7 : R * X ≤ P * R ^ 2 * X := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        exact hR2.trans (le_mul_of_one_le_left (by positivity) hP)
      have a8 : P * X ≤ P * R ^ 2 * X := mul_le_mul_of_nonneg_right hPR hX
      nlinarith
    · refine le_trans ?_ (hbig _ (add_nonneg (norm_nonneg _) (abs_nonneg _)))
      set x := (1 - r) • bar σ + r • k with hx
      set x' := (1 - r') • bar σ + r' • k' with hx'
      have a1 : ‖x - x'‖ ≤ r * ‖k - k'‖ + |r - r'| * (2 * R) := by
        have e : x - x' = r • (k - k') + (r - r') • (k' - bar σ) := by rw [hx, hx']; module
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1, Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdiam k' hk') (abs_nonneg _))
      have a2 : r * ‖k - k'‖ ≤ P * (r * ‖κ k - κ k'‖) := by
        calc r * ‖k - k'‖ ≤ r * (P * ‖κ k - κ k'‖) :=
              mul_le_mul_of_nonneg_left (hp.ge k hk k' hk') hr.1
          _ = _ := by ring
      have a3 : r * ‖κ k - κ k'‖ ≤ ‖r • κ k - r' • κ k'‖ + |r - r'| := by
        have e : r • (κ k - κ k') = (r • κ k - r' • κ k') - (r - r') • κ k' := by module
        calc r * ‖κ k - κ k'‖ = ‖r • (κ k - κ k')‖ := by
              rw [norm_smul, Real.norm_of_nonneg hr.1]
          _ ≤ ‖r • κ k - r' • κ k'‖ + ‖(r - r') • κ k'‖ := by rw [e]; exact norm_sub_le _ _
          _ ≤ _ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (hκ1 k' (hQ i hk')))
      set Z := ‖r • κ k - r' • κ k'‖
      set S := |r - r'|
      have hZ : 0 ≤ Z := norm_nonneg _
      have hS : 0 ≤ S := abs_nonneg _
      have a4 : P * (r * ‖κ k - κ k'‖) ≤ P * (Z + S) := mul_le_mul_of_nonneg_left a3 (by linarith)
      have a5 : R * S ≤ P * R ^ 2 * S := by
        refine mul_le_mul_of_nonneg_right ?_ hS
        exact hR2.trans (le_mul_of_one_le_left (by positivity) hP)
      have a6 := mul_le_mul_of_nonneg_right hPR hZ
      have a7 := mul_le_mul_of_nonneg_right hPR hS
      nlinarith

end DetCofPos.Alexander
