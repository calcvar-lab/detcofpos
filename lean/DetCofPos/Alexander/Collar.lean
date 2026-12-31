import DetCofPos.Alexander.Push

/-!
# The collar of a disc in the boundary

A form of Lemma 2.4 of [Alex]. `K` is a finite simplicial complex, `F` and `B` are subcomplexes with
`B ⊆ F`. In the application, `K.space` is a region of `ℝ³`, `F.space` a disc of its
boundary and `B.space` the boundary of this disc.

`exists_collar` gives a ball `V` in `K.space` with boundary `V₁ ∪ F.space`, where `V₁` is a disc
with the same boundary as `F.space`. The rest `Y` of `K.space` meets `V` in `V₁`. These are
the hypotheses on the collar in `fill_remove`.

The collar is not the one of the note, a product `F × [0, 1]` made of dual blocks of a second
barycentric subdivision. It is pinched along `B.space`: it is the inverse image, by the push of
`exists_push`, of the region between `F.space` and the graph of a function that vanishes on
`B.space` only. No subdivision is used: the push crosses all the simplices of `F` outside `B`, and
not only the vertices.

Hypothesis, not proved here: for the simplices `σ` of `F` outside `B`, `link K σ` has a chart
(`LinkChart`). In `ℝ³` it is given by `exists_linkChart`.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ### Piecewise affine functions -/

/-- A piecewise affine function is Lipschitz on the convex subsets of its domain. -/
theorem IsPW.lip {n R : ℝ} {u : E → ℝ} {B Q : Set E} (h : IsPW n R u B) (hQ : Convex ℝ Q)
    (hQB : Q ⊆ B) : ∀ x ∈ Q, ∀ y ∈ Q, |u x - u y| ≤ R * ‖x - y‖ := by
  obtain ⟨ι, i, C, -, hC, p⟩ := h
  have hcont : ContinuousOn u B := by
    rw [← hC]
    exact (locallyFinite_of_finite C).continuousOn_iUnion (fun i => (p i).1.isClosed)
      fun i => continuousOn_of_le (p i).2.2.2
  intro x hx y hy
  set γ : ℝ → E := fun t => x + t • (y - x) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγB : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B := fun t ht => hQB (by
    have := hQ hx hy (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
    have e : γ t = (1 - t) • x + t • y := by rw [hγ]; module
    rwa [e])
  have hγd : ∀ s t : ℝ, s ≤ t → ‖γ t - γ s‖ = (t - s) * ‖x - y‖ := fun s t hst => by
    have e : γ t - γ s = (t - s) • (y - x) := by rw [hγ]; module
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith), norm_sub_rev]
  have key : Icc (0 : ℝ) 1 ⊆ {t | |u (γ t) - u x| ≤ R * (t * ‖x - y‖)} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · have h1 : ContinuousOn (fun t => u (γ t)) (Icc (0 : ℝ) 1) :=
        hcont.comp hγc.continuousOn hγB
      have := isClosed_Icc.isClosed_le
        ((h1.sub continuousOn_const).abs : ContinuousOn (fun t => |u (γ t) - u x|) (Icc (0 : ℝ) 1))
        (by fun_prop : ContinuousOn (fun t : ℝ => R * (t * ‖x - y‖)) (Icc 0 1))
      convert this using 1
      ext t; exact and_comm
    · simp [hγ]
    · rintro t ⟨ht, ht0, ht1⟩ z hz
      have hev : ∀ᶠ s in 𝓝[>] t, ∃ i, γ s ∈ C i := by
        filter_upwards [Ioo_mem_nhdsGT ht1] with s hs
        exact mem_iUnion.1 (hC.symm ▸ hγB s ⟨ht0.trans hs.1.le, hs.2.le⟩)
      obtain ⟨j, hj⟩ : ∃ j, ∃ᶠ s in 𝓝[>] t, γ s ∈ C j := by
        by_contra hcon
        push Not at hcon
        have h2 := eventually_all.2 hcon
        obtain ⟨s, ⟨k, hk⟩, hs⟩ := (hev.and h2).exists
        exact hs k hk
      have htj : γ t ∈ C j := by
        have h3 : ∃ᶠ s in 𝓝 t, γ s ∈ C j := hj.filter_mono nhdsWithin_le_nhds
        exact ((p j).1.isClosed.preimage hγc).mem_of_frequently_of_tendsto h3 tendsto_id
      obtain ⟨s, hs, hs1⟩ := (hj.and_eventually (Ioc_mem_nhdsGT hz)).exists
      refine ⟨s, ?_, hs1⟩
      have h4 := (p j).2.2.2 _ hs _ htj
      rw [hγd t s hs1.1.le] at h4
      have ht : |u (γ t) - u x| ≤ R * (t * ‖x - y‖) := ht
      change |u (γ s) - u x| ≤ R * (s * ‖x - y‖)
      calc |u (γ s) - u x| ≤ |u (γ s) - u (γ t)| + |u (γ t) - u x| := abs_sub_le _ _ _
        _ ≤ R * ((s - t) * ‖x - y‖) + R * (t * ‖x - y‖) := add_le_add h4 ht
        _ = _ := by ring
  have h1 := key (right_mem_Icc.2 zero_le_one)
  have e : γ 1 = y := by rw [hγ]; module
  rw [mem_ofPred_eq, e, one_mul, abs_sub_comm] at h1
  exact h1

/-- Composition with a homeomorphism. -/
theorem IsPW.comp {n R D : ℝ} {p : E → G} {B : Set E} {B' : Set G} {u : G → ℝ}
    (hu : IsPW n R u B') (hp : IsDist D p B B') (hR : 0 ≤ R) :
    IsPW (D * n) (R * D) (u ∘ p) B := by
  obtain ⟨ι, i, Q, c, hQ, q⟩ := hp.pieces
  obtain ⟨κ, k, C, c', hC, r⟩ := hu
  refine ⟨ι × κ, inferInstance, fun i => Q i.1 ∩ p ⁻¹' C i.2, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul c c' (Nat.cast_nonneg _) hp.pos.le
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hx, -⟩; exact hQ ▸ mem_iUnion_of_mem _ hx
    · intro hx
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hQ.symm ▸ hx : x ∈ ⋃ i, Q i)
      obtain ⟨b, hb⟩ := mem_iUnion.1 (hC.symm ▸ hp.mapsTo hx : p x ∈ ⋃ i, C i)
      exact ⟨(a, b), ha, hb⟩
  · rintro ⟨a, b⟩
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (q a).compact.of_isClosed_subset
        ((q a).continuousOn.preimage_isClosed_of_isClosed (q a).compact.isClosed
          (r b).1.isClosed) inter_subset_left
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
      refine ⟨(q a).convex hx hy hs ht hst, ?_⟩
      change p (s • x + t • y) ∈ C b
      rw [(q a).aff x hx y hy s t hs ht hst]
      exact (r b).2.1 hx' hy' hs ht hst
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
      change u (p (s • x + t • y)) = _
      rw [(q a).aff x hx y hy s t hs ht hst]
      exact (r b).2.2.1 _ hx' _ hy' s t hs ht hst
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      calc |u (p x) - u (p y)| ≤ R * ‖p x - p y‖ := (r b).2.2.2 _ hx' _ hy'
        _ ≤ R * (D * ‖x - y‖) := mul_le_mul_of_nonneg_left ((q a).le x hx y hy) hR
        _ = _ := by ring

theorem IsCells.isPW_zero {n R : ℝ} {B : Set E} (h : IsCells n B) (hR : 0 ≤ R) :
    IsPW n R (fun _ => 0) B := by
  obtain ⟨ι, i, Q, c, u, p⟩ := h
  exact ⟨ι, i, Q, c, u, fun i => ⟨(p i).1, (p i).2, fun _ _ _ _ _ _ _ _ _ => by simp,
    fun x _ y _ => by rw [sub_zero, abs_zero]; positivity⟩⟩

theorem IsCells.union {n n' : ℝ} {A B : Set E} (h : IsCells n A) (h' : IsCells n' B) :
    IsCells (n + n') (A ∪ B) := by
  obtain ⟨ι, i, Q, c, u, p⟩ := h
  obtain ⟨κ, k, C, c', u', p'⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim Q C, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Nat.cast_add]; exact add_le_add c c'
  · rw [iUnion_sum]; simp only [Sum.elim_inl, Sum.elim_inr, u, u']
  · rintro (a | b)
    exacts [p a, p' b]

/-- The inverse image of a part of the image. -/
theorem IsDist.preimage {D n : ℝ} {f : E → G} {A : Set E} {B S : Set G} (h : IsDist D f A B)
    (hS : S ⊆ B) (hc : IsCells n S) (hn : 1 ≤ n) : IsDist (D * n) f {x ∈ A | f x ∈ S} S := by
  obtain ⟨g, hg, hl, hr⟩ := h.symm
  obtain ⟨k, hk, kl, -⟩ := (hg.restrict hS hc hn).symm
  have e : g '' S = {x ∈ A | f x ∈ S} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hg.mapsTo (hS hy), by rw [hr (hS hy)]; exact hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨f x, hy, hl hx⟩
  rw [e] at hk
  refine hk.congr ?_
  rw [← e]
  rintro _ ⟨y, hy, rfl⟩
  rw [kl hy, hr (hS hy)]

/-! ### The region between the disc and the graph -/

section lensChart

variable {F B : SimplicialComplex ℝ E} {K : SimplicialComplex ℝ E} {S : Finset (Finset E)}
  {P R n κ₀ : ℝ} {δ : E → W}

/-- The sum of the functions `beta` of the simplices outside `B` vanishes on `B`. -/
theorem sum_beta_zero (hF : F.faces ⊆ K.faces) (hB : B.faces ⊆ F.faces)
    (hS : ∀ σ, σ ∈ S ↔ σ ∈ F.faces ∧ σ ∉ B.faces) {x : E} (hx : x ∈ B.space) :
    ∑ σ ∈ S, beta K σ x = 0 := by
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  refine Finset.sum_eq_zero fun σ hσ => beta_zero_of_not_subset (hF (hB hs)) hx fun h => ?_
  obtain ⟨h1, h2⟩ := (hS σ).1 hσ
  exact h2 (B.down_closed hs h (F.nonempty_of_mem_faces h1))

/-- The distance of a point of `F` to `B` is controlled by the sum of the functions `beta`. -/
theorem near_point (hF : F.faces ⊆ K.faces) (hR : 1 ≤ R) (hc : ∀ s ∈ K.faces, Ctrl K R s)
    (hS : ∀ σ, σ ∈ S ↔ σ ∈ F.faces ∧ σ ∉ B.faces) (m : ℕ) :
    ∀ t ∈ F.faces, t.card ≤ m → ∀ x ∈ convexHull ℝ (t : Set E),
      1 ≤ ∑ σ ∈ S, beta K σ x ∨ ∃ y ∈ B.space, y ∈ convexHull ℝ (t : Set E) ∧
        ‖x - y‖ ≤ 2 * R * ∑ σ ∈ S, beta K σ x := by
  classical
  induction m with
  | zero =>
    intro t ht hm
    exact absurd (F.nonempty_of_mem_faces ht).card_pos (by omega)
  | succ m ih =>
    intro t ht hm x hx
    have f0 : ∀ z, 0 ≤ ∑ σ ∈ S, beta K σ z := fun z =>
      Finset.sum_nonneg fun σ _ => beta_nonneg K σ z
    by_cases htB : t ∈ B.faces
    · refine Or.inr ⟨x, SimplicialComplex.mem_space_iff.2 ⟨t, htB, hx⟩, hx, ?_⟩
      rw [sub_self, norm_zero]
      exact mul_nonneg (by linarith) (f0 x)
    have htS : t ∈ S := (hS t).2 ⟨ht, htB⟩
    have htn := F.nonempty_of_mem_faces ht
    have hle : beta K t x ≤ ∑ σ ∈ S, beta K σ x :=
      Finset.single_le_sum (f := fun σ => beta K σ x) (fun σ _ => beta_nonneg K σ x) htS
    rcases split_at_bar (hF ht) htn subset_rfl hx with ⟨h1, -⟩ | ⟨h1, t', ht', hts, hnt, k, hk, e⟩
    · exact Or.inl (h1 ▸ hle)
    have htF : t' ∈ F.faces := F.down_closed ht hts (K.nonempty_of_mem_faces ht')
    have hlt : t'.card < t.card := Finset.card_lt_card ⟨hts, hnt⟩
    set b := beta K t x with hb
    have b0 : 0 ≤ b := beta_nonneg K t x
    have hbar := bar_mem htn
    have hkt := hull_mono hts hk
    -- the sum is larger than the combination
    have hf : b + (1 - b) * ∑ σ ∈ S, beta K σ k ≤ ∑ σ ∈ S, beta K σ x := by
      rw [← Finset.add_sum_erase _ _ htS, ← Finset.add_sum_erase S (fun σ => beta K σ x) htS,
        beta_zero_of_not_subset ht' hk hnt, zero_add, Finset.mul_sum]
      refine add_le_add hb.le (Finset.sum_le_sum fun σ hσ => ?_)
      have hσn := F.nonempty_of_mem_faces ((hS σ).1 (Finset.mem_of_mem_erase hσ)).1
      obtain ⟨u, hu, e'⟩ := exists_beta (K := K) hσn x
      rw [e']
      have h2 : (1 - b) * coord K k u ≤ coord K x u := by
        rw [e, coord_combo (hF ht) hbar hkt b0 (by linarith) (by ring)]
        linarith [mul_nonneg b0 (coord_nonneg K (bar t) u)]
      calc (1 - b) * beta K σ k ≤ (1 - b) * (σ.card * coord K k u) :=
            mul_le_mul_of_nonneg_left (beta_le hu) (by linarith)
        _ = σ.card * ((1 - b) * coord K k u) := by ring
        _ ≤ σ.card * coord K x u := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    rcases ih t' htF (by omega) k hk with h2 | ⟨y, hyB, hyt, h2⟩
    · left
      nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - b)]
    · refine Or.inr ⟨y, hyB, hull_mono hts hyt, ?_⟩
      have hyt' := hull_mono hts hyt
      have hd : ‖bar t - y‖ ≤ 2 * R := by
        refine ((hc t (hF ht) _ hbar y hyt').1).trans ?_
        have h3 : ∑ v ∈ t, |coord K (bar t) v - coord K y v| ≤
            ∑ v ∈ t, (coord K (bar t) v + coord K y v) :=
          Finset.sum_le_sum fun v _ => abs_le.2
            ⟨by linarith [coord_nonneg K (bar t) v], by linarith [coord_nonneg K y v]⟩
        rw [Finset.sum_add_distrib, (coord_weight (hF ht) hbar).sum,
          (coord_weight (hF ht) hyt').sum] at h3
        nlinarith
      have e2 : x - y = b • (bar t - y) + (1 - b) • (k - y) := by
        nth_rewrite 1 [e]; module
      calc ‖x - y‖ ≤ b * ‖bar t - y‖ + (1 - b) * ‖k - y‖ := by
            rw [e2]
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg b0, Real.norm_of_nonneg (by linarith)]
        _ ≤ b * (2 * R) + (1 - b) * (2 * R * ∑ σ ∈ S, beta K σ k) :=
            add_le_add (mul_le_mul_of_nonneg_left hd b0)
              (mul_le_mul_of_nonneg_left h2 (by linarith))
        _ = 2 * R * (b + (1 - b) * ∑ σ ∈ S, beta K σ k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hf (by linarith)

/-- A point of `F` where the sum vanishes is in `B`. -/
theorem mem_of_sum_zero (hF : F.faces ⊆ K.faces) (hR : 1 ≤ R) (hc : ∀ s ∈ K.faces, Ctrl K R s)
    (hS : ∀ σ, σ ∈ S ↔ σ ∈ F.faces ∧ σ ∉ B.faces) {x : E} (hx : x ∈ F.space)
    (h : ∑ σ ∈ S, beta K σ x = 0) : x ∈ B.space := by
  obtain ⟨t, ht, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  rcases near_point hF hR hc hS t.card t ht le_rfl x hx with h1 | ⟨y, hy, -, h1⟩
  · rw [h] at h1; exact absurd h1 (by norm_num)
  · rw [h, mul_zero] at h1
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h1)) ▸ hy

/-- The constant of `exists_lensChart`. -/
noncomputable def lensConst (κ P R n : ℝ) : ℝ := 36 * κ ^ 5 * P ^ 8 * R ^ 3 * n ^ 4

/-- **The region between the disc and the graph is a ball.** -/
theorem exists_lensChart [Nontrivial W] (hW : IsPolyNorm κ₀ W) (hK : K.faces.Finite)
    (hF : F.faces ⊆ K.faces) (hB : B.faces ⊆ F.faces) (hR : 1 ≤ R)
    (hc : ∀ s ∈ K.faces, Ctrl K R s) (hn : (K.faces.ncard : ℝ) ≤ n) (hn1 : 1 ≤ n)
    (hS : ∀ σ, σ ∈ S ↔ σ ∈ F.faces ∧ σ ∉ B.faces)
    (hpw : ∀ S' ⊆ S, ∀ p : Finset E → Prop, IsPW n R (fun x => ∑ σ ∈ S', beta K σ x)
      {x | ∃ s ∈ F.faces, p s ∧ x ∈ convexHull ℝ (s : Set E)})
    (d : IsDiscChart P B.space F.space δ) :
    ∃ T : Dbl E → Dbl W, IsDist (lensConst κ₀ P R n) T
        (under F.space fun x => ∑ σ ∈ S, beta K σ x) (closedBall 0 1) ∧
      (∀ x ∈ F.space, T (pt x 0) = lift (-1) (δ x)) ∧
      ∀ x ∈ F.space, T (pt x (∑ σ ∈ S, beta K σ x)) = lift 1 (δ x) := by
  have hP := d.dist.one_le
  have hκ : 1 ≤ κ₀ := by linarith [hW.1]
  set f : E → ℝ := fun x => ∑ σ ∈ S, beta K σ x with hf
  set g : E → ℝ := fun x => 1 - ‖δ x‖ with hg
  have f0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun v _ => beta_nonneg K v x
  have pf : IsPW n R f F.space := by rw [space_eq]; exact hpw S subset_rfl _
  have pg : IsPW (P * κ₀) (1 * P) g F.space := by
    have h1 := (isPW_norm hW zero_le_one).comp d.dist zero_le_one
    have e : (fun w : W => 1 * (1 - ‖w‖)) ∘ δ = g := by
      funext x; exact one_mul _
    rwa [e] at h1
  have g0 : ∀ x ∈ F.space, 0 ≤ g x := fun x hx => by
    have := mem_closedBall_zero_iff.1 (d.dist.mapsTo hx)
    simp only [hg]; linarith
  have gB : ∀ y ∈ B.space, g y = 0 := fun y hy => by simp only [hg, d.norm_eq hy, sub_self]
  have hPR : 1 ≤ P * R := one_le_mul_of_one_le_of_one_le hP hR
  -- comparison of the two functions
  have hgf : ∀ x ∈ F.space, g x ≤ 2 * (P * R) * f x := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    rcases near_point hF hR hc hS s.card s hs le_rfl x hxs with h1 | ⟨y, hy, hys, h1⟩
    · have h1 : 1 ≤ f x := h1
      have : g x ≤ 1 := by simp only [hg]; linarith [norm_nonneg (δ x)]
      nlinarith
    · have hsF : convexHull ℝ (s : Set E) ⊆ F.space := fun u hu =>
        SimplicialComplex.mem_space_iff.2 ⟨s, hs, hu⟩
      have h2 := pg.lip (convex_convexHull ℝ _) hsF x hxs y hys
      rw [gB y hy, sub_zero] at h2
      calc g x ≤ |g x| := le_abs_self _
        _ ≤ 1 * P * ‖x - y‖ := h2
        _ ≤ 1 * P * (2 * R * f x) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = _ := by ring
  have hfg : ∀ x ∈ F.space, f x ≤ 2 * (P * R) * g x := by
    intro x hx
    obtain ⟨e, he, hel, -⟩ := d.dist.symm
    have pe := pf.comp he (by linarith)
    have hz := d.dist.mapsTo hx
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ sphere (0 : W) 1, ‖δ x - y‖ = 1 - ‖δ x‖ := by
      rcases eq_or_ne (δ x) 0 with h0 | h0
      · obtain ⟨y, hy⟩ := NormedSpace.sphere_nonempty (x := (0 : W)).2 zero_le_one
        exact ⟨y, hy, by rw [h0, zero_sub, norm_neg, mem_sphere_zero_iff_norm.1 hy]; simp⟩
      · have h1 := norm_ne_zero_iff.2 h0
        refine ⟨‖δ x‖⁻¹ • δ x, ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1]
        · have h2 : δ x - ‖δ x‖⁻¹ • δ x = (1 - ‖δ x‖⁻¹) • δ x := by module
          have h3 : 1 ≤ ‖δ x‖⁻¹ :=
            (one_le_inv₀ (norm_pos_iff.2 h0)).2 (mem_closedBall_zero_iff.1 hz)
          rw [h2, norm_smul, Real.norm_of_nonpos (by linarith)]
          field_simp
          ring
    have h1 := pe.lip (convex_closedBall _ _) subset_rfl _ hz y (sphere_subset_closedBall hy)
    obtain ⟨y', hy', e'⟩ := d.bdry.symm ▸ hy
    have h2 : (f ∘ e) y = 0 := by
      change f (e y) = 0
      rw [← e', hel (d.sub hy')]
      exact sum_beta_zero hF hB hS hy'
    have h3 : (f ∘ e) (δ x) = f x := congrArg f (hel hx)
    rw [h2, h3, sub_zero, hxy] at h1
    have h4 := g0 x hx
    calc f x ≤ |f x| := le_abs_self _
      _ ≤ R * P * g x := h1
      _ ≤ 2 * (P * R) * g x := by nlinarith [mul_nonneg (by linarith : 0 ≤ P * R) h4]
  -- the three maps
  set N := P * κ₀ * n with hN
  have hPκ : 1 ≤ P * κ₀ := one_le_mul_of_one_le_of_one_le hP hκ
  have hN1 : 1 ≤ N := one_le_mul_of_one_le_of_one_le hPκ hn1
  have hnN : n ≤ N := le_mul_of_one_le_left (by linarith) hPκ
  have hPN : P * κ₀ ≤ N := le_mul_of_one_le_right (by linarith) hn1
  have hRR : R ≤ P * R := le_mul_of_one_le_left (by linarith) hP
  have hPP : 1 * P ≤ P * R := by rw [one_mul]; exact le_mul_of_one_le_right (by linarith) hR
  obtain ⟨T₁, hT₁, a₀, a₁⟩ := squash (pf.mono hnN hRR) (pg.mono hPN hPP) hN1 hPR
    (by linarith : 1 ≤ 2 * (P * R)) (fun x _ => f0 x) hfg hgf
  have hFn : (F.faces.ncard : ℝ) ≤ n := le_trans (by exact_mod_cast ncard_le_ncard hF hK) hn
  have hFc : IsCells n F.space := by
    obtain ⟨ι, i, C, c, u, q⟩ := isCells_faces (hK.subset hF) (fun _ => True) id hFn
    exact ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset E) : Set E), c, u.trans space_eq.symm,
      fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩
  have hT₂ := d.dist.over ((hFc.isPW_zero (by linarith : 0 ≤ P * R)).mono hnN le_rfl)
    (pg.mono hPN hPP) g0 hN1 hPR
  have himg : (fun q : Dbl E => pt (δ q.fst) (0 + q.snd)) '' under F.space g = half W 1 := by
    ext q
    constructor
    · rintro ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩
      have hy1 : y.snd ≤ 1 - ‖δ y.fst‖ := hy1
      constructor
      · change ‖δ y.fst‖ + |0 + y.snd| ≤ 1
        rw [zero_add, abs_of_nonneg hy0]; linarith
      · change 0 ≤ 1 * (0 + y.snd); linarith
    · rintro ⟨h1, h2⟩
      rw [one_mul] at h2
      rw [abs_of_nonneg h2] at h1
      have h3 : q.fst ∈ closedBall (0 : W) 1 := mem_closedBall_zero_iff.2 (by linarith)
      rw [← d.dist.image] at h3
      obtain ⟨x, hx, e⟩ := h3
      refine ⟨pt x q.snd, ⟨hx, h2, ?_⟩, dbl_ext e (zero_add _)⟩
      change q.snd ≤ 1 - ‖δ x‖
      rw [e]; linarith
  rw [himg] at hT₂
  refine ⟨_, ((shear_isDist hW (Or.inl rfl)).comp (hT₂.comp hT₁)).mono (le_of_eq ?_), ?_, ?_⟩
  · rw [hN, lensConst]; ring
  · intro x hx
    change shear 1 (pt (δ (T₁ (pt x 0)).fst) (0 + (T₁ (pt x 0)).snd)) = _
    rw [a₀ x hx, ← shear_lift_zero]
    exact congrArg (shear 1) (dbl_ext rfl (by change (0 : ℝ) + 0 = 0 * (1 - ‖δ x‖); ring))
  · intro x hx
    change shear 1 (pt (δ (T₁ (pt x (f x))).fst) (0 + (T₁ (pt x (f x))).snd)) = _
    rw [a₁ x hx, ← shear_lift_self]
    exact congrArg (shear 1) (dbl_ext rfl (by
      change (0 : ℝ) + (1 - ‖δ x‖) = 1 * (1 - ‖δ x‖); ring))

end lensChart

/-! ### The collar -/

/-- The bound of `exists_collar`. `P` is the distortion of the chart of the disc, `Pl v` the one of
the chart of the link of `v`. -/
noncomputable def collarConst {ι : Type*} (κ P R n : ℝ) (S : Finset ι) (Pl : ι → ℝ) : ℝ :=
  2 * ((∏ v ∈ S, pushConst κ (Pl v) R n) * n) ^ 2 * lensConst κ P R n ^ 2 * n

/-- The collar, with the constants of the functions `beta` as hypotheses. -/
theorem exists_collar_aux [Nontrivial W] {K F B : SimplicialComplex ℝ E} {S : Finset (Finset E)}
    {P R n κ₀ : ℝ} {Pl : Finset E → ℝ} {δ : E → W} (hW : IsPolyNorm κ₀ W) (hK : K.faces.Finite)
    (hF : F.faces ⊆ K.faces) (hB : B.faces ⊆ F.faces) (hR : 1 ≤ R)
    (hc : ∀ s ∈ K.faces, Ctrl K R s) (hn : (K.faces.ncard : ℝ) ≤ n) (hn1 : 1 ≤ n)
    (hS : ∀ σ, σ ∈ S ↔ σ ∈ F.faces ∧ σ ∉ B.faces)
    (hpw : ∀ S' ⊆ S, ∀ p : Finset E → Prop, IsPW n R (fun x => ∑ σ ∈ S', beta K σ x)
      {x | ∃ s ∈ F.faces, p s ∧ x ∈ convexHull ℝ (s : Set E)})
    (d : IsDiscChart P B.space F.space δ)
    (hβ : ∀ σ ∈ S, ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∀ y ∈ convexHull ℝ (s : Set E), |beta K σ x - beta K σ y| ≤ R * ‖x - y‖)
    (h : ∀ σ ∈ S, ∃ κ : E → W, LinkChart K F σ (Pl σ) κ) :
    ∃ (V Y V₁ : Set E) (δV : E → W), V ∪ Y = K.space ∧ V ∩ Y = V₁ ∧
      IsCells (collarConst κ₀ P R n S Pl) Y ∧
      Filled W (collarConst κ₀ P R n S Pl) (collarConst κ₀ P R n S Pl) V (V₁ ∪ F.space) ∧
      IsDiscChart (collarConst κ₀ P R n S Pl) B.space V₁ δV ∧ EqOn δV δ B.space ∧
      V₁ ∩ F.space = B.space ∧
      ∀ x ∈ V, (∀ σ ∈ S, beta K σ x = 0) → x ∈ V₁ := by
  obtain ⟨H, hH, H₁, H₂⟩ := exists_push hW hK hF hR hc hn hn1 S
    (fun σ hσ => ((hS σ).1 hσ).1) hβ hpw h
  obtain ⟨T, hT, T₀, T₁⟩ := exists_lensChart hW hK hF hB hR hc hn hn1 hS hpw d
  set f : E → ℝ := fun x => ∑ σ ∈ S, beta K σ x with hf
  set C := (∏ v ∈ S, pushConst κ₀ (Pl v) R n) * n with hC
  set L := lensConst κ₀ P R n with hL
  have hC1 : 1 ≤ C := hH.one_le
  have hL1 : 1 ≤ L := hT.one_le
  have hP := d.dist.one_le
  have hκ : 1 ≤ κ₀ := by linarith [hW.1]
  have f0 : ∀ x, 0 ≤ f x := fun x => Finset.sum_nonneg fun v _ => beta_nonneg K v x
  have hFK := space_mono hF
  have hFn : (F.faces.ncard : ℝ) ≤ n := le_trans (by exact_mod_cast ncard_le_ncard hF hK) hn
  have cells : ∀ {A : SimplicialComplex ℝ E}, A.faces.Finite → (A.faces.ncard : ℝ) ≤ n →
      IsCells n A.space := fun hA hAn => by
    obtain ⟨ι, i, C, c, u, q⟩ := isCells_faces hA (fun _ => True) id hAn
    exact ⟨ι, i, fun i => convexHull ℝ ((id (C i) : Finset E) : Set E), c, u.trans space_eq.symm,
      fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩
  have hFc := cells (hK.subset hF) hFn
  obtain ⟨zK, hzK, -, -⟩ := ((cells hK hn).zero hn1).symm
  obtain ⟨zF, hzF, hzFl, -⟩ := (hFc.zero hn1).symm
  -- the parts of the enlarged ball
  have u₁ : under F.space f ⊆ lens K.space F.space f := subset_union_right
  have u₂ : (fun x => pt x (0 : ℝ)) '' K.space ⊆ lens K.space F.space f := subset_union_left
  have u₃ : (fun x => pt x (0 : ℝ)) '' F.space ⊆ under F.space f := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨hx, le_rfl, f0 x⟩
  have hV := hH.preimage u₁ hT.isCells hL1
  have hY := hH.preimage u₂ hzK.isCells hn1
  have hV₁ := hH.preimage (u₃.trans u₁) hzF.isCells hn1
  set V := {x ∈ K.space | H x ∈ under F.space f} with hVdef
  set Y := {x ∈ K.space | H x ∈ (fun x => pt x (0 : ℝ)) '' K.space} with hYdef
  set V₁ := {x ∈ K.space | H x ∈ (fun x => pt x (0 : ℝ)) '' F.space} with hV₁def
  have hFV : F.space ⊆ V := fun x hx => ⟨hFK hx, by rw [H₁ x hx]; exact ⟨hx, f0 x, le_rfl⟩⟩
  have hV₁V : V₁ ⊆ V := fun x hx => ⟨hx.1, u₃ hx.2⟩
  have hBF := space_mono hB
  have hB0 : ∀ x ∈ B.space, f x = 0 := fun x hx => sum_beta_zero hF hB hS hx
  have hBV : B.space ⊆ V₁ := fun x hx =>
    ⟨hFK (hBF hx), x, hBF hx, (H₂ x (hFK (hBF hx)) (hB0 x hx)).symm⟩
  -- constants
  have hC0 : 0 < C := by linarith
  have hL0 : 0 < L := by linarith
  have hn0 : 0 < n := by linarith
  have hcc : collarConst κ₀ P R n S Pl = 2 * C ^ 2 * L ^ 2 * n := by rw [collarConst]
  have b₁ : C * n ≤ 2 * C ^ 2 * L ^ 2 * n := by
    have h1 : C ≤ C ^ 2 := le_self_pow₀ hC1 (by norm_num)
    have h2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have : C * 1 ≤ C ^ 2 * L ^ 2 := mul_le_mul h1 h2 zero_le_one (by positivity)
    nlinarith
  have b₂ : L * (C * L) ≤ 2 * C ^ 2 * L ^ 2 * n := by
    have h1 : C ≤ C ^ 2 * n := by
      calc C = C ^ 1 * 1 := by ring
        _ ≤ C ^ 2 * n := by gcongr; norm_num
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L ^ 2)
    nlinarith [mul_pos (mul_pos (pow_pos hC0 2) (pow_pos hL0 2)) hn0]
  have b₃ : L * (C * L) * (C * n + n) ≤ 2 * C ^ 2 * L ^ 2 * n := by
    have h1 : C * n + n ≤ 2 * (C * n) := by nlinarith
    calc _ ≤ L * (C * L) * (2 * (C * n)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have b₄ : P * (n * (C * n)) ≤ 2 * C ^ 2 * L ^ 2 * n := by
    have h1 : P * n ≤ L := by
      have hk : 1 ≤ 36 * κ₀ ^ 5 := by nlinarith [one_le_pow₀ hκ (n := 5)]
      calc P * n = 1 * P ^ 1 * 1 * n ^ 1 := by ring
        _ ≤ 36 * κ₀ ^ 5 * P ^ 8 * R ^ 3 * n ^ 4 := by
          gcongr
          · norm_num
          · exact one_le_pow₀ hR
          · norm_num
        _ = L := by rw [hL, lensConst]
    have h2 : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
    calc P * (n * (C * n)) = P * n * (C * n) := by ring
      _ ≤ L ^ 2 * (C * n) := mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ ≤ L ^ 2 * (2 * C ^ 2 * n) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hn0.le) (by positivity)
          nlinarith
      _ = _ := by ring
  rw [hcc]
  refine ⟨V, Y, V₁, δ ∘ zF ∘ H, ?_, ?_, ?_, ⟨union_subset hV₁V hFV, T ∘ H, ?_, ?_⟩,
    ⟨hBV, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro (h1 | h1) <;> exact h1.1
    · intro hx
      rcases hH.mapsTo hx with h1 | h1
      · exact Or.inr ⟨hx, h1⟩
      · exact Or.inl ⟨hx, h1⟩
  · ext x
    constructor
    · rintro ⟨⟨hx, h1⟩, -, y, hy, e⟩
      refine ⟨hx, y, ?_, e⟩
      rw [← e] at h1
      exact h1.1
    · intro hx
      exact ⟨hV₁V hx, hx.1, image_mono hFK hx.2⟩
  · exact (hY.mono b₁).isCells
  · exact (hT.comp hV).mono b₂
  · have h1 := (hT.comp hV).restrict (union_subset hV₁V hFV) (hV₁.isCells.union hFc)
      (by nlinarith : 1 ≤ C * n + n)
    have e : (T ∘ H) '' (V₁ ∪ F.space) = sphere 0 1 := by
      rw [← graph_union, union_comm (graph W 1), image_union]
      congr 1
      · rw [← (lift_isDist hW (σ := -1) (by norm_num)).image, ← d.dist.image]
        ext q
        constructor
        · rintro ⟨x, ⟨-, y, hy, e⟩, rfl⟩
          refine ⟨δ y, mem_image_of_mem _ hy, ?_⟩
          change _ = T (H x)
          rw [← e, T₀ y hy]
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          have h2 : pt y 0 ∈ H '' K.space := hH.image ▸ u₁ (u₃ (mem_image_of_mem _ hy))
          obtain ⟨x, hx, e⟩ := h2
          exact ⟨x, ⟨hx, y, hy, e.symm⟩, by change T (H x) = _; rw [e, T₀ y hy]⟩
      · rw [← (lift_isDist hW (σ := 1) (by norm_num)).image, ← d.dist.image, image_image]
        exact image_congr fun x hx => by change T (H x) = _; rw [H₁ x hx, T₁ x hx]
    rw [e] at h1
    exact h1.mono b₃
  · exact (d.dist.comp (hzF.comp hV₁)).mono b₄
  · rw [← d.bdry]
    refine image_congr fun x hx => ?_
    change δ (zF (H x)) = δ x
    rw [H₂ x (hFK (hBF hx)) (hB0 x hx)]
    exact congrArg δ (hzFl (hBF hx))
  · intro x hx
    change δ (zF (H x)) = δ x
    rw [H₂ x (hFK (hBF hx)) (hB0 x hx)]
    exact congrArg δ (hzFl (hBF hx))
  · refine Subset.antisymm ?_ fun x hx => ⟨hBV hx, hBF hx⟩
    rintro x ⟨⟨-, y, hy, e⟩, hx⟩
    rw [H₁ x hx] at e
    have h0 : ∑ σ ∈ S, beta K σ x = 0 := by
      have h1 := congrArg (fun q : Dbl E => q.snd) e
      exact h1.symm
    exact mem_of_sum_zero hF hR hc hS hx h0
  · rintro x ⟨hx, h1⟩ h0
    have e := H₂ x hx (Finset.sum_eq_zero h0)
    refine ⟨hx, x, ?_, e.symm⟩
    rw [e] at h1
    exact h1.1

/-- **The collar** (Lemma 2.4 of [Alex], in the pinched form that Lemma 2.5 uses). `S` is the set of
the simplices of `F` that are not in `B`. -/
theorem exists_collar [Nontrivial W] {K F B : SimplicialComplex ℝ E} {S : Finset (Finset E)}
    {P R n κ₀ : ℝ} {Pl : Finset E → ℝ} {δ : E → W} (hW : IsPolyNorm κ₀ W) (hK : K.faces.Finite)
    (h4 : ∀ s ∈ K.faces, s.card ≤ 4) (hF : F.faces ⊆ K.faces) (hB : B.faces ⊆ F.faces)
    (hR : 1 ≤ R) (hc : ∀ s ∈ K.faces, Ctrl K R s) (hn : (K.faces.ncard : ℝ) ≤ n) (hn1 : 1 ≤ n)
    (hS : ∀ σ, σ ∈ S ↔ σ ∈ F.faces ∧ σ ∉ B.faces) (d : IsDiscChart P B.space F.space δ)
    (h : ∀ σ ∈ S, ∃ κ : E → W, LinkChart K F σ (Pl σ) κ) :
    ∃ (V Y V₁ : Set E) (δV : E → W), V ∪ Y = K.space ∧ V ∩ Y = V₁ ∧
      IsCells (collarConst κ₀ P (4 * n * R) (65536 * n) S Pl) Y ∧
      Filled W (collarConst κ₀ P (4 * n * R) (65536 * n) S Pl)
        (collarConst κ₀ P (4 * n * R) (65536 * n) S Pl) V (V₁ ∪ F.space) ∧
      IsDiscChart (collarConst κ₀ P (4 * n * R) (65536 * n) S Pl) B.space V₁ δV ∧
      EqOn δV δ B.space ∧ V₁ ∩ F.space = B.space ∧
      ∀ x ∈ V, (∀ σ ∈ S, beta K σ x = 0) → x ∈ V₁ := by
  have hRR : R ≤ 4 * n * R := by nlinarith
  have hc' : ∀ s ∈ K.faces, Ctrl K (4 * n * R) s := fun s hs x hx y hy => by
    obtain ⟨h1, h2⟩ := hc s hs x hx y hy
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hRR
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right hRR (norm_nonneg _))⟩
  refine exists_collar_aux hW hK hF hB (hR.trans hRR) hc' (by linarith) (by linarith) hS ?_ d ?_ h
  · intro S' hS' p
    refine (isPW_beta hK h4 (by linarith) hc hF hn S' (fun σ hσ => F.nonempty_of_mem_faces
      ((hS σ).1 (hS' hσ)).1) p).mono le_rfl ?_
    have h1 : (S'.card : ℝ) ≤ n := by
      refine le_trans ?_ hn
      rw [← ncard_coe_finset S']
      exact_mod_cast ncard_le_ncard (fun σ hσ => hF ((hS σ).1 (hS' hσ)).1) hK
    nlinarith
  · intro σ _ s hs x hx y hy
    refine (beta_lip (hc s hs) hs hx hy).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : (s.card : ℝ) ≤ 4 := by exact_mod_cast h4 s hs
    nlinarith

/-- **The bound of the note**, `exp (C m ^ 2)`: if `κ`, `R` and `n` are at most `exp m`, if `S` has
at most `m` elements, if `P ≤ exp A` and if `Pl v ≤ exp (a v)`, the constant is at most
`exp (90 m ^ 2 + 4 ∑ a v + 16 A)`. With Lemma 2.1, `a v = 30 (m v) ^ 2` and `A = 30 m ^ 2`, where
`m v` is the number of triangles of the link of `v`. -/
theorem collarConst_le {κ P R n m A : ℝ} {ι : Type*} {S : Finset ι} {Pl a : ι → ℝ}
    (hκ : 0 ≤ κ) (hP : 0 ≤ P) (hR : 0 ≤ R) (hn : 0 ≤ n) (hm : 1 ≤ m) (hκm : κ ≤ Real.exp m)
    (hRm : R ≤ Real.exp m) (hnm : n ≤ Real.exp m) (hS : (S.card : ℝ) ≤ m) (hPA : P ≤ Real.exp A)
    (hl : ∀ v ∈ S, 0 ≤ Pl v ∧ Pl v ≤ Real.exp (a v)) :
    collarConst κ P R n S Pl ≤ Real.exp (90 * m ^ 2 + 4 * ∑ v ∈ S, a v + 16 * A) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h9700 : (9700 : ℝ) ≤ Real.exp 10 := by
    calc (9700 : ℝ) ≤ 2.7 ^ 10 := by norm_num
      _ ≤ Real.exp 1 ^ 10 := by gcongr
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  have h36 : (36 : ℝ) ≤ Real.exp 4 := by
    calc (36 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have push : ∀ v ∈ S, pushConst κ (Pl v) R n ≤ Real.exp (10 + 17 * m + 2 * a v) := by
    intro v hv
    obtain ⟨h3, h4⟩ := hl v hv
    calc pushConst κ (Pl v) R n = 9700 * κ ^ 3 * Pl v ^ 2 * R ^ 6 * n ^ 8 := by
          rw [pushConst, pushOne]; ring
      _ ≤ Real.exp 10 * Real.exp m ^ 3 * Real.exp (a v) ^ 2 * Real.exp m ^ 6 *
          Real.exp m ^ 8 := by gcongr
      _ = _ := by
          simp only [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
  have hC : (∏ v ∈ S, pushConst κ (Pl v) R n) * n ≤
      Real.exp (28 * m ^ 2 + 2 * ∑ v ∈ S, a v) := by
    have h3 : ∏ v ∈ S, pushConst κ (Pl v) R n ≤ ∏ v ∈ S, Real.exp (10 + 17 * m + 2 * a v) :=
      Finset.prod_le_prod (fun v hv => by
        have := (hl v hv).1
        rw [pushConst, pushOne]; positivity) push
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum] at h3
    have h5 := mul_le_mul_of_nonneg_right hS (by linarith : 0 ≤ 10 + 17 * m)
    calc _ ≤ Real.exp (S.card * (10 + 17 * m) + 2 * ∑ v ∈ S, a v) * Real.exp m :=
          mul_le_mul h3 hnm hn (Real.exp_pos _).le
      _ = Real.exp (S.card * (10 + 17 * m) + 2 * ∑ v ∈ S, a v + m) :=
          (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  have hC0 : 0 ≤ (∏ v ∈ S, pushConst κ (Pl v) R n) * n :=
    mul_nonneg (Finset.prod_nonneg fun v hv => by
      have := (hl v hv).1
      rw [pushConst, pushOne]; positivity) hn
  have hL : lensConst κ P R n ≤ Real.exp (4 + 12 * m + 8 * A) := by
    calc lensConst κ P R n = 36 * κ ^ 5 * P ^ 8 * R ^ 3 * n ^ 4 := rfl
      _ ≤ Real.exp 4 * Real.exp m ^ 5 * Real.exp A ^ 8 * Real.exp m ^ 3 * Real.exp m ^ 4 := by
          gcongr
      _ = _ := by
          simp only [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
  have hL0 : 0 ≤ lensConst κ P R n := by rw [lensConst]; positivity
  calc collarConst κ P R n S Pl
      ≤ Real.exp 1 * Real.exp (28 * m ^ 2 + 2 * ∑ v ∈ S, a v) ^ 2 *
        Real.exp (4 + 12 * m + 8 * A) ^ 2 * Real.exp m := by
        rw [collarConst]; gcongr
    _ = Real.exp (1 + 2 * (28 * m ^ 2 + 2 * ∑ v ∈ S, a v) + 2 * (4 + 12 * m + 8 * A) + m) := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

end DetCofPos.Alexander
