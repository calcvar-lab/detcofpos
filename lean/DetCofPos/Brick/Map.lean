import DetCofPos.Brick.Metric
import DetCofPos.Annulus.UnitMetric

/-!
# The map from the bricks onto the dual cells

`dmap` is the bijection of the space which is affine on every simplex of the subdivided paving and
maps `qpt s` to `bpt s`. It is bi-Lipschitz with an absolute constant: `exists_biLip`.
-/

open Set Metric Geometry

namespace DetCofPos.Brick

open Alexander (IsChainF latPt)

/-- The simplex of the subdivided paving given by a chain. -/
def cellQ (c : Finset (Finset Lat)) : Set (Sp 3) := convexHull ℝ (qpt '' (c : Set (Finset Lat)))

/-- The simplex of the subdivided Kuhn triangulation given by a chain. -/
def cellB (c : Finset (Finset Lat)) : Set (Sp 3) := convexHull ℝ (bpt '' (c : Set (Finset Lat)))

theorem mem_hull_image {κ : Type*} {c : Finset κ} {v : κ → Sp 3} {p : Sp 3} :
    p ∈ convexHull ℝ (v '' (c : Set κ)) ↔
      ∃ a : κ → ℝ, (∀ s ∈ c, 0 ≤ a s) ∧ ∑ s ∈ c, a s = 1 ∧ ∑ s ∈ c, a s • v s = p := by
  classical
  constructor
  · intro hp
    have hcv : Convex ℝ {p | ∃ a : κ → ℝ, (∀ s ∈ c, 0 ≤ a s) ∧ ∑ s ∈ c, a s = 1 ∧
        ∑ s ∈ c, a s • v s = p} := by
      rintro _ ⟨a, a0, a1, rfl⟩ _ ⟨b, b0, b1, rfl⟩ r t hr ht hrt
      refine ⟨fun s => r * a s + t * b s, fun s hs =>
        add_nonneg (mul_nonneg hr (a0 s hs)) (mul_nonneg ht (b0 s hs)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a1, b1, mul_one, mul_one,
          hrt]
      · simp only [add_smul, mul_smul]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
    refine convexHull_min ?_ hcv hp
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨fun t => if t = s then 1 else 0, fun t _ => ?_, ?_, ?_⟩
    · beta_reduce; split_ifs <;> norm_num
    · rw [Finset.sum_ite_eq' c s, if_pos (Finset.mem_coe.1 hs)]
    · simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' c s, if_pos (Finset.mem_coe.1 hs)]
  · rintro ⟨a, a0, a1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem a0 a1 fun s hs =>
      subset_convexHull ℝ _ (mem_image_of_mem v hs)

theorem isCompact_cellQ (c : Finset (Finset Lat)) : IsCompact (cellQ c) :=
  (c.finite_toSet.image _).isCompact_convexHull ℝ

theorem isCompact_cellB (c : Finset (Finset Lat)) : IsCompact (cellB c) :=
  (c.finite_toSet.image _).isCompact_convexHull ℝ

/-- **The map.** -/
noncomputable def dmap (p : Sp 3) : Sp 3 :=
  ∑ s ∈ (exists_rep p).choose, (exists_rep p).choose_spec.choose s • bpt s

variable {c : Finset (Finset Lat)} {a : Finset Lat → ℝ} {p q : Sp 3}

theorem IsRep.dmap_eq (h : IsRep c a p) : dmap p = ∑ s ∈ c, a s • bpt s := by
  obtain ⟨e1, e2⟩ := h.unique (exists_rep p).choose_spec.choose_spec
  exact Finset.sum_congr e1.symm fun s hs => by rw [e2 s (e1 ▸ hs)]

theorem IsCh.exists_isRep (h : IsCh c) (a0 : ∀ s ∈ c, 0 ≤ a s) (a1 : ∑ s ∈ c, a s = 1) :
    IsRep (c.filter fun s => 0 < a s) a (∑ s ∈ c, a s • qpt s) ∧
      ∑ s ∈ c.filter (fun s => 0 < a s), a s • bpt s = ∑ s ∈ c, a s • bpt s := by
  have h0 : ∀ s ∈ c, s ∉ c.filter (fun s => 0 < a s) → a s = 0 := fun s hs h =>
    le_antisymm (not_lt.1 fun h' => h (Finset.mem_filter.2 ⟨hs, h'⟩)) (a0 s hs)
  have hs := Finset.filter_subset (fun s => 0 < a s) c
  refine ⟨⟨h.1.mono hs, fun s h' => h.2 s (hs h'), fun s h' => (Finset.mem_filter.1 h').2, ?_, ?_⟩,
    ?_⟩
  · rw [← a1]; exact Finset.sum_subset hs h0
  · exact Finset.sum_subset hs fun s h1 h2 => by rw [h0 s h1 h2, zero_smul]
  · exact Finset.sum_subset hs fun s h1 h2 => by rw [h0 s h1 h2, zero_smul]

theorem IsCh.dmap_sum (h : IsCh c) (a0 : ∀ s ∈ c, 0 ≤ a s) (a1 : ∑ s ∈ c, a s = 1) :
    dmap (∑ s ∈ c, a s • qpt s) = ∑ s ∈ c, a s • bpt s := by
  obtain ⟨h1, h2⟩ := h.exists_isRep a0 a1
  rw [h1.dmap_eq, h2]

theorem IsRep.mem_cellQ (h : IsRep c a p) : p ∈ cellQ c :=
  mem_hull_image.2 ⟨a, fun s hs => (h.pos s hs).le, h.sum, h.bary⟩

theorem IsCh.image_cellQ (h : IsCh c) : dmap '' cellQ c = cellB c := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, a0, a1, rfl⟩ := mem_hull_image.1 hx
    rw [h.dmap_sum a0 a1]; exact mem_hull_image.2 ⟨a, a0, a1, rfl⟩
  · intro hy
    obtain ⟨a, a0, a1, rfl⟩ := mem_hull_image.1 hy
    exact ⟨_, mem_hull_image.2 ⟨a, a0, a1, rfl⟩, h.dmap_sum a0 a1⟩

/-- `dmap` is affine on the simplices. -/
theorem IsCh.affOn (h : IsCh c) : Alexander.AffOn dmap (cellQ c) := by
  intro x hx y hy r t hr ht hrt
  obtain ⟨a, a0, a1, rfl⟩ := mem_hull_image.1 hx
  obtain ⟨b, b0, b1, rfl⟩ := mem_hull_image.1 hy
  have e : ∀ v : Finset Lat → Sp 3, r • ∑ s ∈ c, a s • v s + t • ∑ s ∈ c, b s • v s =
      ∑ s ∈ c, (r * a s + t * b s) • v s := fun v => by
    simp only [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  rw [e, h.dmap_sum a0 a1, h.dmap_sum b0 b1, e]
  refine h.dmap_sum (fun s hs =>
    add_nonneg (mul_nonneg hr (a0 s hs)) (mul_nonneg ht (b0 s hs))) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a1, b1, mul_one, mul_one, hrt]

/-- The bounds on one simplex. -/
theorem IsCh.bounds {R : ℝ} (hR : ∀ c, IsCh c → ∀ w : Finset Lat → ℝ, ∑ s ∈ c, w s = 0 →
    ‖∑ s ∈ c, w s • bpt s‖ ≤ R * ‖∑ s ∈ c, w s • qpt s‖ ∧
    ‖∑ s ∈ c, w s • qpt s‖ ≤ R * ‖∑ s ∈ c, w s • bpt s‖) (h : IsCh c) (hp : p ∈ cellQ c)
    (hq : q ∈ cellQ c) : ‖dmap p - dmap q‖ ≤ R * ‖p - q‖ ∧ ‖p - q‖ ≤ R * ‖dmap p - dmap q‖ := by
  obtain ⟨a, a0, a1, rfl⟩ := mem_hull_image.1 hp
  obtain ⟨b, b0, b1, rfl⟩ := mem_hull_image.1 hq
  have e : ∀ v : Finset Lat → Sp 3, ∑ s ∈ c, a s • v s - ∑ s ∈ c, b s • v s =
      ∑ s ∈ c, (a s - b s) • v s := fun v => by
    simp only [sub_smul]; rw [Finset.sum_sub_distrib]
  rw [h.dmap_sum a0 a1, h.dmap_sum b0 b1, e, e]
  exact hR c h _ (by rw [Finset.sum_sub_distrib, a1, b1, sub_self])

/-! ### The map is a bijection -/

theorem exists_chain_of_mem {n : ℕ} {t : Finset (Sp 3)} (ht : t ∈ (cubeCx n).faces) :
    ∃ c, IsCh c ∧ (t : Set (Sp 3)) = bpt '' (c : Set (Finset Lat)) := by
  classical
  obtain ⟨d, -, d2, d3, rfl⟩ := Alexander.mem_sdCx.1 ht
  choose! f f1 f2 f3 f4 using fun s hs => Alexander.mem_boxCx.1 (d2 s hs)
  have f5 : ∀ s ∈ d, cpt (f s) = s := fun s hs => (f4 s hs).symm
  refine ⟨d.image f, ⟨?_, ?_⟩, ?_⟩
  · intro s hs t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    rw [← cpt_subset, ← cpt_subset (s := f v), f5 u hu, f5 v hv]
    exact d3 u hu v hv
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨f2 u hu, f1 u hu⟩
  · rw [Finset.coe_image, Finset.coe_image, image_image]
    exact image_congr fun u hu => by rw [bpt, f5 u hu]

theorem dmap_surj : Function.Surjective dmap := by
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := (norm_nonneg y).trans_lt hn
    exact_mod_cast this
  have hy : y ∈ (cubeCx n).space := by
    rw [cubeCx_space_eq hn0]; exact mem_closedBall_zero_iff.2 hn.le
  obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
  obtain ⟨c, hc, e⟩ := exists_chain_of_mem ht
  rw [e] at hyt
  have : y ∈ dmap '' cellQ c := by rw [hc.image_cellQ]; exact hyt
  exact this.imp fun _ h => h.2

/-- The weights are given by the image. -/
theorem IsRep.coord_eq {n : ℕ} (h : IsRep c a p) (hn : IsFlag n c) {s : Finset Lat}
    (hs : Clq s) (hne : s.Nonempty) (hsn : ∀ x ∈ s, Alexander.InBox n x) :
    (s ∈ c → coord (cubeCx n) (dmap p) (bpt s) = a s) ∧
      (s ∉ c → coord (cubeCx n) (dmap p) (bpt s) = 0) := by
  classical
  have inj : ∀ u ∈ c, ∀ v ∈ c, bpt u = bpt v → u = v := fun u hu v hv e => hn.bpt_eq hn hu hv e
  have hs' : IsFlag n {s} := by
    refine ⟨fun u hu v hv => ?_, fun u hu => ?_⟩
    · rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv]; exact Or.inl subset_rfl
    · rw [Finset.mem_singleton.1 hu]; exact ⟨hne, hs, hsn⟩
  have hf : c.image bpt ∈ (cubeCx n).faces := chain_mem h.nonempty (fun s hs => hn.cpt_mem hs) hn.1
  set w : Sp 3 → ℝ := fun v => ∑ u ∈ c, if bpt u = v then a u else 0 with hw
  have w1 : ∀ u ∈ c, w (bpt u) = a u := fun u hu => by
    simp only [hw]
    rw [Finset.sum_eq_single u (fun v hv hvu => if_neg fun e => hvu (inj v hv u hu e))
      (fun h => absurd hu h), if_pos rfl]
  have w0 : ∀ v ∉ c.image bpt, w v = 0 := fun v hv =>
    Finset.sum_eq_zero fun u hu => if_neg fun e : bpt u = v =>
      hv (by rw [← e]; exact Finset.mem_image_of_mem _ hu)
  have W : IsWeight (c.image bpt) w (dmap p) := by
    refine ⟨fun v => Finset.sum_nonneg fun u hu => ?_, w0, ?_, ?_⟩
    · split_ifs
      · exact (h.pos u hu).le
      · exact le_rfl
    · rw [Finset.sum_image inj, Finset.sum_congr rfl w1, h.sum]
    · rw [Finset.sum_image inj, h.dmap_eq]
      exact Finset.sum_congr rfl fun u hu => by rw [w1 u hu]
  rw [DetCofPos.coord_eq hf W]
  refine ⟨w1 s, fun hsc => w0 _ fun h1 => ?_⟩
  obtain ⟨u, hu, e⟩ := Finset.mem_image.1 h1
  have e' : u = s := hn.bpt_eq hs' hu (Finset.mem_singleton_self s) e
  exact hsc (e' ▸ hu)

theorem dmap_inj : Function.Injective dmap := by
  classical
  intro p q hpq
  obtain ⟨c, a, h⟩ := exists_rep p
  obtain ⟨d, b, h'⟩ := exists_rep q
  obtain ⟨n, -, H⟩ := exists_inBox ((c ∪ d).biUnion id)
  have hb : ∀ s ∈ c ∪ d, ∀ x ∈ s, Alexander.InBox n x := fun s hs x hx =>
    H x (Finset.mem_biUnion.2 ⟨s, hs, hx⟩)
  have hc : IsFlag n c := ⟨h.chain, fun s hs =>
    ⟨(h.clq s hs).2, (h.clq s hs).1, hb s (Finset.mem_union_left _ hs)⟩⟩
  have hd : IsFlag n d := ⟨h'.chain, fun s hs =>
    ⟨(h'.clq s hs).2, (h'.clq s hs).1, hb s (Finset.mem_union_right _ hs)⟩⟩
  have e : c = d := by
    ext s
    constructor
    · intro hs
      by_contra hsd
      have h1 := (h.coord_eq hc (h.clq s hs).1 (h.clq s hs).2 (hc.2 s hs).2.2).1 hs
      have h2 := (h'.coord_eq hd (h.clq s hs).1 (h.clq s hs).2 (hc.2 s hs).2.2).2 hsd
      rw [hpq, h2] at h1; exact (h.pos s hs).ne h1
    · intro hs
      by_contra hsd
      have h1 := (h'.coord_eq hd (h'.clq s hs).1 (h'.clq s hs).2 (hd.2 s hs).2.2).1 hs
      have h2 := (h.coord_eq hc (h'.clq s hs).1 (h'.clq s hs).2 (hd.2 s hs).2.2).2 hsd
      rw [← hpq, h2] at h1; exact (h'.pos s hs).ne h1
  subst e
  rw [← h.bary, ← h'.bary]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 := (h.coord_eq hc (h.clq s hs).1 (h.clq s hs).2 (hc.2 s hs).2.2).1 hs
  have h2 := (h'.coord_eq hd (h.clq s hs).1 (h.clq s hs).2 (hc.2 s hs).2.2).1 hs
  rw [← h1, ← h2, hpq]

/-! ### The map is bi-Lipschitz -/

/-- The chains whose simplices meet a compact set are finitely many. -/
theorem finite_chains {T : Set (Sp 3)} (hT : IsCompact T) :
    ∃ I : Set (Finset (Finset Lat)), I.Finite ∧ (∀ c ∈ I, IsCh c) ∧
      ∀ p ∈ T, ∀ c a, IsRep c a p → c ∈ I := by
  classical
  have hF := locallyFinite_brk.finite_nonempty_inter_compact hT
  set F := hF.toFinset
  refine ⟨{c | IsCh c} ∩ ((nbA F).powerset.powerset : Set (Finset (Finset Lat))),
    (Finset.finite_toSet _).inter_of_right _, fun c hc => hc.1, fun p hp c a h => ⟨h.isCh, ?_⟩⟩
  refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun s hs => Finset.mem_powerset.2 fun y hy => ?_)
  obtain ⟨x, hx⟩ := idx_nonempty p
  have hxs := h.idx_mem.2 s hs hx
  exact mem_nbA F (hF.mem_toFinset.2 ⟨p, mem_idx.1 hx, hp⟩) ((h.clq s hs).1 y hy x hxs)

/-- **The map is bi-Lipschitz with an absolute constant.** -/
theorem exists_biLip : ∃ R : ℝ, 1 ≤ R ∧ BiLip R dmap univ := by
  obtain ⟨R, hR1, hR⟩ := exists_const
  refine ⟨2 * R, by linarith, fun x _ y _ => ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (by linarith)]
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖dmap x‖ ‖dmap y‖)
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := (le_max_of_le_left (norm_nonneg _)).trans_lt hn
      exact_mod_cast this
    set k := Function.invFun dmap with hk
    have kl : ∀ x, k (dmap x) = x := Function.leftInverse_invFun dmap_inj
    have mem : ∀ z, ‖z‖ < n → z ∈ (cubeCx n).space := fun z hz => by
      rw [cubeCx_space_eq hn0]; exact mem_closedBall_zero_iff.2 hz.le
    have h := lip_of_cover (X := Sp 3) (I := (cubeCx n).faces)
      (Alexander.sdCx_finite (Alexander.boxCx_finite n))
      (C := fun t => convexHull ℝ (t : Set (Sp 3)))
      (fun t _ => (t.finite_toSet.isCompact_convexHull ℝ).isClosed)
      (A := (cubeCx n).space) (by rw [cubeCx_space_eq hn0]; exact convex_closedBall _ _)
      (fun z hz => by
        obtain ⟨t, ht, h⟩ := SimplicialComplex.mem_space_iff.1 hz
        exact mem_iUnion₂.2 ⟨t, ht, h⟩) (F := k) (L := R) (by linarith)
      (fun t ht u hu v hv => by
        obtain ⟨c, hc, e⟩ := exists_chain_of_mem ht
        have hu := hu.1; have hv := hv.1
        rw [e] at hu hv
        obtain ⟨u, hu', rfl⟩ := hc.image_cellQ.symm.subset hu
        obtain ⟨v, hv', rfl⟩ := hc.image_cellQ.symm.subset hv
        rw [kl, kl, dist_eq_norm]
        exact (hc.bounds hR hu' hv').2.trans
          (mul_le_mul_of_nonneg_left (norm_le_eN _) (by linarith)))
      (mem _ ((le_max_left _ _).trans_lt hn)) (mem _ ((le_max_right _ _).trans_lt hn))
    rw [kl, kl, dist_eq_norm] at h
    calc eN (x - y) ≤ 2 * ‖x - y‖ := eN_le_two_of_abs fun i => norm_le_pi_norm (x - y) i
      _ ≤ 2 * (R * eN (dmap x - dmap y)) := by linarith
      _ = _ := by ring
  · obtain ⟨I, h1, h2, h3⟩ := finite_chains (T := segment ℝ x y) (by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop))
    have h := lip_of_cover (X := Sp 3) h1 (C := cellQ) (fun c _ => (isCompact_cellQ c).isClosed)
      (convex_segment (𝕜 := ℝ) x y) (fun z hz => by
        obtain ⟨c, a, h⟩ := exists_rep z
        exact mem_iUnion₂.2 ⟨c, h3 z hz c a h, h.mem_cellQ⟩) (F := dmap) (L := R) (by linarith)
      (fun c hc u hu v hv => by
        rw [dist_eq_norm]
        exact ((h2 c hc).bounds hR hu.1 hv.1).1.trans
          (mul_le_mul_of_nonneg_left (norm_le_eN _) (by linarith)))
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    rw [dist_eq_norm] at h
    calc eN (dmap x - dmap y) ≤ 2 * ‖dmap x - dmap y‖ :=
          eN_le_two_of_abs fun i => norm_le_pi_norm (dmap x - dmap y) i
      _ ≤ 2 * (R * eN (x - y)) := by linarith
      _ = _ := by ring

end DetCofPos.Brick
