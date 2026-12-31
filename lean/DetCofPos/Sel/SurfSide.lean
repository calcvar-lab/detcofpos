import DetCofPos.Sel.CollarMap
import DetCofPos.Sel.GridFill
import DetCofPos.Sel.KuhnMetric
import DetCofPos.Alexander.RatApprox

/-!
# The two sides of the surface

Let `A` be a finite set of lattice points, in the interior of the cube `[-n, n]³`. The surface
`surfCx A n` is the set of the points of the cube where the largest coordinate with respect to the
vertices in `A` is equal to the largest coordinate with respect to the other vertices.

* `mem_surf_iff`: this description.
* `surf_outer`, `surf_inner`: if the complement of `A` is connected, the points outside the cube and
  the points where the other vertices win are on the outer side. The points where `A` wins are on
  the inner side.

This is a part of step (B6) of the proof without the theorem of Bing.
-/

open Set Metric Geometry Topology

namespace DetCofPos

open Alexander (boxCx boxCx_finite boxCx_space latPt latPt_inj bar InBox)

/-- The vertices of the Kuhn triangulation. -/
noncomputable def boxV (n : ℕ) : Finset (Sp 3) := verts (boxCx_finite n)

theorem sub_boxV (n : ℕ) : ∀ s ∈ (boxCx n).faces, s ⊆ boxV n := fun _ hs _ hv =>
  (mem_verts _).2 (singleton_mem_faces hs hv)

theorem exists_of_boxV {n : ℕ} {v : Sp 3} (hv : v ∈ boxV n) :
    ∃ z : Lat, InBox n z ∧ v = latPt z := by
  obtain ⟨c, -, -, c3, e⟩ := Alexander.mem_boxCx.1 ((mem_verts _).1 hv)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 (e ▸ Finset.mem_singleton_self v)
  exact ⟨z, c3 z hz, rfl⟩

/-- The points of `ℝ³` given by `A`. -/
def ptS (A : Finset Lat) : Set (Sp 3) := latPt '' (A : Set Lat)

theorem mem_ptS {A : Finset Lat} {z : Lat} : latPt z ∈ ptS A ↔ z ∈ A :=
  latPt_inj.mem_set_image

/-- The largest coordinate of a point in a chain is the coordinate of the points of the smallest
member. -/
theorem chain_max {K : SimplicialComplex ℝ (Sp 3)} {d : Finset (Finset (Sp 3))}
    (hd : Alexander.IsChainF d) (hK : ∀ s ∈ d, s ∈ K.faces)
    {a : Finset (Sp 3) → ℝ} (h0 : ∀ s ∈ d, 0 < a s) (h1 : ∑ s ∈ d, a s = 1) :
    ∃ T : ℝ, 0 < T ∧ (∀ v, coord K (∑ s ∈ d, a s • bar s) v ≤ T) ∧
      (∀ v, coord K (∑ s ∈ d, a s • bar s) v = T ↔ ∀ s ∈ d, v ∈ s) ∧
      ∃ m ∈ d, ∀ s ∈ d, m ⊆ s := by
  classical
  have hne : d.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by simp [h] at h1
  have pos : ∀ s ∈ d, 0 < a s * (s.card : ℝ)⁻¹ := fun s hs =>
    mul_pos (h0 s hs) (inv_pos.2 (by exact_mod_cast (K.nonempty_of_mem_faces (hK s hs)).card_pos))
  have hc := fun v => Alexander.coord_chain hd hK (fun s hs => (h0 s hs).le) h1 v
  refine ⟨∑ s ∈ d, a s * (s.card : ℝ)⁻¹, Finset.sum_pos pos hne, fun v => ?_, fun v => ?_, ?_⟩
  · rw [hc]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s hs _ =>
      (pos s hs).le
  · rw [hc]
    constructor
    · intro h s hs
      by_contra hv
      refine h.not_lt (Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) hs
        (fun h' => hv (Finset.mem_filter.1 h').2) (pos s hs) fun t ht _ => (pos t ht).le)
    · intro h; rw [Finset.filter_true_of_mem h]
  · obtain ⟨m, hm, hmin⟩ := d.exists_min_image Finset.card hne
    exact ⟨m, hm, fun s hs => (hd m hm s hs).elim id fun h =>
      (Finset.eq_of_subset_of_card_le h (hmin s hs)).symm.subset⟩

variable {A : Finset Lat} {n : ℕ}

/-- **The points of the surface.** -/
theorem mem_surf_iff (hbox : BoxNbd A n) {x : Sp 3} : x ∈ (surfCx A n).space ↔ x ∈ (boxCx n).space ∧
    mxA (boxCx n) (boxV n) (ptS A) x = mxB (boxCx n) (boxV n) (ptS A) x := by
  classical
  have hV := sub_boxV n
  constructor
  · intro hx
    obtain ⟨t, ⟨ht, hm⟩, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
    have hxK : x ∈ (boxCx n).space := by
      rw [← Alexander.sdCx_space]; exact (cubeCx n).convexHull_subset_space ht hx
    refine ⟨hxK, ?_⟩
    obtain ⟨c, c1, c2, c3, rfl⟩ := Alexander.mem_sdCx.1 ht
    obtain ⟨d, hd, a, a0, a1, rfl⟩ := (Alexander.mem_hull_bar c2).1 hx
    obtain ⟨T, T0, t1, t2, m, hmd, hmin⟩ := chain_max (c3.mono hd) (fun s hs => c2 s (hd hs)) a0 a1
    -- the smallest member is mixed
    obtain ⟨u, ⟨hu, ⟨p, hp, hpA⟩, q, hq, hqA⟩, e⟩ := hm _ (Finset.mem_image_of_mem _ (hd hmd))
    have hmK := c2 m (hd hmd)
    have e2 : m = cpt u := Alexander.bar_inj hmK
      (Mixed.cpt_mem hbox ⟨hu, ⟨p, hp, hpA⟩, q, hq, hqA⟩) e
    have vp : latPt p ∈ m := by rw [e2]; exact Finset.mem_map_of_mem _ hp
    have vq : latPt q ∈ m := by rw [e2]; exact Finset.mem_map_of_mem _ hq
    have cp := (t2 (latPt p)).2 fun s hs => hmin s hs vp
    have cq := (t2 (latPt q)).2 fun s hs => hmin s hs vq
    have e3 : mxA (boxCx n) (boxV n) (ptS A) (∑ s ∈ d, a s • bar s) = T :=
      le_antisymm (mxc_le T0.le fun v _ => t1 v) (by
        rw [← cp]
        exact coord_le_mxc (Finset.mem_filter.2 ⟨hV m hmK vp, mem_ptS.2 hpA⟩) _)
    have e4 : mxB (boxCx n) (boxV n) (ptS A) (∑ s ∈ d, a s • bar s) = T :=
      le_antisymm (mxc_le T0.le fun v _ => t1 v) (by
        rw [← cq]
        exact coord_le_mxc (Finset.mem_filter.2 ⟨hV m hmK vq, fun h => hqA (mem_ptS.1 h)⟩) _)
    rw [e3, e4]
  · rintro ⟨hxK, he⟩
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hxK
    obtain ⟨c, c1, c2, c3, hxc⟩ := Alexander.exists_chain s.card s hs rfl x hx
    have c2' : ∀ t ∈ c, t ∈ (boxCx n).faces := fun t ht => (c2 t ht).1
    obtain ⟨d, hd, a, a0, a1, e⟩ := (Alexander.mem_hull_bar c2').1 hxc
    have hdK : ∀ t ∈ d, t ∈ (boxCx n).faces := fun t ht => c2' t (hd ht)
    obtain ⟨T, T0, t1, t2, m, hmd, hmin⟩ := chain_max (c3.mono hd) hdK a0 a1
    rw [e] at t1 t2
    have q := quarter_le (A := ptS A) hV hxK
    obtain ⟨v, hv, ev⟩ := exists_mxc (K := boxCx n) (x := x)
      (U := (boxV n).filter (· ∈ ptS A)) (by change 0 < mxA _ _ _ _; linarith)
    obtain ⟨w, hw, ew⟩ := exists_mxc (K := boxCx n) (x := x)
      (U := (boxV n).filter (· ∉ ptS A)) (by change 0 < mxB _ _ _ _; linarith)
    change _ = mxA _ _ _ _ at ev
    change _ = mxB _ _ _ _ at ew
    -- the largest coordinate
    have hT : T ≤ mxA (boxCx n) (boxV n) (ptS A) x := by
      obtain ⟨z, hz⟩ := (boxCx n).nonempty_of_mem_faces (hdK m hmd)
      rw [← (t2 z).2 fun s hs => hmin s hs hz]
      by_cases hzA : z ∈ ptS A
      · exact coord_le_mxc (Finset.mem_filter.2 ⟨hV m (hdK m hmd) hz, hzA⟩) x
      · rw [he]; exact coord_le_mxc (Finset.mem_filter.2 ⟨hV m (hdK m hmd) hz, hzA⟩) x
    have kv := (t2 v).1 (le_antisymm (t1 v) (by rw [ev]; exact hT))
    have kw := (t2 w).1 (le_antisymm (t1 w) (by rw [ew, ← he]; exact hT))
    refine SimplicialComplex.mem_space_iff.2 ⟨d.image bar, ⟨Alexander.mem_sdCx.2
      ⟨d, ⟨m, hmd⟩, hdK, c3.mono hd, rfl⟩, fun y hy => ?_⟩,
      (Alexander.mem_hull_bar hdK).2 ⟨d, subset_rfl, a, a0, a1, e⟩⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨g, -, g2, -, rfl⟩ := Alexander.mem_boxCx.1 (hdK t ht)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 (kv _ ht)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 (kw _ ht)
    exact ⟨g, ⟨g2, ⟨p, hp, mem_ptS.1 (Finset.mem_filter.1 hv).2⟩, q, hq, fun h =>
      (Finset.mem_filter.1 hw).2 (mem_ptS.2 h)⟩, rfl⟩

/-! ### The sides -/

/-- A segment outside `S` does not change the side. -/
theorem seg_outer {S : Set (Sp 3)} {x y : Sp 3} (h : ∀ p ∈ segment ℝ x y, p ∉ S)
    (hy : y ∈ outer S) : x ∈ outer S := by
  have h1 : y ∈ connectedComponentIn Sᶜ x :=
    (convex_segment x y).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ x y) h
      (right_mem_segment ℝ x y)
  exact ⟨h x (left_mem_segment ℝ x y), by rw [connectedComponentIn_eq h1]; exact hy.2⟩

theorem boxCx_space' (hn : 0 < n) : (boxCx n).space = closedBall (0 : Sp 3) n := by
  rw [boxCx_space hn]
  ext x
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  rfl

/-- The points outside the cube are on the outer side. -/
theorem outer_of_notMem (hn : 0 < n) {S : Set (Sp 3)} (hS : S ⊆ (boxCx n).space) {x : Sp 3}
    (hx : x ∉ (boxCx n).space) : x ∈ outer S := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : IsPreconnected (boxCx n).spaceᶜ := by
    rw [boxCx_space' hn]; exact (Alexander.isSides_cube hn').outer
  have h2 : ¬ Bornology.IsBounded (boxCx n).spaceᶜ := fun h => by
    rw [boxCx_space' hn] at h
    have := (isBounded_closedBall (x := (0 : Sp 3)) (r := (n : ℝ))).union h
    rw [union_compl_self] at this
    exact NormedSpace.unbounded_univ ℝ (Sp 3) this
  exact ⟨fun h => hx (hS h), fun h => not_mem_inner_of_unbounded h1 (fun y hy h => hy (hS h)) h2 hx
    ⟨fun h => hx (hS h), h⟩⟩

/-- A point of the cube whose vertices are not in `A`. -/
theorem mxA_eq_zero {s : Finset (Sp 3)} (hs : s ∈ (boxCx n).faces) {x : Sp 3}
    (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) (h : ∀ v ∈ s, 0 < coord (boxCx n) x v → v ∉ ptS A) :
    mxA (boxCx n) (boxV n) (ptS A) x = 0 := by
  classical
  refine le_antisymm (mxc_le le_rfl fun v hv => ?_) (mxc_nonneg _ _ _)
  by_contra h0
  refine h v ?_ (not_le.1 h0) (Finset.mem_filter.1 hv).2
  by_contra hvs
  exact h0 (coord_eq_zero hs hx hvs).le

/-- The points of the cube with a coordinate `± n`. -/
theorem mxA_frontier (hbox : BoxNbd A n) {x : Sp 3} (hx : x ∈ (boxCx n).space) {i : Fin 3}
    (hi : (n : ℝ) ≤ |x i|) : mxA (boxCx n) (boxV n) (ptS A) x = 0 := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  have w := coord_weight hs hxs
  refine mxA_eq_zero hs hxs fun v hv h0 => ?_
  rintro ⟨z, hz, rfl⟩
  have hb : ∀ u ∈ s, |u i| ≤ n := fun u hu => by
    obtain ⟨y, hy, rfl⟩ := exists_of_boxV (sub_boxV n s hs hu)
    have := hy i
    change |((y i : ℤ) : ℝ)| ≤ n
    exact_mod_cast this
  -- the neighbours of a point of `A` are in the cube
  have hz1 : |z i| < n := by
    have h1 := hbox z hz (up z i) (Or.inr (step_up z i)) i
    have h2 := hbox z hz (dn z i) (Or.inl fun k => by
      by_cases hk : k = i
      · subst hk; right; simp [GridFaces.dn_self]
      · left; exact (GridFaces.dn_ne z hk).symm) i
    rw [up_self] at h1
    rw [GridFaces.dn_self] at h2
    rw [abs_le] at h1 h2
    rw [abs_lt]; constructor <;> omega
  have hz2 : |latPt z i| < n := by change |((z i : ℤ) : ℝ)| < n; exact_mod_cast hz1
  have e : x i = ∑ u ∈ s, coord (boxCx n) x u * u i := by
    conv_lhs => rw [← w.bary]
    simp [Finset.sum_apply]
  have : |x i| < n := by
    rw [e]
    calc _ ≤ ∑ u ∈ s, |coord (boxCx n) x u * u i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ s, coord (boxCx n) x u * |u i| := Finset.sum_congr rfl fun u _ => by
          rw [abs_mul, abs_of_nonneg (w.nonneg u)]
      _ < ∑ u ∈ s, coord (boxCx n) x u * n := Finset.sum_lt_sum
          (fun u hu => mul_le_mul_of_nonneg_left (hb u hu) (w.nonneg u))
          ⟨_, hv, mul_lt_mul_of_pos_left hz2 h0⟩
      _ = n := by rw [← Finset.sum_mul, w.sum, one_mul]
  linarith

theorem notMem_surf_of_zero (hbox : BoxNbd A n) {x : Sp 3}
    (h : mxA (boxCx n) (boxV n) (ptS A) x = 0) : x ∉ (surfCx A n).space := fun hx => by
  obtain ⟨h1, h2⟩ := (mem_surf_iff hbox).1 hx
  have := quarter_le (A := ptS A) (sub_boxV n) h1
  rw [← h2, h] at this
  norm_num at this

/-- The lattice points outside `A` are on the outer side. -/
theorem lat_outer (hn : 0 < n) (hbox : BoxNbd A n) (h2 : LatConn (A : Set Lat)ᶜ) {z : Lat}
    (hz : z ∉ A) : latPt z ∈ outer (surfCx A n).space := by
  classical
  have hS : (surfCx A n).space ⊆ (boxCx n).space := fun x hx => ((mem_surf_iff hbox).1 hx).1
  -- a segment that enters the cube
  have out : ∀ x y : Lat, ¬ InBox n x → Adj x y → ∀ p ∈ segment ℝ (latPt x) (latPt y),
      p ∈ (boxCx n).space → p = latPt y ∧ InBox n y := by
    rintro x y hx hxy p ⟨α, β, hα, hβ, hab, rfl⟩ hp
    rw [boxCx_space hn] at hp
    obtain ⟨i, hi⟩ := not_forall.1 hx
    have h1 := abs_le.1 (hp i)
    simp only [Pi.add_apply, Pi.smul_apply, latPt, smul_eq_mul] at h1
    have h3 : y i ≤ x i + 1 ∧ x i ≤ y i + 1 := by
      rcases hxy with h | h <;> have := h i <;> omega
    have hα0 : α = 0 := by
      refine le_antisymm (not_lt.1 fun h0 => ?_) hα
      rcases lt_abs.1 (not_le.1 hi) with h | h
      · have e1 : (n : ℝ) + 1 ≤ x i := by exact_mod_cast h
        have e2 : (n : ℝ) ≤ y i := by
          have : (n : ℤ) ≤ y i := by omega
          exact_mod_cast this
        nlinarith
      · have e1 : (n : ℝ) + 1 ≤ -(x i : ℝ) := by exact_mod_cast h
        have e2 : (n : ℝ) ≤ -(y i : ℝ) := by
          have : (n : ℤ) ≤ -y i := by omega
          exact_mod_cast this
        nlinarith
    have hβ1 : β = 1 := by linarith
    have e : α • latPt x + β • latPt y = latPt y := by rw [hα0, hβ1, zero_smul, zero_add, one_smul]
    refine ⟨e, fun j => ?_⟩
    have := hp j
    rw [e] at this
    change |((y j : ℤ) : ℝ)| ≤ n at this
    exact_mod_cast this
  -- a segment between two neighbours outside `A`
  have seg : ∀ x y : Lat, x ∉ A → y ∉ A → Adj x y → ∀ p ∈ segment ℝ (latPt x) (latPt y),
      p ∉ (surfCx A n).space := by
    intro x y hx hy hxy p hp hpS
    have hpK := hS hpS
    have single : ∀ x : Lat, x ∉ A → InBox n x → latPt x ∉ (surfCx A n).space := by
      intro x hx hxb
      have hs : ({latPt x} : Finset (Sp 3)) ∈ (boxCx n).faces := Alexander.mem_boxCx.2
        ⟨{x}, Finset.singleton_nonempty _, fun a ha b hb => by
          rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact Or.inl (Step.refl x),
          fun a ha => by rw [Finset.mem_singleton.1 ha]; exact hxb, by simp⟩
      refine notMem_surf_of_zero hbox (mxA_eq_zero hs (subset_convexHull ℝ _ (by simp))
        fun v hv _ h => ?_)
      rw [Finset.mem_singleton.1 hv] at h; exact hx (mem_ptS.1 h)
    by_cases hxb : InBox n x
    · by_cases hyb : InBox n y
      · have hs : ({latPt x, latPt y} : Finset (Sp 3)) ∈ (boxCx n).faces := Alexander.mem_boxCx.2
          ⟨{x, y}, by simp, fun a ha b hb => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            exacts [Or.inl (Step.refl _), hxy, hxy.symm, Or.inl (Step.refl _)],
            fun a ha => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> assumption, by simp [Finset.map_insert]⟩
        refine notMem_surf_of_zero hbox (mxA_eq_zero hs (x := p) (by
          rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair]; exact hp)
          fun v hv _ h => ?_) hpS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hx (mem_ptS.1 h)
        · exact hy (mem_ptS.1 h)
      · obtain ⟨e, hxb⟩ := out y x hyb hxy.symm p (by rwa [segment_symm]) hpK
        exact single x hx hxb (e ▸ hpS)
    · obtain ⟨e, hyb⟩ := out x y hxb hxy p hp hpK
      exact single y hy hyb (e ▸ hpS)
  -- a point far away
  let o : Lat := fun _ => n + 1
  have hob : ¬ InBox n o := fun h => by
    have := (abs_le.1 (h 0)).2; simp only [o] at this; omega
  have hoA : o ∉ A := fun h => hob (hbox o h o (Or.inl (Step.refl o)))
  have hoS : latPt o ∈ outer (surfCx A n).space := outer_of_notMem hn hS fun h => by
    rw [boxCx_space hn] at h
    have := (abs_le.1 (h 0)).2
    simp only [latPt, o] at this
    push_cast at this; linarith
  have key := h2 (fun z => if latPt z ∈ outer (surfCx A n).space then 1 else 0)
    (fun x hx y hy hxy => by
      have e : latPt x ∈ outer (surfCx A n).space ↔ latPt y ∈ outer (surfCx A n).space :=
        ⟨seg_outer (seg y x hy hx hxy.symm), seg_outer (seg x y hx hy hxy)⟩
      simp only [e]) z hz o hoA
  simp only [if_pos hoS] at key
  by_contra hcon
  rw [if_neg hcon] at key
  exact zero_ne_one key

/-- **The outer side.** -/
theorem surf_outer (hn : 0 < n) (hbox : BoxNbd A n) (h2 : LatConn (A : Set Lat)ᶜ) {x : Sp 3}
    (hx : x ∈ (boxCx n).space →
      mxA (boxCx n) (boxV n) (ptS A) x < mxB (boxCx n) (boxV n) (ptS A) x) :
    x ∈ outer (surfCx A n).space := by
  classical
  by_cases hxK : x ∈ (boxCx n).space
  swap
  · exact outer_of_notMem hn (fun x hx => ((mem_surf_iff hbox).1 hx).1) hxK
  have hlt := hx hxK
  have a0 : 0 ≤ mxA (boxCx n) (boxV n) (ptS A) x := mxc_nonneg _ _ _
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hxK
  obtain ⟨v, hv, ev⟩ := exists_mxc (K := boxCx n) (x := x)
    (U := (boxV n).filter (· ∉ ptS A)) (a0.trans_lt hlt)
  change _ = mxB _ _ _ _ at ev
  obtain ⟨z, hz, rfl⟩ := exists_of_boxV (Finset.mem_filter.1 hv).1
  have hvA := (Finset.mem_filter.1 hv).2
  have hvs : latPt z ∈ s := by
    by_contra h
    have := coord_eq_zero hs hxs h
    linarith
  have hvh : latPt z ∈ convexHull ℝ (s : Set (Sp 3)) := subset_convexHull ℝ _ hvs
  have hv1 := singleton_mem_faces hs hvs
  refine seg_outer (y := latPt z) ?_ (lat_outer hn hbox h2 fun h => hvA (mem_ptS.2 h))
  rintro p ⟨α, β, hα, hβ, hab, rfl⟩ hp
  have he := ((mem_surf_iff hbox).1 hp).2
  have c := coord_combo hs hxs hvh hα hβ hab
  have k1 : mxA (boxCx n) (boxV n) (ptS A) (α • x + β • latPt z) ≤
      α * mxA (boxCx n) (boxV n) (ptS A) x := by
    refine mxc_le (by positivity) fun u hu => ?_
    have hu2 := (Finset.mem_filter.1 hu).2
    rw [c u, coord_ne hv1 fun h => hvA (h ▸ hu2), mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (coord_le_mxc hu x) hα
  have k2 : α * mxB (boxCx n) (boxV n) (ptS A) x + β ≤
      mxB (boxCx n) (boxV n) (ptS A) (α • x + β • latPt z) := by
    refine le_trans (le_of_eq ?_) (coord_le_mxc hv _)
    rw [c, ev, coord_self hv1, mul_one]
  rw [he] at k1
  rcases hα.eq_or_lt with h | h
  · rw [← h] at k1 k2 hab; linarith
  · have := mul_lt_mul_of_pos_left hlt h; linarith

theorem continuousOn_of_eN {F : Sp 3 → ℝ} {E : Set (Sp 3)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ E, ∀ y ∈ E, |F x - F y| ≤ C * eN (x - y)) : ContinuousOn F E := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (C * 2).toNNReal) fun x hx y hy => ?_).continuousOn
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm, mul_assoc]
  exact (h x hx y hy).trans (mul_le_mul_of_nonneg_left
    (eN_le_two_of_abs fun i => norm_le_pi_norm (x - y) i) hC)

/-- **The inner side.** -/
theorem surf_inner (hn : 0 < n) (hbox : BoxNbd A n) {x : Sp 3} (hxK : x ∈ (boxCx n).space)
    (hx : mxB (boxCx n) (boxV n) (ptS A) x < mxA (boxCx n) (boxV n) (ptS A) x) :
    x ∈ inner (surfCx A n).space := by
  classical
  obtain ⟨Λ, hΛ, hU⟩ := exists_kuhn_metric
  have hfin := boxCx_finite n
  have hKc : (boxCx n).space = closedBall (0 : Sp 3) n := boxCx_space' hn
  have hconv : Convex ℝ (boxCx n).space := by rw [hKc]; exact convex_closedBall _ _
  have hcl : IsClosed (boxCx n).space := by rw [hKc]; exact isClosed_closedBall
  have cA : ContinuousOn (mxA (boxCx n) (boxV n) (ptS A)) (boxCx n).space :=
    continuousOn_of_eN (by positivity) fun x hx y hy => mxc_lip hfin hconv hΛ (hU n).1 _ hx hy
  have cB : ContinuousOn (mxB (boxCx n) (boxV n) (ptS A)) (boxCx n).space :=
    continuousOn_of_eN (by positivity) fun x hx y hy => mxc_lip hfin hconv hΛ (hU n).1 _ hx hy
  -- the two open sides
  have o1 : IsClosed {x ∈ (boxCx n).space |
      mxB (boxCx n) (boxV n) (ptS A) x ≤ mxA (boxCx n) (boxV n) (ptS A) x} := hcl.isClosed_le cB cA
  have o2 : IsClosed ({x ∈ (boxCx n).space |
      mxA (boxCx n) (boxV n) (ptS A) x ≤ mxB (boxCx n) (boxV n) (ptS A) x} ∪
        closure (boxCx n).spaceᶜ) := (hcl.isClosed_le cA cB).union isClosed_closure
  have fr : ∀ y ∈ closure (boxCx n).spaceᶜ, y ∈ (boxCx n).space →
      mxA (boxCx n) (boxV n) (ptS A) y = 0 := by
    intro y hy hyK
    by_contra h0
    have h1 : ∀ i, |y i| < n := fun i => not_le.1 fun h => h0 (mxA_frontier hbox hyK h)
    rw [closure_compl, hKc, interior_closedBall _ (by positivity)] at hy
    exact hy (mem_ball_zero_iff.2 ((pi_norm_lt_iff (by positivity)).2 h1))
  have hxS : x ∉ (surfCx A n).space := fun h => hx.ne' ((mem_surf_iff hbox).1 h).2
  refine ⟨hxS, ?_⟩
  have hsub : connectedComponentIn (surfCx A n).spaceᶜ x ⊆ (boxCx n).space := by
    by_contra hcon
    obtain ⟨y, hy, hyK⟩ := not_subset.1 hcon
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_connectedComponentIn
      ({x ∈ (boxCx n).space | mxA (boxCx n) (boxV n) (ptS A) x ≤
        mxB (boxCx n) (boxV n) (ptS A) x} ∪ closure (boxCx n).spaceᶜ)ᶜ
      {x ∈ (boxCx n).space | mxB (boxCx n) (boxV n) (ptS A) x ≤
        mxA (boxCx n) (boxV n) (ptS A) x}ᶜ o2.isOpen_compl o1.isOpen_compl
      (fun z hz => by
        have hzS := connectedComponentIn_subset _ _ hz
        by_cases hzK : z ∈ (boxCx n).space
        · rcases lt_trichotomy (mxA (boxCx n) (boxV n) (ptS A) z)
            (mxB (boxCx n) (boxV n) (ptS A) z) with h | h | h
          · exact Or.inr fun h' => not_lt.2 h'.2 h
          · exact absurd ((mem_surf_iff hbox).2 ⟨hzK, h⟩) hzS
          · refine Or.inl ?_
            rintro (h' | h')
            · exact not_lt.2 h'.2 h
            · rw [fr z h' hzK] at h
              exact not_lt.2 (mxc_nonneg _ _ _) h
        · exact Or.inr fun h' => hzK h'.1)
      ⟨x, mem_connectedComponentIn hxS, by
        rintro (h' | h')
        · exact not_lt.2 h'.2 hx
        · rw [fr x h' hxK] at hx
          exact not_lt.2 (mxc_nonneg _ _ _) hx⟩
      ⟨y, hy, fun h' => hyK h'.1⟩
    refine hz1 ?_
    by_cases hzK : z ∈ (boxCx n).space
    · exact Or.inl ⟨hzK, not_lt.1 fun h => hz2 ⟨hzK, h.le⟩⟩
    · exact Or.inr (subset_closure hzK)
  rw [hKc] at hsub
  exact isBounded_closedBall.subset hsub

end DetCofPos
