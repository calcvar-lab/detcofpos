import DetCofPos.Alexander.Separate
import DetCofPos.Alexander.Inside
import DetCofPos.Alexander.PlaneCurve
import DetCofPos.Alexander.Slab

/-!
# The regions of a floor are subcomplexes

Let `K` be a finite complex whose space is a surface with a floor at the height `s` (`IsFloor`).

* `IsSplit.frontier_subset`: the frontier of a region is in the curves.
* `IsFloor.congr`: the definition of a floor uses the surface only between `α` and `β`.
* `IsFloor.horizontal_near`: the surface is horizontal near a point over the interior of a region.
* `IsFloor.exists_plate_cx`: the region `Q j`, at the height `s`, is the space of a subcomplex
  of `K`. This is a hypothesis of `separate_events`.

The proof of the last statement uses the carrier `σ` of a point `x` over the interior of the
region. A simplex that contains `x` is horizontal. If a point of the open simplex `σ` is over the
frontier of the region, it is a limit of points of a vertical wall, so it is in a simplex that is
not horizontal, and this simplex contains `x`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {K : SimplicialComplex ℝ (Sp 3)} {Γ Γ' : Set (Sp 2)} {r : ℕ} {Q : ℕ → Set (Sp 2)}
  {X : Set (Sp 3)} {α s β : ℝ} {t : ℕ → ℝ}

theorem dist_le_of_hor_eq {a b : Sp 3} (h : hor a = hor b) : dist a b ≤ |a 2 - b 2| := by
  rw [dist_pi_le_iff (abs_nonneg _)]
  intro i
  fin_cases i
  · have : a 0 = b 0 := congrFun h 0
    change dist (a 0) (b 0) ≤ _
    rw [this, dist_self]; exact abs_nonneg _
  · have : a 1 = b 1 := congrFun h 1
    change dist (a 1) (b 1) ≤ _
    rw [this, dist_self]; exact abs_nonneg _
  · exact (Real.dist_eq _ _).le

/-- The frontier of a region of a split is in the curves. -/
theorem IsSplit.frontier_subset (h : IsSplit Γ Γ' r Q) {j : ℕ} (hj : j < r) :
    frontier (Q j) ⊆ Γ ∪ Γ' := by
  intro p hp
  have hQ : p ∈ Q j := (h.plate j hj).isCompact.isClosed.frontier_subset hp
  by_cases k : p ∈ Γ
  · exact Or.inl k
  · exact Or.inr ((h.on j hj p hQ).2 (subset_closure (Or.inr ⟨hp, k⟩)))

/-- The definition of a floor uses the surface only between the heights `α` and `β`. -/
theorem IsFloor.congr {X' : Set (Sp 3)} (h : IsFloor Γ Γ' r Q X α s β t)
    (e : ∀ x : Sp 3, α ≤ x 2 → x 2 ≤ β → (x ∈ X' ↔ x ∈ X)) : IsFloor Γ Γ' r Q X' α s β t :=
  ⟨h.split, fun x h1 h2 => (e x h1 h2).trans (h.surface x h1 h2), h.low, h.up, h.room, h.room',
    h.mono⟩

/-- The surface is horizontal near a point over the interior of a region. -/
theorem IsFloor.horizontal_near (h : IsFloor Γ Γ' r Q X α s β t) (hβ : s < β) {j : ℕ}
    (hj : j < r) {x : Sp 3} (hx : hor x ∈ interior (Q j)) (hxs : x 2 = s) :
    ∃ ε > 0, ∀ y ∈ X, dist y x < ε → y 2 = s := by
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 isOpen_interior _ hx
  refine ⟨min ε (min (s - α) (β - s)),
    lt_min ε0 (lt_min (sub_pos.2 h.low) (sub_pos.2 hβ)), fun y hy hd => ?_⟩
  have d2 : |y 2 - x 2| ≤ dist y x := by
    rw [← Real.dist_eq]; exact dist_le_pi_dist y x 2
  have dh : dist (hor y) (hor x) ≤ dist y x := by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_hor y x
  have hy' : hor y ∈ interior (Q j) :=
    hε (mem_ball.2 (lt_of_le_of_lt dh (hd.trans_le (min_le_left _ _))))
  have nc : hor y ∉ Γ ∪ Γ' := fun k => Set.disjoint_left.1 (h.split.int j hj) hy' k
  have b1 := abs_le.1 (d2.trans (hd.le.trans (min_le_right _ _)))
  have b2 : min (s - α) (β - s) ≤ s - α := min_le_left _ _
  have b3 : min (s - α) (β - s) ≤ β - s := min_le_right _ _
  rcases (h.surface y (by linarith [b1.1]) (by linarith [b1.2])).1 hy with k | ⟨i, -, -, k⟩ | k
  · exact absurd (Or.inl k.1) nc
  · exact k
  · exact absurd (Or.inr k.1) nc

/-- **The regions of a floor are subcomplexes.** -/
theorem IsFloor.exists_plate_cx (hK : K.faces.Finite) (h : IsFloor Γ Γ' r Q K.space α s β t)
    (hβ : s < β) {j : ℕ} (hj : j < r) :
    ∃ F : SimplicialComplex ℝ (Sp 3), F.faces ⊆ K.faces ∧ F.space = flat (Q j) s := by
  have cQ : IsClosed (Q j) := (h.split.plate j hj).isCompact.isClosed
  let F : SimplicialComplex ℝ (Sp 3) :=
    { faces := {σ | σ ∈ K.faces ∧ convexHull ℝ (σ : Set (Sp 3)) ⊆ flat (Q j) s}
      isRelLowerSet_faces := fun _ hs => ⟨K.nonempty_of_mem_faces hs.1, fun _ hts ht =>
        ⟨K.down_closed hs.1 hts ht, (convexHull_mono (Finset.coe_subset.2 hts)).trans hs.2⟩⟩
      indep := fun hs => K.indep hs.1
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  have hF : F.faces ⊆ K.faces := fun σ hσ => hσ.1
  have cF : IsClosed F.space := (isCompact_space (hK.subset hF)).isClosed
  -- the points over the interior of the region
  have key : ∀ x : Sp 3, hor x ∈ interior (Q j) → x 2 = s → x ∈ F.space := by
    intro x hx hxs
    have xK : x ∈ K.space :=
      (h.surface x (by rw [hxs]; exact h.low.le) (by rw [hxs]; exact hβ.le)).2
        (Or.inr (Or.inl ⟨j, hj, interior_subset hx, hxs⟩))
    obtain ⟨σ, hσ, wx, px⟩ := exists_carrier xK
    obtain ⟨ε, ε0, fl⟩ := h.horizontal_near hβ hj hx hxs
    -- a simplex that contains `x` is horizontal
    have hz : ∀ τ ∈ K.faces, x ∈ convexHull ℝ (τ : Set (Sp 3)) → ∀ u ∈ τ, u 2 = s := by
      intro τ hτ hxτ u hu
      set δ : ℝ := min 1 (ε / (2 * (dist u x + 1))) with hδ
      have d0 : 0 < dist u x + 1 := by positivity
      have δ0 : 0 < δ := lt_min one_pos (by positivity)
      have δ1 : δ ≤ 1 := min_le_left _ _
      have δ2 : δ * dist u x < ε := by
        have h1 : δ ≤ ε / (2 * (dist u x + 1)) := min_le_right _ _
        calc δ * dist u x ≤ ε / (2 * (dist u x + 1)) * dist u x :=
              mul_le_mul_of_nonneg_right h1 dist_nonneg
          _ = ε * (dist u x / (2 * (dist u x + 1))) := by ring
          _ < ε * 1 := by
              refine mul_lt_mul_of_pos_left ?_ ε0
              rw [div_lt_one (by positivity)]; linarith [dist_nonneg (x := u) (y := x)]
          _ = ε := mul_one ε
      have ym : (1 - δ) • x + δ • u ∈ convexHull ℝ (τ : Set (Sp 3)) :=
        convex_convexHull ℝ _ hxτ (subset_convexHull ℝ _ (Finset.mem_coe.2 hu)) (by linarith)
          δ0.le (by ring)
      have yd : dist ((1 - δ) • x + δ • u) x < ε := by
        have e : (1 - δ) • x + δ • u - x = δ • (u - x) := by module
        rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg δ0.le, ← dist_eq_norm]; exact δ2
      have e2 := fl _ (SimplicialComplex.mem_space_iff.2 ⟨τ, hτ, ym⟩) yd
      have e3 : (1 - δ) * x 2 + δ * u 2 = s := e2
      rw [hxs] at e3
      have e4 : δ * (u 2 - s) = 0 := by linarith
      rcases mul_eq_zero.1 e4 with k | k
      · exact absurd k δ0.ne'
      · linarith
    have hσs : ∀ p ∈ convexHull ℝ (σ : Set (Sp 3)), p 2 = s := fun p hp =>
      hull_height (convex_singleton s) (fun u hu => hz σ hσ wx.mem u hu) hp
    have xo : x ∈ openAt K σ σ := ⟨wx.mem, fun v hv => (px v).2 hv⟩
    -- the points of the open simplex are over the region
    have rel : ∀ y ∈ openAt K σ σ, hor y ∈ Q j := by
      intro y hy
      by_contra hyQ
      have seg : segment ℝ x y ⊆ openAt K σ σ := (convex_openAt hσ).segment_subset xo hy
      obtain ⟨w, hw, hwf⟩ : ∃ w ∈ segment ℝ x y, hor w ∈ frontier (Q j) := by
        by_contra hn
        push Not at hn
        have cov : segment ℝ x y ⊆ hor ⁻¹' interior (Q j) ∪ hor ⁻¹' (Q j)ᶜ := by
          intro p hp
          by_cases k : hor p ∈ Q j
          · left
            by_contra k'
            exact hn p hp ⟨subset_closure k, k'⟩
          · exact Or.inr k
        have sub := IsPreconnected.subset_left_of_subset_union
          (isOpen_interior.preimage hor.continuous) (cQ.isOpen_compl.preimage hor.continuous)
          (Disjoint.preimage _ (disjoint_compl_right.mono_left interior_subset)) cov
          ⟨x, left_mem_segment ℝ x y, hx⟩ (convex_segment x y).isPreconnected
        exact hyQ (interior_subset (sub (right_mem_segment ℝ x y)))
      have wσ := seg hw
      have ws : w 2 = s := hσs w wσ.1
      -- the simplices that are not horizontal
      set B : Set (Sp 3) := ⋃ τ ∈ {τ : Finset (Sp 3) | τ ∈ K.faces ∧ ∃ u ∈ τ, u 2 ≠ s},
        convexHull ℝ (τ : Set (Sp 3)) with hB
      have cB : IsClosed B := Set.Finite.isClosed_biUnion (hK.subset fun τ hτ => hτ.1)
        fun τ _ => Set.Finite.isClosed_convexHull (𝕜 := ℝ) τ.finite_toSet
      have offB : ∀ p ∈ K.space, p 2 ≠ s → p ∈ B := by
        intro p hp hps
        obtain ⟨τ, hτ, hpτ⟩ := SimplicialComplex.mem_space_iff.1 hp
        have ex : ∃ u ∈ τ, u 2 ≠ s := by
          by_contra hn
          push Not at hn
          exact hps (hull_height (convex_singleton s) (fun u hu => hn u hu) hpτ)
        exact mem_biUnion (x := τ) ⟨hτ, ex⟩ hpτ
      have wB : w ∈ B := by
        by_contra hn
        obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 cB.isOpen_compl w hn
        set δ : ℝ := min (ρ / 2) (min (s - α) (β - s)) with hδ
        have δ0 : 0 < δ := lt_min (half_pos ρ0) (lt_min (sub_pos.2 h.low) (sub_pos.2 hβ))
        have δρ : δ < ρ := (min_le_left _ _).trans_lt (half_lt_self ρ0)
        have δα : δ ≤ s - α := (min_le_right _ _).trans (min_le_left _ _)
        have δβ : δ ≤ β - s := (min_le_right _ _).trans (min_le_right _ _)
        rcases h.split.frontier_subset hj hwf with k | k
        · have m : lifted (s - δ) (hor w) ∈ K.space :=
            (h.surface _ (by rw [lifted_two]; linarith) (by rw [lifted_two]; linarith)).2
              (Or.inl ⟨by rw [hor_lifted]; exact k, by rw [lifted_two]; linarith⟩)
          refine hρ (mem_ball.2 ?_) (offB _ m (by rw [lifted_two]; linarith))
          refine (dist_le_of_hor_eq (hor_lifted _)).trans_lt ?_
          rw [lifted_two, ws, abs_lt]; constructor <;> linarith
        · have m : lifted (s + δ) (hor w) ∈ K.space :=
            (h.surface _ (by rw [lifted_two]; linarith) (by rw [lifted_two]; linarith)).2
              (Or.inr (Or.inr ⟨by rw [hor_lifted]; exact k, by rw [lifted_two]; linarith⟩))
          refine hρ (mem_ball.2 ?_) (offB _ m (by rw [lifted_two]; linarith))
          refine (dist_le_of_hor_eq (hor_lifted _)).trans_lt ?_
          rw [lifted_two, ws, abs_lt]; constructor <;> linarith
      obtain ⟨τ, ⟨hτ, u, hu, hus⟩, hwτ⟩ := mem_iUnion₂.1 wB
      have στ : σ ⊆ τ := subset_of_pos hτ hwτ wσ.2
      exact hus (hz τ hτ (convexHull_mono (Finset.coe_subset.2 στ) wx.mem) u hu)
    -- the closed simplex is over the region
    have sub : convexHull ℝ (σ : Set (Sp 3)) ⊆ flat (Q j) s := by
      intro y hy
      refine ⟨?_, hσs y hy⟩
      have hf : Continuous fun τ : ℝ => hor ((1 - τ) • y + τ • x) :=
        hor.continuous.comp (by fun_prop)
      have h1 : Ioc (0 : ℝ) 1 ⊆ (fun τ : ℝ => hor ((1 - τ) • y + τ • x)) ⁻¹' Q j := by
        intro τ hτ
        refine rel _ ⟨convex_convexHull ℝ _ hy wx.mem (by linarith [hτ.2]) hτ.1.le (by ring),
          fun v hv => ?_⟩
        rw [coord_combo hσ hy wx.mem (by linarith [hτ.2]) hτ.1.le (by ring)]
        have p1 := mul_nonneg (show 0 ≤ 1 - τ by linarith [hτ.2]) (coord_nonneg K y v)
        have p2 := mul_pos hτ.1 ((px v).2 hv)
        linarith
      have h2 := closure_minimal h1 (cQ.preimage hf)
      rw [closure_Ioc (zero_ne_one' ℝ)] at h2
      have h3 := h2 (left_mem_Icc.2 zero_le_one)
      simpa using h3
    exact SimplicialComplex.mem_space_iff.2 ⟨σ, ⟨hσ, sub⟩, wx.mem⟩
  refine ⟨F, hF, Subset.antisymm (fun x hx => ?_) fun x hx => ?_⟩
  · obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact hσ.2 hxσ
  · rw [← lifted_hor hx.2]
    exact cF.closure_subset (map_mem_closure continuous_lifted
      ((h.split.plate j hj).regular hx.1)
      fun p hp => key _ (by rw [hor_lifted]; exact hp) (lifted_two p))

/-- **The number of regions of a floor** is at most the number of faces of the complex. -/
theorem IsFloor.card_le (hK : K.faces.Finite) (h : IsFloor Γ Γ' r Q K.space α s β t)
    (hβ : s < β) : r ≤ K.faces.ncard := by
  classical
  have ex : ∀ j, ∃ σ : Finset (Sp 3), j < r →
      σ ∈ K.faces ∧ convexHull ℝ (σ : Set (Sp 3)) ⊆ flat (Q j) s := fun j => by
    by_cases hj : j < r
    · obtain ⟨F, f1, f2⟩ := h.exists_plate_cx hK hβ hj
      obtain ⟨p, hp⟩ := (h.split.plate j hj).nonempty
      have hx : lifted s p ∈ F.space := by
        rw [f2]; exact ⟨by rw [hor_lifted]; exact hp, lifted_two p⟩
      obtain ⟨σ, hσ, -⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact ⟨σ, fun _ => ⟨f1 hσ, by rw [← f2]; exact F.convexHull_subset_space hσ⟩⟩
    · exact ⟨∅, fun k => absurd k hj⟩
  choose σ hσ using ex
  have inj : Set.InjOn σ (Finset.range r : Set ℕ) := by
    intro i hi j hj e
    have hi' : i < r := Finset.mem_range.1 hi
    have hj' : j < r := Finset.mem_range.1 hj
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (hσ i hi').1
    have h1 := (hσ i hi').2 (subset_convexHull ℝ _ hv)
    have h2 := (hσ j hj').2 (subset_convexHull ℝ _ (e ▸ hv))
    exact h.split.unique hi' hj' h1.1 h2.1
  have := Finset.card_le_card_of_injOn (t := hK.toFinset) σ
    (fun i hi => hK.mem_toFinset.2 (hσ i (Finset.mem_range.1 hi)).1) inj
  rwa [Finset.card_range, ← Set.ncard_eq_toFinset_card K.faces hK] at this

end DetCofPos.Alexander
