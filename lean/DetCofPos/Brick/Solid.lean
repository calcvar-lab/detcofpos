import DetCofPos.Brick.Cell
import DetCofPos.Sel.Solid

/-!
# The union of the bricks of a finite set

`sol A` is the union of the bricks of `A` and `bdy A` is its boundary. If the complement of `A` is
connected, then `sol A` is the union of `bdy A` and of the bounded components of its complement:
`bdy_union_inner`. Conversely `latConn_compl` and `latConn_of_bdy` give the connectedness of the
complement of `A` and of `A`.
-/

open Set Metric Topology

namespace DetCofPos.Brick

/-- The union of the bricks of `A`, at the scale `6`. -/
def sol (A : Finset Lat) : Set (Sp 3) := ⋃ x ∈ A, brk x

/-- Its boundary. -/
def bdy (A : Finset Lat) : Set (Sp 3) := frontier (sol A)

variable {A : Finset Lat} {p q : Sp 3} {x y : Lat}

theorem mem_sol : p ∈ sol A ↔ ∃ x ∈ idx p, x ∈ A := by
  simp only [sol, mem_iUnion₂, mem_idx]
  exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩

theorem notMem_sol : p ∉ sol A ↔ (idx p : Set Lat) ⊆ (A : Set Lat)ᶜ := by
  rw [mem_sol]; push Not; rfl

theorem isClosed_sol (A : Finset Lat) : IsClosed (sol A) :=
  A.finite_toSet.isClosed_biUnion fun x _ => isClosed_brk x

theorem isCompact_brk (x : Lat) : IsCompact (brk x) := by
  refine (isCompact_closedBall (fun i => (ctr x i : ℝ)) 3).of_isClosed_subset (isClosed_brk x) ?_
  intro p hp
  exact mem_closedBall.2 ((dist_pi_le_iff (by norm_num)).2 fun i => hp i)

theorem isCompact_sol (A : Finset Lat) : IsCompact (sol A) :=
  A.finite_toSet.isCompact_biUnion fun x _ => isCompact_brk x

/-- The open segment from the centre of a brick to one of its points meets no other brick. -/
theorem idx_segment (hp : p ∈ brk x) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    idx (qpt {x} + t • (p - qpt {x})) = {x} := by
  have hcl : Clq {x} := fun a ha b hb => by
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact Adj.refl' x
  have hne : ({x} : Finset Lat).Nonempty := Finset.singleton_nonempty x
  have hp' : ∀ y ∈ ({x} : Finset Lat), p ∈ brk y := fun y hy => by
    rw [Finset.mem_singleton.1 hy]; exact hp
  refine idx_eq hcl hne (fun y hy => ?_) ?_
  · rw [Finset.mem_singleton.1 hy]
    exact (convex_brk x).add_smul_sub_mem (qpt_mem hcl (Finset.mem_singleton_self x)) hp ⟨h0, h1.le⟩
  · rw [gau_ray _ _ h0]
    exact (mul_le_of_le_one_right h0 (gau_le_one hcl hne hp')).trans_lt h1

/-- The points of the segment from the centre of a brick to one of its points. -/
theorem idx_segment_subset (hp : p ∈ brk x) (hq : q ∈ segment ℝ (qpt {x}) p) :
    idx q ⊆ insert x (idx p) := by
  rw [segment_eq_image'] at hq
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hq
  rcases h1.lt_or_eq with h1 | rfl
  · beta_reduce; rw [idx_segment hp h0 h1]
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  · beta_reduce; rw [one_smul, add_sub_cancel]; exact Finset.subset_insert _ _

theorem mem_interior_sol : p ∈ interior (sol A) ↔ (idx p : Set Lat) ⊆ A := by
  constructor
  · intro h x hx
    by_contra hxA
    have hp := mem_idx.1 hx
    have hlim : Filter.Tendsto (fun t : ℝ => qpt {x} + t • (p - qpt {x})) (𝓝[<] 1) (𝓝 p) := by
      have : Continuous fun t : ℝ => qpt {x} + t • (p - qpt {x}) := by fun_prop
      have := this.tendsto 1
      rw [one_smul, add_sub_cancel] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 h)).and
      (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1))|>.and
        (nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one))).exists
    obtain ⟨y, hy, hyA⟩ := mem_sol.1 h1
    rw [idx_segment hp (le_of_lt h3) h2, Finset.mem_singleton] at hy
    exact hxA (hy ▸ hyA)
  · intro h
    refine mem_interior.2 ⟨{p | (idx p : Set Lat) ⊆ A}, fun q hq => ?_, isOpen_idx _, h⟩
    obtain ⟨x, hx⟩ := idx_nonempty q
    exact mem_sol.2 ⟨x, hx, hq hx⟩

/-- **The boundary**: the points whose bricks are not all in `A`, nor all outside `A`. -/
theorem mem_bdy : p ∈ bdy A ↔ Mixed A (idx p) := by
  rw [bdy, (isClosed_sol A).frontier_eq, mem_sdiff, mem_sol, mem_interior_sol, Mixed,
    and_iff_right (idx_clq p), not_subset]
  rfl

theorem isClosed_bdy (A : Finset Lat) : IsClosed (bdy A) := isClosed_frontier

theorem bdy_subset (A : Finset Lat) : bdy A ⊆ sol A := (isClosed_sol A).frontier_subset

theorem notMem_bdy_of_compl (h : (idx p : Set Lat) ⊆ (A : Set Lat)ᶜ) : p ∉ bdy A := fun h' =>
  notMem_sol.2 h (bdy_subset A h')

theorem notMem_bdy_of_subset (h : (idx p : Set Lat) ⊆ A) : p ∉ bdy A := fun h' => by
  obtain ⟨-, -, x, hx, hxA⟩ := mem_bdy.1 h'
  exact hxA (h hx)

theorem idx_ctr (x : Lat) : idx (qpt {x}) = {x} := idx_qpt (fun a ha b hb => by
  rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact Adj.refl' x)
  (Finset.singleton_nonempty x)

/-- The complement of the boundary contains the segments of the outer bricks. -/
theorem same_comp (hp : p ∈ brk x) (hx : x ∉ A) (h : (idx p : Set Lat) ⊆ (A : Set Lat)ᶜ) :
    connectedComponentIn (bdy A)ᶜ p = connectedComponentIn (bdy A)ᶜ (qpt {x}) := by
  have hs : segment ℝ (qpt {x}) p ⊆ (bdy A)ᶜ := fun q hq => by
    refine notMem_bdy_of_compl fun y hy => ?_
    rcases Finset.mem_insert.1 (idx_segment_subset hp hq (Finset.mem_coe.1 hy)) with rfl | hy
    · exact hx
    · exact h hy
  have hc := (convex_segment (𝕜 := ℝ) (qpt {x}) p).isPreconnected
  exact connectedComponentIn_eq (hc.subset_connectedComponentIn (right_mem_segment ℝ _ _) hs
    (left_mem_segment ℝ _ _))

theorem same_comp_adj (h : Adj x y) (hx : x ∉ A) (hy : y ∉ A) :
    connectedComponentIn (bdy A)ᶜ (qpt {x}) = connectedComponentIn (bdy A)ᶜ (qpt {y}) := by
  have hcl : Clq {x, y} := fun a ha b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact Adj.refl' _ | exact h | exact h.symm
  have hi : idx (qpt {x, y}) = {x, y} := idx_qpt hcl ⟨x, by simp⟩
  have hs : (idx (qpt {x, y}) : Set Lat) ⊆ (A : Set Lat)ᶜ := by
    rw [hi]; intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  rw [← same_comp (qpt_mem hcl (by simp)) hx hs, ← same_comp (qpt_mem hcl (by simp)) hy hs]

theorem inner_eq_of_comp {S : Set (Sp 3)} (hp : p ∈ Sᶜ) (hq : q ∈ Sᶜ)
    (h : connectedComponentIn Sᶜ p = connectedComponentIn Sᶜ q) : p ∈ inner S ↔ q ∈ inner S := by
  simp only [inner, mem_ofPred_eq, hp, hq, h, true_and]

theorem ctr_notMem_bdy (x : Lat) : qpt {x} ∈ (bdy A)ᶜ := by
  intro h
  obtain ⟨-, ⟨a, ha, haA⟩, b, hb, hbA⟩ := mem_bdy.1 h
  rw [idx_ctr, Finset.mem_singleton] at ha hb
  exact hbA (hb ▸ ha ▸ haA)

/-- The interior is in the bounded components. -/
theorem interior_subset_inner : interior (sol A) ⊆ inner (bdy A) := by
  intro p hp
  have h1 : p ∈ (bdy A)ᶜ := fun h => h.2 hp
  refine ⟨h1, (isCompact_sol A).isBounded.subset ?_⟩
  have hc := isPreconnected_connectedComponentIn (F := (bdy A)ᶜ) (x := p)
  refine (hc.subset_left_of_subset_union isOpen_interior (isClosed_sol A).isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (fun q hq => ?_)
    ⟨p, mem_connectedComponentIn h1, hp⟩).trans interior_subset
  have hq := connectedComponentIn_subset _ _ hq
  by_cases h : q ∈ sol A
  · left; by_contra h'
    exact hq ⟨subset_closure h, h'⟩
  · exact Or.inr h

/-- **The solid bounded by the boundary.** -/
theorem bdy_union_inner (h : LatConn (A : Set Lat)ᶜ) : bdy A ∪ inner (bdy A) = sol A := by
  classical
  refine Subset.antisymm (union_subset (bdy_subset A) fun p hp => ?_) fun p hp => ?_
  swap
  · by_cases h' : p ∈ interior (sol A)
    · exact Or.inr (interior_subset_inner h')
    · exact Or.inl ⟨subset_closure hp, h'⟩
  by_contra hpA
  have hpc := notMem_sol.1 hpA
  obtain ⟨x, hx⟩ := idx_nonempty p
  have hxA : x ∉ A := hpc hx
  have hin : qpt {x} ∈ inner (bdy A) :=
    (inner_eq_of_comp hp.1 (ctr_notMem_bdy x) (same_comp (mem_idx.1 hx) hxA hpc)).1 hp
  set K := connectedComponentIn (bdy A)ᶜ (qpt {x}) with hK
  have key := h (fun y => if connectedComponentIn (bdy A)ᶜ (qpt {y}) = K then 1 else 0)
    fun y hy z hz hyz => by rw [same_comp_adj hyz hy hz]
  have all : ∀ y ∉ A, qpt {y} ∈ K := fun y hy => by
    have := key x hxA y hy
    simp only [← hK, if_true] at this
    have e : connectedComponentIn (bdy A)ᶜ (qpt {y}) = K := by
      by_contra hne; rw [if_neg hne] at this; exact absurd this (by decide)
    rw [← e]; exact mem_connectedComponentIn (ctr_notMem_bdy y)
  obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le.1 hin.2)
  have hinj : Function.Injective fun n : ℕ => (![(n : ℤ), 0, 0] : Lat) := fun a b h => by
    have := congrFun h 0; simpa using this
  obtain ⟨n, hn, hnB⟩ : ∃ n : ℕ, (![(n : ℤ), 0, 0] : Lat) ∉ A ∧ B < n := by
    have h1 : {n : ℕ | (![(n : ℤ), 0, 0] : Lat) ∈ A}.Finite :=
      A.finite_toSet.preimage hinj.injOn
    obtain ⟨m, hm⟩ := h1.bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt B
    refine ⟨m + 1 + k, fun h => ?_, hk.trans_le (by exact_mod_cast Nat.le_add_left _ _)⟩
    have := hm h; omega
  have h1 := (norm_le_pi_norm _ 0).trans (hB _ (all _ hn))
  rw [qpt_singleton, Real.norm_eq_abs, ctr_zero] at h1
  have h2 := (le_abs_self _).trans h1
  simp only [Matrix.cons_val] at h2
  push_cast at h2
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-! ### The converse -/

/-- If the solid is `sol A`, then the complement of `A` is connected. -/
theorem latConn_compl (h : bdy A ∪ inner (bdy A) = sol A) : LatConn (A : Set Lat)ᶜ := by
  classical
  -- no finite part
  have key : ∀ C : Finset Lat, (∀ x ∈ C, x ∉ A) → (∀ x ∈ C, ∀ y ∉ A, Adj x y → y ∈ C) → C = ∅ := by
    intro C hCA hC
    by_contra hne
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hin : qpt {z} ∈ inner (bdy A) := by
      refine ⟨ctr_notMem_bdy z, (isCompact_sol C).isBounded.subset ?_⟩
      have hc := isPreconnected_connectedComponentIn (F := (bdy A)ᶜ) (x := qpt {z})
      have hsub : {p | (idx p : Set Lat) ⊆ C} ⊆ sol C := fun p hp => by
        obtain ⟨x, hx⟩ := idx_nonempty p; exact mem_sol.2 ⟨x, hx, hp hx⟩
      refine (hc.subset_left_of_subset_union (isOpen_idx (C : Set Lat))
        (isOpen_idx (C : Set Lat)ᶜ) ?_ (fun q hq => ?_)
        ⟨_, mem_connectedComponentIn (ctr_notMem_bdy z), ?_⟩).trans hsub
      · refine disjoint_left.2 fun p h1 h2 => ?_
        obtain ⟨x, hx⟩ := idx_nonempty p; exact h2 hx (h1 hx)
      · have hq := connectedComponentIn_subset _ _ hq
        by_cases h1 : ∃ x ∈ idx q, x ∈ C
        · obtain ⟨x, hx, hxC⟩ := h1
          left
          have h2 : ∀ y ∈ idx q, y ∉ A := fun y hy hyA =>
            hq (mem_bdy.2 ⟨idx_clq q, ⟨y, hy, hyA⟩, x, hx, hCA x hxC⟩)
          exact fun y hy => hC x hxC y (h2 y hy) (idx_clq q x hx y hy)
        · push Not at h1; exact Or.inr h1
      · change (idx (qpt {z}) : Set Lat) ⊆ C
        rw [idx_ctr, Finset.coe_singleton, singleton_subset_iff]; exact hz
    have := h.subset (Or.inr hin)
    obtain ⟨y, hy, hyA⟩ := mem_sol.1 this
    rw [idx_ctr, Finset.mem_singleton] at hy
    exact hCA z hz (hy ▸ hyA)
  intro s hs x hx y hy
  -- far points
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ x ∈ A, x ∉ farS r := by
    refine ⟨A.sup fun x => Finset.univ.sup fun i => (x i).natAbs, fun x hx => ?_⟩
    rintro ⟨i, hi⟩
    have h1 := Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := fun x : Lat => Finset.univ.sup fun i => (x i).natAbs) hx
    rw [Int.abs_eq_natAbs] at hi
    exact absurd (h1.trans h2) (not_le.2 (by exact_mod_cast hi))
  have hfar : LocC (farS r) s := fun u hu v hv h => hs u (fun h' => hr u h' hu) v
    (fun h' => hr v h' hv) h
  let o : Lat := fun _ => (r : ℤ) + 1
  have ho : o ∈ farS r := ⟨0, by
    change (r : ℤ) < |(r : ℤ) + 1|; rw [abs_of_nonneg (by positivity)]; omega⟩
  have all : ∀ z ∉ A, s z = s o := by
    intro z hz
    by_contra hne
    have hfin : {w : Lat | w ∉ farS r}.Finite := by
      refine (Set.finite_Icc (fun _ => -(r : ℤ)) fun _ => (r : ℤ)).subset fun w hw => ?_
      have : ∀ i, |w i| ≤ r := fun i => not_lt.1 fun h => hw ⟨i, h⟩
      exact ⟨fun i => (abs_le.1 (this i)).1, fun i => (abs_le.1 (this i)).2⟩
    have hmem : ∀ w, w ∈ hfin.toFinset.filter (fun w => w ∉ A ∧ s w = s z) ↔
        w ∉ A ∧ s w = s z := by
      intro w
      rw [Finset.mem_filter, hfin.mem_toFinset]
      refine ⟨fun h => h.2, fun h => ⟨fun hw => hne ?_, h⟩⟩
      rw [← h.2]; exact hfar.far hw ho
    have := key (hfin.toFinset.filter fun w => w ∉ A ∧ s w = s z)
      (fun w hw => ((hmem w).1 hw).1) fun w hw v hv hwv => (hmem v).2 ⟨hv, by
        obtain ⟨h1, h2⟩ := (hmem w).1 hw
        rw [← h2]; exact (hs w h1 v hv hwv).symm⟩
    have h2 := (hmem z).2 ⟨hz, rfl⟩
    rw [this] at h2; exact absurd h2 (Finset.notMem_empty _)
  rw [all x hx, all y hy]

theorem mixed_pair (h : Adj x y) (hx : x ∈ A) (hy : y ∉ A) : Mixed A {x, y} :=
  ⟨fun a ha b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact Adj.refl' _ | exact h | exact h.symm,
    ⟨x, by simp, hx⟩, y, by simp, hy⟩

theorem mixed_nonempty {s : Finset Lat} (h : Mixed A s) : s.Nonempty :=
  h.2.1.imp fun _ h => h.1

theorem idx_mixed {s : Finset Lat} (h : Mixed A s) : idx (qpt s) = s :=
  idx_qpt h.1 (mixed_nonempty h)

theorem qpt_mem_bdy {s : Finset Lat} (h : Mixed A s) : qpt s ∈ bdy A := by
  rw [mem_bdy, idx_mixed h]; exact h

/-- If the boundary is connected, then `A` is connected. -/
theorem latConn_of_bdy (h : IsPreconnected (bdy A)) : LatConn (A : Set Lat) := by
  classical
  intro s hs x hx y hy
  by_contra hne
  -- every part has a boundary point
  have part : ∀ z ∈ A, ∃ p ∈ bdy A, ∀ w ∈ idx p, w ∈ A → s w = s z := by
    intro z hz
    by_contra! hcon
    have h1 : LocC univ fun w => if w ∈ A ∧ s w = s z then 1 else 0 := by
      have one : ∀ u v, Adj u v → u ∈ A → s u = s z → v ∈ A ∧ s v = s z := by
        intro u v huv hu hus
        have hv : v ∈ A := by
          by_contra hv
          have hm := mixed_pair huv hu hv
          obtain ⟨w, hw, hwA, hws⟩ := hcon _ (qpt_mem_bdy hm)
          rw [idx_mixed hm] at hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hws hus
          · exact hv hwA
        exact ⟨hv, by rw [← hus]; exact (hs u hu v hv huv).symm⟩
      intro u _ v _ huv
      have : (u ∈ A ∧ s u = s z) ↔ (v ∈ A ∧ s v = s z) :=
        ⟨fun h => one u v huv h.1 h.2, fun h => one v u huv.symm h.1 h.2⟩
      simp only [this]
    obtain ⟨o, ho⟩ := A.exists_notMem
    have h2 := h1.univ_eq z o
    simp only [hz, ho, false_and, true_and, if_true, if_false] at h2
    exact absurd h2 (by decide)
  obtain ⟨p, hp, h1⟩ := part x hx
  obtain ⟨q, hq, h2⟩ := part y hy
  obtain ⟨u, hu, h3, h4⟩ := h _ _ (isOpen_idx {w | w ∈ A → s w = s x})
    (isOpen_idx {w | w ∈ A → s w ≠ s x}) (fun u hu => by
      obtain ⟨-, ⟨a, ha, haA⟩, -⟩ := mem_bdy.1 hu
      by_cases e : s a = s x
      · exact Or.inl fun w hw hwA => by
          rw [← e]; exact hs w hwA a haA (idx_clq u w hw a ha)
      · exact Or.inr fun w hw hwA e' => e (by
          rw [← e']; exact hs a haA w hwA (idx_clq u a ha w hw)))
    ⟨p, hp, h1⟩ ⟨q, hq, fun w hw hwA e => hne (by rw [← e]; exact h2 w hw hwA)⟩
  obtain ⟨-, ⟨a, ha, haA⟩, -⟩ := mem_bdy.1 hu
  exact h4 ha haA (h3 ha haA)

end DetCofPos.Brick
