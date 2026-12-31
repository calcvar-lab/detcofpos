import DetCofPos.Disc.Local

/-!
# The first homology group modulo two of a triangulated disc

`K` is a finite simplicial complex whose space is a disc.

* `SqChart.exists_coboundary`: every cocycle modulo two on the edges of `K` is a coboundary. A
  cocycle defines a double covering of the disc, which is trivial. The proof cuts the square into
  small squares and extends the trivialization from one to the next.
* `SqChart.exists_bounding`: every set of edges with an even number of edges at each vertex is the
  boundary, modulo two, of a set of triangles. This follows by duality.

No cited result is used.
-/

open Set Geometry Filter Topology Metric

namespace DetCofPos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

theorem two_aux1 : ∀ a₁ a₂ a₃ a₄ a₅ : ZMod 2, a₁ + a₂ = a₃ → a₄ + a₂ = a₅ → a₅ + a₅ = a₅ →
    a₁ + a₄ = a₃ := by decide

theorem two_aux2 : ∀ a₁ a₂ a₃ a₄ a₅ : ZMod 2, a₁ + a₂ = a₅ → a₃ + a₄ = a₅ →
    a₁ + a₃ = a₂ + a₄ := by decide

theorem two_aux3 : ∀ a₁ a₂ : ZMod 2, a₁ = a₂ + (a₁ + a₂) := by decide

theorem two_aux4 : ∀ a₁ a₂ τ : ZMod 2, a₁ + τ + (a₂ + τ) = a₁ + a₂ := by decide

namespace SqChart

variable (C : SqChart K.space) {c : E → E → ZMod 2}

/-- `c` is a cocycle modulo two on the edges of `K`. -/
def IsCocycle (K : SimplicialComplex ℝ E) (c : E → E → ZMod 2) : Prop :=
  ∀ s ∈ K.faces, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, c u v + c v w = c u w

/-- A trivialization over `A` of the double covering defined by the cocycle `c`: on the open star
of each vertex `v` a locally constant function `σ_v`, with `σ_u + σ_v = c u v`. -/
def Triv (c : E → E → ZMod 2) (A : Set (ℝ × ℝ)) : Prop :=
  ∃ σ : ℝ × ℝ → E → ZMod 2,
    (∀ v, ContinuousOn (fun z => σ z v) (A ∩ {z | 0 < coord K (C.g z) v})) ∧
    ∀ z ∈ A, ∀ u v, 0 < coord K (C.g z) u → 0 < coord K (C.g z) v → σ z u + σ z v = c u v

variable {C} in
theorem Triv.mono {A B : Set (ℝ × ℝ)} (h : C.Triv c B) (hAB : A ⊆ B) : C.Triv c A := by
  obtain ⟨σ, h1, h2⟩ := h
  exact ⟨σ, fun v => (h1 v).mono (inter_subset_inter_left _ hAB), fun z hz => h2 z (hAB hz)⟩

theorem triv_small (hc : IsCocycle K c) {A : Set (ℝ × ℝ)} (hA : A ⊆ sq) {v₀ : E}
    (h : ∀ z ∈ A, 0 < coord K (C.g z) v₀) : C.Triv c A := by
  refine ⟨fun _ v => c v v₀, fun v => continuousOn_const, fun z hz u v hu hv => ?_⟩
  obtain ⟨s, hs, -, h1⟩ := exists_carrier (C.g_maps (hA hz))
  have hu' := (h1 u).1 hu
  have hv' := (h1 v).1 hv
  have h0 := (h1 v₀).1 (h z hz)
  have e1 := hc s hs u hu' v₀ h0 v hv'
  have e2 := hc s hs v hv' v₀ h0 v hv'
  have e3 := hc s hs v hv' v hv' v hv'
  exact two_aux1 _ _ _ _ _ e1 e2 e3

variable (hK : K.faces.Finite)

include hK in
theorem continuousOn_coord_g (v : E) : ContinuousOn (fun z => coord K (C.g z) v) sq :=
  (continuousOn_coord hK v).comp C.g_cont C.g_maps

include hK in
/-- Two trivializations over closed sets with a connected intersection give a trivialization over
the union. -/
theorem triv_union {A B : Set (ℝ × ℝ)} (hA : IsClosed A) (hB : IsClosed B) (hAs : A ⊆ sq)
    (hAB : IsPreconnected (A ∩ B)) (h1 : C.Triv c A) (h2 : C.Triv c B) : C.Triv c (A ∪ B) := by
  classical
  obtain ⟨σ, s1, s2⟩ := h1
  obtain ⟨ρ, r1, r2⟩ := h2
  -- the difference is constant on the intersection
  obtain ⟨τ, hτ⟩ : ∃ τ : ZMod 2, ∀ z ∈ A ∩ B, ∀ v, 0 < coord K (C.g z) v →
      σ z v = ρ z v + τ := by
    rcases (A ∩ B).eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
    · exact ⟨0, fun z hz => by rw [h] at hz; exact hz.elim⟩
    have hcar : ∀ z ∈ A ∩ B, ∃ v, 0 < coord K (C.g z) v := by
      intro z hz
      obtain ⟨s, hs, -, h1⟩ := exists_carrier (C.g_maps (hAs hz.1))
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
      exact ⟨v, (h1 v).2 hv⟩
    choose! w hw using hcar
    set δ : ℝ × ℝ → ZMod 2 := fun z => σ z (w z) + ρ z (w z) with hδdef
    have hδ : ∀ z ∈ A ∩ B, ∀ v, 0 < coord K (C.g z) v → σ z v + ρ z v = δ z := by
      intro z hz v hv
      have e1 := s2 z hz.1 v (w z) hv (hw z hz)
      have e2 := r2 z hz.2 v (w z) hv (hw z hz)
      exact two_aux2 _ _ _ _ _ e1 e2
    have hδc : ContinuousOn δ (A ∩ B) := by
      intro z hz
      have h3 : ContinuousOn (fun y => σ y (w z) + ρ y (w z))
          ((A ∩ B) ∩ {y | 0 < coord K (C.g y) (w z)}) :=
        ((s1 _).mono (inter_subset_inter_left _ inter_subset_left)).add
          ((r1 _).mono (inter_subset_inter_left _ inter_subset_right))
      have h4 : {y | 0 < coord K (C.g y) (w z)} ∈ 𝓝[A ∩ B] z :=
        nhdsWithin_mono z (inter_subset_left.trans hAs)
          ((C.continuousOn_coord_g hK (w z) z (hAs hz.1)).eventually (lt_mem_nhds (hw z hz)))
      have h5 : ContinuousWithinAt (fun y => σ y (w z) + ρ y (w z)) (A ∩ B) z :=
        (h3 z ⟨hz, hw z hz⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin h4)
      exact h5.congr_of_eventuallyEq (by
        filter_upwards [h4, self_mem_nhdsWithin] with y hy hyAB using (hδ y hyAB _ hy).symm)
        (hδ z hz _ (hw z hz)).symm
    refine ⟨δ z₀, fun z hz v hv => ?_⟩
    rw [← hAB.constant hδc hz hz₀, ← hδ z hz v hv]
    exact two_aux3 _ _
  set f : ℝ × ℝ → E → ZMod 2 := fun z v => if z ∈ A then σ z v else ρ z v + τ with hf
  have fA : ∀ z ∈ A, ∀ v, f z v = σ z v := fun z hz v => if_pos hz
  have fB : ∀ z ∈ B, ∀ v, 0 < coord K (C.g z) v → f z v = ρ z v + τ := by
    intro z hz v hv
    by_cases h : z ∈ A
    · rw [fA z h, hτ z ⟨h, hz⟩ v hv]
    · exact if_neg h
  refine ⟨f, fun v => ?_, ?_⟩
  · rintro z ⟨-, hzv⟩
    rw [union_inter_distrib_right]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : z ∈ A
      · exact (s1 v z ⟨h, hzv⟩).congr (fun y hy => fA y hy.1 v) (fA z h v)
      · exact continuousWithinAt_of_notMem_closure fun h' =>
          h (closure_minimal inter_subset_left hA h')
    · by_cases h : z ∈ B
      · exact ((r1 v z ⟨h, hzv⟩).add continuousWithinAt_const).congr
          (fun y hy => fB y hy.1 v hy.2) (fB z h v hzv)
      · exact continuousWithinAt_of_notMem_closure fun h' =>
          h (closure_minimal inter_subset_left hB h')
  · rintro z (hz | hz) u v hu hv
    · rw [fA z hz, fA z hz]; exact s2 z hz u v hu hv
    · rw [fB z hz u hu, fB z hz v hv, ← r2 z hz u v hu hv]
      exact two_aux4 _ _ _

include hK in
/-- The double covering is trivial over the square. -/
theorem triv_sq (hc : IsCocycle K c) : C.Triv c sq := by
  have hopen : ∀ v, ∃ O : Set (ℝ × ℝ), IsOpen O ∧
      (fun z => coord K (C.g z) v) ⁻¹' Ioi 0 ∩ sq = O ∩ sq := fun v =>
    continuousOn_iff'.1 (C.continuousOn_coord_g hK v) (Ioi 0) isOpen_Ioi
  choose O hO hOe using hopen
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric isCompact_sq hO (fun z hz => by
    obtain ⟨s, hs, -, h1⟩ := exists_carrier (C.g_maps hz)
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    exact mem_iUnion.2 ⟨v, ((hOe v).subset ⟨(h1 v).2 hv, hz⟩).1⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  have hdiv : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) / N = (m : ℝ) / N + 1 / N := fun m => by
    push_cast; rw [add_div]
  have hmono : ∀ m : ℕ, (m : ℝ) / N ≤ ((m + 1 : ℕ) : ℝ) / N := fun m => by
    rw [hdiv]; linarith [div_pos one_pos hN0]
  have hle : ∀ m : ℕ, m ≤ n + 1 → (m : ℝ) / N ≤ 1 := fun m hm => by
    rw [div_le_one hN0, hN]; exact_mod_cast hm
  have hpos : ∀ m : ℕ, 0 ≤ (m : ℝ) / N := fun m => by positivity
  set I : ℕ → Set ℝ := fun m => Icc ((m : ℝ) / N) (((m + 1 : ℕ) : ℝ) / N) with hI
  have hIsub : ∀ m < n + 1, I m ⊆ Icc 0 1 := fun m hm => Icc_subset_Icc (hpos m) (hle _ hm)
  -- a small square
  have hcell : ∀ i < n + 1, ∀ j < n + 1, C.Triv c (I i ×ˢ I j) := by
    intro i hi j hj
    have hz : (((i : ℝ) / N, (j : ℝ) / N) : ℝ × ℝ) ∈ sq :=
      ⟨⟨hpos i, hle i hi.le⟩, ⟨hpos j, hle j hj.le⟩⟩
    obtain ⟨v, hv⟩ := hL _ hz
    refine C.triv_small hc (prod_mono (hIsub i hi) (hIsub j hj)) (v₀ := v) fun y hy => ?_
    refine ((hOe v).symm.subset ⟨hv ?_, prod_mono (hIsub i hi) (hIsub j hj) hy⟩).1
    have h1 := hy.1
    have h2 := hy.2
    simp only [hI, hdiv, mem_Icc] at h1 h2
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith
  -- a row
  have hrow : ∀ j < n + 1, ∀ m ≤ n + 1, C.Triv c (Icc 0 ((m : ℝ) / N) ×ˢ I j) := by
    intro j hj m
    induction m with
    | zero =>
      intro _
      refine (hcell 0 (Nat.succ_pos n) j hj).mono (prod_mono ?_ subset_rfl)
      simp only [hI, Nat.cast_zero, zero_div]
      exact Icc_subset_Icc le_rfl (hpos 1)
    | succ m ih =>
      intro hm
      have h1 : Icc 0 (((m + 1 : ℕ) : ℝ) / N) ×ˢ I j =
          Icc 0 ((m : ℝ) / N) ×ˢ I j ∪ I m ×ˢ I j := by
        rw [← union_prod, Icc_union_Icc_eq_Icc (hpos m) (hmono m)]
      rw [h1]
      refine C.triv_union hK (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
        (prod_mono (Icc_subset_Icc le_rfl (hle m (Nat.le_of_succ_le hm))) (hIsub j hj)) ?_
        (ih (Nat.le_of_succ_le hm)) (hcell m hm j hj)
      rw [← inter_prod, hI, Icc_inter_Icc]
      exact isPreconnected_Icc.prod isPreconnected_Icc
  -- the union of the rows
  have hcol : ∀ m ≤ n + 1, C.Triv c (Icc 0 1 ×ˢ Icc 0 ((m : ℝ) / N)) := by
    have hfull : ∀ j < n + 1, C.Triv c (Icc 0 1 ×ˢ I j) := fun j hj => by
      have h1 := hrow j hj (n + 1) le_rfl
      have h2 : ((n + 1 : ℕ) : ℝ) / N = 1 := by
        rw [hN]; push_cast; exact div_self (by positivity)
      rwa [h2] at h1
    intro m
    induction m with
    | zero =>
      intro _
      refine (hfull 0 (Nat.succ_pos n)).mono (prod_mono subset_rfl ?_)
      simp only [hI, Nat.cast_zero, zero_div]
      exact Icc_subset_Icc le_rfl (hpos 1)
    | succ m ih =>
      intro hm
      have h1 : Icc (0 : ℝ) 1 ×ˢ Icc 0 (((m + 1 : ℕ) : ℝ) / N) =
          Icc 0 1 ×ˢ Icc 0 ((m : ℝ) / N) ∪ Icc 0 1 ×ˢ I m := by
        rw [← prod_union, Icc_union_Icc_eq_Icc (hpos m) (hmono m)]
      rw [h1]
      refine C.triv_union hK (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
        (prod_mono subset_rfl (Icc_subset_Icc le_rfl (hle m (Nat.le_of_succ_le hm)))) ?_
        (ih (Nat.le_of_succ_le hm)) (hfull m hm)
      rw [← prod_inter, hI, Icc_inter_Icc]
      exact isPreconnected_Icc.prod isPreconnected_Icc
  have h1 := hcol (n + 1) le_rfl
  have h2 : ((n + 1 : ℕ) : ℝ) / N = 1 := by
    rw [hN]; push_cast; exact div_self (by positivity)
  rwa [h2] at h1

include hK C in
/-- **Every cocycle modulo two of a triangulated disc is a coboundary.** -/
theorem exists_coboundary [DecidableEq E] (hc : IsCocycle K c) :
    ∃ s : E → ZMod 2, ∀ u v, u ≠ v → {u, v} ∈ K.faces → c u v = s u + s v := by
  obtain ⟨σ, h1, h2⟩ := C.triv_sq hK hc
  have key : ∀ a b, a ≠ b → {a, b} ∈ K.faces →
      σ (C.h a) a = σ (C.h ((1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b)) a := by
    intro a b hab h
    have haf : {a} ∈ K.faces := singleton_mem_faces h (by simp)
    have hbf : {b} ∈ K.faces := singleton_mem_faces h (by simp)
    have m1 : a ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
    have m2 : b ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
    set P : ℝ → E := fun t => (1 - t) • a + t • b with hP
    have hPX : ∀ t ∈ Ico (0 : ℝ) 1, P t ∈ K.space := fun t ht =>
      K.convexHull_subset_space h (convex_convexHull ℝ _ m1 m2 (by linarith [ht.2]) ht.1 (by ring))
    have hPc : ∀ t ∈ Ico (0 : ℝ) 1, 0 < coord K (P t) a := fun t ht => by
      rw [hP, coord_combo h m1 m2 (by linarith [ht.2]) ht.1 (by ring), coord_self haf,
        coord_ne hbf hab]
      linarith [ht.2]
    have hcont : ContinuousOn (fun t => σ (C.h (P t)) a) (Ico 0 1) := by
      refine (h1 a).comp (C.h_cont.comp (by fun_prop) hPX) fun t ht =>
        ⟨C.h_maps (hPX t ht), ?_⟩
      rw [mem_ofPred_eq, C.gh _ (hPX t ht)]
      exact hPc t ht
    have h3 := isPreconnected_Ico.constant hcont (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp)
      (show (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 by constructor <;> norm_num)
    have h4 : P 0 = a := by simp [hP]
    rw [h4] at h3
    exact h3
  refine ⟨fun v => σ (C.h v) v, fun u v huv h => ?_⟩
  have huf : {u} ∈ K.faces := singleton_mem_faces h (by simp)
  have hvf : {v} ∈ K.faces := singleton_mem_faces h (by simp)
  have m1 : u ∈ convexHull ℝ (({u, v} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  have m2 : v ∈ convexHull ℝ (({u, v} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have e1 := key u v huv h
  have e2 := key v u huv.symm (by rwa [Finset.pair_comm])
  have e3 : (1 - (1 / 2 : ℝ)) • v + (1 / 2 : ℝ) • u = (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v := by
    rw [add_comm]; norm_num
  rw [e3] at e2
  set m : E := (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v with hm
  have hmX : m ∈ K.space := K.convexHull_subset_space h (segment_mem_hull m1 m2 ht)
  have cu : 0 < coord K m u := by
    rw [hm, coord_segment h m1 m2 ht, coord_self huf, coord_ne hvf huv]; norm_num
  have cv : 0 < coord K m v := by
    rw [hm, coord_segment h m1 m2 ht, coord_self hvf, coord_ne huf huv.symm]; norm_num
  change c u v = σ (C.h u) u + σ (C.h v) v
  rw [e1, e2]
  exact (h2 (C.h m) (C.h_maps hmX) u v (by rwa [C.gh m hmX]) (by rwa [C.gh m hmX])).symm

end SqChart

end DetCofPos
