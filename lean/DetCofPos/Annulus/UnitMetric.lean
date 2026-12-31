import DetCofPos.Annulus.Gauge
import DetCofPos.Disc.Coord
import DetCofPos.Topology

/-!
# From the unit metric of a triangulation to the Euclidean distance

`K` is a finite simplicial complex in `ℝ³` whose space is convex, and each simplex of `K` is
`Λ`-comparable to the regular simplex of side one. This file follows the argument of the common
weights in the proof of Proposition 5.1 of [v2].

* `coord_lip`: the barycentric coordinates are `2 Λ`-Lipschitz.
* `exists_commonWeights`: two close points `x`, `y` are joined by a path `x → z → y` whose two parts
  lie in simplices of `K`, where `z` is the barycentre of the common weights.
* `chart_biLip`: a chart of a union of simplices with a cost for the unit metric is bi-Lipschitz for
  the Euclidean distance.
* `lip_union`: a map that is Lipschitz on two unions of simplices is Lipschitz on their union.

No cited result is used.
-/

open Set Geometry Filter Topology
open scoped ENNReal

namespace DetCofPos

/-- `f` is `D`-Lipschitz on `E` for the Euclidean distance. -/
def LipE (D : ℝ) (f : Sp 3 → Sp 3) (E : Set (Sp 3)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, eN (f x - f y) ≤ D * eN (x - y)

/-! ## Lipschitz estimates through a finite cover -/

theorem dist_le_of_cover {X ι : Type*} [PseudoMetricSpace X] {f : ℝ → X} {I : Set ι}
    (hI : I.Finite) {C : ι → Set ℝ} (hC : ∀ i ∈ I, IsClosed (C i)) {L : ℝ} (hL0 : 0 ≤ L)
    (hcov : Icc (0 : ℝ) 1 ⊆ ⋃ i ∈ I, C i)
    (hL : ∀ i ∈ I, ∀ s ∈ C i ∩ Icc 0 1, ∀ t ∈ C i ∩ Icc 0 1, dist (f s) (f t) ≤ L * |s - t|) :
    dist (f 0) (f 1) ≤ L := by
  set S : Set ℝ := {t | dist (f 0) (f t) ≤ L * t} with hS
  have hcont : ContinuousOn f (Icc 0 1) := by
    intro t ht
    have h1 : Icc (0 : ℝ) 1 = ⋃ i ∈ I, C i ∩ Icc 0 1 := by
      rw [← iUnion₂_inter]; exact (inter_eq_right.2 hcov).symm
    rw [h1, ContinuousWithinAt, nhdsWithin_biUnion hI]
    refine tendsto_iSup.2 fun i => tendsto_iSup.2 fun hi => ?_
    by_cases hti : t ∈ C i
    · have h2 : LipschitzOnWith L.toNNReal f (C i ∩ Icc 0 1) :=
        LipschitzOnWith.of_dist_le_mul fun s hs u hu => by
          rw [Real.coe_toNNReal L hL0, Real.dist_eq]; exact hL i hi s hs u hu
      exact h2.continuousOn t ⟨hti, ht⟩
    · have h2 : 𝓝[C i ∩ Icc 0 1] t = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.1 fun h =>
        hti (closure_minimal inter_subset_left (hC i hi) h)
      rw [h2]; exact tendsto_bot
  have hclosed : IsClosed (S ∩ Icc 0 1) := by
    have h2 : ContinuousOn (fun t => dist (f 0) (f t)) (Icc 0 1) :=
      (continuous_const.dist continuous_id).comp_continuousOn hcont
    have h1 : IsClosed {t ∈ Icc (0 : ℝ) 1 | dist (f 0) (f t) ≤ L * t} :=
      isClosed_Icc.isClosed_le h2 (by fun_prop)
    convert h1 using 1
    ext t; exact and_comm
  have h0 : (0 : ℝ) ∈ S := by simp [hS]
  have hsub := hclosed.Icc_subset_of_forall_exists_gt h0 (by
    rintro t ⟨htS, ht0, ht1⟩ y hy
    -- a piece that contains `t` and a point just after it
    have hty : t < min y 1 := lt_min hy ht1
    have hin : ∀ s ∈ Ioo t (min y 1), s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨ht0.trans hs.1.le, (hs.2.trans_le (min_le_right _ _)).le⟩
    have h1 : Ioo t (min y 1) ⊆ ⋃ i ∈ I, C i ∩ Ioo t (min y 1) := by
      rw [← iUnion₂_inter]; exact fun s hs => ⟨hcov (hin s hs), hs⟩
    have h2 : t ∈ closure (⋃ i ∈ I, C i ∩ Ioo t (min y 1)) := closure_mono h1 (by
      rw [closure_Ioo hty.ne]; exact left_mem_Icc.2 hty.le)
    rw [hI.closure_biUnion] at h2
    obtain ⟨i, hi, h3⟩ := mem_iUnion₂.1 h2
    have h4 : t ∈ C i := closure_minimal inter_subset_left (hC i hi) h3
    obtain ⟨s, hsC, hs⟩ := closure_nonempty_iff.1 ⟨t, h3⟩
    refine ⟨s, ?_, hs.1, hs.2.le.trans (min_le_left _ _)⟩
    have h5 := hL i hi t ⟨h4, ht0, ht1.le⟩ s ⟨hsC, hin s hs⟩
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hs.1)] at h5
    calc dist (f 0) (f s) ≤ dist (f 0) (f t) + dist (f t) (f s) := dist_triangle _ _ _
      _ ≤ L * t + L * (s - t) := add_le_add htS h5
      _ = L * s := by ring)
  have h1 : dist (f 0) (f 1) ≤ L * 1 := hsub (right_mem_Icc.2 zero_le_one)
  rwa [mul_one] at h1

/-- A map that is Lipschitz on each set of a finite closed cover of a convex set is Lipschitz. -/
theorem lip_of_cover {X ι : Type*} [PseudoMetricSpace X] {I : Set ι} (hI : I.Finite)
    {C : ι → Set (Sp 3)} (hC : ∀ i ∈ I, IsClosed (C i)) {A : Set (Sp 3)} (hA : Convex ℝ A)
    (hcov : A ⊆ ⋃ i ∈ I, C i) {F : Sp 3 → X} {L : ℝ} (hL0 : 0 ≤ L)
    (hF : ∀ i ∈ I, ∀ x ∈ C i ∩ A, ∀ y ∈ C i ∩ A, dist (F x) (F y) ≤ L * eN (x - y)) {x y : Sp 3}
    (hx : x ∈ A) (hy : y ∈ A) : dist (F x) (F y) ≤ L * eN (x - y) := by
  set γ : ℝ → Sp 3 := fun t => x + t • (y - x) with hγ
  have hγA : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ A := fun t ht => hA.add_smul_sub_mem hx hy ht
  have h1 : ∀ s t, eN (γ s - γ t) = |s - t| * eN (x - y) := by
    intro s t
    have h2 : γ s - γ t = (s - t) • (y - x) := by simp only [hγ]; module
    rw [h2, eN_smul, eN_sub_comm]
  have h3 := dist_le_of_cover hI (C := fun i => γ ⁻¹' C i) (f := F ∘ γ) (L := L * eN (x - y))
    (fun i hi => (hC i hi).preimage (by fun_prop)) (mul_nonneg hL0 (eN_nonneg _))
    (fun t ht => by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (hcov (hγA t ht))
      exact mem_iUnion₂.2 ⟨i, hi, h⟩)
    (fun i hi s hs t ht => by
      have h4 := hF i hi _ ⟨hs.1, hγA s hs.2⟩ _ ⟨ht.1, hγA t ht.2⟩
      rw [h1] at h4
      calc _ ≤ L * (|s - t| * eN (x - y)) := h4
        _ = _ := by ring)
  simpa [hγ] using h3

/-! ## The common weights -/

theorem IsWeight.isBary {s : Finset (Sp 3)} {w : Sp 3 → ℝ} {x : Sp 3} (h : IsWeight s w x) :
    IsBary s w x := ⟨fun v _ => h.nonneg v, h.sum, h.bary⟩

theorem IsBary.mem {s : Finset (Sp 3)} {w : Sp 3 → ℝ} {x : Sp 3} (h : IsBary s w x) :
    x ∈ convexHull ℝ (s : Set (Sp 3)) :=
  Finset.mem_convexHull'.2 ⟨w, h.1, h.2.1, h.2.2⟩

theorem abs_sub_le_simplexDist {s : Finset (Sp 3)} {w w' : Sp 3 → ℝ} {v : Sp 3} (hv : v ∈ s) :
    |w v - w' v| ≤ 2 * simplexDist s w w' := by
  have h1 : (w v - w' v) ^ 2 ≤ ∑ v ∈ s, (w v - w' v) ^ 2 :=
    Finset.single_le_sum (f := fun v => (w v - w' v) ^ 2) (fun _ _ => sq_nonneg _) hv
  have h0 : 0 ≤ ∑ v ∈ s, (w v - w' v) ^ 2 := (sq_nonneg _).trans h1
  rw [simplexDist]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

theorem simplexDist_le_sum (s : Finset (Sp 3)) (w w' : Sp 3 → ℝ) :
    simplexDist s w w' ≤ ∑ v ∈ s, |w v - w' v| := by
  rw [simplexDist]
  have h0 : 0 ≤ ∑ v ∈ s, |w v - w' v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine Real.sqrt_le_iff.2 ⟨h0, ?_⟩
  have h1 : ∑ v ∈ s, |w v - w' v| ^ 2 ≤ (∑ v ∈ s, |w v - w' v|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  simp only [sq_abs] at h1
  have h2 : 0 ≤ ∑ v ∈ s, (w v - w' v) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem sum_eq_of_support {V W : Type*} [AddCommMonoid W] {s t : Finset V} {F : V → W}
    (hs : ∀ v ∉ s, F v = 0) (ht : ∀ v ∉ t, F v = 0) : ∑ v ∈ s, F v = ∑ v ∈ t, F v := by
  classical
  exact (Finset.sum_subset (Finset.subset_union_left (s₂ := t)) fun v _ hv => hs v hv).trans
    (Finset.sum_subset (Finset.subset_union_right (s₁ := s)) fun v _ hv => ht v hv).symm

/-- Normalizing weights `μ ≤ a` of total mass `M` moves `a` by at most `2 (1 - M)`. -/
theorem sum_abs_sub_div {s : Finset (Sp 3)} {a μ : Sp 3 → ℝ} (ha : ∑ v ∈ s, a v = 1)
    (hμ0 : ∀ v, 0 ≤ μ v) (hμ : ∀ v, μ v ≤ a v) {M : ℝ} (hM : ∑ v ∈ s, μ v = M) (hM0 : 0 < M) :
    ∑ v ∈ s, |a v - μ v / M| ≤ 2 * (1 - M) := by
  have hM1 : M ≤ 1 := by rw [← hM, ← ha]; exact Finset.sum_le_sum fun v _ => hμ v
  have h1 : ∀ v ∈ s, |a v - μ v / M| ≤ (a v - μ v) + (μ v / M - μ v) := by
    intro v _
    have h2 : μ v ≤ μ v / M := by
      rw [le_div_iff₀ hM0]; exact mul_le_of_le_one_right (hμ0 v) hM1
    rw [abs_le]
    constructor <;> linarith [hμ v]
  calc ∑ v ∈ s, |a v - μ v / M| ≤ ∑ v ∈ s, ((a v - μ v) + (μ v / M - μ v)) :=
        Finset.sum_le_sum h1
    _ = 2 * (1 - M) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_div, ha, hM, div_self hM0.ne']
        ring

section Unit

variable {K : SimplicialComplex ℝ (Sp 3)} {Λ : ℝ}

theorem card_le_four {s : Finset (Sp 3)} (hs : s ∈ K.faces) : s.card ≤ 4 := by
  have h1 := (K.indep hs).card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (range ((↑) : s → Sp 3)))
  rw [Module.finrank_fin_fun] at h2
  have h3 : Fintype.card s ≤ 3 + 1 := h1.trans (Nat.add_le_add_right h2 1)
  rwa [Fintype.card_coe] at h3

/-- The barycentric coordinates are Lipschitz. -/
theorem coord_lip (hfin : K.faces.Finite) (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ)
    (hU : ∀ s ∈ K.faces, UnitComparable s Λ) {x y : Sp 3} (hx : x ∈ K.space) (hy : y ∈ K.space)
    (v : Sp 3) : |coord K x v - coord K y v| ≤ 2 * Λ * eN (x - y) := by
  have h := lip_of_cover (X := ℝ) hfin (C := fun s => convexHull ℝ (s : Set (Sp 3)))
    (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed) hconv (subset_refl K.space)
    (F := fun x => coord K x v) (L := 2 * Λ) (by positivity) (by
      intro s hs x hx y hy
      have hx' := coord_weight hs hx.1
      have hy' := coord_weight hs hy.1
      rw [Real.dist_eq]
      by_cases hv : v ∈ s
      · have h1 := (hU s hs _ _ x y hx'.isBary hy'.isBary).1
        have h2 := abs_sub_le_simplexDist (w := coord K x) (w' := coord K y) hv
        rw [inv_mul_le_iff₀ (by positivity)] at h1
        linarith
      · rw [hx'.zero v hv, hy'.zero v hv, sub_zero, abs_zero]
        have := eN_nonneg (x - y)
        positivity) hx hy
  rwa [Real.dist_eq] at h

/-- **The path through the common weights.** Two close points `x` and `y` of the space of `K` have a
common barycentre `z` of the carriers `s` of `x` and `t` of `y`. -/
theorem exists_commonWeights (hfin : K.faces.Finite) (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ)
    (hU : ∀ s ∈ K.faces, UnitComparable s Λ) {x y : Sp 3} (hx : x ∈ K.space) (hy : y ∈ K.space)
    (h : 8 * Λ * eN (x - y) < 1) :
    ∃ s ∈ K.faces, ∃ t ∈ K.faces, ∃ (w : Sp 3 → ℝ) (z : Sp 3),
      (∀ v ∈ s, 0 < coord K x v) ∧ (∀ v ∈ t, 0 < coord K y v) ∧
      IsBary s (coord K x) x ∧ IsBary s w z ∧ IsBary t w z ∧ IsBary t (coord K y) y ∧
      simplexDist s (coord K x) w ≤ 16 * Λ * eN (x - y) ∧
      simplexDist t w (coord K y) ≤ 16 * Λ * eN (x - y) := by
  classical
  obtain ⟨s, hs, hsw, hsp⟩ := exists_carrier hx
  obtain ⟨t, ht, htw, htp⟩ := exists_carrier hy
  set μ : Sp 3 → ℝ := fun v => min (coord K x v) (coord K y v) with hμ
  have hμ0 : ∀ v, 0 ≤ μ v := fun v => le_min (coord_nonneg K x v) (coord_nonneg K y v)
  have zs : ∀ v ∉ s, μ v = 0 := fun v hv => le_antisymm
    ((min_le_left _ _).trans (hsw.zero v hv).le) (hμ0 v)
  have zt : ∀ v ∉ t, μ v = 0 := fun v hv => le_antisymm
    ((min_le_right _ _).trans (htw.zero v hv).le) (hμ0 v)
  set M := ∑ v ∈ s, μ v with hM
  have hMt : ∑ v ∈ t, μ v = M := sum_eq_of_support zt zs
  have hE := eN_nonneg (x - y)
  have h1 : 1 - M ≤ 8 * Λ * eN (x - y) := by
    rw [← hsw.sum, hM, ← Finset.sum_sub_distrib]
    calc ∑ v ∈ s, (coord K x v - μ v) ≤ ∑ _v ∈ s, 2 * Λ * eN (x - y) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h2 := (abs_le.1 (coord_lip hfin hconv hΛ hU hx hy v)).2
          rcases min_choice (coord K x v) (coord K y v) with h3 | h3
          · simp only [hμ, h3, sub_self]; positivity
          · simp only [hμ, h3]; exact h2
      _ = s.card * (2 * Λ * eN (x - y)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (2 * Λ * eN (x - y)) := by
          gcongr; exact_mod_cast card_le_four hs
      _ = _ := by ring
  have hM0 : 0 < M := by linarith
  have sm : ∀ r : Finset (Sp 3), ∑ v ∈ r, μ v = M → ∑ v ∈ r, μ v / M = 1 := fun r hr => by
    rw [← Finset.sum_div, hr, div_self hM0.ne']
  refine ⟨s, hs, t, ht, fun v => μ v / M, ∑ v ∈ s, (μ v / M) • v, fun v hv => (hsp v).2 hv,
    fun v hv => (htp v).2 hv, hsw.isBary, ⟨fun v _ => div_nonneg (hμ0 v) hM0.le, sm s hM.symm, rfl⟩,
    ⟨fun v _ => div_nonneg (hμ0 v) hM0.le, sm t hMt, ?_⟩, htw.isBary, ?_, ?_⟩
  · exact sum_eq_of_support (fun v hv => by simp only [zt v hv, zero_div, zero_smul])
      fun v hv => by simp only [zs v hv, zero_div, zero_smul]
  · refine (simplexDist_le_sum _ _ _).trans ?_
    have h2 := sum_abs_sub_div hsw.sum hμ0 (fun v => min_le_left _ _) hM.symm hM0
    linarith
  · refine (simplexDist_le_sum _ _ _).trans ?_
    have h2 := sum_abs_sub_div htw.sum hμ0 (fun v => min_le_right _ _) hMt hM0
    simp only [abs_sub_comm (μ _ / M)]
    linarith

/-- The point `z` of the path is in every union of simplices that contains `x`, and in every union
of simplices that contains `y`. -/
theorem exists_mid (hfin : K.faces.Finite) (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ)
    (hU : ∀ s ∈ K.faces, UnitComparable s Λ) {x y : Sp 3} (hx : x ∈ K.space) (hy : y ∈ K.space)
    (h : 8 * Λ * eN (x - y) < 1) :
    ∃ z, (∀ A, IsUnionOfFaces K A → x ∈ A → z ∈ A) ∧ (∀ A, IsUnionOfFaces K A → y ∈ A → z ∈ A) ∧
      eN (x - z) ≤ 16 * Λ ^ 2 * eN (x - y) ∧ eN (z - y) ≤ 16 * Λ ^ 2 * eN (x - y) := by
  obtain ⟨s, hs, t, ht, w, z, hsp, htp, b1, b2, b3, b4, d1, d2⟩ :=
    exists_commonWeights hfin hconv hΛ hU hx hy h
  have key : ∀ {x : Sp 3} {s : Finset (Sp 3)}, (∀ v ∈ s, 0 < coord K x v) → IsBary s w z →
      ∀ A, IsUnionOfFaces K A → x ∈ A → z ∈ A := by
    intro x s hsp hz A hA hxA
    obtain ⟨r, hr, hxr, hrA⟩ := hA x hxA
    have hsr : s ⊆ r := fun v hv => by
      by_contra h; exact (hsp v hv).ne' (coord_eq_zero hr hxr h)
    exact hrA (convexHull_mono (Finset.coe_subset.2 hsr) hz.mem)
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨z, key hsp b2, key htp b3, ?_, ?_⟩
  · refine (hU s hs _ _ x z b1 b2).2.trans ?_
    calc Λ * _ ≤ Λ * (16 * Λ * eN (x - y)) := by gcongr
      _ = _ := by ring
  · refine (hU t ht _ _ z y b3 b4).2.trans ?_
    calc Λ * _ ≤ Λ * (16 * Λ * eN (x - y)) := by gcongr
      _ = _ := by ring

/-! ## Charts -/

theorem eN_zero : eN (0 : Sp 3) = 0 := eN_eq_zero.2 rfl

theorem UnitChain.lower (hU : ∀ s ∈ K.faces, UnitComparable s Λ) {x y : Sp 3} {L : ℝ}
    (h : UnitChain K x y L) : eN (x - y) ≤ Λ * L := by
  induction h with
  | nil hx => rw [sub_self, eN_zero, mul_zero]
  | cons h hs hy hz ih =>
    have h1 := (hU _ hs _ _ _ _ hy hz).2
    have h2 := eN_sub_le _ _ _ |>.trans (add_le_add ih h1)
    rwa [← mul_add] at h2

theorem unitEDist_lower (hΛ : 1 ≤ Λ) (hU : ∀ s ∈ K.faces, UnitComparable s Λ) (x y : Sp 3) :
    ENNReal.ofReal (eN (x - y) / Λ) ≤ unitEDist K x y := by
  refine le_iInf₂ fun L h => ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by linarith), mul_comm]
  exact h.lower hU

/-- **From the unit metric to the Euclidean distance.** `A` is a union of simplices of `K`, and `g`
is a chart of `A` with cost `Λ'` for the unit metric of `A`. -/
theorem chart_biLip (hfin : K.faces.Finite) (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ)
    (hU : ∀ s ∈ K.faces, UnitComparable s Λ) {A : Set (Sp 3)} (hA : IsUnionOfFaces K A)
    {g : Sp 3 → Sp 3} {Λ' : ℝ} (hΛ' : 1 ≤ Λ')
    (hg : ∀ x ∈ A, ∀ y ∈ A,
      ENNReal.ofReal (eN (g x - g y)) ≤ ENNReal.ofReal Λ' * unitEDist (restrict K A) x y ∧
      unitEDist (restrict K A) x y ≤ ENNReal.ofReal Λ' * ENNReal.ofReal (eN (g x - g y)))
    (hd : ∀ x ∈ A, ∀ y ∈ A, eN (g x - g y) ≤ 2) : BiLip (32 * Λ * Λ') g A := by
  have hAK : A ⊆ K.space := fun x hx => by
    obtain ⟨s, hs, h1, -⟩ := hA x hx
    exact K.convexHull_subset_space hs h1
  have hΛ0 : 0 < Λ := by linarith
  have hΛ0' : 0 < Λ' := by linarith
  intro x hx y hy
  have hE := eN_nonneg (x - y)
  have hE' := eN_nonneg (g x - g y)
  constructor
  · have h1 := (unitEDist_lower (K := restrict K A) hΛ (fun s hs => hU s hs.1) x y).trans
      (hg x hx y hy).2
    rw [← ENNReal.ofReal_mul hΛ0'.le, ENNReal.ofReal_le_ofReal_iff (by positivity),
      div_le_iff₀ hΛ0] at h1
    rw [inv_mul_le_iff₀ (by positivity)]
    calc eN (x - y) ≤ Λ' * eN (g x - g y) * Λ := h1
      _ = 1 * (Λ * Λ' * eN (g x - g y)) := by ring
      _ ≤ 32 * (Λ * Λ' * eN (g x - g y)) := by gcongr; norm_num
      _ = _ := by ring
  · by_cases h : 8 * Λ * eN (x - y) < 1
    · obtain ⟨s, hs, t, ht, w, z, hsp, htp, b1, b2, b3, b4, d1, d2⟩ :=
        exists_commonWeights hfin hconv hΛ hU (hAK hx) (hAK hy) h
      have mem : ∀ {x : Sp 3} {s : Finset (Sp 3)}, s ∈ K.faces → (∀ v ∈ s, 0 < coord K x v) →
          x ∈ A → s ∈ (restrict K A).faces := by
        intro x s hs hsp hxA
        obtain ⟨r, hr, hxr, hrA⟩ := hA x hxA
        have hsr : s ⊆ r := fun v hv => by
          by_contra h; exact (hsp v hv).ne' (coord_eq_zero hr hxr h)
        exact ⟨hs, (convexHull_mono (Finset.coe_subset.2 hsr)).trans hrA⟩
      have hs' := mem hs hsp hx
      have ht' := mem ht htp hy
      have hchain := ((UnitChain.nil ((restrict K A).convexHull_subset_space hs' b1.mem)).cons
        hs' b1 b2).cons ht' b3 b4
      have h1 := (hg x hx y hy).1.trans (mul_le_mul_right (iInf₂_le _ hchain) _)
      have h2 : (0 : ℝ) + simplexDist s (coord K x) w + simplexDist t w (coord K y) ≤
          32 * Λ * eN (x - y) := by linarith
      have h3 := h1.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal h2) _)
      rw [← ENNReal.ofReal_mul hΛ0'.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
      calc _ ≤ _ := h3
        _ = _ := by ring
    · push Not at h
      calc eN (g x - g y) ≤ 2 := hd x hx y hy
        _ ≤ 2 * (8 * Λ * eN (x - y)) := by linarith
        _ = 16 * Λ * eN (x - y) * 1 := by ring
        _ ≤ 16 * Λ * eN (x - y) * (2 * Λ') := by gcongr; linarith
        _ = _ := by ring

/-- **Gluing along simplices.** A map that is `L`-Lipschitz on two unions of simplices, and whose
values are at distance at most `R`, is Lipschitz on the union. -/
theorem lip_union (hfin : K.faces.Finite) (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ)
    (hU : ∀ s ∈ K.faces, UnitComparable s Λ) {A A' : Set (Sp 3)} (hA : IsUnionOfFaces K A)
    (hA' : IsUnionOfFaces K A') {f : Sp 3 → Sp 3} {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hf : LipE L f A) (hf' : LipE L f A')
    (hd : ∀ x ∈ A ∪ A', ∀ y ∈ A ∪ A', eN (f x - f y) ≤ R) :
    LipE (32 * Λ ^ 2 * L + 8 * Λ * R) f (A ∪ A') := by
  have hAK : ∀ {A : Set (Sp 3)}, IsUnionOfFaces K A → A ⊆ K.space := fun hA x hx => by
    obtain ⟨s, hs, h1, -⟩ := hA x hx
    exact K.convexHull_subset_space hs h1
  have hΛ0 : 0 < Λ := by linarith
  -- a pair of points in two unions of simplices
  have key : ∀ {B B' : Set (Sp 3)}, IsUnionOfFaces K B → IsUnionOfFaces K B' → LipE L f B →
      LipE L f B' → ∀ x ∈ B, ∀ y ∈ B', x ∈ A ∪ A' → y ∈ A ∪ A' →
      eN (f x - f y) ≤ (32 * Λ ^ 2 * L + 8 * Λ * R) * eN (x - y) := by
    intro B B' hB hB' h1 h2 x hx y hy hx' hy'
    have hE := eN_nonneg (x - y)
    by_cases h : 8 * Λ * eN (x - y) < 1
    · obtain ⟨z, z1, z2, d1, d2⟩ := exists_mid hfin hconv hΛ hU (hAK hB hx) (hAK hB' hy) h
      have e1 := h1 x hx z (z1 B hB hx)
      have e2 := h2 z (z2 B' hB' hy) y hy
      calc eN (f x - f y) ≤ eN (f x - f z) + eN (f z - f y) := eN_sub_le _ _ _
        _ ≤ L * (16 * Λ ^ 2 * eN (x - y)) + L * (16 * Λ ^ 2 * eN (x - y)) := by
            gcongr
            · exact e1.trans (by gcongr)
            · exact e2.trans (by gcongr)
        _ = 32 * Λ ^ 2 * L * eN (x - y) := by ring
        _ ≤ _ := by gcongr; linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hΛ0.le) hR]
    · push Not at h
      calc eN (f x - f y) ≤ R := hd x hx' y hy'
        _ = R * 1 := (mul_one R).symm
        _ ≤ R * (8 * Λ * eN (x - y)) := by gcongr
        _ = 8 * Λ * R * eN (x - y) := by ring
        _ ≤ _ := by
            gcongr
            have : 0 ≤ 32 * Λ ^ 2 * L := by positivity
            linarith
  rintro x (hx | hx) y (hy | hy)
  · exact key hA hA hf hf x hx y hy (Or.inl hx) (Or.inl hy)
  · exact key hA hA' hf hf' x hx y hy (Or.inl hx) (Or.inr hy)
  · exact key hA' hA hf' hf x hx y hy (Or.inr hx) (Or.inl hy)
  · exact key hA' hA' hf' hf' x hx y hy (Or.inr hx) (Or.inr hy)

end Unit

end DetCofPos
