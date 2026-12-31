import DetCofPos.Analysis.Domain
import DetCofPos.Constructible

/-!
# Local properties of a disc

A disc is homeomorphic to the unit square `sq`. This file gives two properties of the points of a
disc `X`, in the form used for triangulated discs.

* `SqChart.not_separated`: a point does not separate its small neighbourhoods in `X`.
* `SqChart.mem_nhds_image`: if `φ` is an injective continuous map of an open subset `U` of the
  plane into `X`, then `φ(U)` is a neighbourhood in `X` of each of its points, and these points
  correspond to interior points of the square. This is invariance of domain.

No cited result is used.
-/

open Set Filter Topology Metric

namespace DetCofPos

/-- The unit square. -/
def sq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The square is a disc. -/
theorem exists_square : Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ))) := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hQ
  set s := L ⁻¹' Q with hs
  have hconv : Convex ℝ s := ((convex_Icc 0 1).prod (convex_Icc 0 1)).linear_preimage
    L.toLinearEquiv.toLinearMap
  have hclosed : IsClosed s := (isClosed_Icc.prod isClosed_Icc).preimage L.continuous
  have hint : (interior s).Nonempty := by
    refine ⟨L.symm (1 / 2, 1 / 2), ?_⟩
    have h : L ⁻¹' interior Q = interior (L ⁻¹' Q) := L.toHomeomorph.preimage_interior Q
    rw [hs, ← h]
    change L (L.symm (1 / 2, 1 / 2)) ∈ interior Q
    rw [L.apply_symm_apply, hQ, interior_prod_eq, interior_Icc]
    constructor <;> constructor <;> norm_num
  have hbdd : Bornology.IsBounded s :=
    L.antilipschitz.isBounded_preimage (isBounded_Icc 0 1 |>.prod (isBounded_Icc 0 1))
  obtain ⟨h, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint
    hbdd
  rw [hclosed.closure_eq] at h2
  have h3 : L.toHomeomorph '' s = Q := image_preimage_eq _ L.surjective
  exact ⟨(Homeomorph.setCongr h2.symm).trans ((h.image s).symm.trans
    ((L.toHomeomorph.image s).trans (Homeomorph.setCongr h3)))⟩

/-- A point does not disconnect a convex subset of the plane that has interior points. -/
theorem isPreconnected_diff_singleton {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) (z : ℝ × ℝ) : IsPreconnected (C \ {z}) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  by_cases hz : z ∈ segment ℝ x y
  swap
  · exact ⟨segment ℝ x y, fun p hp => ⟨hC.segment_subset hx.1 hy.1 hp, fun h => hz (h ▸ hp)⟩,
      left_mem_segment ℝ x y, right_mem_segment ℝ x y, (convex_segment x y).isPreconnected⟩
  have hxy : x ≠ y := by
    rintro rfl
    rw [segment_same] at hz
    exact hx.2 (mem_singleton_iff.1 hz).symm
  -- the equation of the line through `x` and `y`
  set ℓ : ℝ × ℝ → ℝ := fun q => (y.1 - x.1) * (q.2 - x.2) - (y.2 - x.2) * (q.1 - x.1) with hℓ
  have hcombo : ∀ (a b : ℝ) (p q : ℝ × ℝ), a + b = 1 →
      ℓ (a • p + b • q) = a * ℓ p + b * ℓ q := by
    intro a b p q hab
    obtain rfl : a = 1 - b := by linarith
    simp only [hℓ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hx0 : ℓ x = 0 := by simp [hℓ]
  have hy0 : ℓ y = 0 := by simp only [hℓ]; ring
  have hz0 : ℓ z = 0 := by
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz
    rw [hcombo a b x y hab, hx0, hy0]; ring
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ C, ℓ w ≠ 0 := by
    obtain ⟨p, hp⟩ := hne
    by_contra! h0
    have hcont : Tendsto (fun ε : ℝ => p + ε • ((-(y.2 - x.2), y.1 - x.1) : ℝ × ℝ)) (𝓝 0)
        (𝓝 p) := by
      have h : Continuous fun ε : ℝ => p + ε • ((-(y.2 - x.2), y.1 - x.1) : ℝ × ℝ) := by fun_prop
      have h' := h.tendsto 0
      rwa [zero_smul, add_zero] at h'
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
      (hcont.eventually (mem_interior_iff_mem_nhds.1 hp))
    have h3 := h0 _ (h2 (show dist (δ / 2) 0 < δ by
      rw [Real.dist_0_eq_abs, abs_of_pos (by positivity)]; linarith))
    have h4 := h0 p (interior_subset hp)
    have h5 : ℓ (p + (δ / 2) • ((-(y.2 - x.2), y.1 - x.1) : ℝ × ℝ)) =
        ℓ p + δ / 2 * ((y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2) := by
      simp only [hℓ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h5, h4, zero_add] at h3
    have h6 : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 = 0 :=
      (mul_eq_zero.1 h3).resolve_left (by positivity)
    have h7 : (y.1 - x.1) ^ 2 = 0 := by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)]
    have h8 : (y.2 - x.2) ^ 2 = 0 := by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)]
    exact hxy (Prod.ext (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h7])
      (by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h8]))
  have hseg : ∀ p ∈ C \ {z}, ℓ p = 0 → segment ℝ p w ⊆ C \ {z} := by
    intro p hp hp0 q hq
    refine ⟨hC.segment_subset hp.1 hw hq, fun h => hp.2 ?_⟩
    rw [mem_singleton_iff] at h ⊢
    obtain ⟨a, b, ha, hb, hab, hq'⟩ := hq
    have h1 : b * ℓ w = 0 := by
      have h2 := hcombo a b p w hab
      rw [hq', h, hz0, hp0, mul_zero, zero_add] at h2
      exact h2.symm
    obtain rfl : b = 0 := (mul_eq_zero.1 h1).resolve_right hw0
    obtain rfl : a = 1 := by linarith
    rw [← h, ← hq', one_smul, zero_smul, add_zero]
  exact ⟨segment ℝ x w ∪ segment ℝ y w, union_subset (hseg x hx hx0) (hseg y hy hy0),
    Or.inl (left_mem_segment ℝ x w), Or.inr (left_mem_segment ℝ y w),
    (convex_segment x w).isPreconnected.union w (right_mem_segment ℝ x w)
      (right_mem_segment ℝ y w) (convex_segment y w).isPreconnected⟩

theorem convex_sq : Convex ℝ sq := (convex_Icc 0 1).prod (convex_Icc 0 1)

theorem isCompact_sq : IsCompact sq := isCompact_Icc.prod isCompact_Icc

theorem interior_sq : interior sq = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [sq, interior_prod_eq, interior_Icc]

theorem interior_sq_inter {z : ℝ × ℝ} (hz : z ∈ sq) {r : ℝ} (hr : 0 < r) :
    (interior (sq ∩ ball z r)).Nonempty := by
  rw [interior_inter, isOpen_ball.interior_eq]
  have h : z ∈ closure (interior sq) := by
    rw [interior_sq, closure_prod_eq, closure_Ioo zero_ne_one]; exact hz
  obtain ⟨y, hy, hyz⟩ := Metric.mem_closure_iff.1 h r hr
  exact ⟨y, hy, by rw [mem_ball']; exact hyz⟩

theorem isPreconnected_sq_diff {z : ℝ × ℝ} (hz : z ∈ sq) {r : ℝ} (hr : 0 < r) :
    IsPreconnected ((sq ∩ ball z r) \ {z}) :=
  isPreconnected_diff_singleton (convex_sq.inter (convex_ball z r)) (interior_sq_inter hz hr) z

theorem nonempty_sq_diff {z : ℝ × ℝ} (hz : z ∈ sq) {r : ℝ} (hr : 0 < r) :
    ((sq ∩ ball z r) \ {z}).Nonempty := by
  obtain ⟨p, hp⟩ := interior_sq_inter hz hr
  by_cases h : p = z
  · have : (𝓝[≠] p).NeBot := Module.punctured_nhds_neBot ℝ (ℝ × ℝ) p
    obtain ⟨q, hq1, hq2⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.1 hp)) (self_mem_nhdsWithin : {p}ᶜ ∈ 𝓝[≠] p))
    exact ⟨q, hq1, fun h1 => hq2 (h.symm ▸ h1)⟩
  · exact ⟨p, interior_subset hp, h⟩

/-- A homeomorphism of `X` with the unit square, given by two maps inverse to each other. -/
structure SqChart {E : Type*} [TopologicalSpace E] (X : Set E) where
  h : E → ℝ × ℝ
  g : ℝ × ℝ → E
  h_cont : ContinuousOn h X
  g_cont : ContinuousOn g sq
  h_maps : MapsTo h X sq
  g_maps : MapsTo g sq X
  gh : ∀ x ∈ X, g (h x) = x
  hg : ∀ z ∈ sq, h (g z) = z

theorem IsDisc.nonempty_sqChart {E : Type*} [TopologicalSpace E] {X : Set E} (hX : IsDisc X) :
    Nonempty (SqChart X) := by
  classical
  obtain ⟨e⟩ := hX
  obtain ⟨q⟩ := exists_square
  let f : X ≃ₜ sq := e.symm.trans q
  let p₀ : E := (e ⟨0, by simp⟩ : X)
  refine ⟨⟨fun x => if hx : x ∈ X then (f ⟨x, hx⟩ : ℝ × ℝ) else 0,
    fun z => if hz : z ∈ sq then (f.symm ⟨z, hz⟩ : E) else p₀, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h : X.domRestrict (fun x => if hx : x ∈ X then (f ⟨x, hx⟩ : ℝ × ℝ) else 0) =
        fun x => (f x : ℝ × ℝ) := by funext x; simp
    rw [h]; exact continuous_subtype_val.comp f.continuous
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have h : sq.domRestrict (fun z => if hz : z ∈ sq then (f.symm ⟨z, hz⟩ : E) else p₀) =
        fun z => (f.symm z : E) := by funext z; simp
    rw [h]; exact continuous_subtype_val.comp f.symm.continuous
  · intro x hx; simp only [dif_pos hx]; exact (f ⟨x, hx⟩).2
  · intro z hz; simp only [dif_pos hz]; exact (f.symm ⟨z, hz⟩).2
  · intro x hx; simp only [dif_pos hx, Subtype.coe_eta, Homeomorph.symm_apply_apply,
      Subtype.coe_prop, dite_true]
  · intro z hz; simp only [dif_pos hz, Subtype.coe_eta, Homeomorph.apply_symm_apply,
      Subtype.coe_prop, dite_true]

namespace SqChart

variable {E : Type*} [TopologicalSpace E] {X : Set E} (C : SqChart X) {x : E}

include C

theorem isPreconnected : IsPreconnected X := by
  have h : X = C.g '' sq := by
    ext y
    exact ⟨fun hy => ⟨C.h y, C.h_maps hy, C.gh y hy⟩, by rintro ⟨z, hz, rfl⟩; exact C.g_maps hz⟩
  rw [h]
  exact convex_sq.isPreconnected.image _ C.g_cont

theorem tendsto_g (hx : x ∈ X) : Tendsto C.g (𝓝[sq] (C.h x)) (𝓝[X] x) := by
  have h1 := C.g_cont (C.h x) (C.h_maps hx)
  rw [ContinuousWithinAt, C.gh x hx] at h1
  exact tendsto_nhdsWithin_iff.2 ⟨h1, eventually_mem_nhdsWithin.mono fun z hz => C.g_maps hz⟩

/-- A neighbourhood of a point of a disc contains a connected punctured neighbourhood. -/
theorem exists_punctured (hx : x ∈ X) {N : Set E} (hN : N ∈ 𝓝[X] x) :
    ∃ T ⊆ (N ∩ X) \ {x}, IsPreconnected T ∧ T.Nonempty ∧ T ∈ 𝓝[X \ {x}] x := by
  obtain ⟨r, hr, h1⟩ := Metric.mem_nhdsWithin_iff.1 (C.tendsto_g hx hN)
  have hz := C.h_maps hx
  refine ⟨C.g '' ((sq ∩ ball (C.h x) r) \ {C.h x}), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, ⟨⟨h2, h3⟩, h4⟩, rfl⟩
    refine ⟨⟨h1 ⟨h3, h2⟩, C.g_maps h2⟩, fun h5 => h4 ?_⟩
    rw [mem_singleton_iff] at h5 ⊢
    rw [← C.hg z h2, h5]
  · exact (isPreconnected_sq_diff hz hr).image _ (C.g_cont.mono fun z hz => hz.1.1)
  · exact (nonempty_sq_diff hz hr).image _
  · have h2 : C.h ⁻¹' ball (C.h x) r ∈ 𝓝[X \ {x}] x :=
      nhdsWithin_mono x sdiff_subset ((C.h_cont x hx) (ball_mem_nhds _ hr))
    filter_upwards [h2, self_mem_nhdsWithin] with y hy hyX
    refine ⟨C.h y, ⟨⟨C.h_maps hyX.1, hy⟩, fun h3 => hyX.2 ?_⟩, C.gh y hyX.1⟩
    rw [mem_singleton_iff] at h3 ⊢
    rw [← C.gh y hyX.1, h3, C.gh x hx]

theorem neBot (hx : x ∈ X) : (𝓝[X \ {x}] x).NeBot := by
  rw [Filter.neBot_iff]
  intro h
  obtain ⟨u, hu, h1⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (Filter.empty_mem_iff_bot.2 h)
  obtain ⟨T, hT, -, ⟨y, hy⟩, -⟩ := C.exists_punctured hx (mem_nhdsWithin_of_mem_nhds hu)
  exact h1 ⟨(hT hy).1.1, (hT hy).1.2, (hT hy).2⟩

/-- **A point of a disc does not separate its neighbourhoods.** -/
theorem not_separated (hx : x ∈ X) {a₁ a₂ : E → ℝ} (h1 : ContinuousOn a₁ X)
    (h2 : ContinuousOn a₂ X) {N : Set E} (hN : N ∈ 𝓝[X] x)
    (hcov : ∀ y ∈ N, y ∈ X → y ≠ x → 0 < a₁ y ∨ 0 < a₂ y)
    (hdisj : ∀ y ∈ N, y ∈ X → 0 < a₁ y → 0 < a₂ y → False)
    (hf1 : ∃ᶠ y in 𝓝[X \ {x}] x, 0 < a₁ y) (hf2 : ∃ᶠ y in 𝓝[X \ {x}] x, 0 < a₂ y) : False := by
  obtain ⟨T, hT, hTc, -, hTn⟩ := C.exists_punctured hx hN
  obtain ⟨u₁, hu₁, e1⟩ := continuousOn_iff'.1 h1 (Ioi 0) isOpen_Ioi
  obtain ⟨u₂, hu₂, e2⟩ := continuousOn_iff'.1 h2 (Ioi 0) isOpen_Ioi
  have m1 : ∀ y ∈ X, y ∈ u₁ ↔ 0 < a₁ y := fun y hy =>
    ⟨fun h => (e1.symm.subset ⟨h, hy⟩).1, fun h => (e1.subset ⟨h, hy⟩).1⟩
  have m2 : ∀ y ∈ X, y ∈ u₂ ↔ 0 < a₂ y := fun y hy =>
    ⟨fun h => (e2.symm.subset ⟨h, hy⟩).1, fun h => (e2.subset ⟨h, hy⟩).1⟩
  obtain ⟨y₁, p1, q1⟩ := (hf1.and_eventually hTn).exists
  obtain ⟨y₂, p2, q2⟩ := (hf2.and_eventually hTn).exists
  obtain ⟨y, hy, hy1, hy2⟩ := hTc u₁ u₂ hu₁ hu₂
    (fun y hy => (hcov y (hT hy).1.1 (hT hy).1.2 (hT hy).2).imp (m1 y (hT hy).1.2).2
      (m2 y (hT hy).1.2).2)
    ⟨y₁, q1, (m1 y₁ (hT q1).1.2).2 p1⟩ ⟨y₂, q2, (m2 y₂ (hT q2).1.2).2 p2⟩
  exact hdisj y (hT hy).1.1 (hT hy).1.2 ((m1 y (hT hy).1.2).1 hy1) ((m2 y (hT hy).1.2).1 hy2)

/-- **Invariance of domain in a disc.** -/
theorem mem_nhds_image {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → E} (hφ : ContinuousOn φ U)
    (hi : InjOn φ U) (hX : MapsTo φ U X) {u : ℝ × ℝ} (hu : u ∈ U) :
    φ '' U ∈ 𝓝[X] (φ u) ∧ C.h (φ u) ∈ interior sq := by
  have hinj : InjOn C.h X := fun y hy y' hy' h => by rw [← C.gh y hy, h, C.gh y' hy']
  have h1 : IsOpen ((fun p => C.h (φ p)) '' U) :=
    isOpen_image_two hU (C.h_cont.comp hφ hX) fun p hp p' hp' h =>
      hi hp hp' (hinj (hX hp) (hX hp') h)
  have h2 : C.h (φ u) ∈ (fun p => C.h (φ p)) '' U := ⟨u, hu, rfl⟩
  constructor
  · have h3 : C.h ⁻¹' ((fun p => C.h (φ p)) '' U) ∈ 𝓝[X] (φ u) :=
      (C.h_cont (φ u) (hX hu)) (h1.mem_nhds h2)
    filter_upwards [h3, self_mem_nhdsWithin] with y hy hyX
    obtain ⟨p, hp, hpy⟩ := hy
    exact ⟨p, hp, hinj (hX hp) hyX hpy⟩
  · refine interior_maximal ?_ h1 h2
    rintro _ ⟨p, hp, rfl⟩
    exact C.h_maps (hX hp)

end SqChart

end DetCofPos
