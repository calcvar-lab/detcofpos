import DetCofPos.Alexander.Separate
import DetCofPos.Alexander.LocalWall

/-!
# The regions of a section in a square

Planar part of Step 5 in Section 4 of [Alex]. Let `Ω` be a section of the ball, with boundary curves
`Γ`, and let `D` be a square. When the box over `D` is removed, the curves `Γ` become
`cut Ω Γ D`: the curves outside `D`, and the part of `Ω` in the boundary of `D`. The regions `Q i`
are the closures of the components of the interior of `Ω ∩ D`.

* `TwoArm.exists_sides`: near a point with two arms, the complement of the curves has two sides.
* `exists_comps`: an open set that is locally connected at the points of its closure has finitely
  many components, and their closures are disjoint.
* `IsSection Ω Γ D`: the assumptions. At a point of `Γ` in the boundary of `D`, one arm
  enters the interior of `D` and the other one leaves `D`.
* `IsSection.exists_split`: the relations `IsSplit` between `Γ` and `cut Ω Γ D`, in both directions.

The arcs `α_j`, `δ_j` of the note are not used: the regions are not assumed to be discs.
-/

open Set Metric Filter Topology

namespace DetCofPos.Alexander

/-! ### The two sides of a curve -/

section Sides

variable {X U : Set (Sp 2)} {p d d' : Sp 2}

/-- In a small ball, the set is equal to the union of its two arms. -/
theorem TwoArm.exists_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X U : Set E}
    {p d d' : E} (h : TwoArm X p d d') (hU : U ∈ 𝓝 p) : ∃ ε > 0, ball p ε ⊆ U ∧
      ∀ x ∈ ball p ε, x ∈ X ↔ ∃ r : ℝ, 0 ≤ r ∧ (x = p + r • d ∨ x = p + r • d') := by
  obtain ⟨ε₁, h1, h1'⟩ := Metric.mem_nhds_iff.1 (inter_mem hU h.near)
  have key : ∀ e : E, e ≠ 0 → (∀ᶠ r : ℝ in 𝓝[≥] 0, p + r • e ∈ X) →
      ∃ ε > 0, ∀ r : ℝ, 0 ≤ r → p + r • e ∈ ball p ε → p + r • e ∈ X := by
    intro e he hX
    obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 hX
    refine ⟨η * ‖e‖, mul_pos hη (norm_pos_iff.2 he), fun r hr hx => h2 ⟨?_, hr⟩⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul] at hx
    rw [mem_ball_zero_iff]
    exact lt_of_mul_lt_mul_right hx (norm_nonneg _)
  obtain ⟨ε₂, h2, h2'⟩ := key d h.ne h.arm
  obtain ⟨ε₃, h3, h3'⟩ := key d' h.ne' h.arm'
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min h1 (lt_min h2 h3),
    fun x hx => (h1' (ball_subset_ball (min_le_left _ _) hx)).1, fun x hx =>
      ⟨(h1' (ball_subset_ball (min_le_left _ _) hx)).2, ?_⟩⟩
  rintro ⟨r, hr, rfl | rfl⟩
  · exact h2' r hr (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)
  · exact h3' r hr (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)

/-- The determinant of two vectors of the plane. -/
def dt (u v : Sp 2) : ℝ := u 0 * v 1 - u 1 * v 0

theorem dt_convex (u p : Sp 2) : Convex ℝ {x | 0 < dt u (x - p)} := by
  intro x hx y hy a b ha hb hab
  change 0 < u 0 * (a * x 1 + b * y 1 - p 1) - u 1 * (a * x 0 + b * y 0 - p 0)
  have h1 : 0 < u 0 * (x 1 - p 1) - u 1 * (x 0 - p 0) := hx
  have h2 : 0 < u 0 * (y 1 - p 1) - u 1 * (y 0 - p 0) := hy
  have e : u 0 * (a * x 1 + b * y 1 - p 1) - u 1 * (a * x 0 + b * y 0 - p 0) =
      a * (u 0 * (x 1 - p 1) - u 1 * (x 0 - p 0)) +
        b * (u 0 * (y 1 - p 1) - u 1 * (y 0 - p 0)) := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  rw [e]
  rcases ha.lt_or_eq with h | h
  · have := mul_pos h h1; have := mul_nonneg hb h2.le; linarith
  · rw [← h] at hab ⊢; rw [(by linarith : b = 1)]; linarith

theorem dt_neg_left (u v : Sp 2) : dt (-u) v = -dt u v := by simp only [dt, Pi.neg_apply]; ring

theorem eq_smul_of_dt {u v : Sp 2} (hu : u ≠ 0) (h : dt u v = 0) : ∃ r : ℝ, v = r • u := by
  have h' : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.1 h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i; exacts [h0, h1])
    refine ⟨v 1 / u 1, ?_⟩
    ext i; fin_cases i
    · change v 0 = v 1 / u 1 * u 0
      rw [h0, zero_mul] at h'
      rw [h0, mul_zero]; exact (mul_eq_zero.1 h'.symm).resolve_left h1
    · change v 1 = v 1 / u 1 * u 1; field_simp
  · refine ⟨v 0 / u 0, ?_⟩
    ext i; fin_cases i
    · change v 0 = v 0 / u 0 * u 0; field_simp
    · change v 1 = v 0 / u 0 * u 1; field_simp; linarith

theorem dt_smul_self (u : Sp 2) (r : ℝ) : dt u (r • u) = 0 := by
  change u 0 * (r * u 1) - u 1 * (r * u 0) = 0; ring

/-- The two sides of a straight curve are convex. -/
theorem TwoArm.exists_sides_line {c : ℝ} (hc : 0 < c) (h : TwoArm X p d (-(c • d)))
    (hU : U ∈ 𝓝 p) : ∃ ε > 0, ball p ε ⊆ U ∧ ∃ A₁ A₂ : Set (Sp 2), Convex ℝ A₁ ∧ Convex ℝ A₂ ∧
      ball p ε \ X = A₁ ∪ A₂ := by
  obtain ⟨ε, hε, h1, h2⟩ := h.exists_ball hU
  refine ⟨ε, hε, h1, ball p ε ∩ {x | 0 < dt d (x - p)}, ball p ε ∩ {x | 0 < dt (-d) (x - p)},
    (convex_ball _ _).inter (dt_convex _ _), (convex_ball _ _).inter (dt_convex _ _), ?_⟩
  rw [← inter_union_distrib_left]
  ext x
  refine and_congr_right fun hx => ?_
  change ¬ x ∈ X ↔ 0 < dt d (x - p) ∨ 0 < dt (-d) (x - p)
  rw [h2 x hx, dt_neg_left, neg_pos]
  constructor
  · intro k
    by_contra k'
    push Not at k'
    obtain ⟨r, hr⟩ := eq_smul_of_dt h.ne (le_antisymm k'.1 k'.2)
    rcases le_total 0 r with h0 | h0
    · exact k ⟨r, h0, Or.inl (by rw [← hr]; abel)⟩
    · refine k ⟨-r / c, div_nonneg (neg_nonneg.2 h0) hc.le, Or.inr ?_⟩
      rw [smul_neg, smul_smul, div_mul_cancel₀ _ hc.ne', neg_smul, neg_neg, ← hr]; abel
  · rintro k ⟨r, -, rfl | rfl⟩
    · rw [add_sub_cancel_left, dt_smul_self] at k
      exact k.elim (lt_irrefl _) (lt_irrefl _)
    · rw [add_sub_cancel_left, smul_neg, smul_smul, ← neg_smul, dt_smul_self] at k
      exact k.elim (lt_irrefl _) (lt_irrefl _)

/-- **Near a point with two arms, the complement of the curves has two sides.** -/
theorem TwoArm.exists_sides (h : TwoArm X p d d') (hU : U ∈ 𝓝 p) : ∃ ε > 0, ball p ε ⊆ U ∧
    ∃ A₁ A₂ : Set (Sp 2), IsPreconnected A₁ ∧ IsPreconnected A₂ ∧ ball p ε \ X = A₁ ∪ A₂ := by
  by_cases hδ : dt d d' = 0
  · obtain ⟨r, hr⟩ := eq_smul_of_dt h.ne hδ
    have hr0 : r < 0 := by
      rcases lt_trichotomy r 0 with k | k | k
      · exact k
      · exact absurd (by rw [hr, k, zero_smul]) h.ne'
      · exact absurd hr (h.dir r k)
    have e : d' = -((-r) • d) := by rw [neg_smul, neg_neg, hr]
    rw [e] at h
    obtain ⟨ε, hε, h1, A₁, A₂, c₁, c₂, h2⟩ := h.exists_sides_line (neg_pos.2 hr0) hU
    exact ⟨ε, hε, h1, A₁, A₂, c₁.isPreconnected, c₂.isPreconnected, h2⟩
  obtain ⟨ε, hε, h1, h2⟩ := h.exists_ball hU
  set δ := dt d d' with hδd
  have hδ2 : 0 < δ * δ := mul_self_pos.2 hδ
  -- the two coordinates
  set A : Sp 2 → ℝ := fun x => dt (-(δ • d')) (x - p) with hA
  set B : Sp 2 → ℝ := fun x => dt (δ • d) (x - p) with hB
  have cramer : ∀ x, (δ * δ) • (x - p) = A x • d + B x • d' := by
    intro x
    ext i
    fin_cases i
    · change (d 0 * d' 1 - d 1 * d' 0) * (d 0 * d' 1 - d 1 * d' 0) * (x 0 - p 0) =
        (-((d 0 * d' 1 - d 1 * d' 0) * d' 0) * (x 1 - p 1) -
          -((d 0 * d' 1 - d 1 * d' 0) * d' 1) * (x 0 - p 0)) * d 0 +
        ((d 0 * d' 1 - d 1 * d' 0) * d 0 * (x 1 - p 1) -
          (d 0 * d' 1 - d 1 * d' 0) * d 1 * (x 0 - p 0)) * d' 0
      ring
    · change (d 0 * d' 1 - d 1 * d' 0) * (d 0 * d' 1 - d 1 * d' 0) * (x 1 - p 1) =
        (-((d 0 * d' 1 - d 1 * d' 0) * d' 0) * (x 1 - p 1) -
          -((d 0 * d' 1 - d 1 * d' 0) * d' 1) * (x 0 - p 0)) * d 1 +
        ((d 0 * d' 1 - d 1 * d' 0) * d 0 * (x 1 - p 1) -
          (d 0 * d' 1 - d 1 * d' 0) * d 1 * (x 0 - p 0)) * d' 1
      ring
  have vA : ∀ a b : ℝ, A (p + (a • d + b • d')) = a * (δ * δ) := fun a b => by
    rw [hA]
    change -(δ * d' 0) * (p 1 + (a * d 1 + b * d' 1) - p 1) -
      -(δ * d' 1) * (p 0 + (a * d 0 + b * d' 0) - p 0) = a * (δ * δ)
    rw [hδd]; unfold dt; ring
  have vB : ∀ a b : ℝ, B (p + (a • d + b • d')) = b * (δ * δ) := fun a b => by
    rw [hB]
    change (δ * d 0) * (p 1 + (a * d 1 + b * d' 1) - p 1) -
      (δ * d 1) * (p 0 + (a * d 0 + b * d' 0) - p 0) = b * (δ * δ)
    rw [hδd]; unfold dt; ring
  have back : ∀ {x : Sp 2} {t : ℝ} {e : Sp 2}, (δ * δ) • (x - p) = t • e →
      x = p + (t / (δ * δ)) • e := by
    intro x t e k
    rw [div_eq_inv_mul, mul_smul, ← k, smul_smul, inv_mul_cancel₀ hδ2.ne', one_smul]; abel
  have hX : ∀ x ∈ ball p ε, x ∈ X ↔ (B x = 0 ∧ 0 ≤ A x) ∨ (A x = 0 ∧ 0 ≤ B x) := by
    intro x hx
    rw [h2 x hx]
    constructor
    · rintro ⟨r, hr, rfl | rfl⟩
      · have e : p + r • d = p + (r • d + (0 : ℝ) • d') := by rw [zero_smul, add_zero]
        rw [e, vA, vB]; exact Or.inl ⟨zero_mul _, mul_nonneg hr hδ2.le⟩
      · have e : p + r • d' = p + ((0 : ℝ) • d + r • d') := by rw [zero_smul, zero_add]
        rw [e, vA, vB]; exact Or.inr ⟨zero_mul _, mul_nonneg hr hδ2.le⟩
    · rintro (⟨k, k'⟩ | ⟨k, k'⟩)
      · exact ⟨A x / (δ * δ), div_nonneg k' hδ2.le, Or.inl (back (by
          rw [cramer, k, zero_smul, add_zero]))⟩
      · exact ⟨B x / (δ * δ), div_nonneg k' hδ2.le, Or.inr (back (by
          rw [cramer, k, zero_smul, zero_add]))⟩
  have nA : {x | A x < 0} = {x | 0 < dt (δ • d') (x - p)} := by
    ext x; change dt (-(δ • d')) (x - p) < 0 ↔ _; rw [dt_neg_left, neg_lt_zero]; rfl
  have nB : {x | B x < 0} = {x | 0 < dt (-(δ • d)) (x - p)} := by
    ext x; change dt (δ • d) (x - p) < 0 ↔ 0 < dt (-(δ • d)) (x - p); rw [dt_neg_left, neg_pos]
  obtain ⟨η, hη, h3⟩ := exists_pos ((tendsto_ray p (-(d + d'))).eventually (ball_mem_nhds p hε))
  have e3 : p + η • -(d + d') = p + ((-η) • d + (-η) • d') := by module
  rw [e3] at h3
  have hη' : -η * (δ * δ) < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.2 hη) hδ2
  refine ⟨ε, hε, h1, ball p ε ∩ ({x | 0 < A x} ∩ {x | 0 < B x}),
    (ball p ε ∩ {x | A x < 0}) ∪ (ball p ε ∩ {x | B x < 0}),
    ((convex_ball _ _).inter ((dt_convex _ _).inter (dt_convex _ _))).isPreconnected,
    IsPreconnected.union _ ⟨h3, by rw [mem_ofPred_eq, vA]; exact hη'⟩
      ⟨h3, by rw [mem_ofPred_eq, vB]; exact hη'⟩
      ((convex_ball _ _).inter (nA ▸ dt_convex _ _)).isPreconnected
      ((convex_ball _ _).inter (nB ▸ dt_convex _ _)).isPreconnected, ?_⟩
  rw [← inter_union_distrib_left, ← inter_union_distrib_left]
  ext x
  refine and_congr_right fun hx => ?_
  change ¬ x ∈ X ↔ (0 < A x ∧ 0 < B x) ∨ (A x < 0 ∨ B x < 0)
  rw [hX x hx]
  constructor
  · intro k
    by_contra k'
    push Not at k'
    obtain ⟨k1, k2, k3⟩ := k'
    rcases k2.lt_or_eq with k4 | k4
    · exact k (Or.inl ⟨le_antisymm (k1 k4) k3, k2⟩)
    · exact k (Or.inr ⟨k4.symm, k3⟩)
  · rintro k (⟨k1, k2⟩ | ⟨k1, k2⟩) <;> rcases k with ⟨k3, k4⟩ | k3 | k3 <;> linarith

end Sides

/-! ### The components -/

/-- **The components of a locally connected region.** -/
theorem exists_comps {E : Type*} [TopologicalSpace E] [LocallyConnectedSpace E] {G D : Set E}
    (hG : IsOpen G) (hD : IsCompact D) (hGD : closure G ⊆ D)
    (loc : ∀ p ∈ D, ∃ N ∈ 𝓝 p, IsPreconnected (N ∩ G)) :
    ∃ (r : ℕ) (U : ℕ → Set E), (∀ i < r, IsOpen (U i) ∧ IsPreconnected (U i) ∧ (U i).Nonempty ∧
      U i ⊆ G) ∧ (∀ x ∈ G, ∃ i < r, x ∈ U i) ∧
      ∀ i < r, ∀ j < r, i ≠ j → Disjoint (closure (U i)) (closure (U j)) := by
  classical
  have ex : ∀ p, ∃ N, p ∈ D → N ∈ 𝓝 p ∧ IsPreconnected (N ∩ G) := fun p => by
    by_cases hp : p ∈ D
    · obtain ⟨N, h⟩ := loc p hp; exact ⟨N, fun _ => h⟩
    · exact ⟨∅, fun k => absurd k hp⟩
  choose N hN using ex
  have same : ∀ p ∈ D, ∀ x ∈ N p ∩ G, ∀ y ∈ N p ∩ G,
      connectedComponentIn G x = connectedComponentIn G y := fun p hp x hx y hy =>
    connectedComponentIn_eq ((hN p hp).2.subset_connectedComponentIn hx inter_subset_right hy)
  obtain ⟨t, hcov⟩ := hD.elim_nhds_subcover' (fun p _ => N p) fun p hp => (hN p hp).1
  let F : Set (Set E) := connectedComponentIn G '' G
  let φ : D → Set E := fun p => if h : (N p ∩ G).Nonempty then connectedComponentIn G h.some else ∅
  have hF : F.Finite := by
    refine (t.finite_toSet.image φ).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxD : x ∈ D := hGD (subset_closure hx)
    have hxc : x ∈ ⋃ x ∈ t, N x.1 := hcov hxD
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxc
    have hne : (N p ∩ G).Nonempty := ⟨x, hxp, hx⟩
    refine ⟨p, hp, ?_⟩
    change (if h : (N p ∩ G).Nonempty then connectedComponentIn G h.some else ∅) = _
    rw [dif_pos hne]
    exact same p p.2 _ hne.some_mem _ ⟨hxp, hx⟩
  let e := hF.toFinset.equivFin
  set r := hF.toFinset.card
  let U : ℕ → Set E := fun i => if h : i < r then (e.symm ⟨i, h⟩ : Set E) else ∅
  have hU : ∀ i (h : i < r), U i = (e.symm ⟨i, h⟩ : Set E) := fun i h => dif_pos h
  have mem : ∀ i < r, ∃ x ∈ G, U i = connectedComponentIn G x := fun i hi => by
    obtain ⟨x, hx, k⟩ := hF.mem_toFinset.1 (e.symm ⟨i, hi⟩).2
    exact ⟨x, hx, (hU i hi).trans k.symm⟩
  refine ⟨r, U, fun i hi => ?_, fun x hx => ?_, fun i hi j hj hij => ?_⟩
  · obtain ⟨x, hx, k⟩ := mem i hi
    rw [k]
    exact ⟨hG.connectedComponentIn, isPreconnected_connectedComponentIn,
      ⟨x, mem_connectedComponentIn hx⟩, connectedComponentIn_subset _ _⟩
  · let c : hF.toFinset := ⟨connectedComponentIn G x, hF.mem_toFinset.2 ⟨x, hx, rfl⟩⟩
    refine ⟨e c, (e c).2, ?_⟩
    rw [hU _ (e c).2, Fin.eta, Equiv.symm_apply_apply]
    exact mem_connectedComponentIn hx
  · rw [disjoint_left]
    intro p hp hp'
    obtain ⟨x, hx, k⟩ := mem i hi
    obtain ⟨y, hy, k'⟩ := mem j hj
    have si : U i ⊆ G := k ▸ connectedComponentIn_subset _ _
    have sj : U j ⊆ G := k' ▸ connectedComponentIn_subset _ _
    have hpD : p ∈ D := hGD (closure_mono si hp)
    obtain ⟨x', x1, x2⟩ := mem_closure_iff_nhds.1 hp _ (hN p hpD).1
    obtain ⟨y', y1, y2⟩ := mem_closure_iff_nhds.1 hp' _ (hN p hpD).1
    have h1 := same p hpD x' ⟨x1, si x2⟩ y' ⟨y1, sj y2⟩
    have h3 : x' ∈ connectedComponentIn G x := k ▸ x2
    have h4 : y' ∈ connectedComponentIn G y := k' ▸ y2
    have h2 : U i = U j :=
      k.trans ((connectedComponentIn_eq h3).trans (h1.trans ((connectedComponentIn_eq h4).symm.trans
        k'.symm)))
    rw [hU i hi, hU j hj] at h2
    exact hij (congrArg Fin.val (e.symm.injective (Subtype.ext h2)))

/-! ### The section -/

/-- `Ω` is a section with boundary curves `Γ`, in general position with respect to `D`. -/
structure IsSection (Ω Γ D : Set (Sp 2)) : Prop where
  closed : IsClosed Ω
  closed' : IsClosed Γ
  sub : Γ ⊆ Ω
  int : IsOpen (Ω \ Γ)
  near_in : Γ ⊆ closure (Ω \ Γ)
  near_out : Γ ⊆ closure Ωᶜ
  arms : ∀ p ∈ Γ, ∃ d d', TwoArm Γ p d d'
  compact : IsCompact D
  convex : Convex ℝ D
  fat : (interior D).Nonempty
  /-- At the boundary of `D`, one arm enters `D` and the other one leaves it. -/
  cross : ∀ p ∈ Γ, p ∈ frontier D → ∃ d d' : Sp 2, TwoArm Γ p d d' ∧
    (∀ᶠ r : ℝ in 𝓝[>] 0, p + r • d ∈ interior D) ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, p + r • d' ∉ D

/-- The curves after the removal of the box over `D`. -/
def cut (Ω Γ D : Set (Sp 2)) : Set (Sp 2) := (Γ \ D) ∪ (Ω ∩ frontier D)

namespace IsSection

variable {Ω Γ D : Set (Sp 2)} (h : IsSection Ω Γ D)
include h

theorem isClosed_cut : IsClosed (cut Ω Γ D) := by
  have e : cut Ω Γ D = (Γ \ interior D) ∪ (Ω ∩ frontier D) := by
    ext p
    constructor
    · rintro (k | k)
      · exact Or.inl ⟨k.1, fun k' => k.2 (interior_subset k')⟩
      · exact Or.inr k
    · rintro (k | k)
      · by_cases k' : p ∈ D
        · exact Or.inr ⟨h.sub k.1, h.compact.isClosed.frontier_eq ▸ ⟨k', k.2⟩⟩
        · exact Or.inl ⟨k.1, k'⟩
      · exact Or.inr k
  rw [e]
  exact (h.closed'.sdiff isOpen_interior).union (h.closed.inter isClosed_frontier)

/-- One of the two sides is in `Ω`. -/
theorem side_eq {p : Sp 2} (hp : p ∈ Γ) {W : Set (Sp 2)} (hW : W ∈ 𝓝 p) {A₁ A₂ : Set (Sp 2)}
    (c₁ : IsPreconnected A₁) (c₂ : IsPreconnected A₂) (e : W \ Γ = A₁ ∪ A₂) :
    W ∩ (Ω \ Γ) = A₁ ∨ W ∩ (Ω \ Γ) = A₂ := by
  have dich : ∀ A : Set (Sp 2), IsPreconnected A → A ⊆ W \ Γ →
      A ⊆ Ω \ Γ ∨ A ⊆ Ωᶜ := by
    intro A cA hA
    refine isPreconnected_iff_subset_of_disjoint.1 cA _ _ h.int h.closed.isOpen_compl
      (fun x hx => ?_) ?_
    · by_cases k : x ∈ Ω
      · exact Or.inl ⟨k, (hA hx).2⟩
      · exact Or.inr k
    · rw [← not_nonempty_iff_eq_empty]; rintro ⟨x, -, k1, k2⟩; exact k2 k1.1
  have s₁ : A₁ ⊆ W \ Γ := e ▸ subset_union_left
  have s₂ : A₂ ⊆ W \ Γ := e ▸ subset_union_right
  obtain ⟨x, hx, hxΩ⟩ := mem_closure_iff_nhds.1 (h.near_in hp) _ hW
  obtain ⟨y, hy, hyΩ⟩ := mem_closure_iff_nhds.1 (h.near_out hp) _ hW
  have mx : x ∈ A₁ ∪ A₂ := e ▸ ⟨hx, hxΩ.2⟩
  have my : y ∈ A₁ ∪ A₂ := e ▸ ⟨hy, fun k => hyΩ (h.sub k)⟩
  have fin : ∀ {A A' : Set (Sp 2)}, A ⊆ W \ Γ → W \ Γ = A ∪ A' → A ⊆ Ω \ Γ →
      A' ⊆ Ωᶜ → W ∩ (Ω \ Γ) = A := by
    intro A A' hA e' k k'
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ⟨(hA hz).1, k hz⟩
    exact (e' ▸ ⟨hz.1, hz.2.2⟩ : z ∈ A ∪ A').resolve_right fun k'' => k' k'' hz.2.1
  rcases dich A₁ c₁ s₁ with k₁ | k₁ <;> rcases dich A₂ c₂ s₂ with k₂ | k₂
  · exact absurd (my.elim (fun k => (k₁ k).1) fun k => (k₂ k).1) hyΩ
  · exact Or.inl (fin s₁ e k₁ k₂)
  · exact Or.inr (fin s₂ (e.trans (union_comm _ _)) k₂ k₁)
  · exact absurd hxΩ.1 (mx.elim (fun k => k₁ k) fun k => k₂ k)

theorem locally_connected (p : Sp 2) (hp : p ∈ D) :
    ∃ N ∈ 𝓝 p, IsPreconnected (N ∩ (interior D ∩ (Ω \ Γ))) := by
  by_cases hpΓ : p ∈ Γ
  swap
  · by_cases hpΩ : p ∈ Ω
    · obtain ⟨ε, hε, k⟩ := Metric.isOpen_iff.1 h.int p ⟨hpΩ, hpΓ⟩
      refine ⟨_, ball_mem_nhds p hε, ?_⟩
      have e : ball p ε ∩ (interior D ∩ (Ω \ Γ)) = ball p ε ∩ interior D := by
        ext x; exact ⟨fun k' => ⟨k'.1, k'.2.1⟩, fun k' => ⟨k'.1, k'.2, k k'.1⟩⟩
      rw [e]; exact ((convex_ball _ _).inter h.convex.interior).isPreconnected
    · refine ⟨Ωᶜ, h.closed.isOpen_compl.mem_nhds hpΩ, ?_⟩
      have e : Ωᶜ ∩ (interior D ∩ (Ω \ Γ)) = ∅ :=
        eq_empty_of_forall_notMem fun x k => k.1 k.2.2.1
      rw [e]; exact isPreconnected_empty
  by_cases hpD : p ∈ interior D
  · obtain ⟨d, d', a⟩ := h.arms p hpΓ
    obtain ⟨ε, hε, k, A₁, A₂, c₁, c₂, e⟩ := a.exists_sides (isOpen_interior.mem_nhds hpD)
    refine ⟨_, ball_mem_nhds p hε, ?_⟩
    have e' : ball p ε ∩ (interior D ∩ (Ω \ Γ)) = ball p ε ∩ (Ω \ Γ) := by
      ext x; exact ⟨fun k' => ⟨k'.1, k'.2.2⟩, fun k' => ⟨k'.1, k k'.1, k'.2⟩⟩
    rw [e']
    rcases h.side_eq hpΓ (ball_mem_nhds p hε) c₁ c₂ e with k' | k' <;> rw [k']
    exacts [c₁, c₂]
  · obtain ⟨d, d', a, ar, ar'⟩ := h.cross p hpΓ (h.compact.isClosed.frontier_eq ▸ ⟨hp, hpD⟩)
    obtain ⟨ε, hε, -, e⟩ := a.exists_ball univ_mem
    refine ⟨_, ball_mem_nhds p hε, ?_⟩
    have e' : ball p ε ∩ (interior D ∩ (Ω \ Γ)) = ball p ε ∩ interior D ∩ (Ω \ Γ) :=
      (inter_assoc _ _ _).symm
    rw [e']
    set W := ball p ε ∩ interior D with hW
    have oW : IsOpen W := isOpen_ball.inter isOpen_interior
    have cW : Convex ℝ W := (convex_ball _ _).inter h.convex.interior
    -- a point of the inner arm
    have hb : ∀ᶠ r : ℝ in 𝓝[>] 0, p + r • d ∈ ball p ε :=
      ((tendsto_ray p d).eventually (ball_mem_nhds p hε)).filter_mono
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
    obtain ⟨r₁, ⟨q1, q2⟩, hr₁⟩ := ((hb.and ar).and self_mem_nhdsWithin).exists
    have hr₁ : (0 : ℝ) < r₁ := hr₁
    have hq : p + r₁ • d ∈ Γ := (e _ q1).2 ⟨r₁, hr₁.le, Or.inl rfl⟩
    -- the two halves of `W`
    have halves : W \ Γ = (W ∩ {x | 0 < dt d (x - p)}) ∪ (W ∩ {x | 0 < dt (-d) (x - p)}) := by
      rw [← inter_union_distrib_left]
      ext x
      refine and_congr_right fun hx => ?_
      change ¬ x ∈ Γ ↔ 0 < dt d (x - p) ∨ 0 < dt (-d) (x - p)
      rw [e x hx.1, dt_neg_left, neg_pos]
      constructor
      · intro k
        by_contra k'
        push Not at k'
        obtain ⟨r, hr⟩ := eq_smul_of_dt a.ne (le_antisymm k'.1 k'.2)
        rcases le_or_gt 0 r with h0 | h0
        · exact k ⟨r, h0, Or.inl (by rw [← hr]; abel)⟩
        · refine hpD ?_
          have hs : 0 < r₁ - r := by linarith
          have ep : p = (r₁ / (r₁ - r)) • x + (-r / (r₁ - r)) • (p + r₁ • d) := by
            have ex : x = p + r • d := by rw [← hr]; abel
            rw [ex]
            ext i
            change p i = r₁ / (r₁ - r) * (p i + r * d i) + -r / (r₁ - r) * (p i + r₁ * d i)
            field_simp; ring
          rw [ep]
          exact h.convex.interior hx.2 q2 (by positivity) (div_nonneg (by linarith) hs.le)
            (by field_simp; ring)
      · rintro k ⟨r, hr, rfl | rfl⟩
        · rw [add_sub_cancel_left, dt_smul_self] at k
          exact k.elim (lt_irrefl _) (lt_irrefl _)
        · rcases hr.lt_or_eq with h0 | h0
          swap
          · rw [← h0, zero_smul, add_zero] at hx; exact hpD hx.2
          have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r := nhdsWithin_le_nhds (eventually_lt_nhds h0)
          obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ((ar'.and h2).and self_mem_nhdsWithin).exists
          have t3 : (0 : ℝ) < t := t3
          refine t1 ?_
          have et : p + t • d' = p + (t / r) • ((p + r • d') - p) := by
            rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ h0.ne']
          rw [et]
          exact h.convex.add_smul_sub_mem hp (interior_subset hx.2)
            ⟨by positivity, (div_le_one h0).2 t2.le⟩
    have c₁ : IsPreconnected (W ∩ {x | 0 < dt d (x - p)}) :=
      (cW.inter (dt_convex _ _)).isPreconnected
    have c₂ : IsPreconnected (W ∩ {x | 0 < dt (-d) (x - p)}) :=
      (cW.inter (dt_convex _ _)).isPreconnected
    rcases h.side_eq hq (oW.mem_nhds ⟨q1, q2⟩) c₁ c₂ halves with k' | k' <;> rw [k']
    exacts [c₁, c₂]

/-- A point of `Γ` in the boundary of `D` is a limit of points of `Γ` outside `D`. -/
theorem limit_out {p : Sp 2} (hp : p ∈ Γ) (hpD : p ∈ frontier D) : p ∈ closure (Γ \ D) := by
  obtain ⟨d, d', a, -, ar'⟩ := h.cross p hp hpD
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, p + r • d' ∈ Γ :=
    a.arm'.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  exact mem_closure_of_tendsto ((tendsto_ray p d').mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self)) (h1.and ar')

/-- **The regions of the section.** -/
theorem exists_split : ∃ (r : ℕ) (Q : ℕ → Set (Sp 2)), IsSplit (cut Ω Γ D) Γ r Q ∧
    IsSplit Γ (cut Ω Γ D) r Q ∧ (∀ i < r, Q i ⊆ Ω ∩ D) ∧
    ∀ p ∈ Ω ∩ D, (∃ i < r, p ∈ Q i) ∨ (p ∈ Γ ∧ p ∈ cut Ω Γ D) := by
  have hDc := h.compact.isClosed
  set G := interior D ∩ (Ω \ Γ) with hG
  have GD : closure G ⊆ D := closure_minimal (fun x hx => interior_subset hx.1) hDc
  have GΩ : closure G ⊆ Ω := closure_minimal (fun x hx => hx.2.1) h.closed
  obtain ⟨r, U, hU, cov, dis⟩ := exists_comps (isOpen_interior.inter h.int) h.compact GD
    h.locally_connected
  set Q : ℕ → Set (Sp 2) := fun i => closure (U i) with hQ
  have QD : ∀ i < r, Q i ⊆ D := fun i hi => (closure_mono (hU i hi).2.2.2).trans GD
  have QΩ : ∀ i < r, Q i ⊆ Ω := fun i hi => (closure_mono (hU i hi).2.2.2).trans GΩ
  have cQ : ∀ i, IsClosed (Q i) := fun i => isClosed_closure
  have covc : ∀ p ∈ closure G, ∃ i < r, p ∈ Q i := by
    have : closure G ⊆ ⋃ i ∈ Finset.range r, Q i := by
      refine closure_minimal (fun x hx => ?_) (isClosed_biUnion_finset fun i _ => cQ i)
      obtain ⟨i, hi, k⟩ := cov x hx
      exact mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, subset_closure k⟩
    intro p hp
    obtain ⟨i, hi, k⟩ := mem_iUnion₂.1 (this hp)
    exact ⟨i, Finset.mem_range.1 hi, k⟩
  have plate : ∀ i < r, IsPlate (Q i) := fun i hi => by
    obtain ⟨u1, u2, u3, u4⟩ := hU i hi
    have s : U i ⊆ interior (Q i) := interior_maximal subset_closure u1
    exact ⟨h.compact.of_isClosed_subset (cQ i) (QD i hi), u3.mono subset_closure, closure_mono s,
      u2.subset_closure s interior_subset⟩
  -- the interior of a region does not meet the curves
  have intΓ : ∀ i < r, ∀ p ∈ interior (Q i), p ∉ Γ := fun i hi p hp k => by
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 (h.near_out k) _ (isOpen_interior.mem_nhds hp)
    exact hx' (QΩ i hi (interior_subset hx))
  have intc : ∀ i < r, ∀ p ∈ interior (Q i), p ∉ cut Ω Γ D := fun i hi p hp k =>
    k.elim (fun k => k.2 (QD i hi (interior_subset hp)))
      fun k => k.2.2 (interior_mono (QD i hi) hp)
  have intd : ∀ i < r, Disjoint (interior (Q i)) (cut Ω Γ D ∪ Γ) := fun i hi =>
    disjoint_left.2 fun p hp k => k.elim (intc i hi p hp) (intΓ i hi p hp)
  -- the points that are not in a region
  have inΓ : ∀ p ∈ Γ, p ∈ interior D → p ∈ closure G := fun p hp hpD => by
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 (h.near_in hp) _
      (inter_mem hN (isOpen_interior.mem_nhds hpD))
    exact ⟨x, hx.1, hx.2, hx'⟩
  have inD : ∀ p ∈ Ω \ Γ, p ∈ D → p ∈ closure G := fun p hp hpD => by
    rw [mem_closure_iff_nhds]
    intro N hN
    have h1 : p ∈ closure (interior D) := by
      rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.fat]
      exact subset_closure hpD
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 h1 _ (inter_mem hN (h.int.mem_nhds hp))
    exact ⟨x, hx.1, hx', hx.2⟩
  have fr : ∀ {p}, p ∈ D → p ∉ interior D → p ∈ frontier D := fun a b => hDc.frontier_eq ▸ ⟨a, b⟩
  have off : ∀ p, (∀ i < r, p ∉ Q i) → (p ∈ cut Ω Γ D ↔ p ∈ Γ) := fun p hp => by
    have no : p ∉ closure G := fun k => by
      obtain ⟨i, hi, k⟩ := covc p k; exact hp i hi k
    constructor
    · rintro (k | k)
      · exact k.1
      · by_contra k'; exact no (inD p ⟨k.1, k'⟩ (hDc.frontier_subset k.2))
    · intro k
      by_cases hpD : p ∈ D
      · exact Or.inr ⟨h.sub k, fr hpD fun k' => no (inΓ p k k')⟩
      · exact Or.inl ⟨k, hpD⟩
  have disj : ∀ i < r, ∀ j < r, i ≠ j → Disjoint (Q i) (Q j) := dis
  -- near a region, there is no other region
  have near : ∀ i < r, ∀ p ∈ Q i, {x | ∀ j < r, j ≠ i → x ∉ Q j} ∈ 𝓝 p := fun i hi p hp => by
    have e : {x | ∀ j < r, j ≠ i → x ∉ Q j} = ⋂ j ∈ (Finset.range r).erase i, (Q j)ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_erase, Finset.mem_range, mem_compl_iff]
      exact ⟨fun k j hj => k j hj.2 hj.1, fun k j hj hne => k j ⟨hne, hj⟩⟩
    rw [e]
    refine (isOpen_biInter_finset fun j _ => (cQ j).isOpen_compl).mem_nhds ?_
    refine mem_iInter₂.2 fun j hj => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hj
    exact disjoint_right.1 (disj j (Finset.mem_range.1 h2) i hi h1) hp
  have lim : ∀ i < r, ∀ p ∈ Q i, ∀ {A Z : Set (Sp 2)}, IsClosed Z →
      (∀ x ∈ A, (∀ j < r, j ≠ i → x ∉ Q j) → x ∈ Z) → p ∈ closure A → p ∈ Z := by
    intro i hi p hp A Z hZ hA hpA
    rw [← hZ.closure_eq, mem_closure_iff_nhds]
    intro N hN
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 hpA _ (inter_mem hN (near i hi p hp))
    exact ⟨x, hx.1, hA x hx' hx.2⟩
  -- the points of the frontier of a region
  have frQ : ∀ i < r, ∀ x ∈ frontier (Q i), (∀ j < r, j ≠ i → x ∉ Q j) → x ∉ G := by
    intro i hi x hx hn hxG
    obtain ⟨j, hj, k⟩ := cov x hxG
    by_cases e : j = i
    · subst e
      exact hx.2 (interior_maximal subset_closure (hU j hj).1 k)
    · exact hn j hj e (subset_closure k)
  have none : ∀ i < r, ∀ x, x ∉ interior (Q i) → x ∉ frontier (Q i) →
      (∀ j < r, j ≠ i → x ∉ Q j) → ∀ j < r, x ∉ Q j := by
    intro i hi x h1 h2 hn j hj k
    by_cases e : j = i
    · subst e; exact h2 ((cQ j).frontier_eq ▸ ⟨k, h1⟩)
    · exact hn j hj e k
  have outQ : ∀ i < r, Γ \ D ⊆ (frontier (Q i))ᶜ := fun i hi x hx k =>
    hx.2 (QD i hi ((cQ i).frontier_subset k))
  refine ⟨r, Q, ⟨h.isClosed_cut, h.closed', plate, disj, intd, off, fun i hi p hp => ⟨?_, ?_⟩⟩,
    ⟨h.closed', h.isClosed_cut, plate, disj, fun i hi => by rw [union_comm]; exact intd i hi,
      fun p hp => (off p hp).symm, fun i hi p hp => ⟨?_, ?_⟩⟩,
    fun i hi x hx => ⟨QΩ i hi hx, QD i hi hx⟩, fun p hp => ?_⟩
  · intro k
    by_cases hpD : p ∈ interior D
    · refine subset_closure (Or.inr ⟨(cQ i).frontier_eq ▸ ⟨hp, fun k' => intΓ i hi p k' k⟩, ?_⟩)
      rintro (k' | k')
      exacts [k'.2 (interior_subset hpD), k'.2.2 hpD]
    · exact closure_mono (fun x hx => Or.inl ⟨Or.inl hx, outQ i hi hx⟩)
        (h.limit_out k (fr (QD i hi hp) hpD))
  · refine lim i hi p hp h.closed' ?_
    rintro x (⟨k1, k2⟩ | ⟨k1, k2⟩) hn
    · exact (off x (none i hi x (fun k => intc i hi x k k1) k2 hn)).1 k1
    · have hxQ := (cQ i).frontier_subset k1
      by_contra k
      refine frQ i hi x k1 hn ⟨?_, QΩ i hi hxQ, k⟩
      by_contra k'
      exact k2 (Or.inr ⟨QΩ i hi hxQ, fr (QD i hi hxQ) k'⟩)
  · rintro (k | k)
    · exact absurd (QD i hi hp) k.2
    · by_cases k' : p ∈ Γ
      · exact closure_mono (fun x hx => Or.inl ⟨hx.1, outQ i hi hx⟩) (h.limit_out k' k.2)
      · exact subset_closure (Or.inr ⟨(cQ i).frontier_eq ▸ ⟨hp, fun k'' =>
          intc i hi p k'' (Or.inr k)⟩, k'⟩)
  · refine lim i hi p hp h.isClosed_cut ?_
    rintro x (⟨k1, k2⟩ | ⟨k1, k2⟩) hn
    · exact (off x (none i hi x (fun k => intΓ i hi x k k1) k2 hn)).2 k1
    · have hxQ := (cQ i).frontier_subset k1
      exact Or.inr ⟨QΩ i hi hxQ, fr (QD i hi hxQ) fun k => frQ i hi x k1 hn ⟨k, QΩ i hi hxQ, k2⟩⟩
  · by_cases k : p ∈ Γ
    · by_cases k' : p ∈ interior D
      · exact Or.inl (covc p (inΓ p k k'))
      · exact Or.inr ⟨k, Or.inr ⟨hp.1, fr hp.2 k'⟩⟩
    · exact Or.inl (covc p (inD p ⟨hp.1, k⟩ hp.2))

end IsSection

end DetCofPos.Alexander
