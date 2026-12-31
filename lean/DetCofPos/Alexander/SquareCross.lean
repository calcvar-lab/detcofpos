import DetCofPos.Alexander.Floor

/-!
# The curve crosses the boundary of the square

Two facts for the assumption `cross` of `IsSection`.

* `cross_of_closure`: it is enough that the point is a limit of points of the curve inside `D`, and
  of points of the curve outside `D`. This condition is preserved by homeomorphisms.
* `IsTrans P q r z`: general position of the complex `P` with respect to the square with centre `q`
  and half-side `r`, at the height `z`. The simplices with at most two vertices do not meet the
  boundary of the square, and the complex does not meet the corners.
* `IsTrans.limits`: this gives the two limits.

`IsTrans` is an assumption on the initial sphere. The choice of the square is not made here.
-/

open Set Metric Filter Topology Geometry

namespace DetCofPos.Alexander

theorem cross_of_closure {Γ D : Set (Sp 2)} {p d d' : Sp 2} (hD : Convex ℝ D) (hp : p ∈ D)
    (h : TwoArm Γ p d d') (h1 : p ∈ closure (Γ ∩ interior D)) (h2 : p ∈ closure (Γ \ D)) :
    ∃ d d' : Sp 2, TwoArm Γ p d d' ∧
      (∀ᶠ r : ℝ in 𝓝[>] 0, p + r • d ∈ interior D) ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, p + r • d' ∉ D := by
  obtain ⟨ε, hε, -, hb⟩ := h.exists_ball univ_mem
  -- a point in the interior gives an arm in the interior
  have inn : ∀ (e : Sp 2) (r : ℝ), 0 ≤ r → p + r • e ∈ interior D → p ∉ interior D →
      ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • e ∈ interior D := by
    intro e r hr hi hpi
    have hr0 : 0 < r := lt_of_le_of_ne hr fun k => hpi (by rwa [← k, zero_smul, add_zero] at hi)
    filter_upwards [Ioo_mem_nhdsGT hr0] with t ht
    have e1 : p + t • e = p + (t / r) • ((p + r • e) - p) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hr0.ne']
    rw [e1]
    exact hD.add_smul_sub_mem_interior hp hi ⟨div_pos ht.1 hr0, (div_le_one hr0).2 ht.2.le⟩
  have hpi : p ∉ interior D := fun k => by
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 h2 _ (isOpen_interior.mem_nhds k)
    exact hx'.2 (interior_subset hx)
  -- if an arm is not outside, it is in `D` near `p`
  have out : ∀ e : Sp 2, (¬ ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • e ∉ D) →
      ∃ η > 0, ∀ r : ℝ, 0 ≤ r → r < η → p + r • e ∈ D := by
    intro e he
    obtain ⟨t, k, ht⟩ := ((not_eventually.1 he).and_eventually self_mem_nhdsWithin).exists
    have ht : (0 : ℝ) < t := ht
    refine ⟨t, ht, fun r r0 r1 => ?_⟩
    have e1 : p + r • e = p + (r / t) • ((p + t • e) - p) := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne']
    rw [e1]
    exact hD.add_smul_sub_mem hp (not_not.1 k) ⟨by positivity, (div_le_one ht).2 r1.le⟩
  -- one of the arms is outside
  have ex : (∀ᶠ t : ℝ in 𝓝[>] 0, p + t • d ∉ D) ∨ ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • d' ∉ D := by
    by_contra k
    rw [not_or] at k
    obtain ⟨η, hη, k1⟩ := out d k.1
    obtain ⟨η', hη', k2⟩ := out d' k.2
    have pos : 0 < min ε (min (η * ‖d‖) (η' * ‖d'‖)) :=
      lt_min hε (lt_min (mul_pos hη (norm_pos_iff.2 h.ne)) (mul_pos hη' (norm_pos_iff.2 h.ne')))
    obtain ⟨x, hx, hxΓ, hxD⟩ := mem_closure_iff_nhds.1 h2 _ (ball_mem_nhds p pos)
    have small : ∀ (e : Sp 2) (r θ : ℝ), 0 ≤ r → p + r • e ∈ ball p (θ * ‖e‖) → r < θ := by
      intro e r θ hr k
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr] at k
      exact lt_of_mul_lt_mul_right k (norm_nonneg _)
    obtain ⟨r, hr, rfl | rfl⟩ := (hb x (ball_subset_ball (min_le_left _ _) hx)).1 hxΓ
    · exact hxD (k1 r hr (small d r η hr
        (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx)))
    · exact hxD (k2 r hr (small d' r η' hr
        (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx)))
  obtain ⟨x, hx, hxΓ, hxD⟩ := mem_closure_iff_nhds.1 h1 _ (ball_mem_nhds p hε)
  obtain ⟨r, hr, k⟩ := (hb x hx).1 hxΓ
  have clash : ∀ e : Sp 2, (∀ᶠ t : ℝ in 𝓝[>] 0, p + t • e ∈ interior D) →
      (∀ᶠ t : ℝ in 𝓝[>] 0, p + t • e ∉ D) → False := fun e a b => by
    obtain ⟨t, t1, t2⟩ := (a.and b).exists
    exact t2 (interior_subset t1)
  rcases k with rfl | rfl
  · have a := inn d r hr hxD hpi
    exact ⟨d, d', h, a, ex.resolve_left fun k => clash d a k⟩
  · have a := inn d' r hr hxD hpi
    exact ⟨d', d, h.symm, a, ex.resolve_right fun k => clash d' a k⟩

/-! ### General position -/

section Move

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : Finset E} {w γ : E → ℝ} {y : E}

theorem weight_add (h : IsWeight t w y) (h0 : ∑ v ∈ t, γ v = 0) (hz : ∀ v ∉ t, γ v = 0) {r : ℝ}
    (hr : ∀ v ∈ t, 0 ≤ w v + r * γ v) :
    IsWeight t (fun v => w v + r * γ v) (y + r • ∑ v ∈ t, γ v • v) := by
  refine ⟨fun v => ?_, fun v hv => ?_, ?_, ?_⟩
  · by_cases hv : v ∈ t
    · exact hr v hv
    · rw [h.zero v hv, hz v hv, mul_zero, add_zero]
  · rw [h.zero v hv, hz v hv, mul_zero, add_zero]
  · rw [Finset.sum_add_distrib, h.sum, ← Finset.mul_sum, h0, mul_zero, add_zero]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, h.bary, ← Finset.smul_sum]

/-- A point with positive weights can be moved in the plane of the simplex. -/
theorem weight_near (h : IsWeight t w y) (hw : ∀ v ∈ t, 0 < w v) (h0 : ∑ v ∈ t, γ v = 0)
    (hz : ∀ v ∉ t, γ v = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, y + r • ∑ v ∈ t, γ v • v ∈ convexHull ℝ (t : Set E) := by
  have h1 : ∀ᶠ r : ℝ in 𝓝 0, ∀ v ∈ t, 0 < w v + r * γ v := by
    rw [Finset.eventually_all]
    intro v hv
    have : Tendsto (fun r : ℝ => w v + r * γ v) (𝓝 0) (𝓝 (w v)) := by
      have k : Continuous fun r : ℝ => w v + r * γ v := by fun_prop
      have k1 := k.tendsto 0
      rwa [zero_mul, add_zero] at k1
    exact this.eventually (eventually_gt_nhds (hw v hv))
  filter_upwards [h1] with r hr
  exact (weight_add h h0 hz fun v hv => (hr v hv).le).mem

/-- Moved far enough, it reaches a face. -/
theorem weight_exit [DecidableEq E] (h : IsWeight t w y) (h0 : ∑ v ∈ t, γ v = 0)
    (hz : ∀ v ∉ t, γ v = 0) (hne : ∃ v ∈ t, γ v ≠ 0) : ∃ r : ℝ, ∃ k ∈ t,
      y + r • ∑ v ∈ t, γ v • v ∈ convexHull ℝ ((t.erase k : Finset E) : Set E) := by
  have neg : ({v ∈ t | γ v < 0}).Nonempty := by
    by_contra k
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at k
    obtain ⟨v, hv, hv'⟩ := hne
    exact hv' ((Finset.sum_eq_zero_iff_of_nonneg fun u hu => not_lt.1 (k hu)).1 h0 v hv)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image _ (fun v => w v / -γ v) neg
  obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
  set r := w k / -γ k with hr
  have r0 : 0 ≤ r := div_nonneg (h.nonneg k) (by linarith)
  have W := weight_add (r := r) h h0 hz fun v hv => by
    rcases lt_or_ge (γ v) 0 with c | c
    · have := hmin v (Finset.mem_filter.2 ⟨hv, c⟩)
      have h2 : r * -γ v ≤ w v := (le_div_iff₀ (by linarith)).1 this
      linarith
    · have := h.nonneg v; have := mul_nonneg r0 c; linarith
  have zk : w k + r * γ k = 0 := by
    have : γ k ≠ 0 := k2.ne
    rw [hr]; field_simp; ring
  refine ⟨r, k, k1, IsWeight.mem (w := fun v => w v + r * γ v) ⟨W.nonneg, fun v hv => ?_, ?_, ?_⟩⟩
  · by_cases e : v = k
    · rw [e]; exact zk
    · exact W.zero v fun hv' => hv (Finset.mem_erase.2 ⟨e, hv'⟩)
  · exact (Finset.sum_erase t (f := fun v => w v + r * γ v) zk).trans W.sum
  · exact (Finset.sum_erase t (f := fun v => (w v + r * γ v) • v)
      (by rw [zk, zero_smul])).trans W.bary

end Move

/-- A triangle has a direction of constant height. -/
theorem exists_level_dir {t : Finset (Sp 3)} (h3 : t.card = 3) : ∃ γ : Sp 3 → ℝ,
    ∑ v ∈ t, γ v = 0 ∧ (∀ v ∉ t, γ v = 0) ∧ (∃ v ∈ t, γ v ≠ 0) ∧ (∑ v ∈ t, γ v • v) 2 = 0 := by
  classical
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 h3
  have mk : ∀ a b c : ℝ, a + b + c = 0 → (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      a * u 2 + b * v 2 + c * w 2 = 0 → ∃ γ : Sp 3 → ℝ,
        ∑ x ∈ ({u, v, w} : Finset (Sp 3)), γ x = 0 ∧ (∀ x ∉ ({u, v, w} : Finset (Sp 3)), γ x = 0) ∧
          (∃ x ∈ ({u, v, w} : Finset (Sp 3)), γ x ≠ 0) ∧
          (∑ x ∈ ({u, v, w} : Finset (Sp 3)), γ x • x) 2 = 0 := by
    intro a b c h1 h2 h4
    let γ : Sp 3 → ℝ := fun x => if x = u then a else if x = v then b else if x = w then c else 0
    have gu : γ u = a := if_pos rfl
    have gv : γ v = b := (if_neg huv.symm).trans (if_pos rfl)
    have gw : γ w = c := (if_neg huw.symm).trans ((if_neg hvw.symm).trans (if_pos rfl))
    have sm : ∀ {M : Type} [AddCommMonoid M] (F : Sp 3 → M),
        ∑ x ∈ ({u, v, w} : Finset (Sp 3)), F x = F u + (F v + F w) := fun F => by
      rw [Finset.sum_insert (by simp [huv, huw]), Finset.sum_insert (by simp [hvw]),
        Finset.sum_singleton]
    refine ⟨γ, ?_, fun x hx => ?_, ?_, ?_⟩
    · rw [sm, gu, gv, gw]; linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact (if_neg hx.1).trans ((if_neg hx.2.1).trans (if_neg hx.2.2))
    · rcases h2 with h | h | h
      exacts [⟨u, by simp, gu ▸ h⟩, ⟨v, by simp, gv ▸ h⟩, ⟨w, by simp, gw ▸ h⟩]
    · rw [sm, gu, gv, gw]
      change a * u 2 + (b * v 2 + c * w 2) = 0; linarith
  by_cases h : v 2 = u 2 ∧ w 2 = u 2
  · exact mk (-1) 1 0 (by ring) (Or.inr (Or.inl one_ne_zero)) (by rw [h.1]; ring)
  · refine mk (v 2 - w 2) (w 2 - u 2) (u 2 - v 2) (by ring) ?_ (by ring)
    rw [not_and_or] at h
    rcases h with h | h
    · exact Or.inr (Or.inr (sub_ne_zero.2 (Ne.symm h)))
    · exact Or.inr (Or.inl (sub_ne_zero.2 h))

/-- General position with respect to the square with centre `q` and half-side `r`, at the
height `z`. -/
structure IsTrans (P : SimplicialComplex ℝ (Sp 3)) (q : Sp 2) (r z : ℝ) : Prop where
  edge : ∀ s ∈ P.faces, s.card ≤ 2 → ∀ x ∈ convexHull ℝ (s : Set (Sp 3)), x 2 = z →
    hor x ∉ frontier (closedBall q r)
  corner : ∀ x ∈ P.space, x 2 = z → ¬ (|hor x 0 - q 0| = r ∧ |hor x 1 - q 1| = r)

theorem mem_square {q p : Sp 2} {r : ℝ} (hr : 0 < r) :
    p ∈ closedBall q r ↔ ∀ i, |p i - q i| ≤ r := by
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr.le]; rfl

theorem mem_square_int {q p : Sp 2} {r : ℝ} (hr : 0 < r) :
    p ∈ interior (closedBall q r) ↔ ∀ i, |p i - q i| < r := by
  rw [interior_closedBall _ hr.ne', mem_ball_iff_norm, pi_norm_lt_iff hr]; rfl

theorem mem_square_fr {q p : Sp 2} {r : ℝ} (hr : 0 < r) :
    p ∈ frontier (closedBall q r) ↔ (∀ i, |p i - q i| ≤ r) ∧ ∃ i, |p i - q i| = r := by
  rw [isClosed_closedBall.frontier_eq, Set.mem_sdiff, mem_square hr, mem_square_int hr]
  refine and_congr_right fun h => ?_
  rw [not_forall]
  exact exists_congr fun i => ⟨fun k => le_antisymm (h i) (not_lt.1 k), fun k => by rw [k]; simp⟩

/-- **The section crosses the boundary of the square.** -/
theorem IsTrans.limits {P : SimplicialComplex ℝ (Sp 3)} {q : Sp 2} {r z : ℝ}
    (h : IsTrans P q r z) (hr : 0 < r) (h3 : ∀ s ∈ P.faces, s.card ≤ 3) {y : Sp 3}
    (hy : y ∈ P.space) (hyz : y 2 = z) (hyf : hor y ∈ frontier (closedBall q r)) :
    hor y ∈ closure (sect P.space z ∩ interior (closedBall q r)) ∧
      hor y ∈ closure (sect P.space z \ closedBall q r) := by
  classical
  obtain ⟨t, ht, tw, tpos⟩ := exists_carrier hy
  have c3 : t.card = 3 := by
    by_contra k
    have := h3 t ht
    exact h.edge t ht (by omega) y tw.mem hyz hyf
  obtain ⟨γ, g0, gz, gne, g2⟩ := exists_level_dir c3
  set w := ∑ v ∈ t, γ v • v with hw
  have hP : convexHull ℝ (t : Set (Sp 3)) ⊆ P.space := fun x hx =>
    SimplicialComplex.mem_space_iff.2 ⟨t, ht, hx⟩
  have lev : ∀ ρ : ℝ, (y + ρ • w) 2 = z := fun ρ => by
    change y 2 + ρ * w 2 = z; rw [g2, mul_zero, add_zero, hyz]
  have co : ∀ (ρ : ℝ) (i : Fin 2), hor (y + ρ • w) i = hor y i + ρ * hor w i := fun ρ i => by
    rw [map_add, map_smul]; rfl
  obtain ⟨f1, i, hi⟩ := (mem_square_fr hr).1 hyf
  have two : ∀ i j k : Fin 2, j ≠ i → k = i ∨ k = j := by decide
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
  have corner : ∀ x ∈ convexHull ℝ (t : Set (Sp 3)), x 2 = z → |hor x i - q i| = r →
      |hor x j - q j| ≠ r := by
    intro x hx hxz k1 k2
    refine h.corner x (hP hx) hxz ⟨?_, ?_⟩
    · rcases two i j 0 hj with e | e <;> rw [e] <;> assumption
    · rcases two i j 1 hj with e | e <;> rw [e] <;> assumption
  have hjlt : |hor y j - q j| < r := lt_of_le_of_ne (f1 j) (corner y tw.mem hyz hi)
  -- the direction is not parallel to the side
  have wi : hor w i ≠ 0 := by
    intro wi
    obtain ⟨ρ, k, hk, hx⟩ := weight_exit tw g0 gz gne
    rw [← hw] at hx
    have hxt := hull_mono (Finset.erase_subset k t) hx
    have ci : ∀ ρ : ℝ, |hor (y + ρ • w) i - q i| = r := fun ρ => by
      rw [co, wi, mul_zero, add_zero, hi]
    have hlt : |hor (y + ρ • w) j - q j| < r := by
      by_contra kk
      have cont : ContinuousOn (fun θ : ℝ => |hor (y + (θ * ρ) • w) j - q j|) (Icc 0 1) := by
        refine Continuous.continuousOn ?_
        have : Continuous fun θ : ℝ => hor (y + (θ * ρ) • w) := by fun_prop
        exact (((continuous_apply j).comp this).sub continuous_const).abs
      obtain ⟨θ, hθ, e⟩ := intermediate_value_Icc zero_le_one cont
        (show r ∈ Icc _ _ from ⟨by
          change |hor (y + (0 * ρ) • w) j - q j| ≤ r
          rw [zero_mul, zero_smul, add_zero]; exact hjlt.le, by
          change r ≤ |hor (y + (1 * ρ) • w) j - q j|
          rw [one_mul]; exact not_lt.1 kk⟩)
      refine corner _ ?_ (lev _) (ci (θ * ρ)) e
      have e1 : y + (θ * ρ) • w = y + θ • ((y + ρ • w) - y) := by
        rw [add_sub_cancel_left, smul_smul]
      rw [e1]; exact (convex_convexHull ℝ _).add_smul_sub_mem tw.mem hxt hθ
    have hcard : (t.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, c3]
    refine h.edge _ (P.down_closed ht (Finset.erase_subset k t)
      (Finset.card_pos.1 (by omega))) hcard.le _ hx (lev ρ) ((mem_square_fr hr).2 ⟨fun l => ?_,
        i, ci ρ⟩)
    rcases two i j l hj with e | e <;> rw [e]
    exacts [(ci ρ).le, hlt.le]
  -- the points on both sides
  have near := weight_near tw (fun v hv => (tpos v).2 hv) g0 gz
  rw [← hw] at near
  have jn : ∀ᶠ ρ : ℝ in 𝓝 0, |hor (y + ρ • w) j - q j| < r := by
    have c : Continuous fun ρ : ℝ => |hor (y + ρ • w) j - q j| := by
      have : Continuous fun ρ : ℝ => hor (y + ρ • w) := by fun_prop
      exact (((continuous_apply j).comp this).sub continuous_const).abs
    have k := c.tendsto 0
    simp only [zero_smul, add_zero] at k
    exact k.eventually (eventually_lt_nhds hjlt)
  have good : ∀ e : ℝ, ∀ᶠ ρ : ℝ in 𝓝[>] 0, (y + (ρ * e) • w ∈ convexHull ℝ (t : Set (Sp 3)) ∧
      |hor (y + (ρ * e) • w) j - q j| < r) ∧ |ρ * e * hor w i| < r := fun e => by
    have k : Tendsto (fun ρ : ℝ => ρ * e) (𝓝[>] 0) (𝓝 0) := by
      have c := (continuous_mul_const e).tendsto 0
      rw [zero_mul] at c
      exact c.mono_left nhdsWithin_le_nhds
    have k' : Tendsto (fun ρ : ℝ => |ρ * e * hor w i|) (𝓝[>] 0) (𝓝 0) := by
      have := (k.mul_const (hor w i)).abs
      rwa [zero_mul, abs_zero] at this
    exact (k.eventually (near.and jn)).and (k'.eventually (eventually_lt_nhds hr))
  have lim : ∀ e : ℝ, Tendsto (fun ρ : ℝ => hor (y + (ρ * e) • w)) (𝓝[>] 0) (𝓝 (hor y)) :=
    fun e => by
      have c : Continuous fun ρ : ℝ => hor (y + (ρ * e) • w) := by fun_prop
      have k := c.tendsto 0
      simp only [zero_mul, zero_smul, add_zero] at k
      exact k.mono_left nhdsWithin_le_nhds
  have inP : ∀ ρ : ℝ, y + ρ • w ∈ convexHull ℝ (t : Set (Sp 3)) →
      hor (y + ρ • w) ∈ sect P.space z := fun ρ k => by
    change lifted z _ ∈ P.space; rw [lifted_hor (lev ρ)]; exact hP k
  set σ := (hor y i - q i) with hσ
  -- the sign of the motion
  have sgn : ∀ e : ℝ, ∀ ρ : ℝ, hor (y + (ρ * e) • w) i - q i = σ + ρ * e * hor w i := fun e ρ => by
    rw [co]; ring
  have w2 : 0 < hor w i * hor w i := mul_self_pos.2 wi
  constructor
  · refine mem_closure_of_tendsto (lim (-σ * hor w i)) ?_
    filter_upwards [good (-σ * hor w i), self_mem_nhdsWithin] with ρ ⟨⟨k1, k2⟩, k3⟩ hρ
    have hρ : (0 : ℝ) < ρ := hρ
    refine ⟨inP _ k1, (mem_square_int hr).2 fun l => ?_⟩
    rcases two i j l hj with e | e <;> rw [e]
    swap; · exact k2
    rw [sgn]
    have m := mul_pos hρ w2
    have e2 : ρ * (-σ * hor w i) * hor w i = -(ρ * (hor w i * hor w i)) * σ := by ring
    rw [e2] at k3 ⊢
    rcases (abs_eq hr.le).1 hi with s | s <;> rw [s] at k3 ⊢ <;> rw [abs_lt] at k3 ⊢ <;>
      constructor <;> nlinarith [mul_pos m hr]
  · refine mem_closure_of_tendsto (lim (σ * hor w i)) ?_
    filter_upwards [good (σ * hor w i), self_mem_nhdsWithin] with ρ ⟨⟨k1, k2⟩, k3⟩ hρ
    have hρ : (0 : ℝ) < ρ := hρ
    refine ⟨inP _ k1, fun kk => ?_⟩
    have k4 := (mem_square hr).1 kk i
    rw [sgn] at k4
    have m := mul_pos hρ w2
    have e2 : ρ * (σ * hor w i) * hor w i = (ρ * (hor w i * hor w i)) * σ := by ring
    rw [e2] at k4
    rcases (abs_eq hr.le).1 hi with s | s <;> rw [s] at k4 <;> rw [abs_le] at k4 <;>
      nlinarith [mul_pos m hr, k4.1, k4.2]

end DetCofPos.Alexander
