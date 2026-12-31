import DetCofPos.Alexander.ConeExt
import DetCofPos.Alexander.Move
import DetCofPos.Alexander.Prism

/-!
# The cone over a disc of the boundary of a convex body

A tool for Step 4 of Section 4 of [Alex]. Let `X` be a convex body, seen from a point `v`, and `D` a
disc of its shell, with boundary curve `c`.

* `coneOver v A`: the union of the segments from `v` to the points of `A`.
* `cone_ext_on`: the extension by a cone of a map given on a part of the shell.
* `cone_filled`: the cone over `D` is a ball. Its boundary is the union of `D` and of the cone over
  `c`. The chart of `D` is extended linearly from `v`.
* `cone_inside`: this ball is the region bounded by its boundary sphere.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type} {X : Set E} {Y : Set F} {p : E} {q : F} {f : ι → E → ℝ}
  {f' : ι → F → ℝ} {Λ Δ R : ℝ}

/-- The union of the segments from `p` to the points of `A`. -/
def coneOver (p : E) (A : Set E) : Set E :=
  (fun c : ℝ × E => p + c.1 • (c.2 - p)) '' (Icc (0 : ℝ) 1 ×ˢ A)

theorem mem_coneOver {A : Set E} {x : E} :
    x ∈ coneOver p A ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ y ∈ A, x = p + t • (y - p) := by
  constructor
  · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact ⟨t, ht.1, ht.2, y, hy, rfl⟩
  · rintro ⟨t, h0, h1, y, hy, rfl⟩; exact ⟨(t, y), ⟨⟨h0, h1⟩, hy⟩, rfl⟩

theorem sub_coneOver (p : E) (A : Set E) : A ⊆ coneOver p A := fun y hy =>
  mem_coneOver.2 ⟨1, zero_le_one, le_rfl, y, hy, by rw [one_smul, add_sub_cancel]⟩

theorem vertex_mem {A : Set E} (h : A.Nonempty) : p ∈ coneOver p A := by
  obtain ⟨y, hy⟩ := h
  exact mem_coneOver.2 ⟨0, le_rfl, zero_le_one, y, hy, by rw [zero_smul, add_zero]⟩

theorem coneOver_mono {A A' : Set E} (h : A ⊆ A') : coneOver p A ⊆ coneOver p A' :=
  image_mono (prod_mono subset_rfl h)

/-- A cone is star-shaped. -/
theorem coneOver_star {A : Set E} {x : E} (hx : x ∈ coneOver p A) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : p + t • (x - p) ∈ coneOver p A := by
  obtain ⟨s, s0, s1, y, hy, rfl⟩ := mem_coneOver.1 hx
  exact mem_coneOver.2 ⟨t * s, mul_nonneg h0 s0, mul_le_one₀ h1 s0 s1, y, hy, by
    rw [add_sub_cancel_left, smul_smul]⟩

namespace ConeBody

theorem isClosed_faceOf (h : ConeBody X p f Λ Δ) (hΛ : 0 ≤ Λ) (i : ι) :
    IsClosed (faceOf X f i) := by
  have hc : ContinuousOn (f i) X :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨Λ, hΛ⟩) fun x hx y hy => by
      rw [Real.dist_eq, dist_eq_norm]; exact h.lip i x hx y hy).continuousOn
  exact hc.preimage_isClosed_of_isClosed h.compact.isClosed (isClosed_singleton (x := (1 : ℝ)))

theorem convex_faceOf (h : ConeBody X p f Λ Δ) (i : ι) : Convex ℝ (faceOf X f i) := by
  rintro x ⟨hx, h1⟩ y ⟨hy, h2⟩ a b ha hb hab
  refine ⟨h.convex hx hy ha hb hab, ?_⟩
  rw [h.aff i x hx y hy a b ha hb hab, h1, h2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

theorem coneOver_sub (h : ConeBody X p f Λ Δ) {A : Set E} (hA : A ⊆ X) : coneOver p A ⊆ X := by
  intro x hx
  obtain ⟨t, h0, h1, y, hy, rfl⟩ := mem_coneOver.1 hx
  exact h.ray_mem (hA hy) h0 h1

/-- The body is the cone over its shell. -/
theorem eq_coneOver (h : ConeBody X p f Λ Δ) (hne : (shellOf X f).Nonempty) :
    X = coneOver p (shellOf X f) :=
  Subset.antisymm (fun _ hx => mem_coneOver.2 (h.polar hne hx)) (h.coneOver_sub fun _ hx => hx.1)

/-- A cone over a part of the shell meets the shell in this part. -/
theorem coneOver_shell (h : ConeBody X p f Λ Δ) {A : Set E} (hA : A ⊆ shellOf X f) {x : E}
    (hx : x ∈ coneOver p A) (hs : x ∈ shellOf X f) : x ∈ A := by
  obtain ⟨t, h0, h1, y, hy, e⟩ := mem_coneOver.1 hx
  have := h.unique hs (hA hy) zero_le_one le_rfl h0 h1
    (by rw [one_smul, add_sub_cancel]; exact e)
  exact this.2 one_pos ▸ hy

/-- A point of a ray other than `p` is in the cone over `A` only if the ray ends in `A`. -/
theorem coneOver_ray (h : ConeBody X p f Λ Δ) {A : Set E} (hA : A ⊆ shellOf X f) {y : E}
    (hy : y ∈ shellOf X f) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (hx : p + t • (y - p) ∈ coneOver p A) : y ∈ A := by
  obtain ⟨s, s0, s1, z, hz, e⟩ := mem_coneOver.1 hx
  exact (h.unique hy (hA hz) h0.le h1 s0 s1 e).2 h0 ▸ hz

end ConeBody

/-- **Extension by a cone of a map given on a part of the shell.** -/
theorem cone_ext_on [Fintype ι] (h : ConeBody X p f Λ Δ) (h' : ConeBody Y q f' Λ Δ) (hΛ : 0 ≤ Λ)
    (hΔ : 0 ≤ Δ) {g : E → F} {A : Set E} {A' : Set F} (hA : A ⊆ shellOf X f)
    (hA' : A' ⊆ shellOf Y f') (hg : IsDist R g A A')
    (hgi : ∀ i, MapsTo g (A ∩ faceOf X f i) (faceOf Y f' i)) {K : ℝ}
    (hK : R * (1 + Λ * Δ) + Λ * Δ ≤ K) (hK' : Fintype.card ι * R ≤ K) :
    IsDist K (coneExt (shellOf X f) p q g) (coneOver p A) (coneOver q A') := by
  have hR := hg.one_le
  have hM : 0 ≤ Λ * Δ := mul_nonneg hΛ hΔ
  obtain ⟨κ, inst, Q, hn, hQ, hp⟩ := hg.pieces
  have ap := fun {y : E} (hy : y ∈ A) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) =>
    h.ext_apply (q := q) g (hA hy) h0 h1
  refine ⟨by nlinarith, ?_, ?_, ι × κ, inferInstance, fun c =>
    coneOver p (Q c.2 ∩ faceOf X f c.1), ?_, ?_, ?_⟩
  · intro x hx x' hx' e
    obtain ⟨r, hr, hr1, y, hy, rfl⟩ := mem_coneOver.1 hx
    obtain ⟨s, hs, hs1, y', hy', rfl⟩ := mem_coneOver.1 hx'
    rw [ap hy hr hr1, ap hy' hs hs1] at e
    obtain ⟨rfl, e2⟩ := h'.unique (hA' (hg.mapsTo hy)) (hA' (hg.mapsTo hy')) hr hr1 hs hs1 e
    rcases hr.eq_or_lt with rfl | h0
    · rw [zero_smul, zero_smul]
    · rw [hg.inj hy hy' (e2 h0)]
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨r, hr, hr1, y, hy, rfl⟩ := mem_coneOver.1 hx
      rw [ap hy hr hr1]
      exact mem_coneOver.2 ⟨r, hr, hr1, _, hg.mapsTo hy, rfl⟩
    · intro hw
      obtain ⟨r, hr, hr1, z, hz, rfl⟩ := mem_coneOver.1 hw
      obtain ⟨y, hy, rfl⟩ := hg.image.symm.subset hz
      exact ⟨_, mem_coneOver.2 ⟨r, hr, hr1, y, hy, rfl⟩, ap hy hr hr1⟩
  · rw [Fintype.card_prod]
    push_cast
    exact (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans hK'
  · ext x
    constructor
    · intro hx
      obtain ⟨⟨i, k⟩, hx⟩ := mem_iUnion.1 hx
      exact coneOver_mono (fun y hy => hQ.subset (mem_iUnion.2 ⟨k, hy.1⟩)) hx
    · intro hx
      obtain ⟨r, hr, hr1, y, hy, rfl⟩ := mem_coneOver.1 hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hQ.symm.subset hy)
      obtain ⟨hyX, i, hi⟩ := hA hy
      exact mem_iUnion.2 ⟨(i, k), mem_coneOver.2 ⟨r, hr, hr1, y, ⟨hk, hyX, hi⟩, rfl⟩⟩
  · rintro ⟨i, k⟩
    have hsub : Q k ⊆ A := fun y hy => hQ.subset (mem_iUnion.2 ⟨k, hy⟩)
    have pc : IsPiece R g (Q k ∩ faceOf X f i) :=
      ⟨(hp k).compact.inter_right (h.isClosed_faceOf hΛ i),
        (hp k).convex.inter (h.convex_faceOf i),
        fun x hx y hy => (hp k).aff x hx.1 y hy.1, fun x hx y hy => (hp k).le x hx.1 y hy.1,
        fun x hx y hy => (hp k).ge x hx.1 y hy.1⟩
    exact (h.piece h' hΛ hR pc inter_subset_right
      ((hgi i).mono_left (inter_subset_inter_left _ hsub))).mono hK

/-! ### The half ball, seen from its pole -/

section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The upper half ball is a cone body, with vertex `(0, 1)`. -/
theorem coneBody_half [Nonempty ι] {κ : ℝ} (hW : IsPolyNorm κ W) (hΛ : 1 ≤ Λ) (hΔ : 2 ≤ Δ) :
    ConeBody (half W 1) (pt 0 1) (fun (_ : ι) x => 1 - x.snd) Λ Δ := by
  have mem : ∀ x : Dbl W, x ∈ half W 1 ↔ ‖x.fst‖ + x.snd ≤ 1 ∧ 0 ≤ x.snd := fun x => by
    change ‖x.fst‖ + |x.snd| ≤ 1 ∧ 0 ≤ 1 * x.snd ↔ _
    rw [one_mul]
    exact ⟨fun h => ⟨by rw [← abs_of_nonneg h.2]; exact h.1, h.2⟩,
      fun h => ⟨by rw [abs_of_nonneg h.2]; exact h.1, h.2⟩⟩
  have hc : IsCompact (half W 1) := by
    obtain ⟨κ', i, Q, -, hQ, hp⟩ := (shear_isDist hW (Or.inl rfl)).isCells
    rw [← hQ]; exact isCompact_iUnion fun i => (hp i).1
  refine ⟨hc, ?_, (mem _).2 ⟨?_, ?_⟩, fun x hx => ?_, fun _ => ?_, fun _ x hx => ?_,
    fun _ x _ y _ a b _ _ hab => ?_, fun _ x _ y _ => ?_, fun x hx hxp => ?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨h1, h2⟩ := (mem x).1 hx
    obtain ⟨h3, h4⟩ := (mem y).1 hy
    refine (mem _).2 ⟨?_, ?_⟩
    · change ‖a • x.fst + b • y.fst‖ + (a * x.snd + b * y.snd) ≤ 1
      have := norm_add_le (a • x.fst) (b • y.fst)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at this
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h3 hb]
    · change 0 ≤ a * x.snd + b * y.snd; positivity
  · rw [pt_fst, pt_snd, norm_zero, zero_add]
  · rw [pt_snd]; exact zero_le_one
  · obtain ⟨h1, h2⟩ := (mem x).1 hx
    rw [norm_dbl_sub, pt_fst, pt_snd, sub_zero, abs_of_nonpos (by linarith [norm_nonneg x.fst])]
    linarith
  · rw [pt_snd, sub_self]
  · linarith [((mem x).1 hx).2]
  · change 1 - (a * x.snd + b * y.snd) = a * (1 - x.snd) + b * (1 - y.snd)
    linear_combination -hab
  · have h1 : |1 - x.snd - (1 - y.snd)| = |x.snd - y.snd| := by
      rw [abs_sub_comm x.snd]; congr 1; ring
    rw [h1, norm_dbl_sub]
    nlinarith [norm_nonneg (x.fst - y.fst), abs_nonneg (x.snd - y.snd)]
  · obtain ⟨h1, h2⟩ := (mem x).1 hx
    have hs : x.snd < 1 := by
      refine lt_of_le_of_ne (by linarith [norm_nonneg x.fst]) fun e => hxp (dbl_ext ?_ ?_)
      · rw [pt_fst]; exact norm_le_zero_iff.1 (by linarith)
      · rw [pt_snd]; exact e
    have h0 : 0 < 1 - x.snd := by linarith
    refine ⟨1 - x.snd, h0, by linarith, pt ((1 - x.snd)⁻¹ • x.fst) 0, (mem _).2 ⟨?_, ?_⟩,
      ‹Nonempty ι›.elim fun i => ⟨i, ?_⟩, dbl_ext ?_ ?_⟩
    · rw [pt_fst, pt_snd, add_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
      exact (inv_mul_le_one₀ h0).2 (by linarith)
    · rw [pt_snd]
    · change 1 - (0 : ℝ) = 1; rw [sub_zero]
    · change x.fst = 0 + (1 - x.snd) • ((1 - x.snd)⁻¹ • x.fst - 0)
      rw [sub_zero, zero_add, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    · change x.snd = 1 + (1 - x.snd) * (0 - 1); ring

end

/-! ### The cone over a disc -/

/-- The interior of a disc is connected. -/
theorem IsDiscChart.isPreconnected {P : ℝ} {c A : Set E} {δ : E → Dbl ℝ}
    (h : IsDiscChart P c A δ) : IsPreconnected (A \ c) := by
  obtain ⟨k, k1, k2, k3⟩ := h.dist.symm
  have e : A \ c = k '' ball 0 1 := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      have h1 := mem_closedBall_zero_iff.1 (h.dist.mapsTo hx)
      exact ⟨δ x, mem_ball_zero_iff.2 (lt_of_le_of_ne h1 fun e => hxc ((h.mem_iff hx).2 e)), k2 hx⟩
    · rintro ⟨w, hw, rfl⟩
      have hw' := ball_subset_closedBall hw
      refine ⟨k1.mapsTo hw', fun k => ?_⟩
      have := h.norm_eq k
      rw [k3 hw'] at this
      exact (mem_ball_zero_iff.1 hw).ne this
  rw [e]
  exact (convex_ball _ _).isPreconnected.image _ (k1.contOn.mono ball_subset_closedBall)

theorem IsDiscChart.nonempty_bdry {P : ℝ} {c A : Set E} {δ : E → Dbl ℝ}
    (h : IsDiscChart P c A δ) : c.Nonempty := by
  have h1 : pt 1 0 ∈ sphere (0 : Dbl ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_dbl, pt_fst, pt_snd]; norm_num
  rw [← h.bdry] at h1
  obtain ⟨x, hx, -⟩ := h1
  exact ⟨x, hx⟩

/-- **The cone over a disc of the shell is a ball.** The chart is linear on the segments from
`p`. -/
theorem cone_filled [Fintype ι] [Nonempty ι] (h : ConeBody X p f Λ Δ) (hΛ : 1 ≤ Λ) (hΔ : 2 ≤ Δ)
    {P : ℝ} {c A : Set E} {δ : E → Dbl ℝ} (hd : IsDiscChart P c A δ) (hA : A ⊆ shellOf X f) {K : ℝ}
    (hK : P * 4 * (1 + Λ * Δ) + Λ * Δ ≤ K) (hK' : Fintype.card ι * (P * 4) ≤ K) :
    Filled (Dbl ℝ) (4 * K * 8) (4 * K) (coneOver p A) (coneOver p c ∪ A) := by
  have hY : ConeBody (half (Dbl ℝ) 1) (pt 0 1) (fun (_ : ι) x => 1 - x.snd) Λ Δ :=
    coneBody_half isPolyNorm_dbl hΛ hΔ
  have g0 : IsDist (P * 4) (lift 0 ∘ δ) A (graph (Dbl ℝ) 0) :=
    ((lift_isDist isPolyNorm_dbl (σ := 0) (by norm_num)).comp hd.dist).mono (by linarith)
  have sh : graph (Dbl ℝ) 0 = shellOf (half (Dbl ℝ) 1) (fun (_ : ι) x => 1 - x.snd) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      rw [zero_mul] at h2
      refine ⟨⟨by rw [h2, abs_zero]; linarith, by rw [h2, mul_zero]⟩, ‹Nonempty ι›.elim fun i =>
        ⟨i, ?_⟩⟩
      change 1 - x.snd = 1; rw [h2, sub_zero]
    · rintro ⟨⟨h1, -⟩, _, h2⟩
      have h2 : 1 - x.snd = 1 := h2
      exact ⟨by linarith [abs_nonneg x.snd], by linarith⟩
  have hne : (shellOf (half (Dbl ℝ) 1) (fun (_ : ι) x => 1 - x.snd)).Nonempty := by
    obtain ⟨y, hy⟩ := hd.nonempty_bdry
    rw [← sh]; exact ⟨_, g0.mapsTo (hd.sub hy)⟩
  have G := cone_ext_on h hY (by linarith) (by linarith) hA sh.subset g0 (fun i x hx =>
    ⟨(sh.subset (g0.mapsTo hx.1)).1, by change 1 - 0 * (1 - ‖δ x‖) = 1; ring⟩) hK hK'
  rw [sh, ← hY.eq_coneOver hne] at G
  refine Filled.of_chart ((shear_isDist isPolyNorm_dbl (Or.inl rfl)).comp G) ?_
  -- the norm of the chart
  have nrm : ∀ y ∈ A, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖shear 1 (coneExt (shellOf X f) p (pt 0 1) (lift 0 ∘ δ) (p + t • (y - p)))‖ =
        t * ‖δ y‖ + |1 - 2 * t + t * ‖δ y‖| := by
    intro y hy t t0 t1
    rw [h.ext_apply (lift 0 ∘ δ) (hA hy) t0 t1]
    have e1 : (pt (0 : Dbl ℝ) 1 + t • ((lift 0 ∘ δ) y - pt 0 1)).fst = t • δ y := by
      change 0 + t • (δ y - 0) = _; rw [zero_add, sub_zero]
    have e2 : (pt (0 : Dbl ℝ) 1 + t • ((lift 0 ∘ δ) y - pt 0 1)).snd = 1 - t := by
      change 1 + t * (0 * (1 - ‖δ y‖) - 1) = _; ring
    rw [norm_dbl, shear, pt_fst, pt_snd, e1, e2, norm_smul, Real.norm_of_nonneg t0]
    congr 2; ring
  ext x
  constructor
  · intro hx
    have key : ∃ y ∈ A, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = p + t • (y - p) ∧ (‖δ y‖ = 1 ∨ t = 1) := by
      rcases hx with hx | hx
      · obtain ⟨t, t0, t1, y, hy, e⟩ := mem_coneOver.1 hx
        exact ⟨y, hd.sub hy, t, t0, t1, e, Or.inl (hd.norm_eq hy)⟩
      · exact ⟨x, hx, 1, zero_le_one, le_rfl, by rw [one_smul, add_sub_cancel], Or.inr rfl⟩
    obtain ⟨y, hy, t, t0, t1, rfl, k⟩ := key
    refine ⟨mem_coneOver.2 ⟨t, t0, t1, y, hy, rfl⟩, ?_⟩
    have hn : ‖δ y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hd.dist.mapsTo hy)
    refine (nrm y hy t t0 t1).trans ?_
    rcases k with k | k
    · rw [k, abs_of_nonneg (by linarith)]; ring
    · rw [k, abs_of_nonpos (by linarith)]; ring
  · rintro ⟨hx, hx1⟩
    obtain ⟨t, t0, t1, y, hy, rfl⟩ := mem_coneOver.1 hx
    have hn : ‖δ y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hd.dist.mapsTo hy)
    have hx1 := (nrm y hy t t0 t1).symm.trans hx1
    have tn : t * ‖δ y‖ ≤ t := mul_le_of_le_one_right t0 hn
    rcases abs_cases (1 - 2 * t + t * ‖δ y‖) with ⟨k, -⟩ | ⟨k, -⟩
    · rw [k] at hx1
      have h1 : t * (1 - ‖δ y‖) = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h1 | h1
      · rw [h1, zero_smul, add_zero]; exact Or.inl (vertex_mem hd.nonempty_bdry)
      · exact Or.inl (mem_coneOver.2 ⟨t, t0, t1, y, (hd.mem_iff hy).2 (by linarith), rfl⟩)
    · rw [k] at hx1
      have h1 : t = 1 := by linarith
      rw [h1, one_smul, add_sub_cancel]; exact Or.inr hy

/-- **The cone over a disc is the region bounded by its boundary.** The proof uses only that each
sphere has two sides. -/
theorem cone_inside {X : Set (Sp 3)} {p : Sp 3} {f : ι → Sp 3 → ℝ} (h : ConeBody X p f Λ Δ)
    {P : ℝ} {c A : Set (Sp 3)} {δ : Sp 3 → Dbl ℝ} (hd : IsDiscChart P c A δ)
    (hA : A ⊆ shellOf X f) {V : Set (Sp 3)} (hV : IsSides (coneOver p c ∪ A) V) :
    V = coneOver p A := by
  have hsub : coneOver p c ∪ A ⊆ coneOver p A :=
    union_subset (coneOver_mono hd.sub) (sub_coneOver p A)
  -- a point outside the cone is on a half-line outside the cone
  have h1 : V ⊆ coneOver p A := by
    intro x hx
    by_contra hxZ
    have hxp : x - p ≠ 0 := fun e =>
      hxZ (by rw [sub_eq_zero.1 e]; exact vertex_mem (hd.nonempty_bdry.mono hd.sub))
    set r : ℝ → Sp 3 := fun s => p + s • (x - p) with hr
    have hc : IsPreconnected (r '' Ici 1) :=
      (convex_Ici (1 : ℝ)).isPreconnected.image _ (by fun_prop)
    have hdis : Disjoint (r '' Ici 1) (coneOver p c ∪ A) := by
      rw [disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ k
      have hs : (1 : ℝ) ≤ s := hs
      have s0 : 0 < s := by linarith
      have := coneOver_star (hsub k) (inv_nonneg.2 s0.le) (inv_le_one_of_one_le₀ hs)
      rw [hr] at this
      dsimp only at this
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ s0.ne', one_smul,
        add_sub_cancel] at this
      exact hxZ this
    have h2 := hV.inn hc hdis ⟨1, self_mem_Ici, by rw [hr]; simp⟩ hx
    obtain ⟨M, hM⟩ := hV.compact.isBounded.subset_closedBall p
    have n0 : 0 < ‖x - p‖ := norm_pos_iff.2 hxp
    have hs : (1 : ℝ) ≤ 1 + |M| / ‖x - p‖ := le_add_of_nonneg_right (by positivity)
    have h3 := hM (h2 ⟨1 + |M| / ‖x - p‖, hs, rfl⟩)
    rw [hr, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), add_mul, div_mul_cancel₀ _ n0.ne', one_mul] at h3
    linarith [le_abs_self M]
  refine Subset.antisymm h1 fun x hx => ?_
  by_cases hxS : x ∈ coneOver p c ∪ A
  · exact hV.sub hxS
  -- the open cone is connected
  have e : coneOver p A \ (coneOver p c ∪ A) =
      (fun c : ℝ × Sp 3 => p + c.1 • (c.2 - p)) '' (Ioo (0 : ℝ) 1 ×ˢ (A \ c)) := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      obtain ⟨t, t0, t1, y, hy, rfl⟩ := mem_coneOver.1 hz
      refine ⟨(t, y), ⟨⟨t0.lt_of_ne ?_, t1.lt_of_ne ?_⟩, hy, fun k => hz' (Or.inl
        (mem_coneOver.2 ⟨t, t0, t1, y, k, rfl⟩))⟩, rfl⟩
      · rintro rfl
        exact hz' (Or.inl (by rw [zero_smul, add_zero]; exact vertex_mem hd.nonempty_bdry))
      · rintro rfl
        exact hz' (Or.inr (by rwa [one_smul, add_sub_cancel]))
    · rintro ⟨⟨t, y⟩, ⟨ht, hy, hyc⟩, rfl⟩
      refine ⟨mem_coneOver.2 ⟨t, ht.1.le, ht.2.le, y, hy, rfl⟩, ?_⟩
      rintro (k | k)
      · exact hyc (h.coneOver_ray (hd.sub.trans hA) (hA hy) ht.1 ht.2.le k)
      · have := h.unique (hA hy) (hA k) ht.1.le ht.2.le zero_le_one le_rfl
          (by rw [one_smul, add_sub_cancel])
        exact ht.2.ne this.1
  have hc : IsPreconnected (coneOver p A \ (coneOver p c ∪ A)) := by
    rw [e]
    exact ((convex_Ioo (0 : ℝ) 1).isPreconnected.prod hd.isPreconnected).image _
      (by fun_prop)
  obtain ⟨z, hz, hzS⟩ : (V \ (coneOver p c ∪ A)).Nonempty := by
    obtain ⟨y, hy⟩ := hd.nonempty_bdry
    exact closure_nonempty_iff.1 ⟨y, hV.near_in (Or.inr (hd.sub hy))⟩
  exact hV.inn hc disjoint_sdiff_left ⟨h1 hz, hzS⟩ hz ⟨hx, hxS⟩

end DetCofPos.Alexander
