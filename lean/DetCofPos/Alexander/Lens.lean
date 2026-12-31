import DetCofPos.Alexander.Glue

/-!
# Regions under a graph

Preparation of the push of a disc (Lemma 2.4 of [Alex]). Points of `Dbl E` are pairs `(x, t)`.

* `under B h`: the points `(x, t)` with `x ∈ B` and `0 ≤ t ≤ h x`.
* `IsPW n R u B`: `u` is affine and `R`-Lipschitz on each of at most `n` compact convex sets that
  cover `B`.
* `IsDist.over`: the map `(x, t) ↦ (p x, u x + t)`.
* `squash`: if `f ≤ M g` and `g ≤ M f`, the regions under `f` and `g` are homeomorphic, over the
  identity of `B`.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The region under the graph of `h`. -/
def under (B : Set E) (h : E → ℝ) : Set (Dbl E) :=
  {q | q.fst ∈ B ∧ 0 ≤ q.snd ∧ q.snd ≤ h q.fst}

/-- `u` is piecewise affine on `B`. -/
def IsPW (n R : ℝ) (u : E → ℝ) (B : Set E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Set E), (Fintype.card ι : ℝ) ≤ n ∧ ⋃ i, Q i = B ∧
    ∀ i, IsCompact (Q i) ∧ Convex ℝ (Q i) ∧ AffOn u (Q i) ∧
      ∀ x ∈ Q i, ∀ y ∈ Q i, |u x - u y| ≤ R * ‖x - y‖

omit [NormedSpace ℝ E] in
theorem continuousOn_of_le {R : ℝ} {u : E → ℝ} {Q : Set E}
    (h : ∀ x ∈ Q, ∀ y ∈ Q, |u x - u y| ≤ R * ‖x - y‖) : ContinuousOn u Q :=
  (LipschitzOnWith.of_dist_le_mul (K := R.toNNReal) fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    exact (h x hx y hy).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal R) (norm_nonneg _))).continuousOn

omit [NormedSpace ℝ E] in
theorem isCompact_under {Q : Set E} {h : E → ℝ} (hQ : IsCompact Q) (hh : ContinuousOn h Q)
    (h0 : ∀ x ∈ Q, 0 ≤ h x) : IsCompact (under Q h) := by
  have h1 : under Q h = (fun p : E × ℝ => pt p.1 (p.2 * h p.1)) '' (Q ×ˢ Icc (0 : ℝ) 1) := by
    ext q
    constructor
    · rintro ⟨h2, h3, h4⟩
      rcases (h0 _ h2).eq_or_lt with h5 | h5
      · exact ⟨(q.fst, 0), ⟨h2, le_rfl, zero_le_one⟩, dbl_ext rfl (by
          change 0 * _ = _; linarith)⟩
      · refine ⟨(q.fst, q.snd / h q.fst), ⟨h2, div_nonneg h3 h5.le, (div_le_one h5).2 h4⟩,
          dbl_ext rfl ?_⟩
        change q.snd / h q.fst * h q.fst = q.snd
        rw [div_mul_cancel₀ _ h5.ne']
    · rintro ⟨⟨x, s⟩, ⟨h2, h3, h4⟩, rfl⟩
      have h2 : x ∈ Q := h2
      have h3 : 0 ≤ s := h3
      have h4 : s ≤ 1 := h4
      exact ⟨h2, mul_nonneg h3 (h0 x h2), mul_le_of_le_one_left (h0 x h2) h4⟩
  rw [h1]
  refine (hQ.prod isCompact_Icc).image_of_continuousOn
    (continuous_pt.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_snd.mul
      (hh.comp continuousOn_fst fun p hp => hp.1))))

theorem convex_under {Q : Set E} {h : E → ℝ} (hQ : Convex ℝ Q) (hh : AffOn h Q) :
    Convex ℝ (under Q h) := by
  rintro x ⟨h1, h2, h3⟩ y ⟨h4, h5, h6⟩ a b ha hb hab
  refine ⟨hQ h1 h4 ha hb hab, ?_, ?_⟩
  · change 0 ≤ a * x.snd + b * y.snd
    positivity
  · change a * x.snd + b * y.snd ≤ h (a • x.fst + b • y.fst)
    rw [hh _ h1 _ h4 a b ha hb hab]
    exact add_le_add (mul_le_mul_of_nonneg_left h3 ha) (mul_le_mul_of_nonneg_left h6 hb)

theorem AffOn.mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {Q Q' : Set E}
    (h : AffOn u Q) (hs : Q' ⊆ Q) : AffOn u Q' := fun x hx y hy => h x (hs hx) y (hs hy)

omit [NormedSpace ℝ E] in
theorem norm_dbl_sub (x y : Dbl E) : ‖x - y‖ = ‖x.fst - y.fst‖ + |x.snd - y.snd| := by
  rw [norm_dbl]; rfl

/-- **Maps over a homeomorphism.** The image is computed in each case. -/
theorem IsDist.over {D n R : ℝ} {p : E → G} {B : Set E} {B' : Set G} (hp : IsDist D p B B')
    {u h : E → ℝ} (hu : IsPW n R u B) (hh : IsPW n R h B) (h0 : ∀ x ∈ B, 0 ≤ h x) (hn : 1 ≤ n)
    (hR : 1 ≤ R) :
    IsDist (3 * D * R * n ^ 2) (fun q : Dbl E => pt (p q.fst) (u q.fst + q.snd)) (under B h)
      ((fun q : Dbl E => pt (p q.fst) (u q.fst + q.snd)) '' under B h) := by
  obtain ⟨ι, i1, Q, c1, u1, p1⟩ := hp.pieces
  obtain ⟨κ, i2, Q', c2, u2, p2⟩ := hu
  obtain ⟨μ, i3, Q'', c3, u3, p3⟩ := hh
  have hD := hp.one_le
  have hDR : 1 ≤ D * R := by nlinarith
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_, rfl, ι × κ × μ, inferInstance,
    fun i => under (Q i.1 ∩ (Q' i.2.1 ∩ Q'' i.2.2)) h, ?_, ?_, ?_⟩
  · rintro x hx y hy e
    have e1 : p x.fst = p y.fst := congrArg (fun q : Dbl G => q.fst) e
    have e2 : u x.fst + x.snd = u y.fst + y.snd := congrArg (fun q : Dbl G => q.snd) e
    have e3 := hp.inj hx.1 hy.1 e1
    rw [e3] at e2
    exact dbl_ext e3 (by linarith)
  · rw [Fintype.card_prod, Fintype.card_prod]
    push_cast
    calc (Fintype.card ι : ℝ) * (Fintype.card κ * Fintype.card μ) ≤ D * (n * n) := by gcongr
      _ ≤ 3 * D * R * n ^ 2 := by nlinarith [mul_pos hp.pos (by linarith : 0 < n ^ 2)]
  · ext q
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, ⟨h1, -⟩, h2⟩
      exact ⟨u1 ▸ mem_iUnion_of_mem _ h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha⟩ := mem_iUnion.1 (u1.symm ▸ h1 : q.fst ∈ ⋃ i, Q i)
      obtain ⟨b, hb⟩ := mem_iUnion.1 (u2.symm ▸ h1 : q.fst ∈ ⋃ i, Q' i)
      obtain ⟨c, hc⟩ := mem_iUnion.1 (u3.symm ▸ h1 : q.fst ∈ ⋃ i, Q'' i)
      exact ⟨(a, b, c), ⟨ha, hb, hc⟩, h2⟩
  · rintro ⟨a, b, c⟩
    dsimp only
    have s1 : Q a ∩ (Q' b ∩ Q'' c) ⊆ Q a := inter_subset_left
    have s2 : Q a ∩ (Q' b ∩ Q'' c) ⊆ Q' b := fun x hx => hx.2.1
    have s3 : Q a ∩ (Q' b ∩ Q'' c) ⊆ Q'' c := fun x hx => hx.2.2
    have hB : Q a ⊆ B := u1 ▸ subset_iUnion Q a
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact isCompact_under ((p1 a).compact.inter_right ((p2 b).1.isClosed.inter (p3 c).1.isClosed))
        ((continuousOn_of_le (p3 c).2.2.2).mono s3) fun x hx => h0 x (hB (s1 hx))
    · exact convex_under ((p1 a).convex.inter ((p2 b).2.1.inter (p3 c).2.1))
        ((p3 c).2.2.1.mono s3)
    · intro x hx y hy s t hs ht hst
      refine dbl_ext ?_ ?_
      · exact (p1 a).aff _ (s1 hx.1) _ (s1 hy.1) s t hs ht hst
      · change u (s • x.fst + t • y.fst) + (s * x.snd + t * y.snd) =
          s * (u x.fst + x.snd) + t * (u y.fst + y.snd)
        rw [(p2 b).2.2.1 _ (s2 hx.1) _ (s2 hy.1) s t hs ht hst]
        simp only [smul_eq_mul]; ring
    all_goals
      intro x hx y hy
      rw [norm_dbl_sub, norm_dbl_sub]
      simp only [pt_fst, pt_snd]
      have a1 := (p1 a).le _ (s1 hx.1) _ (s1 hy.1)
      have a2 := (p1 a).ge _ (s1 hx.1) _ (s1 hy.1)
      have a3 := (p2 b).2.2.2 _ (s2 hx.1) _ (s2 hy.1)
      set X := ‖x.fst - y.fst‖
      set Z := ‖p x.fst - p y.fst‖
      set T := |x.snd - y.snd| with hT
      set V := |u x.fst + x.snd - (u y.fst + y.snd)| with hV
      have hX : 0 ≤ X := norm_nonneg _
      have hZ : 0 ≤ Z := norm_nonneg _
      have hT0 : 0 ≤ T := abs_nonneg _
      have hV0 : 0 ≤ V := abs_nonneg _
      have b1 := abs_le.1 hT.ge
      have b2 := abs_le.1 hV.ge
      have b3 := abs_le.1 a3
      have hDn : D ≤ D * R := le_mul_of_one_le_right (by linarith) hR
      have hRn : R ≤ D * R := le_mul_of_one_le_left (by linarith) hD
      have big : ∀ w : ℝ, 0 ≤ w → 3 * (D * R) * w ≤ 3 * D * R * n ^ 2 * w := fun w hw => by
        have : 3 * (D * R) * w * 1 ≤ 3 * (D * R) * w * n ^ 2 :=
          mul_le_mul_of_nonneg_left hn2 (by positivity)
        linarith
    · refine le_trans ?_ (big (X + T) (by linarith))
      have : V ≤ R * X + T := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_right hDn hX, mul_le_mul_of_nonneg_right hRn hX,
        mul_le_mul_of_nonneg_right hDR hT0]
    · refine le_trans ?_ (big (Z + V) (by linarith))
      have h1 : T ≤ V + R * X := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : R * X ≤ D * R * Z := by
        calc R * X ≤ R * (D * Z) := mul_le_mul_of_nonneg_left a2 (by linarith)
          _ = D * R * Z := by ring
      nlinarith [mul_le_mul_of_nonneg_right hDn hZ, mul_le_mul_of_nonneg_right hDR hV0,
        mul_nonneg (by linarith : 0 ≤ D * R) hZ]

/-- **Change of the height.** -/
theorem squash {n R M : ℝ} {B : Set E} {f g : E → ℝ} (hf : IsPW n R f B) (hg : IsPW n R g B)
    (hn : 1 ≤ n) (hR : 1 ≤ R) (hM : 1 ≤ M) (f0 : ∀ x ∈ B, 0 ≤ f x)
    (hfg : ∀ x ∈ B, f x ≤ M * g x) (hgf : ∀ x ∈ B, g x ≤ M * f x) :
    ∃ T : Dbl E → Dbl E, IsDist (6 * M * R * n ^ 2) T (under B f) (under B g) ∧
      (∀ x ∈ B, T (pt x 0) = pt x 0) ∧ ∀ x ∈ B, T (pt x (f x)) = pt x (g x) := by
  have hM0 : 0 < M := by linarith
  set τ : E → ℝ → ℝ := fun x t => max (t / M) (M * t - (M * f x - g x)) with hτ
  have τ0 : ∀ x ∈ B, τ x 0 = 0 := fun x hx => by
    have := hgf x hx
    simp only [hτ, zero_div, mul_zero]
    exact max_eq_left (by linarith)
  have τf : ∀ x ∈ B, τ x (f x) = g x := fun x hx => by
    have h1 : f x / M ≤ g x := by rw [div_le_iff₀ hM0, mul_comm]; exact hfg x hx
    simp only [hτ]
    rw [max_eq_right (by linarith)]; ring
  have τm : ∀ x, StrictMono (τ x) := fun x a b hab =>
    max_lt_max (div_lt_div_of_pos_right hab hM0)
      (by nlinarith [mul_lt_mul_of_pos_left hab hM0])
  have τc : ∀ x, Continuous (τ x) := fun x => by simp only [hτ]; fun_prop
  obtain ⟨κ, i2, Q', c2, u2, p2⟩ := hf
  obtain ⟨μ, i3, Q'', c3, u3, p3⟩ := hg
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hMR : 1 ≤ M * R := by nlinarith
  refine ⟨fun q => pt q.fst (τ q.fst q.snd), ⟨by nlinarith, ?_, ?_, κ × μ × Bool, inferInstance,
    fun i => {q ∈ under (Q' i.1 ∩ Q'' i.2.1) f | if i.2.2
      then q.snd / M ≤ M * q.snd - (M * f q.fst - g q.fst)
      else M * q.snd - (M * f q.fst - g q.fst) ≤ q.snd / M}, ?_, ?_, ?_⟩,
    fun x hx => dbl_ext rfl (τ0 x hx), fun x hx => dbl_ext rfl (τf x hx)⟩
  · rintro x hx y hy e
    have e : pt x.fst (τ x.fst x.snd) = pt y.fst (τ y.fst y.snd) := e
    have e1 : x.fst = y.fst := by
      have h1 := congrArg (fun q : Dbl E => q.fst) e
      exact h1
    have e2 : τ x.fst x.snd = τ y.fst y.snd := by
      have h1 := congrArg (fun q : Dbl E => q.snd) e
      exact h1
    rw [e1] at e2
    exact dbl_ext e1 ((τm _).injective e2)
  · ext q
    constructor
    · rintro ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨h1, ?_, ?_⟩
      · change 0 ≤ τ x.fst x.snd
        rw [← τ0 _ h1]; exact (τm _).monotone h2
      · change τ x.fst x.snd ≤ g x.fst
        rw [← τf _ h1]; exact (τm _).monotone h3
    · rintro ⟨h1, h2, h3⟩
      have h4 : q.snd ∈ Icc (τ q.fst 0) (τ q.fst (f q.fst)) := by
        rw [τ0 _ h1, τf _ h1]; exact ⟨h2, h3⟩
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc (f0 _ h1) (τc q.fst).continuousOn h4
      exact ⟨pt q.fst t, ⟨h1, ht.1, ht.2⟩, dbl_ext rfl e⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]
    push_cast
    calc (Fintype.card κ : ℝ) * (Fintype.card μ * 2) ≤ n * (n * 2) := by gcongr
      _ ≤ 6 * M * R * n ^ 2 := by nlinarith
  · ext q
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, ⟨⟨h1, -⟩, h2⟩, -⟩
      exact ⟨u2 ▸ mem_iUnion_of_mem _ h1, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨b, hb⟩ := mem_iUnion.1 (u2.symm ▸ h1 : q.fst ∈ ⋃ i, Q' i)
      obtain ⟨c, hc⟩ := mem_iUnion.1 (u3.symm ▸ h1 : q.fst ∈ ⋃ i, Q'' i)
      rcases le_total (q.snd / M) (M * q.snd - (M * f q.fst - g q.fst)) with h | h
      · exact ⟨(b, c, true), ⟨⟨hb, hc⟩, h2⟩, by simpa using h⟩
      · exact ⟨(b, c, false), ⟨⟨hb, hc⟩, h2⟩, by simpa using h⟩
  · rintro ⟨b, c, s⟩
    have hB : Q' b ⊆ B := u2 ▸ subset_iUnion Q' b
    have hcf : ContinuousOn (fun q : Dbl E => f q.fst) (under (Q' b ∩ Q'' c) f) :=
      (continuousOn_of_le (p2 b).2.2.2).comp (by fun_prop) fun q hq => hq.1.1
    have hcg : ContinuousOn (fun q : Dbl E => g q.fst) (under (Q' b ∩ Q'' c) f) :=
      (continuousOn_of_le (p3 c).2.2.2).comp (by fun_prop) fun q hq => hq.1.2
    have hU := isCompact_under ((p2 b).1.inter_right (p3 c).1.isClosed)
      ((continuousOn_of_le (p2 b).2.2.2).mono inter_subset_left) fun x hx => f0 x (hB hx.1)
    have hUc := convex_under ((p2 b).2.1.inter (p3 c).2.1) ((p2 b).2.2.1.mono inter_subset_left)
    have l1 : ContinuousOn (fun q : Dbl E => q.snd / M) (under (Q' b ∩ Q'' c) f) := by fun_prop
    have l2 : ContinuousOn (fun q : Dbl E => M * q.snd - (M * f q.fst - g q.fst))
        (under (Q' b ∩ Q'' c) f) :=
      (continuousOn_const.mul (by fun_prop : Continuous fun q : Dbl E => q.snd).continuousOn).sub
        ((continuousOn_const.mul hcf).sub hcg)
    -- the affine function `q ↦ M t - (M f - g)`
    have aff : ∀ x ∈ under (Q' b ∩ Q'' c) f, ∀ y ∈ under (Q' b ∩ Q'' c) f, ∀ s t : ℝ, 0 ≤ s →
        0 ≤ t → s + t = 1 → M * (s * x.snd + t * y.snd) -
          (M * f (s • x.fst + t • y.fst) - g (s • x.fst + t • y.fst)) =
          s * (M * x.snd - (M * f x.fst - g x.fst)) +
            t * (M * y.snd - (M * f y.fst - g y.fst)) := by
      intro x hx y hy s t hs ht hst
      rw [(p2 b).2.2.1 _ hx.1.1 _ hy.1.1 s t hs ht hst,
        (p3 c).2.2.1 _ hx.1.2 _ hy.1.2 s t hs ht hst]
      simp only [smul_eq_mul]; ring
    have dv : ∀ s t a b : ℝ, (s * a + t * b) / M = s * (a / M) + t * (b / M) := by
      intros; ring
    have big : ∀ w : ℝ, 0 ≤ w → 3 * (M * R) * w ≤ 6 * M * R * n ^ 2 * w := fun w hw => by
      have : 3 * (M * R) * w * 1 ≤ 3 * (M * R) * w * n ^ 2 :=
        mul_le_mul_of_nonneg_left hn2 (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ M * R) hw)
        (by linarith : (0 : ℝ) ≤ n ^ 2)]
    have lipf := (p2 b).2.2.2
    have lipg := (p3 c).2.2.2
    have hMn : M ≤ M * R := le_mul_of_one_le_right hM0.le hR
    have hRn : R ≤ M * R := le_mul_of_one_le_left (by linarith) hM
    cases s
    · simp only [Bool.false_eq_true, if_false]
      have val : ∀ x ∈ {q ∈ under (Q' b ∩ Q'' c) f |
          M * q.snd - (M * f q.fst - g q.fst) ≤ q.snd / M}, τ x.fst x.snd = x.snd / M :=
        fun x hx => max_eq_left hx.2
      have hconv : Convex ℝ {q ∈ under (Q' b ∩ Q'' c) f |
          M * q.snd - (M * f q.fst - g q.fst) ≤ q.snd / M} := by
        rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
        refine ⟨hUc hx hy hs ht hst, ?_⟩
        change M * (s * x.snd + t * y.snd) - (M * f (s • x.fst + t • y.fst) -
          g (s • x.fst + t • y.fst)) ≤ (s * x.snd + t * y.snd) / M
        rw [aff x hx y hy s t hs ht hst, dv]
        exact add_le_add (mul_le_mul_of_nonneg_left hx' hs) (mul_le_mul_of_nonneg_left hy' ht)
      refine ⟨hU.of_isClosed_subset (hU.isClosed.isClosed_le l2 l1) fun q hq => hq.1, hconv,
        ?_, ?_, ?_⟩
      · intro x hx y hy s t hs ht hst
        refine dbl_ext rfl ?_
        have := val _ (hconv hx hy hs ht hst)
        change τ (s • x + t • y).fst (s • x + t • y).snd =
          s * τ x.fst x.snd + t * τ y.fst y.snd
        rw [this, val x hx, val y hy, ← dv]; rfl
      all_goals
        intro x hx y hy
        rw [norm_dbl_sub, norm_dbl_sub]
        simp only [pt_fst, pt_snd]
        rw [val x hx, val y hy, ← sub_div, abs_div, abs_of_pos hM0]
        set X := ‖x.fst - y.fst‖
        set T := |x.snd - y.snd|
        have hX : 0 ≤ X := norm_nonneg _
        have hT0 : 0 ≤ T := abs_nonneg _
        have hTM : 0 ≤ T / M := div_nonneg hT0 hM0.le
      · refine le_trans ?_ (big (X + T) (by linarith))
        have : T / M ≤ T := div_le_self hT0 hM
        nlinarith
      · refine le_trans ?_ (big (X + T / M) (by linarith))
        have : T = M * (T / M) := by field_simp
        nlinarith [mul_le_mul_of_nonneg_right hMn hTM, mul_nonneg (by linarith : 0 ≤ M * R) hTM]
    · simp only [if_true]
      have val : ∀ x ∈ {q ∈ under (Q' b ∩ Q'' c) f |
          q.snd / M ≤ M * q.snd - (M * f q.fst - g q.fst)},
          τ x.fst x.snd = M * x.snd - (M * f x.fst - g x.fst) := fun x hx => max_eq_right hx.2
      have hconv : Convex ℝ {q ∈ under (Q' b ∩ Q'' c) f |
          q.snd / M ≤ M * q.snd - (M * f q.fst - g q.fst)} := by
        rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
        refine ⟨hUc hx hy hs ht hst, ?_⟩
        change (s * x.snd + t * y.snd) / M ≤ M * (s * x.snd + t * y.snd) -
          (M * f (s • x.fst + t • y.fst) - g (s • x.fst + t • y.fst))
        rw [aff x hx y hy s t hs ht hst, dv]
        exact add_le_add (mul_le_mul_of_nonneg_left hx' hs) (mul_le_mul_of_nonneg_left hy' ht)
      refine ⟨hU.of_isClosed_subset (hU.isClosed.isClosed_le l1 l2) fun q hq => hq.1, hconv,
        ?_, ?_, ?_⟩
      · intro x hx y hy s t hs ht hst
        refine dbl_ext rfl ?_
        have := val _ (hconv hx hy hs ht hst)
        change τ (s • x + t • y).fst (s • x + t • y).snd =
          s * τ x.fst x.snd + t * τ y.fst y.snd
        rw [this, val x hx, val y hy, ← aff x hx.1 y hy.1 s t hs ht hst]; rfl
      all_goals
        intro x hx y hy
        rw [norm_dbl_sub, norm_dbl_sub]
        simp only [pt_fst, pt_snd]
        rw [val x hx, val y hy]
        have a1 := abs_le.1 (lipf _ hx.1.1.1 _ hy.1.1.1)
        have a2 := abs_le.1 (lipg _ hx.1.1.2 _ hy.1.1.2)
        set X := ‖x.fst - y.fst‖
        set T := |x.snd - y.snd| with hT
        set V := |M * x.snd - (M * f x.fst - g x.fst) - (M * y.snd - (M * f y.fst - g y.fst))|
          with hV
        have hX : 0 ≤ X := norm_nonneg _
        have hT0 : 0 ≤ T := abs_nonneg _
        have hV0 : 0 ≤ V := abs_nonneg _
        have b1 := abs_le.1 hT.ge
        have b2 := abs_le.1 hV.ge
        have hRX : 0 ≤ R * X := by positivity
      · refine le_trans ?_ (big (X + T) (by linarith))
        have : V ≤ M * T + M * (R * X) + R * X := abs_le.2 ⟨by nlinarith, by nlinarith⟩
        nlinarith [mul_le_mul_of_nonneg_right hMn hT0, mul_le_mul_of_nonneg_right hRn hX,
          mul_le_mul_of_nonneg_right hMR hX, mul_nonneg (by linarith : 0 ≤ M * R) hT0]
      · refine le_trans ?_ (big (X + V) (by linarith))
        have : M * T ≤ V + M * (R * X) + R * X := by
          have h1 : M * T = |M * (x.snd - y.snd)| := by rw [abs_mul, abs_of_pos hM0]
          rw [h1]
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
        have h2 : T ≤ V + 2 * (R * X) := by
          have : M * T ≤ M * (V + 2 * (R * X)) := by
            nlinarith [mul_le_mul_of_nonneg_right hM hV0, mul_le_mul_of_nonneg_right hM hRX]
          exact le_of_mul_le_mul_left this hM0
        nlinarith [mul_le_mul_of_nonneg_right hRn hX, mul_le_mul_of_nonneg_right hMR hX,
          mul_le_mul_of_nonneg_right hMR hV0]

end DetCofPos.Alexander
