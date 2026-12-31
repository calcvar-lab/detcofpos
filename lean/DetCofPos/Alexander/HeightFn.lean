import DetCofPos.Alexander.Separate
import DetCofPos.Alexander.Event

/-!
# The function of the vertical displacement

The function `e` of `Separate.lean` is constructed from a triangulation `T`. Let `K i` be disjoint
subcomplexes of `T`, and let `c i` be numbers. The function `∑ v, w v * coord T x v`, where `w` is
`c i` on the vertices of `K i` and `0` on the other vertices, is equal to `c i` on `K i`. It is
affine on each simplex of `T`. Its restriction to a horizontal plane is `e`.

* `exists_height_fn`: the function `e`.
* `separate_events`: the surface of `IsFloor` is moved by a homeomorphism of distortion at most
  `5 * N * (M * R₀)`, and the new surface has the levels and the events of `Separate.lean`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T : SimplicialComplex ℝ (Sp 3)} {N R₀ : ℝ}

/-- The coordinates are affine on a simplex. -/
theorem coord_affine {s : Finset (Sp 3)} (hs : s ∈ T.faces) {x y : Sp 3}
    (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) (hy : y ∈ convexHull ℝ (s : Set (Sp 3))) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (v : Sp 3) :
    coord T (a • x + b • y) v = a * coord T x v + b * coord T y v := by
  have h1 := coord_weight hs hx
  have h2 := coord_weight hs hy
  have h : IsWeight s (fun v => a * coord T x v + b * coord T y v) (a • x + b • y) := by
    refine ⟨fun v => add_nonneg (mul_nonneg ha (h1.nonneg v)) (mul_nonneg hb (h2.nonneg v)),
      fun v hv => by rw [h1.zero v hv, h2.zero v hv]; ring, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1.sum, h2.sum]; linarith
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h1.bary, h2.bary]
  rw [coord_eq hs h]

/-- **The function `e`.** The regions `Q i`, at the height `s`, are disjoint subcomplexes of `T`.
On each simplex of `T`, the function is the combination of the barycentric coordinates with the
weights `w`, and each weight is `0` or one of the numbers `c i`. -/
theorem exists_height_fn (g : Good T N R₀) {C : Set (Sp 2)} {s : ℝ}
    (hC : ∀ p ∈ C, emb (pt p s) ∈ T.space) (cC : IsCompact C) (vC : Convex ℝ C) {r : ℕ}
    {Q : ℕ → Set (Sp 2)} {K : ℕ → SimplicialComplex ℝ (Sp 3)} (hK : ∀ i < r, (K i).faces ⊆ T.faces)
    (hKQ : ∀ i < r, (K i).space = flat (Q i) s)
    (hd : ∀ i < r, ∀ j < r, i ≠ j → Disjoint (Q i) (Q j)) {c : ℕ → ℝ} {M : ℝ}
    (hc : ∀ i < r, 0 ≤ c i ∧ c i ≤ M) (hM : 0 ≤ M) :
    ∃ e : Sp 2 → ℝ, IsPW N (M * R₀) e C ∧ (∀ p, 0 ≤ e p) ∧ (∀ i < r, ∀ p ∈ Q i, e p = c i) ∧
      ∃ w : Sp 3 → ℝ, (∀ v, w v = 0 ∨ ∃ i < r, w v = c i) ∧
        ∀ t ∈ T.faces, ∀ p : Sp 2, emb (pt p s) ∈ convexHull ℝ (t : Set (Sp 3)) →
          e p = ∑ v ∈ t, w v * coord T (emb (pt p s)) v := by
  classical
  set w : Sp 3 → ℝ := fun v => if h : ∃ i < r, {v} ∈ (K i).faces then c h.choose else 0 with hw
  have w0 : ∀ v, 0 ≤ w v ∧ w v ≤ M := fun v => by
    simp only [hw]
    split_ifs with h
    exacts [hc _ h.choose_spec.1, ⟨le_rfl, hM⟩]
  have wi : ∀ i < r, ∀ v, {v} ∈ (K i).faces → w v = c i := fun i hi v hv => by
    have h : ∃ i < r, {v} ∈ (K i).faces := ⟨i, hi, hv⟩
    have mem : ∀ j < r, {v} ∈ (K j).faces → hor v ∈ Q j := fun j hj hv => by
      have : v ∈ (K j).space := SimplicialComplex.mem_space_iff.2 ⟨_, hv, by simp⟩
      exact ((hKQ j hj).subset this).1
    simp only [hw]
    rw [dif_pos h]
    by_contra k
    exact disjoint_left.1 (hd _ h.choose_spec.1 i hi fun e => k (by rw [e]))
      (mem _ h.choose_spec.1 h.choose_spec.2) (mem i hi hv)
  set V : Finset (Sp 3) := g.fin.toFinset.biUnion id with hV
  have sV : ∀ t ∈ T.faces, t ⊆ V := fun t ht v hv =>
    Finset.mem_biUnion.2 ⟨t, g.fin.mem_toFinset.2 ht, hv⟩
  set f : Sp 3 → ℝ := fun x => ∑ v ∈ V, w v * coord T x v with hf
  have fs : ∀ t ∈ T.faces, ∀ x ∈ convexHull ℝ (t : Set (Sp 3)),
      f x = ∑ v ∈ t, w v * coord T x v := fun t ht x hx =>
    (Finset.sum_subset (sV t ht) fun v _ hv => by
      rw [coord_eq_zero ht hx hv, mul_zero]).symm
  have cR : 0 ≤ R₀ := by linarith [g.one_le']
  refine ⟨fun p => f (emb (pt p s)), ?_, fun p => Finset.sum_nonneg fun v _ =>
    mul_nonneg (w0 v).1 (coord_nonneg T _ v), fun i hi p hp => ?_, w, fun v => ?_,
    fun t ht p hp => fs t ht _ hp⟩
  · obtain ⟨ι, _, A, hA, hAT, q⟩ := isCells_faces g.fin (fun _ => True) id g.card
    have comb : ∀ (p q : Sp 2) {a b : ℝ}, a + b = 1 →
        emb (pt (a • p + b • q) s) = a • emb (pt p s) + b • emb (pt q s) := by
      intro p q a b hab
      refine sp3_ext ?_ ?_
      · rw [map_add, map_smul, map_smul, hor_emb, hor_emb, hor_emb]; rfl
      · change s = a * s + b * s
        rw [← add_mul, hab, one_mul]
    have nor : ∀ p q : Sp 2, ‖emb (pt p s) - emb (pt q s)‖ = ‖p - q‖ := fun p q => by
      rw [norm_level (x := emb (pt p s)) (y := emb (pt q s)) rfl, hor_emb, hor_emb]; rfl
    refine ⟨ι, inferInstance, fun k => {p ∈ C | emb (pt p s) ∈
      convexHull ℝ ((A k : Finset (Sp 3)) : Set (Sp 3))}, hA, ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
    · ext p
      rw [mem_iUnion]
      refine ⟨fun ⟨k, hk⟩ => hk.1, fun hp => ?_⟩
      obtain ⟨t, ht, hpt⟩ := SimplicialComplex.mem_space_iff.1 (hC p hp)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hAT.symm.subset ⟨t, ht, trivial, hpt⟩)
      exact ⟨k, hp, hk⟩
    · exact cC.inter_right (((Finset.finite_toSet _).isCompact_convexHull ℝ).isClosed.preimage
        (continuous_embpt.comp (continuous_id.prodMk continuous_const)))
    · rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ a b ha hb hab
      refine ⟨vC hp hq ha hb hab, ?_⟩
      rw [comb p q hab]
      exact convex_convexHull ℝ _ hp' hq' ha hb hab
    · rintro p ⟨hp, hp'⟩ p₂ ⟨hq, hq'⟩ a b ha hb hab
      have ht := (q k).1
      change f _ = a * f _ + b * f _
      rw [comb p p₂ hab, fs _ ht _ (convex_convexHull ℝ _ hp' hq' ha hb hab), fs _ ht _ hp',
        fs _ ht _ hq', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [coord_affine ht hp' hq' ha hb hab]; ring
    · rintro p ⟨hp, hp'⟩ p₂ ⟨hq, hq'⟩
      have ht := (q k).1
      change |f _ - f _| ≤ _
      rw [fs _ ht _ hp', fs _ ht _ hq', ← Finset.sum_sub_distrib]
      calc |∑ v ∈ A k, (w v * coord T (emb (pt p s)) v - w v * coord T (emb (pt p₂ s)) v)|
          ≤ ∑ v ∈ A k, |w v * coord T (emb (pt p s)) v - w v * coord T (emb (pt p₂ s)) v| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ A k, M * |coord T (emb (pt p s)) v - coord T (emb (pt p₂ s)) v| :=
            Finset.sum_le_sum fun v _ => by
              rw [← mul_sub, abs_mul, abs_of_nonneg (w0 v).1]
              exact mul_le_mul_of_nonneg_right (w0 v).2 (abs_nonneg _)
        _ ≤ M * (R₀ * ‖emb (pt p s) - emb (pt p₂ s)‖) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (g.ctrl _ ht _ hp' _ hq').2 hM
        _ = _ := by rw [nor]; ring
  · have hx : emb (pt p s) ∈ (K i).space := by
      rw [hKQ i hi]; exact ⟨by rw [hor_emb]; exact hp, rfl⟩
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    have ht' := hK i hi ht
    change f _ = _
    rw [fs t ht' _ hxt, Finset.sum_congr rfl fun v hv => by
      rw [wi i hi v ((K i).down_closed ht (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v))], ← Finset.mul_sum, (coord_weight ht' hxt).sum, mul_one]
  · simp only [hw]
    split_ifs with h
    exacts [Or.inr ⟨_, h.choose_spec.1, rfl⟩, Or.inl rfl]

/-- **Step 5 of Section 4 of [Alex]**, for one height `s`. The map `lft e α β` separates the
events. The function `e` is a combination of barycentric coordinates, with weights that are `0`
or one of the numbers `t i - s`. -/
theorem separate_events (g : Good T N R₀) {C : Set (Sp 2)} {Γ Γ' : Set (Sp 2)} {r : ℕ}
    {Q : ℕ → Set (Sp 2)} {X : Set (Sp 3)} {α s β M : ℝ} {t : ℕ → ℝ}
    (h : IsFloor Γ Γ' r Q X α s β t)
    (hC : ∀ p ∈ C, emb (pt p s) ∈ T.space) (cC : IsCompact C) (vC : Convex ℝ C)
    {K : ℕ → SimplicialComplex ℝ (Sp 3)} (hK : ∀ i < r, (K i).faces ⊆ T.faces)
    (hKQ : ∀ i < r, (K i).space = flat (Q i) s) (hM : 1 ≤ M) (ht : ∀ i < r, t i - s ≤ M) :
    ∃ e : Sp 2 → ℝ, (∀ lo hi : ℝ, lo ≤ α → β ≤ hi →
        IsDist (5 * N * (M * R₀)) (lft e α β) (wall C lo hi) (wall C lo hi)) ∧
      (∀ i < r, ∀ p ∈ Q i, e p = t i - s) ∧ (∀ p, 0 ≤ e p) ∧
      ∃ w : Sp 3 → ℝ, (∀ v, w v = 0 ∨ ∃ i < r, w v = t i - s) ∧
        ∀ τ ∈ T.faces, ∀ p : Sp 2, emb (pt p s) ∈ convexHull ℝ (τ : Set (Sp 3)) →
          e p = ∑ v ∈ τ, w v * coord T (emb (pt p s)) v := by
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_height_fn g hC cC vC hK hKQ h.split.disj
    (c := fun i => t i - s) (fun i hi => ⟨by linarith [h.up i hi], ht i hi⟩) (by linarith)
  exact ⟨e, fun lo hi h1 h2 => lft_isDist e1 (fun p _ => e2 p) g.one_le
    (by nlinarith [g.one_le']) h1 h2, e3, e2, e4⟩

end DetCofPos.Alexander
