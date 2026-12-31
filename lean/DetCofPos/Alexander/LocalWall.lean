import DetCofPos.Alexander.LevelDiscs

/-!
# The curves of a vertical part of a sphere

Let `S` be a triangulated sphere that is a vertical wall over `Γ` between two heights. Then `Γ` has
exactly two arms at each of its points: near this point, it is the union of two segments. The proof
uses a general point `y` of the vertical line. The point `y` is in the interior of a triangle, or of
a vertical edge, which is in exactly two triangles of `S`.

* `TwoArm X x d d'`: near `x`, the set `X` is the union of two segments, with directions `d` and
  `d'`.
* `TwoArm.degree`: a vertex with two arms is in exactly two edges.
* `exists_twoArm`: the arms of `Γ`.
* `isTwoCx_level`: a level of the wall is a graph as in `LevelDiscs`.
* `wall_discs`: the curves `Γ` are the boundaries of finitely many polygonal discs. This gives the
  conditions `disc`, `disj` and `level` of Definition 3.1 of [Alex] at one level.

That `S` is vertical near the level is an assumption. The triangulation must contain the level.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {X : Set E} {x y d d' : E}

/-- Near `x`, the set `X` is the union of two segments with directions `d` and `d'`. -/
structure TwoArm (X : Set E) (x d d' : E) : Prop where
  ne : d ≠ 0
  ne' : d' ≠ 0
  dir : ∀ r : ℝ, 0 < r → d' ≠ r • d
  arm : ∀ᶠ r : ℝ in 𝓝[≥] 0, x + r • d ∈ X
  arm' : ∀ᶠ r : ℝ in 𝓝[≥] 0, x + r • d' ∈ X
  near : ∀ᶠ y in 𝓝 x, y ∈ X → ∃ r : ℝ, 0 ≤ r ∧ (y = x + r • d ∨ y = x + r • d')

theorem TwoArm.symm (h : TwoArm X x d d') : TwoArm X x d' d := by
  refine ⟨h.ne', h.ne, fun r hr e => h.dir r⁻¹ (inv_pos.2 hr) ?_, h.arm', h.arm, ?_⟩
  · rw [e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · filter_upwards [h.near] with y hy hX
    exact (hy hX).imp fun _ h => ⟨h.1, h.2.symm⟩

/-- Near `x`, a complex is formed of the simplices that contain `x`. -/
theorem near_faces (hK : K.faces.Finite) (x : E) :
    ∀ᶠ z in 𝓝 x, z ∈ K.space → ∃ f ∈ K.faces, z ∈ convexHull ℝ (f : Set E) ∧
      x ∈ convexHull ℝ (f : Set E) := by
  have h1 : ∀ᶠ z in 𝓝 x, ∀ f ∈ K.faces, x ∉ convexHull ℝ (f : Set E) →
      z ∉ convexHull ℝ (f : Set E) := by
    rw [hK.eventually_all]
    intro f _
    by_cases h : x ∈ convexHull ℝ (f : Set E)
    · exact Eventually.of_forall fun _ k => absurd h k
    · have h2 := ((Finset.finite_toSet f).isCompact_convexHull ℝ).isClosed.isOpen_compl.mem_nhds h
      filter_upwards [h2] with z hz _ using hz
  filter_upwards [h1] with z hz hzK
  obtain ⟨f, hf, hzf⟩ := SimplicialComplex.mem_space_iff.1 hzK
  exact ⟨f, hf, hzf, not_not.1 fun k => hz f hf k hzf⟩

theorem tendsto_ray (x d : E) : Tendsto (fun r : ℝ => x + r • d) (𝓝[≥] 0) (𝓝 x) := by
  have h : Continuous fun r : ℝ => x + r • d := by fun_prop
  have h1 := h.tendsto 0
  rw [zero_smul, add_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem exists_pos {p : ℝ → Prop} (h : ∀ᶠ r : ℝ in 𝓝[≥] 0, p r) : ∃ r : ℝ, 0 < r ∧ p r := by
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, p r := h.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨r, h3, h2⟩

/-- A vector whose small multiples stay in `X` has the direction of an arm. -/
theorem TwoArm.of_ray (h : TwoArm X x d d') {u : E} (hu : u ≠ 0)
    (hX : ∀ᶠ r : ℝ in 𝓝[≥] 0, x + r • u ∈ X) : ∃ r : ℝ, 0 < r ∧ (u = r • d ∨ u = r • d') := by
  obtain ⟨t, ht, h1, h2⟩ := exists_pos (((tendsto_ray x u).eventually h.near).and hX)
  obtain ⟨r, hr, h3⟩ := h1 h2
  have key : ∀ e : E, x + t • u = x + r • e → 0 < t⁻¹ * r ∧ u = (t⁻¹ * r) • e := by
    intro e he
    have h4 : t • u = r • e := add_left_cancel he
    have h5 : u = (t⁻¹ * r) • e := by
      rw [mul_smul, ← h4, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    refine ⟨lt_of_le_of_ne (mul_nonneg (inv_nonneg.2 ht.le) hr) fun k => hu ?_, h5⟩
    rw [h5, ← k, zero_smul]
  rcases h3 with h3 | h3
  · exact ⟨_, (key d h3).1, Or.inl (key d h3).2⟩
  · exact ⟨_, (key d' h3).1, Or.inr (key d' h3).2⟩

/-- Three vertices of a simplex are not on a line. -/
theorem indep_two {f : Finset E} (hf : f ∈ K.faces) {x u v : E} (hx : x ∈ f) (hu : u ∈ f)
    (hv : v ∈ f) (h1 : u ≠ x) (h2 : v ≠ x) (h3 : u ≠ v) {a b : ℝ}
    (h : a • (u - x) + b • (v - x) = 0) : a = 0 ∧ b = 0 := by
  classical
  have h0 := affineIndependent_iff.1 (K.indep hf) Finset.univ
    (fun i => (if i.1 = x then -(a + b) else 0) + (if i.1 = u then a else 0) +
      (if i.1 = v then b else 0))
  have s1 : ∀ (F : E → ℝ), ∑ i : f, F i.1 = ∑ i ∈ f, F i := fun F => Finset.sum_coe_sort f F
  have s2 : ∀ (F : E → E), ∑ i : f, F i.1 = ∑ i ∈ f, F i := fun F => Finset.sum_coe_sort f F
  have h4 := h0 (by
      rw [s1 fun i => (if i = x then -(a + b) else 0) + (if i = u then a else 0) +
        (if i = v then b else 0)]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hx, hu, hv, if_true]; ring) (by
      rw [s2 fun i => ((if i = x then -(a + b) else 0) + (if i = u then a else 0) +
        (if i = v then b else 0)) • i]
      simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq', hx, hu,
        hv, if_true]
      rw [← h]; module)
  have h5 := h4 ⟨u, hu⟩ (Finset.mem_univ _)
  have h6 := h4 ⟨v, hv⟩ (Finset.mem_univ _)
  simp only [h1, h2, h3, h3.symm, if_true, if_false, zero_add, add_zero] at h5 h6
  exact ⟨h5, h6⟩

variable (hK : K.faces.Finite) (h : TwoArm K.space x d d') (hx : {x} ∈ K.faces)
include hK h hx

omit hK hx in
theorem TwoArm.vertex_ray {f : Finset E} (hf : f ∈ K.faces) (hxf : x ∈ f) {z : E}
    (hz : z ∈ convexHull ℝ (f : Set E)) (hzx : z ≠ x) :
    ∃ r : ℝ, 0 < r ∧ (z - x = r • d ∨ z - x = r • d') := by
  refine h.of_ray (sub_ne_zero.2 hzx) ?_
  have : ∀ᶠ r : ℝ in 𝓝[≥] 0, r ≤ 1 :=
    nhdsWithin_le_nhds (eventually_le_nhds (zero_lt_one (α := ℝ)))
  filter_upwards [this, self_mem_nhdsWithin] with r h1 h0
  exact SimplicialComplex.mem_space_iff.2 ⟨f, hf, (convex_convexHull ℝ _).add_smul_sub_mem
    (subset_convexHull ℝ _ hxf) hz ⟨h0, h1⟩⟩

omit hK hx in
/-- The simplices at `x` are at most edges. -/
theorem TwoArm.card_le {f : Finset E} (hf : f ∈ K.faces) (hxf : x ∈ f) : f.card ≤ 2 := by
  classical
  by_contra hc
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1
    (by rw [Finset.card_erase_of_mem hxf]; omega : 1 < (f.erase x).card)
  obtain ⟨u1, u2⟩ := Finset.mem_erase.1 hu
  obtain ⟨v1, v2⟩ := Finset.mem_erase.1 hv
  have ind := fun {a b : ℝ} => indep_two hf hxf u2 v2 u1 v1 huv (a := a) (b := b)
  have su := subset_convexHull ℝ (f : Set E) u2
  have sv := subset_convexHull ℝ (f : Set E) v2
  set m := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v with hm
  have sm : m ∈ convexHull ℝ (f : Set E) :=
    convex_convexHull ℝ _ su sv (by norm_num) (by norm_num) (by norm_num)
  have em : m - x = (1 / 2 : ℝ) • (u - x) + (1 / 2 : ℝ) • (v - x) := by rw [hm]; module
  have mx : m ≠ x := fun k => by
    have := (ind (a := 1 / 2) (b := 1 / 2) (by rw [← em, k, sub_self])).1
    norm_num at this
  obtain ⟨r1, p1, e1⟩ := h.vertex_ray hf hxf su u1
  obtain ⟨r2, p2, e2⟩ := h.vertex_ray hf hxf sv v1
  obtain ⟨r3, p3, e3⟩ := h.vertex_ray hf hxf sm mx
  rw [em] at e3
  have k12 : ∀ e : E, u - x = r1 • e → v - x = r2 • e → False := fun e a b => by
    refine p2.ne' (ind (a := r2) (b := -r1) ?_).1
    rw [a, b]; module
  have k13 : ∀ e : E, u - x = r1 • e → (1 / 2 : ℝ) • (u - x) + (1 / 2 : ℝ) • (v - x) = r3 • e →
      False := fun e a b => by
    have := (ind (a := r1 * (1 / 2) - r3) (b := r1 * (1 / 2)) (by
      calc _ = r1 • ((1 / 2 : ℝ) • (u - x) + (1 / 2 : ℝ) • (v - x)) - r3 • (u - x) := by module
        _ = 0 := by rw [b, a]; module)).2
    linarith
  have k23 : ∀ e : E, v - x = r2 • e → (1 / 2 : ℝ) • (u - x) + (1 / 2 : ℝ) • (v - x) = r3 • e →
      False := fun e a b => by
    have := (ind (a := r2 * (1 / 2)) (b := r2 * (1 / 2) - r3) (by
      calc _ = r2 • ((1 / 2 : ℝ) • (u - x) + (1 / 2 : ℝ) • (v - x)) - r3 • (v - x) := by module
        _ = 0 := by rw [b, a]; module)).1
    linarith
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3
  exacts [k12 _ e1 e2, k12 _ e1 e2, k13 _ e1 e3, k23 _ e2 e3, k23 _ e2 e3, k13 _ e1 e3,
    k12 _ e1 e2, k12 _ e1 e2]

/-- The edge along an arm. -/
theorem TwoArm.exists_edge [DecidableEq E] :
    ∃ w, w ≠ x ∧ {x, w} ∈ K.faces ∧ ∃ r : ℝ, 0 < r ∧ w - x = r • d := by
  obtain ⟨t, ht, h1, h2⟩ := exists_pos (((tendsto_ray x d).eventually (near_faces hK x)).and h.arm)
  obtain ⟨f, hf, hzf, hxf⟩ := h1 h2
  have hxf' : x ∈ f := by
    have h3 := K.inter_subset_convexHull hf hx ⟨hxf, subset_convexHull ℝ _ (by simp)⟩
    by_contra k
    have : (f : Set E) ∩ (({x} : Finset E) : Set E) = ∅ := by
      ext a; simp only [mem_inter_iff, Finset.mem_coe, Finset.mem_singleton, mem_empty_iff_false,
        iff_false, not_and]
      rintro ha rfl; exact k ha
    rw [this, convexHull_empty] at h3
    exact h3
  have hz : x + t • d ≠ x := fun k => by
    rw [add_eq_left, smul_eq_zero] at k
    exact k.elim ht.ne' h.ne
  have hc := h.card_le hf hxf'
  have hc2 : f.card = 2 := by
    have := Finset.card_pos.2 ⟨x, hxf'⟩
    by_contra k
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (by omega : f.card = 1)
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hzf hxf
    exact hz (hzf.trans hxf.symm)
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem hxf', hc2] :
    (f.erase x).card = 1)
  have hwf : w ∈ f.erase x := hw ▸ Finset.mem_singleton_self w
  have ef : f = {x, w} := by rw [← Finset.insert_erase hxf', hw]
  refine ⟨w, (Finset.mem_erase.1 hwf).1, ef ▸ hf, ?_⟩
  rw [ef, Finset.coe_pair, convexHull_pair, segment_eq_image'] at hzf
  obtain ⟨θ, hθ, e⟩ := hzf
  have e' : θ • (w - x) = t • d := add_left_cancel e
  have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 fun k => by
    rw [← k, zero_smul] at e'
    exact (smul_eq_zero.1 e'.symm).elim ht.ne' h.ne
  exact ⟨θ⁻¹ * t, by positivity, by
    rw [mul_smul, ← e', smul_smul, inv_mul_cancel₀ hθ0.ne', one_smul]⟩

omit hK h hx in
/-- Two edges with the same direction are equal. -/
theorem edge_unique [DecidableEq E] {w w' : E} (hw : w ≠ x) (h1 : {x, w} ∈ K.faces)
    (h2 : {x, w'} ∈ K.faces) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (e1 : w - x = r • d)
    (e2 : w' - x = r' • d) : w = w' := by
  by_contra hne
  set θ := min 1 (r' / r) with hθ
  have θ0 : 0 < θ := lt_min one_pos (by positivity)
  have θ1 : θ ≤ 1 := min_le_left _ _
  have θ2 : θ * (r / r') ≤ 1 := by
    calc θ * (r / r') ≤ (r' / r) * (r / r') := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp
  have m1 : x + θ • (w - x) ∈ convexHull ℝ (({x, w} : Finset E) : Set E) :=
    (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) ⟨θ0.le, θ1⟩
  have m2 : x + θ • (w - x) ∈ convexHull ℝ (({x, w'} : Finset E) : Set E) := by
    have : θ • (w - x) = (θ * (r / r')) • (w' - x) := by
      rw [e1, e2, smul_smul, smul_smul]; congr 1; field_simp
    rw [this]
    exact (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) ⟨by positivity, θ2⟩
  have h3 := K.inter_subset_convexHull h1 h2 ⟨m1, m2⟩
  have e : (({x, w} : Finset E) : Set E) ∩ (({x, w'} : Finset E) : Set E) = {x} := by
    ext a
    simp only [Finset.coe_pair, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      exacts [h1, h1, h2, absurd (h1.symm.trans h2) hne]
    · exact fun h => ⟨Or.inl h, Or.inl h⟩
  rw [e, convexHull_singleton, mem_singleton_iff, add_eq_left, smul_eq_zero] at h3
  exact h3.elim θ0.ne' (sub_ne_zero.2 hw)

/-- **A vertex with two arms is in exactly two edges.** -/
theorem TwoArm.degree : {e ∈ K.faces | e.card = 2 ∧ x ∈ e}.ncard = 2 := by
  classical
  obtain ⟨w, w1, w2, r, hr, e1⟩ := h.exists_edge hK hx
  obtain ⟨w', w1', w2', r', hr', e1'⟩ := h.symm.exists_edge hK hx
  have hne : w ≠ w' := by
    rintro rfl
    refine h.dir (r'⁻¹ * r) (by positivity) ?_
    rw [mul_smul, ← e1, e1', smul_smul, inv_mul_cancel₀ hr'.ne', one_smul]
  refine ncard_eq_two.2 ⟨{x, w}, {x, w'}, fun k => ?_, ?_⟩
  · have : w ∈ ({x, w'} : Finset E) := k ▸ by simp
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim w1 hne
  ext f
  rw [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hf, hc, hxf⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem hxf, hc] :
      (f.erase x).card = 1)
    have haf : a ∈ f.erase x := ha ▸ Finset.mem_singleton_self a
    obtain ⟨a1, a2⟩ := Finset.mem_erase.1 haf
    have ef : f = {x, a} := by rw [← Finset.insert_erase hxf, ha]
    obtain ⟨ρ, hρ, k | k⟩ := h.vertex_ray hf hxf (subset_convexHull ℝ _ a2) a1
    · left; rw [ef, edge_unique a1 (ef ▸ hf) w2 hρ hr k e1]
    · right; rw [ef, edge_unique a1 (ef ▸ hf) w2' hρ hr' k e1']
  · rintro (rfl | rfl)
    · exact ⟨w2, Finset.card_pair w1.symm, by simp⟩
    · exact ⟨w2', Finset.card_pair w1'.symm, by simp⟩

end General

/-! ### The general point of a vertical line -/

section Wall

variable {T S Λ : SimplicialComplex ℝ (Sp 3)} {Γ C : Set (Sp 2)} {a b s : ℝ} {p : Sp 2}

/-- The vertical unit vector. -/
def ev : Sp 3 := ![0, 0, 1]

theorem hor_ev : hor ev = 0 := by ext i; fin_cases i <;> rfl

theorem ev_two : ev 2 = 1 := rfl

/-- A general point of a vertical line is not in a simplex with at most two vertices, except in a
vertical edge. -/
theorem exists_height (hS : S.faces.Finite) (p : Sp 2) (hab : a < b) : ∃ t ∈ Ioo a b,
    ∀ f ∈ S.faces, f.card ≤ 2 → lifted t p ∈ convexHull ℝ (f : Set (Sp 3)) →
      f.card = 2 ∧ ∀ v ∈ f, hor v = p := by
  classical
  let bad : Finset (Sp 3) → Set ℝ := fun f => {t | lifted t p ∈ convexHull ℝ (f : Set (Sp 3))}
  have hfin : (⋃ f ∈ {f ∈ S.faces | (bad f).Subsingleton}, bad f).Finite :=
    (hS.subset fun _ h => h.1).biUnion fun f hf => hf.2.finite
  obtain ⟨t, ht, htb⟩ := ((Ioo_infinite hab).sdiff hfin).nonempty
  refine ⟨t, ht, fun f hf hc hpf => ?_⟩
  have h1 : ¬ (bad f).Subsingleton := fun k => htb (mem_iUnion₂.2 ⟨f, ⟨hf, k⟩, hpf⟩)
  rw [not_subsingleton_iff] at h1
  obtain ⟨t₁, h1, t₂, h2, hne⟩ := h1
  have h1 : lifted t₁ p ∈ convexHull ℝ (f : Set (Sp 3)) := h1
  have h2 : lifted t₂ p ∈ convexHull ℝ (f : Set (Sp 3)) := h2
  have h0 := Finset.card_pos.2 (S.nonempty_of_mem_faces hf)
  have hc2 : f.card = 2 := by
    by_contra k
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (by omega : f.card = 1)
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at h1 h2
    exact hne (congrFun (h1.trans h2.symm) 2)
  refine ⟨hc2, ?_⟩
  obtain ⟨u, v, -, rfl⟩ := Finset.card_eq_two.1 hc2
  rw [Finset.coe_pair, convexHull_pair, segment_eq_image'] at h1 h2
  obtain ⟨θ₁, -, e1⟩ := h1
  obtain ⟨θ₂, -, e2⟩ := h2
  have k1 := congrArg hor e1
  have k2 := congrArg hor e2
  rw [hor_lifted, map_add, map_smul, map_sub] at k1 k2
  have hθ : θ₁ ≠ θ₂ := fun k => by
    rw [k, e2] at e1; exact hne (congrFun e1 2).symm
  have k3 : (θ₁ - θ₂) • (hor v - hor u) = 0 := by
    rw [sub_smul, sub_eq_zero]; exact add_left_cancel (k1.trans k2.symm)
  have k4 := (smul_eq_zero.1 k3).resolve_left (sub_ne_zero.2 hθ)
  rw [k4, smul_zero, add_zero] at k1
  intro w hw
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact k1
  · rw [Finset.mem_singleton.1 hw, sub_eq_zero.1 k4, k1]

/-- If all the weights of `y` are positive, `y` can be moved away from a vertex. -/
theorem ray_back {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Finset E} {w : E → ℝ}
    {y v : E} (h : IsWeight f w y) (hv : v ∈ f) (hw : 0 < w v) :
    ∀ᶠ r : ℝ in 𝓝[≥] 0, y - r • (v - y) ∈ convexHull ℝ (f : Set E) := by
  classical
  have h1 : ∀ᶠ r : ℝ in 𝓝[≥] 0, r < w v := nhdsWithin_le_nhds (eventually_lt_nhds hw)
  filter_upwards [h1, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 ≤ r := hr0
  refine IsWeight.mem (w := fun i => (1 + r) * w i - if i = v then r else 0)
    ⟨fun i => ?_, fun i hi => ?_, ?_, ?_⟩
  · have := h.nonneg i
    by_cases e : i = v
    · subst e; rw [if_pos rfl]; nlinarith
    · rw [if_neg e]; nlinarith
  · have e : i ≠ v := fun e => hi (e ▸ hv)
    rw [h.zero i hi, if_neg e]; ring
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h.sum, Finset.sum_ite_eq' f v, if_pos hv]; ring
  · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h.bary, ite_smul,
      zero_smul, Finset.sum_ite_eq', if_pos hv]
    module

/-- The horizontal projection of a triangle with a vertical direction is on a line. -/
theorem hor_line {f : Finset (Sp 3)} (hf : f ∈ S.faces) (h3 : f.card = 3) {y z : Sp 3}
    (hy : y ∈ convexHull ℝ (f : Set (Sp 3))) (hz : z ∈ convexHull ℝ (f : Set (Sp 3)))
    (hyz : y ≠ z) (hh : hor y = hor z) :
    ∃ v ∈ f, hor v ≠ hor y ∧ ∀ x ∈ convexHull ℝ (f : Set (Sp 3)), ∃ m : ℝ,
      hor x - hor y = m • (hor v - hor y) := by
  set W := vectorSpan ℝ (f : Set (Sp 3)) with hW
  have hWd : Module.finrank ℝ W = 2 := by
    have h1 := (S.indep hf).finrank_vectorSpan (n := 2) (by rw [Fintype.card_coe, h3])
    have h2 : vectorSpan ℝ (range ((↑) : f → Sp 3)) = W := by
      rw [hW]; congr 1; exact Subtype.range_coe
    rw [← h2]; exact h1
  have mem : ∀ x ∈ convexHull ℝ (f : Set (Sp 3)), x - y ∈ W := fun x hx => by
    have h1 := vsub_mem_vectorSpan ℝ hx hy
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan] at h1
    exact h1
  let φ : W →ₗ[ℝ] Sp 2 := (hor : Sp 3 →ₗ[ℝ] Sp 2).comp W.subtype
  have hφ : ∀ w : W, φ w = hor w.1 := fun _ => rfl
  have rk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hWd] at rk
  have ker1 : 1 ≤ Module.finrank ℝ (LinearMap.ker φ) := by
    rw [Nat.one_le_iff_ne_zero]
    intro k
    have h1 := Submodule.finrank_eq_zero.1 k
    have h2 : (⟨z - y, mem z hz⟩ : W) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, hφ, map_sub, hh, sub_self]
    rw [h1, Submodule.mem_bot] at h2
    exact hyz (sub_eq_zero.1 (congrArg Subtype.val h2)).symm
  have hv : ∃ v ∈ f, hor v ≠ hor y := by
    by_contra k
    push Not at k
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 h3
    have e : ∀ x ∈ ({u, v, w} : Finset (Sp 3)), x - u = (x 2 - u 2) • ev := fun x hx => by
      refine sp3_ext ?_ ?_
      · rw [map_sub, map_smul, hor_ev, smul_zero, k x hx, k u (by simp), sub_self]
      · change x 2 - u 2 = (x 2 - u 2) * ev 2; rw [ev_two, mul_one]
    have := (indep_two hf (x := u) (u := v) (v := w) (by simp) (by simp) (by simp) huv.symm
      huw.symm hvw (a := w 2 - u 2) (b := -(v 2 - u 2)) (by
        rw [e v (by simp), e w (by simp)]; module)).1
    exact huw (sub_eq_zero.1 (by rw [e w (by simp), this, zero_smul])).symm
  obtain ⟨v, hvf, hv⟩ := hv
  refine ⟨v, hvf, hv, fun x hx => ?_⟩
  have mv := mem v (subset_convexHull ℝ _ hvf)
  have r1 : (⟨hor v - hor y, ⟨v - y, mv⟩, by rw [hφ, map_sub]⟩ : LinearMap.range φ) ≠ 0 :=
    fun k => hv (sub_eq_zero.1 (congrArg Subtype.val k))
  have r2 : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    have : Module.finrank ℝ (LinearMap.range φ) ≠ 0 := fun k => by
      have h1 := Submodule.finrank_eq_zero.1 k
      have h2 : hor v - hor y ∈ LinearMap.range φ := ⟨⟨v - y, mv⟩, by rw [hφ, map_sub]⟩
      rw [h1, Submodule.mem_bot] at h2
      exact hv (sub_eq_zero.1 h2)
    omega
  obtain ⟨m, hm⟩ := (finrank_eq_one_iff_of_nonzero' _ r1).1 r2
    ⟨hor x - hor y, ⟨x - y, mem x hx⟩, by rw [hφ, map_sub]⟩
  exact ⟨m, (congrArg Subtype.val hm).symm⟩

/-- **The arms of the curves.** -/
theorem exists_twoArm (hT : T.faces.Finite) (σ : IsSphCx T S) (hab : a < b)
    (hw : ∀ z : Sp 3, a < z 2 → z 2 < b → (z ∈ S.space ↔ hor z ∈ Γ)) (hp : p ∈ Γ) :
    ∃ d d', TwoArm Γ p d d' := by
  classical
  have hS := hT.subset σ.sub
  obtain ⟨t, ht, gen⟩ := exists_height hS p hab
  set y := lifted t p with hy
  have hy2 : y 2 = t := rfl
  have hyp : hor y = p := hor_lifted p
  have hyS : y ∈ S.space := (hw y ht.1 ht.2).2 (hyp ▸ hp)
  -- near `p`, the points of `Γ` are the points of `S` near `y`
  have slab : ∀ᶠ z : Sp 3 in 𝓝 y, a < z 2 ∧ z 2 < b :=
    ((continuous_apply 2).tendsto y).eventually (Ioo_mem_nhds ht.1 ht.2)
  have lift : ∀ {P : Sp 3 → Prop}, (∀ᶠ z in 𝓝 y, P z) → ∀ᶠ q in 𝓝 p, P (lifted t q) :=
    fun h => (continuous_lifted.tendsto p).eventually h
  have ray : ∀ u : Sp 3, (∀ᶠ r : ℝ in 𝓝[≥] 0, y + r • u ∈ S.space) →
      ∀ᶠ r : ℝ in 𝓝[≥] 0, p + r • hor u ∈ Γ := fun u hu => by
    filter_upwards [hu, (tendsto_ray y u).eventually slab] with r h1 h2
    have := (hw _ h2.1 h2.2).1 h1
    rwa [map_add, map_smul, hyp] at this
  have tow : ∀ f ∈ S.faces, y ∈ convexHull ℝ (f : Set (Sp 3)) → ∀ v ∈ f,
      ∀ᶠ r : ℝ in 𝓝[≥] 0, y + r • (v - y) ∈ S.space := fun f hf hyf v hv => by
    have : ∀ᶠ r : ℝ in 𝓝[≥] 0, r ≤ 1 :=
      nhdsWithin_le_nhds (eventually_le_nhds (zero_lt_one (α := ℝ)))
    filter_upwards [this, self_mem_nhdsWithin] with r h1 h0
    exact SimplicialComplex.mem_space_iff.2 ⟨f, hf, (convex_convexHull ℝ _).add_smul_sub_mem hyf
      (subset_convexHull ℝ _ hv) ⟨h0, h1⟩⟩
  obtain ⟨f, hf, cw, hpos⟩ := exists_carrier hyS
  have hyf := cw.mem
  have carr : ∀ g ∈ S.faces, y ∈ convexHull ℝ (g : Set (Sp 3)) → f ⊆ g := fun g hg hyg v hv => by
    by_contra k
    exact ((hpos v).2 hv).ne' (coord_eq_zero hg hyg k)
  have hc3 := σ.card_le hf
  by_cases h3 : f.card = 3
  · -- the point is in the interior of a triangle
    have nf : ∀ᶠ z in 𝓝 y, z ∈ S.space → z ∈ convexHull ℝ (f : Set (Sp 3)) := by
      filter_upwards [near_faces hS y] with z hz hzS
      obtain ⟨g, hg, h1, h2⟩ := hz hzS
      rwa [σ.maximal h3 g hg (carr g hg h2)] at h1
    obtain ⟨β, hβ, b1, b2⟩ := exists_pos (((tendsto_ray y ev).eventually nf).and
      ((tendsto_ray y ev).eventually slab))
    have hb : hor (y + β • ev) = hor y := by rw [map_add, map_smul, hor_ev, smul_zero, add_zero]
    have b3 := b1 ((hw _ b2.1 b2.2).2 (by rw [hb, hyp]; exact hp))
    obtain ⟨v, hvf, hv, line⟩ := hor_line hf h3 hyf b3 (fun k => by
      have := congrFun k 2
      change y 2 = y 2 + β * ev 2 at this
      rw [ev_two] at this; linarith) hb.symm
    rw [hyp] at hv line
    refine ⟨hor v - p, -(hor v - p), sub_ne_zero.2 hv, neg_ne_zero.2 (sub_ne_zero.2 hv),
      fun r hr k => ?_, ?_, ?_, ?_⟩
    · have : (r + 1) • (hor v - p) = 0 := by rw [add_smul, ← k]; module
      exact (smul_eq_zero.1 this).elim (fun k' => by linarith) (sub_ne_zero.2 hv)
    · have := ray _ (tow f hf hyf v hvf)
      rwa [map_sub, hyp] at this
    · have h1 : ∀ᶠ r : ℝ in 𝓝[≥] 0, y + r • (-(v - y)) ∈ S.space := by
        filter_upwards [ray_back cw hvf ((hpos v).2 hvf)] with r hr
        rw [smul_neg, ← sub_eq_add_neg]
        exact SimplicialComplex.mem_space_iff.2 ⟨f, hf, hr⟩
      have := ray _ h1
      rwa [map_neg, map_sub, hyp] at this
    · filter_upwards [lift nf, lift slab] with q h1 h2 hq
      obtain ⟨m, hm⟩ := line _ (h1 ((hw _ h2.1 h2.2).2 (by rwa [hor_lifted])))
      rw [hor_lifted] at hm
      rcases le_total 0 m with h | h
      · exact ⟨m, h, Or.inl (by rw [← hm]; abel)⟩
      · exact ⟨-m, neg_nonneg.2 h, Or.inr (by rw [smul_neg, neg_smul, neg_neg, ← hm]; abel)⟩
  · -- the point is in a vertical edge
    obtain ⟨h2, vert⟩ := gen f hf (by omega) hyf
    obtain ⟨τ, τ', hne, two⟩ := σ.two_tri hT hf h2
    -- a triangle at the edge has a third vertex
    have third : ∀ g ∈ S.faces, g.card = 3 → f ⊆ g → ∃ c ∈ g, hor c ≠ p ∧
        ∀ x ∈ convexHull ℝ (g : Set (Sp 3)), ∃ m : ℝ, 0 ≤ m ∧ hor x - p = m • (hor c - p) := by
      intro g hg hg3 hfg
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1
        (by rw [Finset.card_sdiff_of_subset hfg, h2, hg3] : (g \ f).card = 1)
      have hcg : c ∈ g \ f := hc ▸ Finset.mem_singleton_self c
      obtain ⟨c1, c2⟩ := Finset.mem_sdiff.1 hcg
      have hyg := hull_mono hfg hyf
      have oth : ∀ w ∈ g, w ≠ c → hor w = p := fun w hw' hwc => vert w (by
        by_contra k
        exact hwc (Finset.mem_singleton.1 (hc ▸ Finset.mem_sdiff.2 ⟨hw', k⟩)))
      have comb : ∀ x ∈ convexHull ℝ (g : Set (Sp 3)), ∃ m : ℝ, 0 ≤ m ∧
          hor x - p = m • (hor c - p) := fun x hx => by
        obtain ⟨w, wx⟩ := exists_isWeight hx
        refine ⟨w c, wx.nonneg c, ?_⟩
        calc hor x - p = ∑ i ∈ g, w i • (hor i - p) := by
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, wx.sum, one_smul]
              rw [← wx.bary, map_sum]; simp only [map_smul]
          _ = w c • (hor c - p) := Finset.sum_eq_single c (fun i hi hic => by
              rw [oth i hi hic, sub_self, smul_zero]) fun k => absurd c1 k
      refine ⟨c, c1, fun hcp => ?_, comb⟩
      have hall : ∀ w ∈ g, hor w = p := fun w hw' => by
        by_cases k : w = c
        · rw [k, hcp]
        · exact oth w hw' k
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h2
      have hu : u ∈ g := hfg (by simp)
      have hv : v ∈ g := hfg (by simp)
      have huc : c ≠ u := fun k => c2 (by simp [k])
      have hvc : v ≠ c := fun k => c2 (by simp [k])
      have e : ∀ x ∈ g, x - u = (x 2 - u 2) • ev := fun x hx => by
        refine sp3_ext ?_ ?_
        · rw [map_sub, map_smul, hor_ev, smul_zero, hall x hx, hall u hu, sub_self]
        · change x 2 - u 2 = (x 2 - u 2) * ev 2; rw [ev_two, mul_one]
      have := (indep_two hg hu hv c1 huv.symm huc hvc (a := c 2 - u 2) (b := -(v 2 - u 2)) (by
          rw [e v hv, e c c1]; module)).1
      exact huc (sub_eq_zero.1 (by rw [e c c1, this, zero_smul]))
    obtain ⟨t1, t2, t3⟩ := (two τ).2 (Or.inl rfl)
    obtain ⟨t1', t2', t3'⟩ := (two τ').2 (Or.inr rfl)
    obtain ⟨c, c1, c2, c3⟩ := third τ t1 t2 t3
    obtain ⟨c', c1', c2', c3'⟩ := third τ' t1' t2' t3'
    have yτ := hull_mono t3 hyf
    have yτ' := hull_mono t3' hyf
    -- a vertical displacement of `y` stays in the edge
    have vmove : ∀ᶠ h : ℝ in 𝓝 0, y + h • ev ∈ convexHull ℝ (f : Set (Sp 3)) := by
      obtain ⟨u, hu⟩ := S.nonempty_of_mem_faces hf
      have hyu : y ≠ u := fun k => by
        have h5 := (gen {u} (singleton_mem_faces hf hu) (by simp)
          (by rw [k]; exact subset_convexHull ℝ _ (by simp))).1
        simp at h5
      have eu : u - y = (u 2 - y 2) • ev := by
        refine sp3_ext ?_ ?_
        · rw [map_sub, map_smul, hor_ev, smul_zero, vert u hu, hyp, sub_self]
        · change u 2 - y 2 = (u 2 - y 2) * ev 2; rw [ev_two, mul_one]
      set k := u 2 - y 2 with hk
      have k0 : k ≠ 0 := fun k0 => hyu (by
        rw [k0, zero_smul] at eu; exact (sub_eq_zero.1 eu).symm)
      obtain ⟨ε, hε, e1, e2⟩ := exists_pos ((ray_back cw hu ((hpos u).2 hu)).and
        (nhdsWithin_le_nhds (eventually_le_nhds (zero_lt_one (α := ℝ)))))
      have e3 : y + ε • (u - y) ∈ convexHull ℝ (f : Set (Sp 3)) :=
        (convex_convexHull ℝ _).add_smul_sub_mem hyf (subset_convexHull ℝ _ hu) ⟨hε.le, e2⟩
      have hd : 0 < ε * |k| := mul_pos hε (abs_pos.2 k0)
      have h6 : ∀ᶠ h : ℝ in 𝓝 0, |h| < ε * |k| := by
        have := (continuous_abs (G := ℝ)).tendsto 0
        rw [abs_zero] at this
        exact this.eventually (eventually_lt_nhds hd)
      filter_upwards [h6] with h hh
      have hθ : |h / (ε * k)| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos hε]; exact (div_le_one hd).2 hh.le
      obtain ⟨q1, q2⟩ := abs_le.1 hθ
      set θ := h / (ε * k) with hθd
      have e4 : y + h • ev = ((1 + θ) / 2) • (y + ε • (u - y)) +
          ((1 - θ) / 2) • (y - ε • (u - y)) := by
        have : h = θ * (ε * k) := by rw [hθd]; field_simp
        rw [eu, this]; module
      rw [e4]
      exact convex_convexHull ℝ _ e3 e1 (by linarith) (by linarith) (by ring)
    refine ⟨hor c - p, hor c' - p, sub_ne_zero.2 c2, sub_ne_zero.2 c2', fun r hr k => ?_, ?_, ?_,
      ?_⟩
    · -- the two triangles are not on the same side
      have h4 : ∀ᶠ θ : ℝ in 𝓝[≥] 0, y + (θ * (r * (c 2 - y 2) - (c' 2 - y 2)) / (1 - θ)) • ev ∈
          convexHull ℝ (f : Set (Sp 3)) := by
        have h5 : Tendsto (fun θ : ℝ => θ * (r * (c 2 - y 2) - (c' 2 - y 2)) / (1 - θ))
            (𝓝 0) (𝓝 0) := by
          have : ContinuousAt (fun θ : ℝ => θ * (r * (c 2 - y 2) - (c' 2 - y 2)) / (1 - θ)) 0 :=
            ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
          have h6 := this.tendsto
          simpa only [zero_mul, zero_div] using h6
        exact nhdsWithin_le_nhds (h5.eventually vmove)
      have h5 : ∀ᶠ θ : ℝ in 𝓝[≥] 0, θ < 1 ∧ θ * r < 1 := by
        refine nhdsWithin_le_nhds ((eventually_lt_nhds one_pos).and ?_)
        have : Tendsto (fun θ : ℝ => θ * r) (𝓝 0) (𝓝 0) := by
          have h6 := (continuous_mul_const r).tendsto 0
          rwa [zero_mul] at h6
        exact this.eventually (eventually_lt_nhds one_pos)
      obtain ⟨θ, θ0, e1, θ1, θ2⟩ := exists_pos (h4.and h5)
      set h := θ * (r * (c 2 - y 2) - (c' 2 - y 2)) / (1 - θ) with hh
      have z1 : y + (θ * r) • (c - y) ∈ convexHull ℝ (τ : Set (Sp 3)) :=
        (convex_convexHull ℝ _).add_smul_sub_mem yτ (subset_convexHull ℝ _ c1)
          ⟨by positivity, θ2.le⟩
      have z2 : (1 - θ) • (y + h • ev) + θ • c' ∈ convexHull ℝ (τ' : Set (Sp 3)) :=
        convex_convexHull ℝ _ (hull_mono t3' e1) (subset_convexHull ℝ _ c1') (by linarith) θ0.le
          (by ring)
      have hz : y + (θ * r) • (c - y) = (1 - θ) • (y + h • ev) + θ • c' := by
        refine sp3_ext ?_ ?_
        · simp only [map_add, map_smul, map_sub, hor_ev, smul_zero, add_zero, hyp]
          have : hor c' = p + r • (hor c - p) := by rw [← k]; abel
          rw [this]; module
        · change y 2 + (θ * r) * (c 2 - y 2) = (1 - θ) * (y 2 + h * ev 2) + θ * c' 2
          have : (1 - θ) * h = θ * (r * (c 2 - y 2) - (c' 2 - y 2)) := by
            rw [hh]; field_simp [(by linarith : (1 - θ) ≠ 0)]
          rw [ev_two, mul_one, mul_add, this]; ring
      have h6 := S.inter_subset_convexHull t1 t1' ⟨z1, hz ▸ z2⟩
      rw [← Finset.coe_inter] at h6
      have h7 : τ ∩ τ' = f := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_inter t3 t3') ?_).symm
        rw [h2]
        by_contra k'
        have k0 := Finset.card_le_card (Finset.inter_subset_left (s₁ := τ) (s₂ := τ'))
        have k1 : (τ ∩ τ').card = 3 := by omega
        have k2 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := τ) (s₂ := τ'))
          (by omega)
        have k3 := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := τ) (s₂ := τ'))
          (by omega)
        exact hne (k2.symm.trans k3)
      rw [h7] at h6
      have h8 : hor (y + (θ * r) • (c - y)) = p := by
        have : convexHull ℝ (f : Set (Sp 3)) ⊆ hor ⁻¹' {p} :=
          convexHull_min (fun v hv => vert v hv)
            ((convex_singleton p).linear_preimage (hor : Sp 3 →ₗ[ℝ] Sp 2))
        exact this h6
      rw [map_add, map_smul, map_sub, hyp, add_eq_left, smul_eq_zero] at h8
      exact h8.elim (by positivity) (sub_ne_zero.2 c2)
    · have := ray _ (tow τ t1 yτ c c1)
      rwa [map_sub, hyp] at this
    · have := ray _ (tow τ' t1' yτ' c' c1')
      rwa [map_sub, hyp] at this
    · filter_upwards [lift (near_faces hS y), lift slab] with q h1 h4 hq
      obtain ⟨g, hg, z1, z2⟩ := h1 ((hw _ h4.1 h4.2).2 (by rwa [hor_lifted]))
      obtain ⟨g', hg', hg3, hgg⟩ := σ.exists_tri hT hg
      have z3 := hull_mono hgg z1
      rcases (two g').1 ⟨hg', hg3, (carr g hg z2).trans hgg⟩ with rfl | rfl
      · obtain ⟨m, m0, hm⟩ := c3 _ z3
        rw [hor_lifted] at hm
        exact ⟨m, m0, Or.inl (by rw [← hm]; abel)⟩
      · obtain ⟨m, m0, hm⟩ := c3' _ z3
        rw [hor_lifted] at hm
        exact ⟨m, m0, Or.inr (by rw [← hm]; abel)⟩

/-- **A level of a vertical wall is a graph whose vertices are in two edges.** -/
theorem isTwoCx_level (hT : T.faces.Finite) (σ : IsSphCx T S)
    (hw : ∀ z : Sp 3, a < z 2 → z 2 < b → (z ∈ S.space ↔ hor z ∈ Γ)) (hs : s ∈ Ioo a b)
    (hΛS : Λ.faces ⊆ S.faces) (hΛ : ∀ x, x ∈ Λ.space ↔ x ∈ S.space ∧ x 2 = s) : IsTwoCx Λ := by
  classical
  have hfin : Λ.faces.Finite := hT.subset (hΛS.trans σ.sub)
  have arm : ∀ x ∈ Λ.space, ∃ d d', TwoArm Λ.space x d d' := by
    intro x hx
    obtain ⟨hxS, hxs⟩ := (hΛ x).1 hx
    have mem : ∀ q, lifted s q ∈ Λ.space ↔ q ∈ Γ := fun q => by
      rw [hΛ, hw _ hs.1 hs.2, hor_lifted]; exact and_iff_left rfl
    have hp : hor x ∈ Γ := (hw x (hxs ▸ hs.1) (hxs ▸ hs.2)).1 hxS
    obtain ⟨d, d', h⟩ := exists_twoArm hT σ (hs.1.trans hs.2) hw hp
    have lin : ∀ (r : ℝ) (e : Sp 2), lifted s (hor x + r • e) = x + r • lifted 0 e := by
      intro r e
      refine sp3_ext ?_ ?_
      · rw [hor_lifted, map_add, map_smul, hor_lifted]
      · change s = x 2 + r * 0; rw [mul_zero, add_zero, hxs]
    have nz : ∀ e : Sp 2, e ≠ 0 → lifted 0 e ≠ 0 := fun e he k => he (by
      rw [← hor_lifted (s := 0) e, k, map_zero])
    refine ⟨lifted 0 d, lifted 0 d', nz _ h.ne, nz _ h.ne', fun r hr k => h.dir r hr ?_, ?_, ?_, ?_⟩
    · rw [← hor_lifted (s := 0) d', k, map_smul, hor_lifted]
    · filter_upwards [h.arm] with r hr
      rw [← lin]; exact (mem _).2 hr
    · filter_upwards [h.arm'] with r hr
      rw [← lin]; exact (mem _).2 hr
    · filter_upwards [(hor.continuous.tendsto x).eventually h.near] with y hy hyΛ
      have hys := ((hΛ y).1 hyΛ).2
      obtain ⟨r, hr, k⟩ := hy ((mem _).1 (by rw [lifted_hor hys]; exact hyΛ))
      refine ⟨r, hr, k.imp (fun k => ?_) fun k => ?_⟩ <;>
        rw [← lin, ← k, lifted_hor hys]
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hxf⟩ := Λ.nonempty_of_mem_faces hf
    obtain ⟨d, d', h⟩ := arm x (Λ.subset_space hf hxf)
    have hx := singleton_mem_faces hf hxf
    have h0 := Finset.card_pos.2 ⟨x, hxf⟩
    have h1 := h.card_le hf hxf
    by_cases h2 : f.card = 2
    · exact ⟨f, hf, h2, subset_rfl⟩
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (by omega : f.card = 1)
      obtain rfl := Finset.mem_singleton.1 hxf
      obtain ⟨w, w1, w2, -⟩ := h.exists_edge hfin hx
      exact ⟨_, w2, Finset.card_pair w1.symm, by simp⟩
  · obtain ⟨d, d', h⟩ := arm x (Λ.subset_space hx (by simp))
    exact h.degree hfin hx

/-- **The curves of a vertical level bound polygonal discs.** The sphere `S'` has the horizontal
face `flat C s`, for instance the boundary of a box (`isFace_boxShell`). -/
theorem wall_discs {S' : SimplicialComplex ℝ (Sp 3)} (hT : T.faces.Finite) (σ : IsSphCx T S)
    (hw : ∀ z : Sp 3, a < z 2 → z 2 < b → (z ∈ S.space ↔ hor z ∈ Γ)) (hs : s ∈ Ioo a b)
    (hΛS : Λ.faces ⊆ S.faces) (hΛ : ∀ x, x ∈ Λ.space ↔ x ∈ S.space ∧ x 2 = s)
    (σ' : IsSphCx T S') (h : IsFace S'.space C s) (hC : Γ ⊆ interior C) :
    ∃ F : Finset (Set (Sp 2)), (∀ P ∈ F, IsPlaneDisc P ∧ P ⊆ interior C ∧ HasDisc T P s) ∧
      (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (frontier P) (frontier Q)) ∧
      Γ = {p | ∃ P ∈ F, p ∈ frontier P} := by
  have sub : Λ.space ⊆ flat (interior C) s := fun x hx => by
    obtain ⟨h1, h2⟩ := (hΛ x).1 hx
    exact ⟨hC ((hw x (h2 ▸ hs.1) (h2 ▸ hs.2)).1 h1), h2⟩
  obtain ⟨F, F1, F2, F3⟩ := level_discs hT σ' h (isTwoCx_level hT σ hw hs hΛS hΛ)
    (fun f hf => mem_of_bar σ'.sub (σ.sub (hΛS hf))
      (h.sub ⟨interior_subset (sub (bar_mem_space hf)).1, (sub (bar_mem_space hf)).2⟩)) sub
  refine ⟨F, F1, F2, ?_⟩
  ext p
  have e : lifted s p ∈ Λ.space ↔ p ∈ Γ := by
    rw [hΛ, hw _ hs.1 hs.2, hor_lifted]; exact and_iff_left rfl
  rw [← e, F3]
  exact ⟨fun k => by have := k.1; rwa [hor_lifted] at this, fun k => ⟨by rwa [hor_lifted], rfl⟩⟩

end Wall

end DetCofPos.Alexander
