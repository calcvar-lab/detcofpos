import DetCofPos.Alexander.Test
import DetCofPos.Disc.Local

/-!
# Charts of polygonal arcs and of a triangle

Preparation of Lemma 2.1 of [Alex]. `K` is a simplicial complex in a normed space.

* `Ctrl K R t`: on the simplex `t`, the distance and the `ℓ¹` distance of the barycentric
  coordinates are comparable, with constant `R`.
* `chainE l`: the edges of the path that visits the vertices of the list `l`.
* `exists_pathChart`: such a path has a chart onto `[-1, 1]`, of distortion `2 R M ^ 2` if it has at
  most `M` edges.
* `filled_triangle`: a triangle is `Filled`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {R : ℝ}

/-- The norm on `t` and the `ℓ¹` distance of the barycentric coordinates are comparable. -/
def Ctrl (K : SimplicialComplex ℝ E) (R : ℝ) (t : Finset E) : Prop :=
  ∀ x ∈ convexHull ℝ (t : Set E), ∀ y ∈ convexHull ℝ (t : Set E),
    ‖x - y‖ ≤ R * ∑ v ∈ t, |coord K x v - coord K y v| ∧
    ∑ v ∈ t, |coord K x v - coord K y v| ≤ R * ‖x - y‖

theorem hull_mono {s t : Finset E} (h : s ⊆ t) :
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.2 h)

theorem Ctrl.face {s t : Finset E} (h : Ctrl K R t) (hs : s ∈ K.faces) (hst : s ⊆ t) :
    Ctrl K R s := by
  intro x hx y hy
  have e : ∑ v ∈ s, |coord K x v - coord K y v| = ∑ v ∈ t, |coord K x v - coord K y v| :=
    Finset.sum_subset hst fun v _ hv => by
      rw [coord_eq_zero hs hx hv, coord_eq_zero hs hy hv, sub_zero, abs_zero]
  rw [e]
  exact h x (hull_mono hst hx) y (hull_mono hst hy)

theorem mem_hull_of_coord {s t : Finset E} (ht : t ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (t : Set E)) (hst : s ⊆ t) (h0 : ∀ v ∈ t, v ∉ s → coord K x v = 0) :
    x ∈ convexHull ℝ (s : Set E) := by
  have h := coord_weight ht hx
  refine Finset.mem_convexHull'.2 ⟨coord K x, fun v _ => h.nonneg v, ?_, ?_⟩
  · rw [← h.sum]; exact Finset.sum_subset hst h0
  · refine Eq.trans ?_ h.bary
    exact Finset.sum_subset hst fun v hv hv' => by rw [h0 v hv hv', zero_smul]

theorem isPolyNorm_real : IsPolyNorm 2 ℝ := by
  refine ⟨le_rfl, Bool, inferInstance, fun s => if s then Icc 0 1 else Icc (-1) 0, by simp, ?_, ?_⟩
  · ext x
    rw [mem_iUnion, mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    constructor
    · rintro ⟨_ | _, h⟩
      · have h' : x ∈ Icc (-1 : ℝ) 0 := h
        exact ⟨h'.1, by linarith [h'.2]⟩
      · have h' : x ∈ Icc (0 : ℝ) 1 := h
        exact ⟨by linarith [h'.1], h'.2⟩
    · intro h
      rcases le_total 0 x with h0 | h0
      · exact ⟨true, (⟨h0, h.2⟩ : x ∈ Icc (0 : ℝ) 1)⟩
      · exact ⟨false, (⟨h.1, h0⟩ : x ∈ Icc (-1 : ℝ) 0)⟩
  · rintro (_ | _)
    · refine ⟨isCompact_Icc, convex_Icc _ _, ?_⟩
      intro x hx y hy a b ha hb hab
      have h := (convex_Icc (-1 : ℝ) 0) hx hy ha hb hab
      simp only [Real.norm_eq_abs, smul_eq_mul] at h ⊢
      rw [abs_of_nonpos h.2, abs_of_nonpos hx.2, abs_of_nonpos hy.2]; ring
    · refine ⟨isCompact_Icc, convex_Icc _ _, ?_⟩
      intro x hx y hy a b ha hb hab
      have h := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
      simp only [Real.norm_eq_abs, smul_eq_mul] at h ⊢
      rw [abs_of_nonneg h.1, abs_of_nonneg hx.1, abs_of_nonneg hy.1]

/-- A map with a single piece. -/
theorem IsPiece.isDist {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {Q : Set E} (h : IsPiece R f Q) (hR : 1 ≤ R) : IsDist R f Q (f '' Q) := by
  refine ⟨hR, fun x hx y hy e => ?_, rfl, Unit, inferInstance, fun _ => Q, by simpa using hR,
    iUnion_const _, fun _ => h⟩
  have := h.ge x hx y hy
  rw [e, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- Restriction of a map with a single piece to a union of cells. -/
theorem IsPiece.restrict {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {Q S : Set E} (h : IsPiece R f Q) (hR : 1 ≤ R) (hS : IsCells R S) (hSQ : S ⊆ Q) :
    IsDist R f S (f '' S) := by
  obtain ⟨ι, i, C, hn, hC, hp⟩ := hS
  have hs : ∀ i, C i ⊆ Q := fun i => (hC ▸ subset_iUnion C i : C i ⊆ S).trans hSQ
  exact ⟨hR, (h.isDist hR).inj.mono hSQ, rfl, ι, i, C, hn, hC, fun i => ⟨(hp i).1, (hp i).2,
    fun x hx y hy => h.aff x (hs i hx) y (hs i hy), fun x hx y hy => h.le x (hs i hx) y (hs i hy),
    fun x hx y hy => h.ge x (hs i hx) y (hs i hy)⟩⟩

variable [DecidableEq E]

/-! ### Paths -/

/-- The edges of a path. -/
def chainE : List E → List (Finset E)
  | [] => []
  | [_] => []
  | a :: b :: l => {a, b} :: chainE (b :: l)

/-- The union of the simplices of a list. -/
def sp (L : List (Finset E)) : Set E := ⋃ s ∈ L, convexHull ℝ (s : Set E)

omit [DecidableEq E] in
theorem mem_sp {L : List (Finset E)} {x : E} :
    x ∈ sp L ↔ ∃ s ∈ L, x ∈ convexHull ℝ (s : Set E) := by simp [sp]

omit [DecidableEq E] in
theorem sp_cons (s : Finset E) (L : List (Finset E)) :
    sp (s :: L) = convexHull ℝ (s : Set E) ∪ sp L := by
  ext x; simp [mem_sp]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem subset_of_mem_chainE : ∀ {l : List E} {e : Finset E}, e ∈ chainE l → ∀ v ∈ e, v ∈ l
  | [], _, h => by simp [chainE] at h
  | [_], _, h => by simp [chainE] at h
  | a :: b :: l, e, h => by
    intro v hv
    rw [chainE, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (subset_of_mem_chainE h v hv)

theorem getLast_mem_sp : ∀ (l : List E) (b c : E),
    (c :: l).getLast (List.cons_ne_nil _ _) ∈ sp (chainE (b :: c :: l))
  | [], b, c => mem_sp.2 ⟨{b, c}, by simp [chainE], subset_convexHull ℝ _ (by simp)⟩
  | d :: l, b, c => by
    rw [chainE, sp_cons, List.getLast_cons (List.cons_ne_nil _ _)]
    exact Or.inr (getLast_mem_sp l c d)

theorem hull_pair_inter {e : Finset E} {a b w : E} (h : {a, b} ∈ K.faces) (he : e ∈ K.faces)
    (ha : a ∉ e) (hw : w ∈ convexHull ℝ (({a, b} : Finset E) : Set E))
    (hw' : w ∈ convexHull ℝ (e : Set E)) : w = b := by
  have h1 : w ∈ convexHull ℝ ((({a, b} : Finset E) ∩ e : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull h he]; exact ⟨hw, hw'⟩
  have h2 : ({a, b} : Finset E) ∩ e ⊆ {b} := by
    intro v hv
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with ⟨rfl | rfl, h3⟩
    · exact absurd h3 ha
    · exact Finset.mem_singleton_self _
  have h3 := hull_mono h2 h1
  rwa [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at h3

/-- The affine chart of an edge onto `[u, u + h]`. -/
theorem edge_chart {a b : E} (hab : a ≠ b) (hK : {a, b} ∈ K.faces) (hc : Ctrl K R {a, b})
    {h D : ℝ} (hh : 0 < h) (hD : 1 ≤ D) (h1 : R * h ≤ D) (h2 : 2 * R ≤ D * h) (u : ℝ) :
    ∃ f : E → ℝ, IsDist D f (convexHull ℝ (({a, b} : Finset E) : Set E)) (Icc u (u + h)) ∧
      f a = u ∧ f b = u + h := by
  have ha : {a} ∈ K.faces := singleton_mem_faces hK (by simp)
  have hb : {b} ∈ K.faces := singleton_mem_faces hK (by simp)
  have hma : a ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  have hmb : b ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  have hsum : ∀ x ∈ convexHull ℝ (({a, b} : Finset E) : Set E),
      coord K x a = 1 - coord K x b := by
    intro x hx
    have := (coord_weight hK hx).sum
    rw [Finset.sum_pair hab] at this
    linarith
  have hS : ∀ x ∈ convexHull ℝ (({a, b} : Finset E) : Set E),
      ∀ y ∈ convexHull ℝ (({a, b} : Finset E) : Set E),
      ∑ v ∈ {a, b}, |coord K x v - coord K y v| = 2 * |coord K x b - coord K y b| := by
    intro x hx y hy
    rw [Finset.sum_pair hab, hsum x hx, hsum y hy, abs_sub_comm (coord K x b)]
    have : 1 - coord K x b - (1 - coord K y b) = coord K y b - coord K x b := by ring
    rw [this]; ring
  have hd : ∀ x y : E, ‖(u + h * coord K x b) - (u + h * coord K y b)‖ =
      h * |coord K x b - coord K y b| := by
    intro x y
    have : (u + h * coord K x b) - (u + h * coord K y b) = h * (coord K x b - coord K y b) := by
      ring
    rw [this, norm_mul, Real.norm_of_nonneg hh.le, Real.norm_eq_abs]
  have hp : IsPiece D (fun x => u + h * coord K x b)
      (convexHull ℝ (({a, b} : Finset E) : Set E)) := by
    refine ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _, ?_, ?_, ?_⟩
    · intro x hx y hy s t hs ht hst
      simp only [smul_eq_mul]
      rw [coord_combo hK hx hy hs ht hst]
      linear_combination -u * hst
    · intro x hx y hy
      rw [hd]
      have h3 := (hc x hx y hy).2
      rw [hS x hx y hy] at h3
      have h4 := abs_nonneg (coord K x b - coord K y b)
      nlinarith [norm_nonneg (x - y), mul_le_mul_of_nonneg_left h3 hh.le,
        mul_le_mul_of_nonneg_right h1 (norm_nonneg (x - y))]
    · intro x hx y hy
      rw [hd]
      have h3 := (hc x hx y hy).1
      rw [hS x hx y hy] at h3
      nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg (coord K x b - coord K y b))]
  refine ⟨fun x => u + h * coord K x b, ?_, by dsimp only; rw [coord_ne ha hab.symm]; ring,
    by dsimp only; rw [coord_self hb]; ring⟩
  convert hp.isDist hD using 1
  ext z
  constructor
  · rintro ⟨h3, h4⟩
    have hs0 : 0 ≤ (z - u) / h := div_nonneg (by linarith) hh.le
    have hs1 : (z - u) / h ≤ 1 := by rw [div_le_one hh]; linarith
    refine ⟨(1 - (z - u) / h) • a + ((z - u) / h) • b,
      convex_convexHull ℝ _ hma hmb (by linarith) hs0 (by ring), ?_⟩
    dsimp only
    rw [coord_combo hK hma hmb (by linarith) hs0 (by ring), coord_self hb, coord_ne ha hab.symm]
    field_simp
    ring
  · rintro ⟨x, hx, rfl⟩
    have h3 := coord_nonneg K x b
    have h4 := coord_nonneg K x a
    rw [hsum x hx] at h4
    exact ⟨by nlinarith, by nlinarith⟩

/-- Charts of a path onto an interval. -/
theorem exists_arc {h D : ℝ} (hh : 0 < h) (hD : 1 ≤ D) (h1 : R * h ≤ D) (h2 : 2 * R ≤ D * h) :
    ∀ (l : List E) (a b : E) (u : ℝ), (a :: b :: l).Nodup →
      (∀ e ∈ chainE (a :: b :: l), e ∈ K.faces ∧ Ctrl K R e) →
      ∃ f : E → ℝ, IsDist ((l.length + 1) * D) f (sp (chainE (a :: b :: l)))
        (Icc u (u + (l.length + 1) * h)) ∧ f a = u ∧
        f ((b :: l).getLast (List.cons_ne_nil _ _)) = u + (l.length + 1) * h := by
  intro l
  induction l with
  | nil =>
    intro a b u hn he
    have hab : a ≠ b := by rintro rfl; simp at hn
    obtain ⟨hK, hc⟩ := he {a, b} (by simp [chainE])
    obtain ⟨f, hf, fa, fb⟩ := edge_chart hab hK hc hh hD h1 h2 u
    refine ⟨f, ?_, fa, by simpa using fb⟩
    have : sp (chainE [a, b]) = convexHull ℝ (({a, b} : Finset E) : Set E) := by
      simp [chainE, sp]
    rw [this]; simpa using hf
  | cons c l ih =>
    intro a b u hn he
    have hab : a ≠ b := by rintro rfl; simp at hn
    have han : a ∉ b :: c :: l := (List.nodup_cons.1 hn).1
    obtain ⟨hK, hc⟩ := he {a, b} (by simp [chainE])
    have he' : ∀ e ∈ chainE (b :: c :: l), e ∈ K.faces ∧ Ctrl K R e := fun e h =>
      he e (by rw [chainE]; exact List.mem_cons_of_mem _ h)
    obtain ⟨f, hf, fa, fb⟩ := edge_chart hab hK hc hh hD h1 h2 u
    obtain ⟨g, hg, gb, gl⟩ := ih b c (u + h) (List.nodup_cons.1 hn).2 he'
    have hbf : b ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
    have hbg : b ∈ sp (chainE (b :: c :: l)) :=
      mem_sp.2 ⟨{b, c}, by simp [chainE], subset_convexHull ℝ _ (by simp)⟩
    have hint : ∀ w ∈ convexHull ℝ (({a, b} : Finset E) : Set E) ∩ sp (chainE (b :: c :: l)),
        w = b := by
      rintro w ⟨hw, hw'⟩
      obtain ⟨e, hes, hwe⟩ := mem_sp.1 hw'
      exact hull_pair_inter hK (he' e hes).1 (fun h => han (subset_of_mem_chainE hes a h)) hw hwe
    have hl0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    obtain ⟨φ, hφ, e1, e2⟩ := hf.glue hg (fun w hw => by rw [hint w hw, fb, gb]) (by
      rintro z ⟨⟨-, h3⟩, h4, -⟩
      exact ⟨b, ⟨hbf, hbg⟩, by rw [fb]; linarith⟩)
    have hlen : (((c :: l).length : ℕ) : ℝ) = l.length + 1 := by simp
    rw [hlen]
    refine ⟨φ, ?_, ?_, ?_⟩
    · have h3 : Icc u (u + h) ∪ Icc (u + h) (u + h + (l.length + 1) * h) =
          Icc u (u + (l.length + 1 + 1) * h) := by
        rw [Icc_union_Icc_eq_Icc (by linarith) (by nlinarith)]
        congr 1; ring
      rw [h3, ← sp_cons] at hφ
      exact hφ.mono (by linarith)
    · rw [e1 (subset_convexHull ℝ _ (by simp)), fa]
    · have hm := getLast_mem_sp l b c
      rw [List.getLast_cons (List.cons_ne_nil _ _), e2 hm, gl]; ring

/-- **Charts of polygonal arcs.** The path goes from `x` to `y` and has at most `M` edges. -/
theorem exists_pathChart (hR : 1 ≤ R) {x y : E} {q : List E} (hn : (x :: (q ++ [y])).Nodup)
    (he : ∀ e ∈ chainE (x :: (q ++ [y])), e ∈ K.faces ∧ Ctrl K R e) {M : ℝ}
    (hM : (q.length : ℝ) + 1 ≤ M) :
    ∃ δ : E → ℝ, IsDiscChart (2 * R * M ^ 2) {x, y} (sp (chainE (x :: (q ++ [y])))) δ ∧
      δ x = -1 ∧ δ y = 1 := by
  obtain ⟨b, l, hbl⟩ : ∃ b l, q ++ [y] = b :: l := by
    cases q with
    | nil => exact ⟨y, [], rfl⟩
    | cons b q => exact ⟨b, q ++ [y], rfl⟩
  have hlen : l.length = q.length := by
    have := congrArg List.length hbl; simp at this; omega
  have hlast : (b :: l).getLast (List.cons_ne_nil _ _) = y := by
    simp only [← hbl, List.getLast_append_singleton]
  rw [hbl] at hn he ⊢
  set N : ℝ := l.length + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; linarith [(Nat.cast_nonneg l.length : (0 : ℝ) ≤ _)]
  have hNM : N ≤ M := by rw [hN, hlen]; exact hM
  have hN0 : 0 < N := by linarith
  have hmul : N * (2 / N) = 2 := by field_simp
  obtain ⟨f, hf, fx, fy⟩ := exists_arc (h := 2 / N) (D := 2 * R * N) (K := K) (R := R)
    (by positivity) (by nlinarith) (by
      have : 2 / N ≤ 2 := by rw [div_le_iff₀ hN0]; linarith
      nlinarith) (by
      have : 2 * R * N * (2 / N) = 2 * R * (N * (2 / N)) := by ring
      rw [this, hmul]; linarith) l x b (-1) hn he
  rw [hlast] at fy
  rw [← hN, hmul] at fy hf
  have fy' : f y = 1 := by rw [fy]; norm_num
  have hxm : x ∈ sp (chainE (x :: b :: l)) :=
    mem_sp.2 ⟨{x, b}, by simp [chainE], subset_convexHull ℝ _ (by simp)⟩
  have hball : Icc (-1 : ℝ) (-1 + 2) = closedBall 0 1 := by
    rw [Real.closedBall_eq_Icc]; norm_num
  rw [hball] at hf
  have hym : y ∈ sp (chainE (x :: b :: l)) := hlast ▸ getLast_mem_sp l x b
  refine ⟨f, ⟨?_, hf.mono ?_, ?_⟩, fx, fy'⟩
  · rintro w (rfl | rfl)
    · exact hxm
    · exact hym
  · have : N ^ 2 ≤ M ^ 2 := by nlinarith
    nlinarith
  · rw [image_pair, fx, fy']
    ext z
    rw [mem_sphere_zero_iff_norm, Real.norm_eq_abs, mem_insert_iff, mem_singleton_iff,
      abs_eq zero_le_one]
    exact or_comm

/-! ### The triangle -/

/-- **A triangle is `Filled`.** -/
theorem filled_triangle (hR : 1 ≤ R) {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hK : {a, b, c} ∈ K.faces) (hc : Ctrl K R {a, b, c}) :
    Filled ℝ (18 * R) (6 * R) (convexHull ℝ (({a, b, c} : Finset E) : Set E))
      (sp [{a, b}, {b, c}, {a, c}]) := by
  set T := convexHull ℝ (({a, b, c} : Finset E) : Set E) with hT
  set f : E → Dbl ℝ := fun x => pt (coord K x b - coord K x a) (coord K x c) with hf
  have hsum : ∀ x ∈ T, coord K x a + coord K x b + coord K x c = 1 := by
    intro x hx
    have := (coord_weight hK hx).sum
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at this
    linarith
  have hS : ∀ x y : E, ∑ v ∈ {a, b, c}, |coord K x v - coord K y v| =
      |coord K x a - coord K y a| + (|coord K x b - coord K y b| +
        |coord K x c - coord K y c|) := fun x y => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have hnorm : ∀ x y : E, ‖f x - f y‖ =
      |(coord K x b - coord K x a) - (coord K y b - coord K y a)| +
        |coord K x c - coord K y c| := fun x y => by
    rw [norm_dbl]; rfl
  have hp : IsPiece (3 * R) f T := by
    refine ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _, ?_, ?_, ?_⟩
    · intro x hx y hy s t hs ht hst
      refine dbl_ext ?_ ?_
      · change coord K (s • x + t • y) b - coord K (s • x + t • y) a =
          s * (coord K x b - coord K x a) + t * (coord K y b - coord K y a)
        rw [coord_combo hK hx hy hs ht hst, coord_combo hK hx hy hs ht hst]; ring
      · change coord K (s • x + t • y) c = s * coord K x c + t * coord K y c
        rw [coord_combo hK hx hy hs ht hst]
    · intro x hx y hy
      have h1 := (hc x hx y hy).2
      rw [hS] at h1
      rw [hnorm]
      have h2 : |(coord K x b - coord K x a) - (coord K y b - coord K y a)| ≤
          |coord K x a - coord K y a| + |coord K x b - coord K y b| := by
        have := abs_le.1 (le_refl |coord K x a - coord K y a|)
        have := abs_le.1 (le_refl |coord K x b - coord K y b|)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [norm_nonneg (x - y)]
    · intro x hx y hy
      have h1 := (hc x hx y hy).1
      rw [hS] at h1
      rw [hnorm]
      set U := |(coord K x b - coord K x a) - (coord K y b - coord K y a)| with hU
      set V := |coord K x c - coord K y c| with hV
      have h3 := hsum x hx
      have h4 := hsum y hy
      have h5 := abs_le.1 hU.ge
      have h6 := abs_le.1 hV.ge
      have h7 : |coord K x a - coord K y a| ≤ (U + V) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have h8 : |coord K x b - coord K y b| ≤ (U + V) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have h9 : 0 ≤ U := abs_nonneg _
      have h10 : 0 ≤ V := abs_nonneg _
      nlinarith
  have himg : f '' T = half ℝ 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 := hsum x hx
      have h2 := coord_nonneg K x a
      have h3 := coord_nonneg K x b
      have h4 := coord_nonneg K x c
      constructor
      · change |coord K x b - coord K x a| + |coord K x c| ≤ 1
        have : |coord K x b - coord K x a| ≤ coord K x a + coord K x b :=
          abs_le.2 ⟨by linarith, by linarith⟩
        rw [abs_of_nonneg h4]; linarith
      · change 0 ≤ 1 * coord K x c
        linarith
    · rintro ⟨h1, h2⟩
      rw [one_mul] at h2
      rw [abs_of_nonneg h2, Real.norm_eq_abs] at h1
      have h3 := abs_le.1 (by linarith : |z.fst| ≤ 1 - z.snd)
      obtain ⟨m, ma, mb, mc, -⟩ := coord_triple hK hab hac hbc
        (α := (1 - z.snd - z.fst) / 2) (β := (1 - z.snd + z.fst) / 2) (γ := z.snd)
        (by linarith) (by linarith) h2 (by ring)
      refine ⟨_, m, dbl_ext ?_ ?_⟩
      · change coord K _ b - coord K _ a = _
        rw [ma, mb]; ring
      · exact mc
  -- the boundary of the triangle
  have hsub : ∀ s : Finset E, s ⊆ {a, b, c} → convexHull ℝ (s : Set E) ⊆ T := fun s h =>
    hull_mono h
  have s1 : ({a, b} : Finset E) ⊆ {a, b, c} := by intro v; simp; tauto
  have s2 : ({b, c} : Finset E) ⊆ {a, b, c} := by intro v; simp; tauto
  have s3 : ({a, c} : Finset E) ⊆ {a, b, c} := by intro v; simp; tauto
  have hbd : ∀ x ∈ T, (x ∈ sp [{a, b}, {b, c}, {a, c}] ↔
      coord K x c = 0 ∨ coord K x a = 0 ∨ coord K x b = 0) := by
    intro x hx
    have face : ∀ s : Finset E, s.Nonempty → s ⊆ {a, b, c} → s ∈ K.faces := fun s h h' =>
      K.down_closed hK h' h
    rw [mem_sp]
    constructor
    · rintro ⟨s, hs, hxs⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact Or.inl (coord_eq_zero (face _ (by simp) s1) hxs (by simp [hac.symm, hbc.symm]))
      · exact Or.inr (Or.inl (coord_eq_zero (face _ (by simp) s2) hxs (by simp [hab, hac])))
      · exact Or.inr (Or.inr (coord_eq_zero (face _ (by simp) s3) hxs (by simp [hab.symm, hbc])))
    · rintro (h | h | h)
      · refine ⟨{a, b}, by simp, mem_hull_of_coord hK hx s1 fun v hv hv' => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv hv'
        rcases hv with rfl | rfl | rfl
        exacts [absurd rfl hv'.1, absurd rfl hv'.2, h]
      · refine ⟨{b, c}, by simp, mem_hull_of_coord hK hx s2 fun v hv hv' => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv hv'
        rcases hv with rfl | rfl | rfl
        exacts [h, absurd rfl hv'.1, absurd rfl hv'.2]
      · refine ⟨{a, c}, by simp, mem_hull_of_coord hK hx s3 fun v hv hv' => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv hv'
        rcases hv with rfl | rfl | rfl
        exacts [absurd rfl hv'.1, h, absurd rfl hv'.2]
  have hST : sp [{a, b}, {b, c}, {a, c}] ⊆ T := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_sp.1 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    exacts [hsub _ s1 hxs, hsub _ s2 hxs, hsub _ s3 hxs]
  have himgS : f '' sp [{a, b}, {b, c}, {a, c}] = graph ℝ 1 ∪ graph ℝ 0 := by
    ext z
    constructor
    · rintro ⟨x, hxS, rfl⟩
      have hx := hST hxS
      have h1 := hsum x hx
      have h2 := coord_nonneg K x a
      have h3 := coord_nonneg K x b
      have h4 := coord_nonneg K x c
      rcases (hbd x hx).1 hxS with h | h | h
      · refine Or.inr ⟨?_, ?_⟩
        · change |coord K x b - coord K x a| ≤ 1
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · change coord K x c = 0 * _
          rw [h, zero_mul]
      · refine Or.inl ⟨?_, ?_⟩
        · change |coord K x b - coord K x a| ≤ 1
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · change coord K x c = 1 * (1 - |coord K x b - coord K x a|)
          rw [h, sub_zero, abs_of_nonneg h3]; linarith
      · refine Or.inl ⟨?_, ?_⟩
        · change |coord K x b - coord K x a| ≤ 1
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · change coord K x c = 1 * (1 - |coord K x b - coord K x a|)
          rw [h, zero_sub, abs_neg, abs_of_nonneg h2]; linarith
    · intro hz
      have hzh : z ∈ half ℝ 1 := (half_filled isPolyNorm_real (Or.inl rfl)).1 hz
      obtain ⟨x, hx, rfl⟩ := himg.symm ▸ hzh
      refine ⟨x, (hbd x hx).2 ?_, rfl⟩
      have h1 := hsum x hx
      rcases hz with ⟨-, h⟩ | ⟨-, h⟩
      · change coord K x c = 1 * (1 - |coord K x b - coord K x a|) at h
        rcases abs_cases (coord K x b - coord K x a) with ⟨h5, -⟩ | ⟨h5, -⟩
        · rw [h5] at h; exact Or.inr (Or.inl (by linarith))
        · rw [h5] at h; exact Or.inr (Or.inr (by linarith))
      · change coord K x c = 0 * _ at h
        rw [zero_mul] at h; exact Or.inl h
  have hcells : IsCells (3 * R) (sp [{a, b}, {b, c}, {a, c}]) := by
    refine ⟨Fin 3, inferInstance, fun i => convexHull ℝ
      ((([{a, b}, {b, c}, {a, c}] : List (Finset E)).get i : Finset E) : Set E), ?_, ?_, ?_⟩
    · simp only [Fintype.card_fin]; push_cast; linarith
    · ext x
      rw [mem_iUnion, mem_sp]
      constructor
      · rintro ⟨i, hi⟩; exact ⟨_, List.get_mem [{a, b}, {b, c}, {a, c}] i, hi⟩
      · rintro ⟨s, hs, hx⟩
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hs
        exact ⟨i, hx⟩
    · exact fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩
  have h3R : 1 ≤ 3 * R := by linarith
  have k1 := hp.isDist h3R
  have k2 := hp.restrict h3R hcells hST
  rw [himg] at k1
  rw [himgS] at k2
  obtain ⟨-, g, hg, hgS⟩ := half_filled isPolyNorm_real (Or.inl rfl)
  exact ⟨hST, g ∘ f, (hg.comp k1).mono (by linarith), (hgS.comp k2).mono (by linarith)⟩

end DetCofPos.Alexander
