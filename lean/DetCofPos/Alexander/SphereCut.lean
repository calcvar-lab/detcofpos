import DetCofPos.Alexander.Exists

/-!
# A curve cuts a triangulated sphere into two discs

* `IsSphCx T S`: `S` is a subcomplex of `T`, the union of two discs with the same boundary, disjoint
  elsewhere. This is the definition of a triangulated sphere in this project.
* `IsSphCx.erase_chart`: a sphere without a triangle is a disc.
* `sphere_split`: the boundary of a disc `D` that meets a sphere `S` in this boundary cuts `S` into
  two discs `D₁` and `D₂`.
* `theta_fill_cut`: Proposition 2.6 of [Alex], for a sphere `S` and a disc `D` as in the note.
* `IsTheta.sph`: the new surfaces `D₁ ∪ D` and `D₂ ∪ D` are spheres, so the cut can be repeated.

The first disc of `S` is filled, and the triangles of the second one are added one by one, except
the erased triangle. This uses an order that avoids a given polygon
(`PolySphere.exists_erase_circuit_ne`). Schoenflies' theorem is not cited.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- Each finite complex is controlled by some constant. -/
theorem exists_ctrl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s ∈ K.faces, Ctrl K R s := by
  classical
  have one : ∀ s ∈ K.faces, ∃ R : ℝ, 0 ≤ R ∧ Ctrl K R s := by
    intro s hs
    let M : (s → ℝ) →ₗ[ℝ] E × ℝ :=
      (Fintype.linearCombination ℝ (fun v : s => (v : E))).prod
        (Fintype.linearCombination ℝ (fun _ : s => (1 : ℝ)))
    have hM : ∀ c : s → ℝ, M c = (∑ v, c v • (v : E), ∑ v, c v) := fun c => by
      simp [M, Fintype.linearCombination_apply]
    have hker : LinearMap.ker M = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [hM] at hc
      have h1 := congrArg Prod.fst hc
      have h2 := congrArg Prod.snd hc
      ext v
      exact affineIndependent_iff.1 (K.indep hs) Finset.univ c h2 h1 v (Finset.mem_univ v)
    obtain ⟨C, -, hC⟩ := M.exists_antilipschitzWith hker
    set A := ∑ v ∈ s, ‖v‖ with hA
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun v _ => norm_nonneg v
    refine ⟨A + s.card * C, by positivity, fun x hx y hy => ?_⟩
    have wx := coord_weight hs hx
    have wy := coord_weight hs hy
    set d : s → ℝ := fun v => coord K x v - coord K y v with hd
    have e1 : ∑ v ∈ s, (coord K x v - coord K y v) • v = x - y := by
      simp only [sub_smul]; rw [Finset.sum_sub_distrib, wx.bary, wy.bary]
    have e2 : M d = (x - y, 0) := by
      rw [hM, ← e1, ← Finset.sum_coe_sort s fun v => (coord K x v - coord K y v) • v]
      refine Prod.ext rfl ?_
      change ∑ v : s, (coord K x v - coord K y v) = 0
      rw [Finset.sum_coe_sort s fun v => coord K x v - coord K y v, Finset.sum_sub_distrib, wx.sum,
        wy.sum, sub_self]
    have hS : 0 ≤ ∑ v ∈ s, |coord K x v - coord K y v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hCn : 0 ≤ (s.card : ℝ) * C := by positivity
    constructor
    · calc ‖x - y‖ ≤ ∑ v ∈ s, |coord K x v - coord K y v| * ‖v‖ := by
            rw [← e1]
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun v _ => ?_)
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ v ∈ s, |coord K x v - coord K y v| * A := Finset.sum_le_sum fun v hv =>
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun v => ‖v‖)
              (fun u _ => norm_nonneg u) hv) (abs_nonneg _)
        _ = A * ∑ v ∈ s, |coord K x v - coord K y v| := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hS
    · have h1 := hC.le_mul_dist d 0
      rw [map_zero, dist_zero_right, dist_zero_right, e2] at h1
      have h2 : ‖((x - y, 0) : E × ℝ)‖ = ‖x - y‖ := by simp [Prod.norm_def]
      rw [h2] at h1
      calc ∑ v ∈ s, |coord K x v - coord K y v| ≤ ∑ _v ∈ s, ‖d‖ :=
            Finset.sum_le_sum fun v hv => norm_le_pi_norm d ⟨v, hv⟩
        _ = s.card * ‖d‖ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ s.card * (C * ‖x - y‖) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = s.card * C * ‖x - y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  choose! R hR0 hR using one
  refine ⟨1 + ∑ s ∈ hK.toFinset, R s, by
    linarith [Finset.sum_nonneg fun s hs => hR0 s (hK.mem_toFinset.1 hs)], fun s hs x hx y hy => ?_⟩
  have h : R s ≤ 1 + ∑ s ∈ hK.toFinset, R s := by
    linarith [Finset.single_le_sum (fun s hs => hR0 s (hK.mem_toFinset.1 hs))
      (hK.mem_toFinset.2 hs)]
  obtain ⟨h1, h2⟩ := hR s hs x hx y hy
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

/-- A chart from a filling. -/
theorem Filled.nonempty_sqChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Pb L : ℝ} {A S : Set E} (h : Filled ℝ Pb L A S) (hA : IsCompact A) :
    Nonempty (SqChart A) := by
  obtain ⟨-, f, hf, -⟩ := h
  let g : Dbl ℝ → ℝ × ℝ := fun q => (q.fst + q.snd, q.fst - q.snd)
  have hg : Continuous g := by fun_prop
  have hn : ∀ q : Dbl ℝ, ‖g q‖ = ‖q‖ := by
    intro q
    rw [norm_dbl, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    change max |q.fst + q.snd| |q.fst - q.snd| = |q.fst| + |q.snd|
    refine le_antisymm (max_le (abs_add_le _ _) (abs_sub _ _)) ?_
    have a1 := le_max_left |q.fst + q.snd| |q.fst - q.snd|
    have a2 := le_max_right |q.fst + q.snd| |q.fst - q.snd|
    have b1 := abs_le.1 a1
    have b2 := abs_le.1 a2
    rcases abs_cases q.fst with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases abs_cases q.snd with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      rw [h1, h2] <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hfc : ContinuousOn f A := by
    obtain ⟨ι, _, Q, -, hu, hp⟩ := hf.pieces
    rw [← hu]
    exact (locallyFinite_of_finite Q).continuousOn_iUnion (fun i => (hp i).compact.isClosed)
      fun i => (hp i).continuousOn
  refine nonempty_sqChart_of hA (φ := g ∘ f) (hg.comp_continuousOn hfc) ?_ ?_
  · intro x hx y hy e
    refine hf.inj hx hy ?_
    have e1 : (f x).fst + (f x).snd = (f y).fst + (f y).snd := congrArg Prod.fst e
    have e2 : (f x).fst - (f x).snd = (f y).fst - (f y).snd := congrArg Prod.snd e
    exact dbl_ext (by linarith) (by linarith)
  · rw [image_comp, hf.image]
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_closedBall_zero_iff] at hq ⊢
      rwa [hn]
    · intro hw
      have e : g (pt ((w.1 + w.2) / 2) ((w.1 - w.2) / 2)) = w := by
        ext
        · change (w.1 + w.2) / 2 + (w.1 - w.2) / 2 = w.1; ring
        · change (w.1 + w.2) / 2 - (w.1 - w.2) / 2 = w.2; ring
      refine ⟨_, ?_, e⟩
      rw [mem_closedBall_zero_iff] at hw ⊢
      rwa [← hn, e]

variable {T F D D₁ D₂ B S : SimplicialComplex ℝ (Sp 3)}

/-! ### Triangulated spheres -/

/-- `S` is a triangulated sphere in `T`: two discs with the same boundary, disjoint elsewhere. -/
structure IsSphCx (T S : SimplicialComplex ℝ (Sp 3)) : Prop where
  sub : S.faces ⊆ T.faces
  discs : ∃ F D B, IsDiscCx T F B ∧ IsDiscCx T D B ∧
    (∀ s ∈ F.faces, s ∈ D.faces → s ∈ B.faces) ∧ ∀ s, s ∈ S.faces ↔ s ∈ F.faces ∨ s ∈ D.faces

/-- The union of two subcomplexes. -/
def joinCx (T K K' : SimplicialComplex ℝ (Sp 3)) : SimplicialComplex ℝ (Sp 3) where
  faces := {s ∈ T.faces | s ∈ K.faces ∨ s ∈ K'.faces}
  isRelLowerSet_faces := fun _ hs => ⟨T.nonempty_of_mem_faces hs.1, fun _ hts ht =>
    ⟨T.down_closed hs.1 hts ht, hs.2.imp (fun h => K.down_closed h hts ht)
      fun h => K'.down_closed h hts ht⟩⟩
  indep := fun hs => T.indep hs.1
  inter_subset_convexHull := fun hs ht => T.inter_subset_convexHull hs.1 ht.1

theorem mem_joinCx {K K' : SimplicialComplex ℝ (Sp 3)} (h : K.faces ⊆ T.faces)
    (h' : K'.faces ⊆ T.faces) {s : Finset (Sp 3)} :
    s ∈ (joinCx T K K').faces ↔ s ∈ K.faces ∨ s ∈ K'.faces :=
  ⟨fun hs => hs.2, fun hs => ⟨hs.elim (fun a => h a) fun a => h' a, hs⟩⟩

theorem space_of_iff {K K' : SimplicialComplex ℝ (Sp 3)}
    (h : ∀ s, s ∈ S.faces ↔ s ∈ K.faces ∨ s ∈ K'.faces) : S.space = K.space ∪ K'.space := by
  ext x
  simp only [mem_union, SimplicialComplex.mem_space_iff, h]
  constructor
  · rintro ⟨s, h1 | h1, h2⟩
    exacts [Or.inl ⟨s, h1, h2⟩, Or.inr ⟨s, h1, h2⟩]
  · rintro (⟨s, h1, h2⟩ | ⟨s, h1, h2⟩)
    exacts [⟨s, Or.inl h1, h2⟩, ⟨s, Or.inr h1, h2⟩]

/-- Two discs with the same boundary, disjoint elsewhere, form a sphere. -/
theorem isSphCx_join (dF : IsDiscCx T F B) (dD : IsDiscCx T D B)
    (hFD : ∀ s ∈ F.faces, s ∈ D.faces → s ∈ B.faces) : IsSphCx T (joinCx T F D) :=
  ⟨fun _ h => h.1, F, D, B, dF, dD, hFD, fun _ => mem_joinCx dF.sub dD.sub⟩

/-- The two spheres given by a cut. -/
theorem IsTheta.sph (θ : IsTheta T D D₁ D₂ B) :
    IsSphCx T (joinCx T D₁ D) ∧ IsSphCx T (joinCx T D₂ D) :=
  ⟨isSphCx_join θ.d₁ θ.d θ.h₁, isSphCx_join θ.d₂ θ.d θ.h₂⟩

theorem IsDiscCx.card_le_three (d : IsDiscCx T F B) {s : Finset (Sp 3)} (hs : s ∈ F.faces) :
    s.card ≤ 3 := by
  obtain ⟨C⟩ := d.chart
  exact C.card_le_three hs

theorem IsSphCx.card_le (σ : IsSphCx T S) {s : Finset (Sp 3)} (hs : s ∈ S.faces) :
    s.card ≤ 3 := by
  obtain ⟨F, D, B, dF, dD, -, h⟩ := σ.discs
  exact ((h s).1 hs).elim dF.card_le_three dD.card_le_three

theorem IsSphCx.maximal (σ : IsSphCx T S) {t₀ : Finset (Sp 3)} (h3 : t₀.card = 3) :
    ∀ t ∈ S.faces, t₀ ⊆ t → t = t₀ :=
  fun _ ht h => (Finset.eq_of_subset_of_card_le h (by rw [h3]; exact σ.card_le ht)).symm

theorem IsDiscCx.exists_tri (d : IsDiscCx T F B) (hT : T.faces.Finite) {s : Finset (Sp 3)}
    (hs : s ∈ F.faces) : ∃ t ∈ F.faces, t.card = 3 ∧ s ⊆ t := by
  obtain ⟨C⟩ := d.chart
  obtain ⟨t, ht, h⟩ := C.exists_triangle_of_mem (hT.subset d.sub) hs
  obtain ⟨h1, h2⟩ := (mem_triSet _).1 ht
  exact ⟨t, h1, h2, h⟩

theorem IsSphCx.exists_tri (σ : IsSphCx T S) (hT : T.faces.Finite) {s : Finset (Sp 3)}
    (hs : s ∈ S.faces) : ∃ t ∈ S.faces, t.card = 3 ∧ s ⊆ t := by
  obtain ⟨F, D, B, dF, dD, -, h⟩ := σ.discs
  rcases (h s).1 hs with h1 | h1
  · obtain ⟨t, h2, h3⟩ := dF.exists_tri hT h1; exact ⟨t, (h t).2 (Or.inl h2), h3⟩
  · obtain ⟨t, h2, h3⟩ := dD.exists_tri hT h1; exact ⟨t, (h t).2 (Or.inr h2), h3⟩

/-- An interior edge of a disc is in two triangles. -/
theorem IsDiscCx.two_tri (d : IsDiscCx T F B) (hT : T.faces.Finite) {e : Finset (Sp 3)}
    (he : e ∈ F.faces) (h2 : e.card = 2) (heB : e ∉ B.faces) :
    ∃ t t', t ≠ t' ∧ ∀ u, u ∈ F.faces ∧ u.card = 3 ∧ e ⊆ u ↔ u = t ∨ u = t' := by
  classical
  have hF := hT.subset d.sub
  obtain ⟨C⟩ := d.chart
  have h1 : (trisOf hF e).card = 2 :=
    (C.card_trisOf hF ((mem_edgeSet hF).2 ⟨he, h2⟩)).resolve_left fun h =>
      heB ((d.bd e he h2).2 (by rw [IsDiscCx.ncard_eq hF, h]))
  obtain ⟨t, t', hne, h⟩ := Finset.card_eq_two.1 h1
  refine ⟨t, t', hne, fun u => ?_⟩
  rw [← and_assoc, ← mem_triSet hF, ← mem_trisOf hF, h, Finset.mem_insert, Finset.mem_singleton]

/-- An edge of a sphere is in two triangles. -/
theorem IsSphCx.two_tri (σ : IsSphCx T S) (hT : T.faces.Finite) {e : Finset (Sp 3)}
    (he : e ∈ S.faces) (h2 : e.card = 2) :
    ∃ t t', t ≠ t' ∧ ∀ u, u ∈ S.faces ∧ u.card = 3 ∧ e ⊆ u ↔ u = t ∨ u = t' := by
  obtain ⟨F, D, B, dF, dD, hFD, h⟩ := σ.discs
  have hen := S.nonempty_of_mem_faces he
  by_cases heB : e ∈ B.faces
  · obtain ⟨t, a1, a2, a3, a4⟩ := dF.exists_unique_tri heB h2
    obtain ⟨t', b1, b2, b3, b4⟩ := dD.exists_unique_tri heB h2
    refine ⟨t, t', fun e => ?_, fun u => ⟨fun ⟨c1, c2, c3⟩ => ?_, ?_⟩⟩
    · have := dF.card_le (hFD t a1 (e ▸ b1)); omega
    · exact ((h u).1 c1).imp (fun c => a4 u c c2 c3) fun c => b4 u c c2 c3
    · rintro (rfl | rfl)
      exacts [⟨(h _).2 (Or.inl a1), a2, a3⟩, ⟨(h _).2 (Or.inr b1), b2, b3⟩]
  · rcases (h e).1 he with h1 | h1
    · obtain ⟨t, t', hne, ht⟩ := dF.two_tri hT h1 h2 heB
      refine ⟨t, t', hne, fun u => ?_⟩
      rw [← ht, h]
      exact ⟨fun ⟨c1, c2, c3⟩ => ⟨c1.resolve_right fun c =>
        heB (hFD e h1 (D.down_closed c c3 hen)), c2, c3⟩, fun ⟨c1, c2⟩ => ⟨Or.inl c1, c2⟩⟩
    · obtain ⟨t, t', hne, ht⟩ := dD.two_tri hT h1 h2 heB
      refine ⟨t, t', hne, fun u => ?_⟩
      rw [← ht, h]
      exact ⟨fun ⟨c1, c2, c3⟩ => ⟨c1.resolve_left fun c =>
        heB (hFD e (F.down_closed c c3 hen) h1), c2, c3⟩, fun ⟨c1, c2⟩ => ⟨Or.inr c1, c2⟩⟩

/-- A set of triangles of a sphere closed through the edges is empty or full. -/
theorem IsSphCx.connected (σ : IsSphCx T S) (hT : T.faces.Finite) {A : Set (Finset (Sp 3))}
    (hA : ∀ e ∈ S.faces, e.card = 2 → ∀ t ∈ S.faces, ∀ t' ∈ S.faces, t.card = 3 → t'.card = 3 →
      e ⊆ t → e ⊆ t' → t ∈ A → t' ∈ A) {t t' : Finset (Sp 3)} (ht : t ∈ S.faces)
    (h3 : t.card = 3) (ht' : t' ∈ S.faces) (h3' : t'.card = 3) (h : t ∈ A) : t' ∈ A := by
  classical
  obtain ⟨F, D, B, dF, dD, hFD, hS⟩ := σ.discs
  have key : ∀ {X : SimplicialComplex ℝ (Sp 3)}, IsDiscCx T X B →
      (∀ s ∈ X.faces, s ∈ S.faces) → ∀ u ∈ X.faces, u.card = 3 → ∀ u' ∈ X.faces, u'.card = 3 →
        u ∈ A → u' ∈ A := by
    intro X d hX u hu hu3 u' hu' hu3' huA
    obtain ⟨C⟩ := d.chart
    have hXf := hT.subset d.sub
    refine C.tri_connected hXf (fun e he s hs s' hs' a b => ?_) ((mem_triSet hXf).2 ⟨hu, hu3⟩) huA
      ((mem_triSet hXf).2 ⟨hu', hu3'⟩)
    obtain ⟨c1, c2⟩ := (mem_edgeSet hXf).1 he
    obtain ⟨c3, c4⟩ := (mem_triSet hXf).1 hs
    obtain ⟨c5, c6⟩ := (mem_triSet hXf).1 hs'
    exact hA e (hX e c1) c2 s (hX s c3) s' (hX s' c5) c4 c6 a b
  have hFS : ∀ s ∈ F.faces, s ∈ S.faces := fun s h => (hS s).2 (Or.inl h)
  have hDS : ∀ s ∈ D.faces, s ∈ S.faces := fun s h => (hS s).2 (Or.inr h)
  obtain ⟨e, he, h2⟩ := dF.exists_edge (hT.subset dF.sub)
  obtain ⟨a, a1, a2, a3, -⟩ := dF.exists_unique_tri he h2
  obtain ⟨b, b1, b2, b3, -⟩ := dD.exists_unique_tri he h2
  have heS := hFS e (dF.bdSub he)
  rcases (hS t).1 ht with k | k <;> rcases (hS t').1 ht' with k' | k'
  · exact key dF hFS t k h3 t' k' h3' h
  · exact key dD hDS b b1 b2 t' k' h3' (hA e heS h2 a (hFS a a1) b (hDS b b1) a2 b2 a3 b3
      (key dF hFS t k h3 a a1 a2 h))
  · exact key dF hFS a a1 a2 t' k' h3' (hA e heS h2 b (hDS b b1) a (hFS a a1) b2 a2 b3 a3
      (key dD hDS t k h3 b b1 b2 h))
  · exact key dD hDS t k h3 t' k' h3' h

/-- The same statement for the triangles at a vertex. -/
theorem IsSphCx.link (σ : IsSphCx T S) (hT : T.faces.Finite) {A : Set (Finset (Sp 3))} {x : Sp 3}
    (hA : ∀ e ∈ S.faces, e.card = 2 → x ∈ e → ∀ t ∈ S.faces, ∀ t' ∈ S.faces, t.card = 3 →
      t'.card = 3 → e ⊆ t → e ⊆ t' → t ∈ A → t' ∈ A) {t t' : Finset (Sp 3)} (ht : t ∈ S.faces)
    (h3 : t.card = 3) (hx : x ∈ t) (ht' : t' ∈ S.faces) (h3' : t'.card = 3) (hx' : x ∈ t')
    (h : t ∈ A) : t' ∈ A := by
  classical
  obtain ⟨F, D, B, dF, dD, hFD, hS⟩ := σ.discs
  have key : ∀ {X : SimplicialComplex ℝ (Sp 3)}, IsDiscCx T X B →
      (∀ s ∈ X.faces, s ∈ S.faces) → ∀ u ∈ X.faces, u.card = 3 → x ∈ u → ∀ u' ∈ X.faces,
        u'.card = 3 → x ∈ u' → u ∈ A → u' ∈ A := by
    intro X d hX u hu hu3 hxu u' hu' hu3' hxu' huA
    obtain ⟨C⟩ := d.chart
    have hXf := hT.subset d.sub
    refine C.tri_link hXf (fun e he hxe s hs s' hs' a b => ?_) ((mem_triSet hXf).2 ⟨hu, hu3⟩) hxu
      huA ((mem_triSet hXf).2 ⟨hu', hu3'⟩) hxu'
    obtain ⟨c1, c2⟩ := (mem_edgeSet hXf).1 he
    obtain ⟨c3, c4⟩ := (mem_triSet hXf).1 hs
    obtain ⟨c5, c6⟩ := (mem_triSet hXf).1 hs'
    exact hA e (hX e c1) c2 hxe s (hX s c3) s' (hX s' c5) c4 c6 a b
  have hFS : ∀ s ∈ F.faces, s ∈ S.faces := fun s h => (hS s).2 (Or.inl h)
  have hDS : ∀ s ∈ D.faces, s ∈ S.faces := fun s h => (hS s).2 (Or.inr h)
  -- an edge of the common boundary at `x`
  have mid : ∀ u ∈ F.faces, ∀ u' ∈ D.faces, x ∈ u → x ∈ u' → ∃ e ∈ B.faces, e.card = 2 ∧ x ∈ e := by
    intro u hu u' hu' h1 h2
    obtain ⟨e, he, h3, h4⟩ := dF.bdPure {x} (hFD _ (singleton_mem_faces hu h1)
      (singleton_mem_faces hu' h2))
    exact ⟨e, he, h3, h4 (Finset.mem_singleton_self x)⟩
  rcases (hS t).1 ht with k | k <;> rcases (hS t').1 ht' with k' | k'
  · exact key dF hFS t k h3 hx t' k' h3' hx' h
  · obtain ⟨e, he, h2, hxe⟩ := mid t k t' k' hx hx'
    obtain ⟨a, a1, a2, a3, -⟩ := dF.exists_unique_tri he h2
    obtain ⟨b, b1, b2, b3, -⟩ := dD.exists_unique_tri he h2
    exact key dD hDS b b1 b2 (b3 hxe) t' k' h3' hx' (hA e (hFS e (dF.bdSub he)) h2 hxe a (hFS a a1)
      b (hDS b b1) a2 b2 a3 b3 (key dF hFS t k h3 hx a a1 a2 (a3 hxe) h))
  · obtain ⟨e, he, h2, hxe⟩ := mid t' k' t k hx' hx
    obtain ⟨a, a1, a2, a3, -⟩ := dF.exists_unique_tri he h2
    obtain ⟨b, b1, b2, b3, -⟩ := dD.exists_unique_tri he h2
    exact key dF hFS a a1 a2 (a3 hxe) t' k' h3' hx' (hA e (hFS e (dF.bdSub he)) h2 hxe b (hDS b b1)
      a (hFS a a1) b2 a2 b3 a3 (key dD hDS t k h3 hx b b1 b2 (b3 hxe) h))
  · exact key dD hDS t k h3 hx t' k' h3' hx' h

/-! ### A sphere without a triangle is a disc -/

theorem IsDiscCx.mem_none (d : IsDiscCx T D B) (hD : D.faces.Finite)
    (C : SqChart D.space) (e : edgeSet hD) :
    e ∈ (C.polySphere hD).edges none ↔ e.1 ∈ B.faces := by
  obtain ⟨h1, h2⟩ := (mem_edgeSet hD).1 e.2
  rw [d.bd _ h1 h2, IsDiscCx.ncard_eq hD]
  exact mem_polyEdges_none hD

theorem isCompact_triSp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (A : Finset (Option (triSet hK))) :
    IsCompact (triSp hK A) := by
  have e : triSp hK A = ⋃ t ∈ {t : triSet hK | some t ∈ A}, convexHull ℝ (t.1 : Set E) := by
    ext w; simp [triSp]
  rw [e]
  exact (toFinite _).isCompact_biUnion fun t _ =>
    (Finset.finite_toSet t.1).isCompact_convexHull ℝ

/-- The other disc is a cap. -/
theorem isCap_disc (dF : IsDiscCx T F B) (dD : IsDiscCx T D B)
    (hFD : ∀ s ∈ F.faces, s ∈ D.faces → s ∈ B.faces) (hD : D.faces.Finite) (C : SqChart D.space) :
    C.IsCap hD F.space := by
  refine ⟨fun e he w hw => SimplicialComplex.mem_space_iff.2
    ⟨e.1, dF.bdSub ((dD.mem_none hD C e).1 he), hw⟩, fun t w hw hwt => ?_⟩
  obtain ⟨s, hs, hws⟩ := SimplicialComplex.mem_space_iff.1 hw
  have htD := ((mem_triSet hD).1 t.2).1
  have h1 : w ∈ convexHull ℝ ((s ∩ t.1 : Finset (Sp 3)) : Set (Sp 3)) := by
    rw [Finset.coe_inter, ← T.convexHull_inter_convexHull (dF.sub hs) (dD.sub htD)]
    exact ⟨hws, hwt⟩
  have hn : (s ∩ t.1).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; rw [h] at h1; simp at h1
  have hB : s ∩ t.1 ∈ B.faces := hFD _ (F.down_closed hs Finset.inter_subset_left hn)
    (D.down_closed htD Finset.inter_subset_right hn)
  obtain ⟨e, he, h2, hse⟩ := dD.bdPure _ hB
  have mk : ∀ g ∈ B.faces, g.card = 2 → ∃ g' ∈ (C.polySphere hD).edges none, g'.1 = g :=
    fun g hg hg2 => ⟨⟨g, (mem_edgeSet hD).2 ⟨dD.bdSub hg, hg2⟩⟩, (dD.mem_none hD C _).2 hg, rfl⟩
  refine ⟨s ∩ t.1, Finset.inter_subset_right, h1, fun x hx => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨g, hg, h3⟩ := mk e he h2
    exact ⟨g, hg, h3 ▸ hse hx⟩
  · exact mk _ (B.down_closed hB (pair_subset ha hb) (by simp)) (Finset.card_pair hab)

/-- The disc `F` and the triangles of `A` form a disc, if the boundary of `A` is a simple closed
curve. -/
theorem fill_cap (dF : IsDiscCx T F B) (dD : IsDiscCx T D B)
    (hFD : ∀ s ∈ F.faces, s ∈ D.faces → s ∈ B.faces) (hF : F.faces.Finite) (hD : D.faces.Finite)
    (C : SqChart D.space) {R : ℝ} (hR : 1 ≤ R) (hcF : ∀ t ∈ triSet hF, Ctrl F R t)
    (hc : ∀ t ∈ triSet hD, Ctrl D R t) : ∃ (ℓ : ℕ) (M : ℝ), ∀ n, ∀ A : Finset (Option (triSet hD)),
      A.card = n + 1 → none ∈ A → (C.polySphere hD).Circuit ((C.polySphere hD).bd A) →
        ∃ p, C.IsCurve hD A p ∧ p.length ≤ ℓ + n ∧
          ∃ L, Filled ℝ (8 * R * M ^ 2) L (capSp hD F.space A) (sp (cyc p)) := by
  set P := C.polySphere hD with hP
  obtain ⟨CF⟩ := dF.chart
  -- the boundary curve of `D`
  obtain ⟨p₀, hp₀⟩ : ∃ p, C.IsBdCurve hD {none}ᶜ p := by
    have hb : P.Circuit (P.bd {none}ᶜ) := by
      rw [P.bd_compl, P.bd_singleton]
      exact ⟨P.edges_nonempty none, P.evenSet_edges none, P.polygon none⟩
    obtain ⟨n, hn⟩ : ∃ n, ({none}ᶜ : Finset (Option (triSet hD))).card = n + 1 := by
      obtain ⟨e, he⟩ := hb.1
      obtain ⟨φ, hφ, -⟩ := P.mem_bd.1 he
      exact Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨φ, hφ⟩).ne'
    obtain ⟨p, hp, -⟩ := C.filled_curve hD hR hc n _ hn (by simp) hb le_rfl
    exact ⟨p, hp⟩
  have hmem : ∀ e : edgeSet hD, e.1 ∈ cyc p₀ ↔ e.1 ∈ B.faces := fun e => by
    rw [← hp₀.mem e, C.toPoly_polySphere, ← hP, P.bd_compl, P.bd_singleton, dD.mem_none hD C]
  have hsp₀ : sp (cyc p₀) = bdSp hF := by
    rw [dF.bdSp_eq hF]
    ext w
    rw [mem_sp, SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, hs, hw⟩
      exact ⟨s, (hmem ⟨s, hp₀.edge s hs⟩).1 hs, hw⟩
    · rintro ⟨s, hs, hw⟩
      obtain ⟨e, he, h2, hse⟩ := dD.bdPure s hs
      exact ⟨e, (hmem ⟨e, (mem_edgeSet hD).2 ⟨dD.bdSub he, h2⟩⟩).2 he, hull_mono hse hw⟩
  set N := Fintype.card (Option (triSet hD)) with hN
  set M : ℝ := p₀.length + N + (triSet hF).card + 3 with hM
  have hM3 : 3 ≤ M := by
    have h1 : (0 : ℝ) ≤ p₀.length := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (triSet hF).card := Nat.cast_nonneg _
    linarith
  refine ⟨p₀.length, M, fun n => ?_⟩
  induction n with
  | zero =>
    intro A hA hnone _
    obtain ⟨φ, rfl⟩ := Finset.card_eq_one.1 hA
    obtain rfl : none = φ := Finset.mem_singleton.1 hnone
    refine ⟨p₀, ⟨hp₀.nodup, hp₀.three_le, hp₀.edge, fun e => ?_⟩, by omega,
      discConst R (triSet hF).card, ?_⟩
    · rw [← hp₀.mem e, C.toPoly_polySphere, ← hP, P.bd_compl]
    · have e1 : capSp hD F.space {none} = F.space := by
        ext w; simp [capSp, triSp]
      rw [e1, hsp₀]
      refine (filled_disc hF CF hR hcF).mono ?_ le_rfl
      have h1 : (0 : ℝ) ≤ p₀.length := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have : ((triSet hF).card : ℝ) + 2 ≤ M := by linarith
      gcongr
  | succ n ih =>
    intro A hA hnone hb
    obtain ⟨φ, hφ, hne, hb'⟩ := P.exists_erase_circuit_ne hb (by omega) hnone
    rcases φ with _ | t
    · exact absurd rfl hne
    have hcard : (A.erase (some t)).card = n + 1 := by
      rw [Finset.card_erase_of_mem hφ]; omega
    obtain ⟨p, hp, hl, L, hL⟩ := ih _ hcard (Finset.mem_erase.2 ⟨by simp, hnone⟩) hb'
    have hle : A.card ≤ N := Finset.card_le_univ A
    have hpM : (p.length : ℝ) + 1 ≤ M := by
      have h1 : ((p.length + 1 : ℕ) : ℝ) ≤ ((p₀.length + N : ℕ) : ℝ) := by
        exact_mod_cast (by omega)
      have h3 : (0 : ℝ) ≤ (triSet hF).card := Nat.cast_nonneg _
      push_cast at h1; linarith
    obtain ⟨p', hp', hl', hF'⟩ := C.add_triangle_cap hD hR hc hφ
      (fun _ => isCap_disc dF dD hFD hD C) (Finset.card_pos.1 (by omega)) hb hb' hM3 hpM hp hL
    exact ⟨p', hp', by omega, _, hF'⟩

/-- **A sphere without a triangle is a disc.** -/
theorem IsSphCx.erase_chart (σ : IsSphCx T S) (hT : T.faces.Finite) {t₀ : Finset (Sp 3)}
    (h₀ : t₀ ∈ S.faces) (h3 : t₀.card = 3) :
    Nonempty (SqChart (eraseCx S t₀ (σ.maximal h3)).space) := by
  classical
  obtain ⟨F, D, B, dF, dD, hFD, hS⟩ := σ.discs
  wlog h : t₀ ∈ D.faces generalizing F D
  · exact this D F dD dF (fun s h h' => hFD s h' h) (fun s => (hS s).trans or_comm)
      (((hS t₀).1 h₀).resolve_right h)
  have hF := hT.subset dF.sub
  have hD := hT.subset dD.sub
  obtain ⟨C⟩ := dD.chart
  obtain ⟨R, hR, hc⟩ := exists_ctrl hT
  obtain ⟨ℓ, M, hfill⟩ := fill_cap dF dD hFD hF hD C hR
    (fun t ht => Ctrl.sub dF.sub ((mem_triSet hF).1 ht).1 (hc t (dF.sub ((mem_triSet hF).1 ht).1)))
    fun t ht => Ctrl.sub dD.sub ((mem_triSet hD).1 ht).1 (hc t (dD.sub ((mem_triSet hD).1 ht).1))
  set P := C.polySphere hD with hP
  set τ : triSet hD := ⟨t₀, (mem_triSet hD).2 ⟨h, h3⟩⟩ with hτ
  have hnone : none ∈ ({some τ}ᶜ : Finset (Option (triSet hD))) := by simp
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨_, hnone⟩).ne'
  obtain ⟨p, -, -, L, hL⟩ := hfill n _ hn hnone (by
    rw [P.bd_compl, P.bd_singleton]
    exact ⟨P.edges_nonempty _, P.evenSet_edges _, P.polygon _⟩)
  have hsp : (eraseCx S t₀ (σ.maximal h3)).space = capSp hD F.space {some τ}ᶜ := by
    ext w
    rw [SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, ⟨hs, hne⟩, hw⟩
      have big : ∀ t ∈ D.faces, t.card = 3 → t ≠ t₀ → s ⊆ t → w ∈ capSp hD F.space {some τ}ᶜ :=
        fun t ht ht3 hne hst => Or.inr ⟨⟨t, (mem_triSet hD).2 ⟨ht, ht3⟩⟩, by
          simpa [hτ] using hne, hull_mono hst hw⟩
      by_cases hsF : s ∈ F.faces
      · exact Or.inl ⟨hnone, SimplicialComplex.mem_space_iff.2 ⟨s, hsF, hw⟩⟩
      have hsD := ((hS s).1 hs).resolve_left hsF
      obtain ⟨t, ht, ht3, hst⟩ := dD.exists_tri hT hsD
      by_cases htt : t = t₀
      swap
      · exact big t ht ht3 htt hst
      subst htt
      -- an edge of the erased triangle that contains `s`
      obtain ⟨x, hx, hxs⟩ : ∃ x ∈ t, x ∉ s := by
        by_contra! hcon
        exact hne (Finset.Subset.antisymm hst hcon)
      have h2 : (t.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, ht3]
      have hse : s ⊆ t.erase x := fun y hy =>
        Finset.mem_erase.2 ⟨fun e => hxs (e ▸ hy), hst hy⟩
      have heD : t.erase x ∈ D.faces :=
        D.down_closed ht (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega))
      by_cases heB : t.erase x ∈ B.faces
      · exact absurd (F.down_closed (dF.bdSub heB) hse (S.nonempty_of_mem_faces hs)) hsF
      · obtain ⟨a, b, hab, hu⟩ := dD.two_tri hT heD h2 heB
        obtain ⟨u, hut, hu'⟩ : ∃ u, u ≠ t ∧ (u = a ∨ u = b) := by
          by_cases h : a = t
          · exact ⟨b, fun h' => hab (h.trans h'.symm), Or.inr rfl⟩
          · exact ⟨a, h, Or.inl rfl⟩
        obtain ⟨c1, c2, c3⟩ := (hu u).2 hu'
        exact big u c1 c2 hut (hse.trans c3)
    · rintro (⟨-, hw⟩ | ⟨t, ht, hw⟩)
      · obtain ⟨s, hs, hw⟩ := SimplicialComplex.mem_space_iff.1 hw
        refine ⟨s, ⟨(hS s).2 (Or.inl hs), fun e => ?_⟩, hw⟩
        have := dF.card_le (hFD s hs (e ▸ h))
        rw [e] at this; omega
      · refine ⟨t.1, ⟨(hS _).2 (Or.inr ((mem_triSet hD).1 t.2).1), fun e => ?_⟩, hw⟩
        exact (by simpa using ht : t ≠ τ) (Subtype.ext e)
  rw [hsp]
  refine hL.nonempty_sqChart ?_
  have e2 : capSp hD F.space {some τ}ᶜ = F.space ∪ triSp hD {some τ}ᶜ := by
    ext w; simp [capSp]
  rw [e2]
  exact (isCompact_space hF).union (isCompact_triSp hD _)

/-! ### The cut -/

/-- The edges of the boundary of a disc form a simple closed curve. -/
theorem IsDiscCx.bd_circuit (d : IsDiscCx T D B) (hT : T.faces.Finite)
    {Z : Finset (Finset (Sp 3))} (hZ : ∀ e, e ∈ Z ↔ e ∈ B.faces ∧ e.card = 2) :
    (∀ x, Even {e ∈ Z | x ∈ e}.card) ∧
      ∀ Z' ⊆ Z, (∀ x, Even {e ∈ Z' | x ∈ e}.card) → Z' = ∅ ∨ Z' = Z := by
  have hD := hT.subset d.sub
  obtain ⟨C⟩ := d.chart
  set P := C.polySphere hD with hP
  have back : ∀ Z' ⊆ Z, ∃ z' ⊆ P.edges none,
      z'.map (Function.Embedding.subtype (· ∈ edgeSet hD)) = Z' := by
    intro Z' hZ'
    refine ⟨(P.edges none).filter fun e => e.1 ∈ Z', Finset.filter_subset _ _, ?_⟩
    ext e
    rw [Finset.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩; exact (Finset.mem_filter.1 he).2
    · intro he
      obtain ⟨h1, h2⟩ := (hZ e).1 (hZ' he)
      exact ⟨⟨e, (mem_edgeSet hD).2 ⟨d.bdSub h1, h2⟩⟩,
        Finset.mem_filter.2 ⟨(d.mem_none hD C _).2 h1, he⟩, rfl⟩
  have full : (P.edges none).map (Function.Embedding.subtype (· ∈ edgeSet hD)) = Z := by
    ext e
    rw [Finset.mem_map, hZ]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨(d.mem_none hD C e).1 he, ((mem_edgeSet hD).1 e.2).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨e, (mem_edgeSet hD).2 ⟨d.bdSub h1, h2⟩⟩, (d.mem_none hD C _).2 h1, rfl⟩
  have ev : ∀ z' : Finset (edgeSet hD), ∀ x,
      {e ∈ z'.map (Function.Embedding.subtype (· ∈ edgeSet hD)) | x ∈ e}.card =
        {e ∈ z' | x ∈ P.ends e}.card := by
    intro z' x
    rw [Finset.filter_map, Finset.card_map]; rfl
  refine ⟨fun x => ?_, fun Z' hZ' heven => ?_⟩
  · rw [← full, ev]; exact P.evenSet_edges none x
  · obtain ⟨z', hz', rfl⟩ := back Z' hZ'
    rcases P.polygon none z' hz' fun x => (ev z' x) ▸ heven x with h | h
    · exact Or.inl (by rw [h, Finset.map_empty])
    · exact Or.inr (by rw [h, full])

/-- A triangulated simple closed curve: a nonempty set of edges, even at each vertex, and minimal
for this property. -/
structure IsCircCx (B : SimplicialComplex ℝ (Sp 3)) : Prop where
  pure : ∀ s ∈ B.faces, ∃ e ∈ B.faces, e.card = 2 ∧ s ⊆ e
  nonempty : ∃ e ∈ B.faces, e.card = 2
  circuit : ∀ Z : Finset (Finset (Sp 3)), (∀ e, e ∈ Z ↔ e ∈ B.faces ∧ e.card = 2) →
    (∀ x, Even {e ∈ Z | x ∈ e}.card) ∧
      ∀ Z' ⊆ Z, (∀ x, Even {e ∈ Z' | x ∈ e}.card) → Z' = ∅ ∨ Z' = Z

theorem IsDiscCx.isCirc (d : IsDiscCx T D B) (hT : T.faces.Finite) : IsCircCx B :=
  ⟨d.bdPure, d.exists_edge (hT.subset d.sub), fun _ hZ => d.bd_circuit hT hZ⟩

theorem IsCircCx.card_le (d : IsCircCx B) {s : Finset (Sp 3)} (hs : s ∈ B.faces) :
    s.card ≤ 2 := by
  obtain ⟨e, -, h2, h⟩ := d.pure s hs
  exact h2 ▸ Finset.card_le_card h

/-- The side of the curve that does not contain the triangle `t₀`. -/
theorem IsSphCx.side (σ : IsSphCx T S) (hT : T.faces.Finite) (d : IsCircCx B)
    (hBS : B.faces ⊆ S.faces) {t₀ : Finset (Sp 3)} (h₀ : t₀ ∈ S.faces) (h3 : t₀.card = 3) :
    ∃ D₁, IsDiscCx T D₁ B ∧ D₁.faces ⊆ S.faces ∧ t₀ ∉ D₁.faces := by
  classical
  obtain ⟨C⟩ := σ.erase_chart hT h₀ h3
  set L := eraseCx S t₀ (σ.maximal h3) with hLdef
  have hS := hT.subset σ.sub
  have hL : L.faces.Finite := eraseCx_finite hS
  set P := C.polySphere hL with hP
  have hLT : L.faces ⊆ T.faces := fun s hs => σ.sub hs.1
  have hBL : ∀ e ∈ B.faces, e ∈ L.faces := fun e he => ⟨hBS he, fun h => by
    have := d.card_le he; rw [h] at this; omega⟩
  -- the curve
  set z : Finset (edgeSet hL) := Finset.univ.filter fun e => e.1 ∈ B.faces with hz
  have mz : ∀ e, e ∈ z ↔ e.1 ∈ B.faces := fun e => by simp [hz]
  set ι := Function.Embedding.subtype (· ∈ edgeSet hL) with hι
  have hZ : ∀ e, e ∈ z.map ι ↔ e ∈ B.faces ∧ e.card = 2 := by
    intro e
    rw [Finset.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨(mz e).1 he, ((mem_edgeSet hL).1 e.2).2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨e, (mem_edgeSet hL).2 ⟨hBL e h1, h2⟩⟩, (mz _).2 h1, rfl⟩
  have ev : ∀ z' : Finset (edgeSet hL), ∀ x,
      {e ∈ z'.map ι | x ∈ e}.card = {e ∈ z' | x ∈ P.ends e}.card := by
    intro z' x
    rw [Finset.filter_map, Finset.card_map]; rfl
  obtain ⟨c1, c2⟩ := d.circuit _ hZ
  have hcirc : P.Circuit z := by
    refine ⟨?_, fun x => (ev z x) ▸ c1 x, fun z' hz' heven => ?_⟩
    · obtain ⟨e, he, h2⟩ := d.nonempty
      exact ⟨⟨e, (mem_edgeSet hL).2 ⟨hBL e he, h2⟩⟩, (mz _).2 he⟩
    · rcases c2 _ (Finset.map_subset_map.2 hz') fun x => (ev z' x) ▸ heven x with h | h
      · exact Or.inl (Finset.map_eq_empty.1 h)
      · exact Or.inr (Finset.map_injective ι h)
  obtain ⟨A, hA, hnone⟩ := P.exists_bd hcirc.2.1 none
  obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := by
    obtain ⟨e, he⟩ := hcirc.1
    obtain ⟨φ, hφ, -⟩ := P.mem_bd.1 (hA ▸ he)
    exact Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨φ, hφ⟩).ne'
  obtain ⟨R, hR, hc⟩ := exists_ctrl hT
  obtain ⟨p, -, hF⟩ := C.filled_curve hL hR (fun t ht => Ctrl.sub hLT ((mem_triSet hL).1 ht).1
    (hc t (hLT ((mem_triSet hL).1 ht).1))) n A hn hnone (hA ▸ hcirc) le_rfl
  let D₁ : SimplicialComplex ℝ (Sp 3) :=
    { faces := {s ∈ L.faces | ∃ t : triSet hL, some t ∈ A ∧ s ⊆ t.1}
      isRelLowerSet_faces := fun _ hs => ⟨L.nonempty_of_mem_faces hs.1, fun _ hts ht =>
        ⟨L.down_closed hs.1 hts ht, hs.2.imp fun _ h => ⟨h.1, hts.trans h.2⟩⟩⟩
      indep := fun hs => L.indep hs.1
      inter_subset_convexHull := fun hs ht => L.inter_subset_convexHull hs.1 ht.1 }
  have m₁ : ∀ s, s ∈ D₁.faces ↔ s ∈ L.faces ∧ ∃ t : triSet hL, some t ∈ A ∧ s ⊆ t.1 :=
    fun _ => Iff.rfl
  have tri₁ : ∀ s ∈ D₁.faces, s.card = 3 → ∃ t : triSet hL, some t ∈ A ∧ s = t.1 := by
    rintro s ⟨-, t, ht, hst⟩ hs3
    exact ⟨t, ht, Finset.eq_of_subset_of_card_le hst (by rw [((mem_triSet hL).1 t.2).2, hs3])⟩
  have tri₂ : ∀ t : triSet hL, some t ∈ A → t.1 ∈ D₁.faces := fun t ht =>
    ⟨((mem_triSet hL).1 t.2).1, t, ht, subset_rfl⟩
  have hsp : D₁.space = triSp hL A := by
    ext w
    rw [SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, ⟨-, t, ht, hst⟩, hw⟩; exact ⟨t, ht, hull_mono hst hw⟩
    · rintro ⟨t, ht, hw⟩; exact ⟨t.1, tri₂ t ht, hw⟩
  refine ⟨D₁, ⟨fun s hs => hLT hs.1, ?_, fun s hs => ?_, fun e he h2 => ?_, d.pure⟩,
    fun s hs => hs.1.1, fun h => h.1.2 rfl⟩
  · rw [hsp]; exact hF.nonempty_sqChart (isCompact_triSp hL A)
  · obtain ⟨e, he, h2, hse⟩ := d.pure s hs
    have h1 : (⟨e, (mem_edgeSet hL).2 ⟨hBL e he, h2⟩⟩ : edgeSet hL) ∈ P.bd A := by
      rw [hA]; exact (mz _).2 he
    obtain ⟨φ, hφ, -, -, h4, -⟩ := P.mem_bd.1 h1
    rcases φ with _ | t
    · exact absurd hφ hnone
    · exact ⟨hBL s hs, t, hφ, hse.trans ((mem_polyEdges_some hL).1 h4)⟩
  · obtain ⟨heL, t, htA, het⟩ := he
    set g : edgeSet hL := ⟨e, (mem_edgeSet hL).2 ⟨heL, h2⟩⟩ with hg
    obtain ⟨φ, ψ, hne, hφψ⟩ := P.two_faces g
    have h1 : e ∈ B.faces ↔ (φ ∈ A ↔ ψ ∉ A) := by
      rw [← P.mem_bd_iff hφψ, hA, mz]
    have hin : ∀ u : triSet hL, e ⊆ u.1 ↔ some u = φ ∨ some u = ψ := fun u => by
      rw [← hφψ]; exact (mem_polyEdges_some hL (t := u) (e := g)).symm
    have hset : ∀ u, u ∈ {t ∈ D₁.faces | t.card = 3 ∧ e ⊆ t} ↔
        ∃ v : triSet hL, some v ∈ A ∧ (some v = φ ∨ some v = ψ) ∧ u = v.1 := by
      intro u
      constructor
      · rintro ⟨h3, h4, h5⟩
        obtain ⟨v, hv, rfl⟩ := tri₁ u h3 h4
        exact ⟨v, hv, (hin v).1 h5, rfl⟩
      · rintro ⟨v, hv, h3, rfl⟩
        exact ⟨tri₂ v hv, ((mem_triSet hL).1 v.2).2, (hin v).2 h3⟩
    have two : φ ∈ A → ψ ∈ A → {t ∈ D₁.faces | t.card = 3 ∧ e ⊆ t}.ncard = 2 := by
      intro h3 h4
      rcases φ with _ | a
      · exact absurd h3 hnone
      rcases ψ with _ | b
      · exact absurd h4 hnone
      refine ncard_eq_two.2 ⟨a.1, b.1, fun h => hne (congrArg some (Subtype.ext h)), ?_⟩
      ext u
      rw [hset, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨v, -, h5 | h5, rfl⟩
        exacts [Or.inl (by rw [Option.some.inj h5]), Or.inr (by rw [Option.some.inj h5])]
      · rintro (rfl | rfl)
        exacts [⟨a, h3, Or.inl rfl, rfl⟩, ⟨b, h4, Or.inr rfl, rfl⟩]
    have one : ∀ α β : Option (triSet hL), α ∈ A → β ∉ A →
        (∀ v : triSet hL, (some v = φ ∨ some v = ψ) ↔ (some v = α ∨ some v = β)) →
          {t ∈ D₁.faces | t.card = 3 ∧ e ⊆ t}.ncard = 1 := by
      intro α β h3 h4 h5
      rcases α with _ | a
      · exact absurd h3 hnone
      refine ncard_eq_one.2 ⟨a.1, ?_⟩
      ext u
      rw [hset, mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, h6, rfl⟩
        rcases (h5 v).1 h6 with h7 | h7
        · rw [Option.some.inj h7]
        · exact absurd (h7 ▸ hv) h4
      · rintro rfl; exact ⟨a, h3, (h5 a).2 (Or.inl rfl), rfl⟩
    rw [h1]
    by_cases h3 : φ ∈ A <;> by_cases h4 : ψ ∈ A
    · rw [two h3 h4]; simp [h3, h4]
    · rw [one φ ψ h3 h4 fun _ => Iff.rfl]; simp [h3, h4]
    · rw [one ψ φ h4 h3 fun _ => or_comm]; simp [h3, h4]
    · rcases (hin t).1 het with h5 | h5
      exacts [absurd (h5 ▸ htA) h3, absurd (h5 ▸ htA) h4]

/-- Two discs of a sphere with the same boundary, one of which does not contain the other one, are
the two sides of this boundary. -/
theorem split_of (hT : T.faces.Finite) (σ : IsSphCx T S) (d₁ : IsDiscCx T D₁ B)
    (d₂ : IsDiscCx T D₂ B) (s₁ : D₁.faces ⊆ S.faces) (s₂ : D₂.faces ⊆ S.faces)
    {t₁ : Finset (Sp 3)} (ht₁ : t₁ ∈ D₁.faces) (h31 : t₁.card = 3) (n₂ : t₁ ∉ D₂.faces) :
    (∀ s ∈ D₁.faces, s ∈ D₂.faces → s ∈ B.faces) ∧
      ∀ s, s ∈ S.faces ↔ s ∈ D₁.faces ∨ s ∈ D₂.faces := by
  classical
  -- how a disc of `S` with boundary `B` contains the triangles at an edge
  have cross : ∀ {X : SimplicialComplex ℝ (Sp 3)}, IsDiscCx T X B → X.faces ⊆ S.faces →
      ∀ e ∈ S.faces, e.card = 2 → ∀ t t', t ≠ t' →
        (∀ u, u ∈ S.faces ∧ u.card = 3 ∧ e ⊆ u ↔ u = t ∨ u = t') →
          (e ∈ B.faces ↔ (t ∈ X.faces ↔ t' ∉ X.faces)) := by
    intro X dX hX e he h2 t t' hne h
    obtain ⟨a1, a2, a3⟩ := (h t).2 (Or.inl rfl)
    obtain ⟨b1, b2, b3⟩ := (h t').2 (Or.inr rfl)
    have hen := S.nonempty_of_mem_faces he
    constructor
    · intro heB
      obtain ⟨u, hu, hu3, heu, huniq⟩ := dX.exists_unique_tri heB h2
      rcases (h u).1 ⟨hX hu, hu3, heu⟩ with rfl | rfl
      · exact iff_of_true hu fun h' => hne (huniq _ h' b2 b3).symm
      · exact iff_of_false (fun h' => hne (huniq _ h' a2 a3)) fun h' => h' hu
    · intro h1
      by_contra heB
      have hX' : e ∈ X.faces := by
        by_cases k : t ∈ X.faces
        · exact X.down_closed k a3 hen
        · exact X.down_closed (not_not.1 fun k' => k (h1.2 k')) b3 hen
      obtain ⟨v, v', hv, hvv⟩ := dX.two_tri hT hX' h2 heB
      obtain ⟨c1, c2⟩ := (hvv v).2 (Or.inl rfl)
      obtain ⟨c3, c4⟩ := (hvv v').2 (Or.inr rfl)
      rcases (h v).1 ⟨hX c1, c2⟩ with rfl | rfl <;> rcases (h v').1 ⟨hX c3, c4⟩ with rfl | rfl <;>
        tauto
  -- each triangle of `S` is in one of the two discs
  have hone : ∀ t ∈ S.faces, t.card = 3 → (t ∈ D₁.faces ↔ t ∉ D₂.faces) := by
    intro t ht h3
    refine σ.connected hT (A := {t | t ∈ D₁.faces ↔ t ∉ D₂.faces}) (fun e he h2 u hu u' hu' k k' a
      a' hA => ?_) (s₁ ht₁) h31 ht h3 (iff_of_true ht₁ n₂)
    by_cases huu : u = u'
    · exact huu ▸ hA
    obtain ⟨v, v', hv, hvv⟩ := σ.two_tri hT he h2
    have c1 := cross d₁ s₁ e he h2 v v' hv hvv
    have c2 := cross d₂ s₂ e he h2 v v' hv hvv
    rw [mem_ofPred_eq] at hA ⊢
    rcases (hvv u).1 ⟨hu, k, a⟩ with rfl | rfl <;>
      rcases (hvv u').1 ⟨hu', k', a'⟩ with rfl | rfl <;> tauto
  refine ⟨fun s h h' => ?_, fun s => ⟨fun hs => ?_, fun h => h.elim (fun h => s₁ h) fun h => s₂ h⟩⟩
  · -- a common simplex of the two discs
    obtain ⟨a, a1, a2, a3⟩ := d₁.exists_tri hT h
    obtain ⟨b, b1, b2, b3⟩ := d₂.exists_tri hT h'
    have hbn : b ∉ D₁.faces := fun k => (hone b (s₂ b1) b2).1 k b1
    have hsn := D₁.nonempty_of_mem_faces h
    have hsc := σ.card_le (s₁ h)
    obtain ⟨x, hx⟩ := hsn
    by_cases hs1 : s.card = 1
    · -- a vertex
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hs1
      obtain rfl := Finset.mem_singleton.1 hx
      by_contra hB
      refine hbn (σ.link hT (A := D₁.faces) (x := x) (fun e he h2 hxe u hu u' hu' k k' c c' hu1 =>
        ?_) (s₁ a1) a2 (a3 hx) (s₂ b1) b2 (b3 hx) a1)
      by_cases huu : u = u'
      · exact huu ▸ hu1
      obtain ⟨v, v', hv, hvv⟩ := σ.two_tri hT he h2
      have c1 := cross d₁ s₁ e he h2 v v' hv hvv
      have heB : e ∉ B.faces := fun k => hB (singleton_mem_faces k hxe)
      rcases (hvv u).1 ⟨hu, k, c⟩ with rfl | rfl <;>
        rcases (hvv u').1 ⟨hu', k', c'⟩ with rfl | rfl <;> tauto
    by_cases hs2 : s.card = 2
    · -- an edge
      obtain ⟨v, v', hv, hvv⟩ := σ.two_tri hT (s₁ h) hs2
      rw [cross d₁ s₁ s (s₁ h) hs2 v v' hv hvv]
      have hab : a ≠ b := fun e => hbn (e ▸ a1)
      rcases (hvv a).1 ⟨s₁ a1, a2, a3⟩ with rfl | rfl <;>
        rcases (hvv b).1 ⟨s₂ b1, b2, b3⟩ with rfl | rfl <;> tauto
    · -- a triangle
      have := Finset.card_pos.2 ⟨x, hx⟩
      exact absurd h' ((hone s (s₁ h) (by omega)).1 h)
  · obtain ⟨t, ht, h3, hst⟩ := σ.exists_tri hT hs
    have hsn := S.nonempty_of_mem_faces hs
    by_cases k : t ∈ D₁.faces
    · exact Or.inl (D₁.down_closed k hst hsn)
    · exact Or.inr (D₂.down_closed (not_not.1 fun k' => k ((hone t ht h3).2 k')) hst hsn)

/-- **A curve cuts a sphere into two discs.** This is the theorem of Schoenflies for a triangulated
sphere. -/
theorem curve_split (hT : T.faces.Finite) (σ : IsSphCx T S) (d : IsCircCx B)
    (hBS : B.faces ⊆ S.faces) :
    ∃ D₁ D₂, IsDiscCx T D₁ B ∧ IsDiscCx T D₂ B ∧ D₁.faces ⊆ S.faces ∧ D₂.faces ⊆ S.faces ∧
      (∀ s ∈ D₁.faces, s ∈ D₂.faces → s ∈ B.faces) ∧
      ∀ s, s ∈ S.faces ↔ s ∈ D₁.faces ∨ s ∈ D₂.faces := by
  obtain ⟨e₀, he₀, h20⟩ := d.nonempty
  obtain ⟨t₀, ht₀, h30, -⟩ := σ.exists_tri hT (hBS he₀)
  obtain ⟨D₁, d₁, s₁, n₁⟩ := σ.side hT d hBS ht₀ h30
  obtain ⟨t₁, ht₁, h31, -⟩ := d₁.exists_tri hT (d₁.bdSub he₀)
  obtain ⟨D₂, d₂, s₂, n₂⟩ := σ.side hT d hBS (s₁ ht₁) h31
  obtain ⟨h1, h2⟩ := split_of hT σ d₁ d₂ s₁ s₂ ht₁ h31 n₂
  exact ⟨D₁, D₂, d₁, d₂, s₁, s₂, h1, h2⟩

/-- The disc `D` meets the sphere `S` in its boundary `B`. -/
theorem sphere_split (hT : T.faces.Finite) (σ : IsSphCx T S) (d : IsDiscCx T D B)
    (hBS : B.faces ⊆ S.faces) (hDS : ∀ s ∈ D.faces, s ∈ S.faces → s ∈ B.faces) :
    ∃ D₁ D₂, IsTheta T D D₁ D₂ B ∧ ∀ s, s ∈ S.faces ↔ s ∈ D₁.faces ∨ s ∈ D₂.faces := by
  obtain ⟨D₁, D₂, d₁, d₂, s₁, s₂, h1, h2⟩ := curve_split hT σ (d.isCirc hT) hBS
  exact ⟨D₁, D₂, ⟨d, d₁, d₂, fun s h h' => hDS s h' (s₁ h), fun s h h' => hDS s h' (s₂ h), h1⟩, h2⟩

/-- The complement of a disc of a sphere is a disc. -/
theorem IsSphCx.compl_disc (σ : IsSphCx T S) (hT : T.faces.Finite) (d : IsDiscCx T D B)
    (hDS : D.faces ⊆ S.faces) : ∃ D₁, IsDiscCx T D₁ B ∧
      (∀ s ∈ D₁.faces, s ∈ D.faces → s ∈ B.faces) ∧
      ∀ s, s ∈ S.faces ↔ s ∈ D₁.faces ∨ s ∈ D.faces := by
  obtain ⟨e₀, he₀, -⟩ := d.exists_edge (hT.subset d.sub)
  obtain ⟨t₀, ht₀, h30, -⟩ := d.exists_tri hT (d.bdSub he₀)
  obtain ⟨D₁, d₁, s₁, n₁⟩ := σ.side hT (d.isCirc hT) (fun _ h => hDS (d.bdSub h)) (hDS ht₀) h30
  obtain ⟨h1, h2⟩ := split_of hT σ d d₁ hDS s₁ ht₀ h30 n₁
  exact ⟨D₁, d₁, fun s h h' => h1 s h' h, fun s => (h2 s).trans or_comm⟩

/-- **Proposition 2.6 of [Alex]**, for a sphere `S` and a disc `D` that meets `S` in its boundary.
The discs `D₁` and `D₂` of the note are constructed. -/
theorem theta_fill_cut {N R : ℝ} (hT : T.faces.Finite) (hTc : IsPreconnected T.spaceᶜ)
    (σ : IsSphCx T S) (d : IsDiscCx T D B) (hBS : B.faces ⊆ S.faces)
    (hDS : ∀ s ∈ D.faces, s ∈ S.faces → s ∈ B.faces) (hS : S.space ⊆ interior T.space)
    (hD : D.space ⊆ interior T.space) (hN1 : 1 ≤ N) (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R)
    (hRN : R ≤ Real.exp N) (hc : ∀ s ∈ T.faces, Ctrl T R s) :
    ∃ D₁ D₂, IsTheta T D D₁ D₂ B ∧ (∀ s, s ∈ S.faces ↔ s ∈ D₁.faces ∨ s ∈ D₂.faces) ∧
      ∀ L₁ L₂ : ℝ,
        Filled (Dbl ℝ) (bdConst N) L₁ (inside (D₁.space ∪ D.space)) (D₁.space ∪ D.space) →
        Filled (Dbl ℝ) (bdConst N) L₂ (inside (D₂.space ∪ D.space)) (D₂.space ∪ D.space) →
        Filled (Dbl ℝ) (bdConst N) (thetaConst N * (L₁ * L₂)) (inside S.space) S.space := by
  obtain ⟨D₁, D₂, θ, h⟩ := sphere_split hT σ d hBS hDS
  have e := space_of_iff h
  refine ⟨D₁, D₂, θ, h, fun L₁ L₂ h₁ h₂ => ?_⟩
  rw [e] at hS ⊢
  exact theta_fill_sphere hT hTc θ hD (subset_union_left.trans hS) (subset_union_right.trans hS)
    hN1 hN hR hRN hc h₁ h₂

end DetCofPos.Alexander
