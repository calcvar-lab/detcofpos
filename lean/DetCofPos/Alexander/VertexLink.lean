import DetCofPos.Alexander.ImageCx

/-!
# The part of a sphere near a vertex

Tools for Step 4 of Section 4 of [Alex]. Let `S` be a triangulated sphere and `v` a vertex of `S`.

* `IsSphCx.isCirc_link`: the link of `v` in `S` is a simple closed curve.
* `IsSphCx.exists_link_chart`: this link has a chart onto the unit circle.
* `exists_gauge_chart`: let `g` be the gauge of a convex body, seen from `v`. If each simplex that
  meets the body contains `v`, the part of the complex in the body has a chart onto the unit disc.
  The norm of the chart is `g`.
* `IsDiscCx.mem_bdry_iff`: in a chart of a triangulated disc onto the unit disc, the boundary
  complex is the set of the points of norm one.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

variable {T S D B : SimplicialComplex ℝ (Sp 3)} {v : Sp 3}

/-! ### The link of a vertex of a sphere -/

/-- An edge of the link of `v` spans a triangle with `v`. -/
theorem IsSphCx.link_edge (σ : IsSphCx T S) {e : Finset (Sp 3)} (he : e ∈ (linkCx S {v}).faces)
    (h2 : e.card = 2) : v ∉ e ∧ insert v e ∈ S.faces ∧ (insert v e).card = 3 := by
  obtain ⟨-, hv, u, hu, hvu, heu⟩ := he
  have hve : v ∉ e := fun h => hv (Finset.singleton_subset_iff.2 h)
  have h3 : (insert v e).card = 3 := by rw [Finset.card_insert_of_notMem hve, h2]
  have hsub : insert v e ⊆ u := Finset.insert_subset (Finset.singleton_subset_iff.1 hvu) heu
  have e' : insert v e = u := Finset.eq_of_subset_of_card_le hsub (by rw [h3]; exact σ.card_le hu)
  exact ⟨hve, e' ▸ hu, h3⟩

/-- The edge opposite to `v` in a triangle is in the link of `v`. -/
theorem link_of_tri {t : Finset (Sp 3)} (ht : t ∈ S.faces) (h3 : t.card = 3) (hv : v ∈ t) :
    t.erase v ∈ (linkCx S {v}).faces ∧ (t.erase v).card = 2 := by
  have h2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, h3]
  have hne : (t.erase v).Nonempty := Finset.card_pos.1 (by omega)
  exact ⟨⟨S.down_closed ht (Finset.erase_subset _ _) hne,
    fun h => Finset.notMem_erase v t (Finset.singleton_subset_iff.1 h), t, ht,
    Finset.singleton_subset_iff.2 hv, Finset.erase_subset _ _⟩, h2⟩

/-- The edges of the link of `v` at `x` are opposite to `v` in the two triangles at the edge
`{v, x}`. -/
theorem IsSphCx.link_at (σ : IsSphCx T S) (hT : T.faces.Finite) {x : Sp 3} (hx : x ≠ v)
    {t₁ t₂ : Finset (Sp 3)} (ht₁ : t₁ ∈ S.faces) (h31 : t₁.card = 3) (ht₂ : t₂ ∈ S.faces)
    (h32 : t₂.card = 3) (hne : t₁ ≠ t₂) (hs₁ : {v, x} ⊆ t₁) (hs₂ : {v, x} ⊆ t₂)
    (e : Finset (Sp 3)) :
    (e ∈ (linkCx S {v}).faces ∧ e.card = 2) ∧ x ∈ e ↔ e = t₁.erase v ∨ e = t₂.erase v := by
  have hvx : ({v, x} : Finset (Sp 3)).card = 2 := Finset.card_pair hx.symm
  obtain ⟨t, t', -, h⟩ := σ.two_tri hT (S.down_closed ht₁ hs₁ (by simp)) hvx
  have h' : ∀ u, u ∈ S.faces ∧ u.card = 3 ∧ {v, x} ⊆ u ↔ u = t₁ ∨ u = t₂ := by
    intro u
    rw [h]
    rcases (h t₁).1 ⟨ht₁, h31, hs₁⟩ with a | a <;> rcases (h t₂).1 ⟨ht₂, h32, hs₂⟩ with b | b
    · exact absurd (a.trans b.symm) hne
    · rw [a, b]
    · rw [a, b]; exact or_comm
    · exact absurd (a.trans b.symm) hne
  constructor
  · rintro ⟨⟨he, h2⟩, hxe⟩
    obtain ⟨hve, hi, h3⟩ := σ.link_edge he h2
    have sub : ({v, x} : Finset (Sp 3)) ⊆ insert v e := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.1 hy]; exact Finset.mem_insert_of_mem hxe
    rcases (h' (insert v e)).1 ⟨hi, h3, sub⟩ with k | k
    · left; rw [← k, Finset.erase_insert hve]
    · right; rw [← k, Finset.erase_insert hve]
  · have one : ∀ u, u ∈ S.faces → u.card = 3 → {v, x} ⊆ u →
        (u.erase v ∈ (linkCx S {v}).faces ∧ (u.erase v).card = 2) ∧ x ∈ u.erase v :=
      fun u hu h3 hs => ⟨link_of_tri hu h3 (hs (by simp)), Finset.mem_erase.2 ⟨hx, hs (by simp)⟩⟩
    rintro (rfl | rfl)
    exacts [one t₁ ht₁ h31 hs₁, one t₂ ht₂ h32 hs₂]

/-- **The link of a vertex of a sphere is a simple closed curve.** -/
theorem IsSphCx.isCirc_link (σ : IsSphCx T S) (hT : T.faces.Finite) (hv : {v} ∈ S.faces) :
    IsCircCx (linkCx S {v}) := by
  obtain ⟨t₀, ht₀, h30, hvt₀⟩ := σ.exists_tri hT hv
  have hvt₀ : v ∈ t₀ := Finset.singleton_subset_iff.1 hvt₀
  have ins : ∀ {u : Finset (Sp 3)}, v ∈ u → insert v (u.erase v) = u := fun h =>
    Finset.insert_erase h
  refine ⟨fun s hs => ?_, ⟨_, (link_of_tri ht₀ h30 hvt₀).1, (link_of_tri ht₀ h30 hvt₀).2⟩,
    fun Z hZ => ⟨fun x => ?_, fun Z' hZ' hev => ?_⟩⟩
  · obtain ⟨-, hvs, u, hu, hvu, hsu⟩ := hs
    obtain ⟨t, ht, h3, hut⟩ := σ.exists_tri hT hu
    have hvt : v ∈ t := hut (Finset.singleton_subset_iff.1 hvu)
    exact ⟨t.erase v, (link_of_tri ht h3 hvt).1, (link_of_tri ht h3 hvt).2, fun y hy =>
      Finset.mem_erase.2 ⟨fun e => hvs (Finset.singleton_subset_iff.2 (e ▸ hy)), hut (hsu hy)⟩⟩
  · -- the number of edges at `x` is zero or two
    by_cases hx : ∃ e ∈ Z, x ∈ e
    · obtain ⟨e₀, he₀, hxe₀⟩ := hx
      obtain ⟨hl, h2⟩ := (hZ e₀).1 he₀
      obtain ⟨hve, hi, h3⟩ := σ.link_edge hl h2
      have hxv : x ≠ v := fun k => hve (k ▸ hxe₀)
      have sub : ({v, x} : Finset (Sp 3)) ⊆ insert v e₀ := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.1 hy]; exact Finset.mem_insert_of_mem hxe₀
      obtain ⟨t, t', hne, h⟩ := σ.two_tri hT (S.down_closed hi sub (by simp))
        (Finset.card_pair hxv.symm)
      obtain ⟨a1, a2, a3⟩ := (h t).2 (Or.inl rfl)
      obtain ⟨b1, b2, b3⟩ := (h t').2 (Or.inr rfl)
      have key := σ.link_at hT hxv a1 a2 b1 b2 hne a3 b3
      have e : {e ∈ Z | x ∈ e} = {t.erase v, t'.erase v} := by
        ext e
        rw [Finset.mem_filter, hZ, key, Finset.mem_insert, Finset.mem_singleton]
      rw [e, Finset.card_pair fun k => hne (by rw [← ins (a3 (by simp)), k, ins (b3 (by simp))])]
      exact even_two
    · have e : {e ∈ Z | x ∈ e} = ∅ := Finset.filter_eq_empty_iff.2 fun e he hxe => hx ⟨e, he, hxe⟩
      rw [e, Finset.card_empty]; exact Even.zero
  · by_cases hem : Z' = ∅
    · exact Or.inl hem
    obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.2 hem
    refine Or.inr (Finset.Subset.antisymm hZ' fun e he => ?_)
    obtain ⟨hl₀, h20⟩ := (hZ e₀).1 (hZ' he₀)
    obtain ⟨hve₀, hi₀, h3₀⟩ := σ.link_edge hl₀ h20
    obtain ⟨hl, h2⟩ := (hZ e).1 he
    obtain ⟨hve, hi, h3⟩ := σ.link_edge hl h2
    have := σ.link hT (A := {t | t.erase v ∈ Z'}) (x := v) ?_ hi₀ h3₀ (Finset.mem_insert_self _ _)
      hi h3 (Finset.mem_insert_self _ _) (by
        change (insert v e₀).erase v ∈ Z'
        rwa [Finset.erase_insert hve₀])
    · have this : (insert v e).erase v ∈ Z' := this
      rwa [Finset.erase_insert hve] at this
    intro e₁ he₁ h21 hve₁ t₁ ht₁ t₂ ht₂ h31 h32 hs₁ hs₂ hA
    by_cases hne : t₁ = t₂
    · exact hne ▸ hA
    obtain ⟨x, hxv, rfl⟩ : ∃ x, x ≠ v ∧ e₁ = {v, x} := by
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h21
      rcases Finset.mem_insert.1 hve₁ with k | k
      · exact ⟨b, fun k' => hab (k'.trans k).symm, by rw [k]⟩
      · rw [Finset.mem_singleton] at k
        exact ⟨a, fun k' => hab (k'.trans k), by rw [k, Finset.pair_comm]⟩
    have key := σ.link_at hT hxv ht₁ h31 ht₂ h32 hne hs₁ hs₂
    by_contra hcon
    have hcon : t₂.erase v ∉ Z' := hcon
    have hA : t₁.erase v ∈ Z' := hA
    have e : {e ∈ Z' | x ∈ e} = {t₁.erase v} := by
      ext e
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases (key e).1 ⟨(hZ e).1 (hZ' h1), h2⟩ with k | k
        · exact k
        · exact absurd (k ▸ h1) hcon
      · rintro rfl
        exact ⟨hA, Finset.mem_erase.2 ⟨hxv, hs₁ (by simp)⟩⟩
    have := hev x
    rw [e, Finset.card_singleton] at this
    exact Nat.not_even_one this

/-- **The link of a vertex of a sphere has a chart onto the unit circle.** -/
theorem IsSphCx.exists_link_chart (σ : IsSphCx T S) (hT : T.faces.Finite) (hv : {v} ∈ S.faces) :
    ∃ γ : Sp 3 → Dbl ℝ, ContinuousOn γ (Alexander.link S {v}) ∧
      InjOn γ (Alexander.link S {v}) ∧ γ '' Alexander.link S {v} = sphere 0 1 := by
  obtain ⟨D₁, D₂, d₁, -⟩ := curve_split hT σ (σ.isCirc_link hT hv) fun s hs => hs.1
  obtain ⟨R, δ, h⟩ := d₁.exists_isDiscChart hT
  rw [linkCx_space] at h
  exact ⟨δ, h.dist.contOn.mono h.sub, h.dist.inj.mono h.sub, h.bdry⟩

/-! ### Charts onto the unit disc -/

/-- The inverse of a continuous injective map on a compact set is continuous. -/
theorem continuousOn_of_leftInv {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [T2Space F] {X : Set E} (hX : IsCompact X) {φ : E → F} (hc : ContinuousOn φ X) {β : F → E}
    (hβ : ∀ x ∈ X, β (φ x) = x) : ContinuousOn β (φ '' X) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨φ '' (X ∩ t), ((hX.inter_right ht).image_of_continuousOn
    (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx, by rwa [mem_preimage, hβ x hx] at h1⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hβ x hx]; exact hxt, x, hx, rfl⟩

/-- A continuous injective map from the open unit disc to the closed one has its values in the open
one. -/
theorem mapsTo_ball_dbl {u : Dbl ℝ → Dbl ℝ} (hc : ContinuousOn u (ball 0 1))
    (hi : InjOn u (ball 0 1)) (hm : MapsTo u (ball 0 1) (closedBall 0 1)) :
    MapsTo u (ball 0 1) (ball 0 1) := by
  have o := isOpen_image_dbl isOpen_ball hc hi
  have k := interior_maximal hm.image_subset o
  rw [interior_closedBall (0 : Dbl ℝ) one_ne_zero] at k
  exact fun w hw => k (mem_image_of_mem u hw)

/-- **The boundary of a triangulated disc, in a chart.** -/
theorem IsDiscCx.mem_bdry_iff (d : IsDiscCx T D B) (hT : T.faces.Finite) {α : Sp 3 → Dbl ℝ}
    (hα : ContinuousOn α D.space) (hi : InjOn α D.space) (hs : α '' D.space = closedBall 0 1)
    {x : Sp 3} (hx : x ∈ D.space) : x ∈ B.space ↔ ‖α x‖ = 1 := by
  obtain ⟨R, δ, h⟩ := d.exists_isDiscChart hT
  obtain ⟨k, k1, k2, -⟩ := h.dist.symm
  have cD := isCompact_space (hT.subset d.sub)
  have hβ : ∀ y ∈ D.space, Function.invFunOn α D.space (α y) = y := fun y hy =>
    hi.leftInvOn_invFunOn hy
  have cβ : ContinuousOn (Function.invFunOn α D.space) (closedBall 0 1) :=
    hs ▸ continuousOn_of_leftInv cD hα hβ
  have mβ : ∀ w ∈ ball (0 : Dbl ℝ) 1, Function.invFunOn α D.space w ∈ D.space ∧
      α (Function.invFunOn α D.space w) = w := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := hs.symm.subset (ball_subset_closedBall hw)
    rw [hβ y hy]; exact ⟨hy, rfl⟩
  have hα1 : ‖α x‖ ≤ 1 := mem_closedBall_zero_iff.1 (hs.subset (mem_image_of_mem α hx))
  have hδ1 : ‖δ x‖ ≤ 1 := mem_closedBall_zero_iff.1 (h.dist.mapsTo hx)
  constructor
  · intro hB
    by_contra hne
    have hw : α x ∈ ball (0 : Dbl ℝ) 1 := mem_ball_zero_iff.2 (lt_of_le_of_ne hα1 hne)
    have := mapsTo_ball_dbl (u := fun w => δ (Function.invFunOn α D.space w))
      (h.dist.contOn.comp (cβ.mono ball_subset_closedBall) fun w hw => (mβ w hw).1)
      (fun w hw w' hw' e => by
        have e' := h.dist.inj (mβ w hw).1 (mβ w' hw').1 e
        rw [← (mβ w hw).2, e', (mβ w' hw').2])
      (fun w hw => h.dist.mapsTo (mβ w hw).1) hw
    simp only [hβ x hx] at this
    exact (mem_ball_zero_iff.1 this).ne (h.norm_eq hB)
  · intro h1
    by_contra hB
    have hw : δ x ∈ ball (0 : Dbl ℝ) 1 := by
      refine mem_ball_zero_iff.2 (lt_of_le_of_ne hδ1 fun e => hB ?_)
      have h2 : δ x ∈ δ '' B.space := by rw [h.bdry]; exact mem_sphere_zero_iff_norm.2 e
      obtain ⟨y, hy, e⟩ := h2
      rwa [← h.dist.inj (h.sub hy) hx e]
    have kD : ∀ w ∈ ball (0 : Dbl ℝ) 1, k w ∈ D.space := fun w hw =>
      k1.mapsTo (ball_subset_closedBall hw)
    have := mapsTo_ball_dbl (u := fun w => α (k w))
      (hα.comp (k1.contOn.mono ball_subset_closedBall) kD)
      (fun w hw w' hw' e => k1.inj (ball_subset_closedBall hw) (ball_subset_closedBall hw')
        (hi (kD w hw) (kD w' hw') e))
      (fun w hw => hs.subset (mem_image_of_mem α (kD w hw))) hw
    simp only [k2 hx] at this
    exact (mem_ball_zero_iff.1 this).ne h1

/-- A chart onto the square from a chart onto the unit disc. -/
theorem nonempty_sqChart_dbl {X : Set (Sp 3)} (hX : IsCompact X) {φ : Sp 3 → Dbl ℝ}
    (hc : ContinuousOn φ X) (hi : InjOn φ X) (hs : φ '' X = closedBall 0 1) :
    Nonempty (SqChart X) := by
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
  refine nonempty_sqChart_of hX (φ := g ∘ φ) (hg.comp_continuousOn hc) ?_ ?_
  · intro x hx y hy e
    refine hi hx hy ?_
    have e1 : (φ x).fst + (φ x).snd = (φ y).fst + (φ y).snd := congrArg Prod.fst e
    have e2 : (φ x).fst - (φ x).snd = (φ y).fst - (φ y).snd := congrArg Prod.snd e
    exact dbl_ext (by linarith) (by linarith)
  · rw [image_comp, hs]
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

/-! ### The part of a star in a convex body -/

theorem bar_singleton (v : Sp 3) : bar ({v} : Finset (Sp 3)) = v := by simp [bar]

/-- **The chart of the part of a star in a convex body.** The function `g` is the gauge of the
body, seen from the vertex `v`. Each simplex that meets the body contains `v`. -/
theorem exists_gauge_chart {K : SimplicialComplex ℝ (Sp 3)} (hK : K.faces.Finite) {v : Sp 3}
    (hv : {v} ∈ K.faces) {γ : Sp 3 → Dbl ℝ} (hγ : ContinuousOn γ (link K {v}))
    (hγi : InjOn γ (link K {v})) (hγs : γ '' link K {v} = sphere 0 1) {g : Sp 3 → ℝ}
    (hg : Continuous g) (hom : ∀ x t, 0 ≤ t → g (v + t • (x - v)) = t * g x)
    (hstar : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set (Sp 3)), g x ≤ 1 → v ∈ s) :
    ∃ Φ : Sp 3 → Dbl ℝ, ContinuousOn Φ (K.space ∩ {x | g x ≤ 1}) ∧
      InjOn Φ (K.space ∩ {x | g x ≤ 1}) ∧ Φ '' (K.space ∩ {x | g x ≤ 1}) = closedBall 0 1 ∧
      ∀ x ∈ K.space ∩ {x | g x ≤ 1}, ‖Φ x‖ = g x := by
  have gv : g v = 0 := by simpa using hom v 0 le_rfl
  have hne : (link K {v}).Nonempty := by
    have h1 : pt 1 0 ∈ sphere (0 : Dbl ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_dbl, pt_fst, pt_snd]; norm_num
    rw [← hγs] at h1
    obtain ⟨x, hx, -⟩ := h1
    exact ⟨x, hx⟩
  -- the link is outside the body
  have out : ∀ k ∈ link K {v}, 1 < g k := by
    rintro k ⟨s, hs, hvs, t, ht, hts, hvt, hk⟩
    by_contra! h
    exact hvt (Finset.singleton_subset_iff.2 (hstar t ht k hk h))
  have nγ : ∀ k ∈ link K {v}, ‖γ k‖ = 1 := fun k hk =>
    mem_sphere_zero_iff_norm.1 (hγs ▸ mem_image_of_mem γ hk)
  -- the points of the segments from `v` to the link
  have ray : ∀ k ∈ link K {v}, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → v + r • (k - v) ∈ K.space ∧
      coord K (v + r • (k - v)) v = 1 - r := by
    rintro k ⟨s, hs, hvs, t, ht, hts, hvt, hk⟩ r r0 r1
    have hvs' : v ∈ convexHull ℝ (s : Set (Sp 3)) :=
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.singleton_subset_iff.1 hvs))
    have hks : k ∈ convexHull ℝ (s : Set (Sp 3)) := hull_mono hts hk
    have e : v + r • (k - v) = (1 - r) • v + r • k := by module
    rw [e]
    refine ⟨SimplicialComplex.mem_space_iff.2 ⟨s, hs,
      convex_convexHull ℝ _ hvs' hks (by linarith) r0 (by ring)⟩, ?_⟩
    rw [coord_combo hs hvs' hks (by linarith) r0 (by ring), coord_self hv,
      coord_eq_zero ht hk fun h => hvt (Finset.singleton_subset_iff.2 h)]
    ring
  have polar : ∀ z ∈ K.space ∩ {x | g x ≤ 1}, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      ∃ k ∈ link K {v}, z = v + r • (k - v) := by
    rintro z ⟨hz, hgz⟩
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hz
    have hvs := hstar s hs z hzs hgz
    obtain ⟨r, ⟨r0, r1⟩, k, hk, e⟩ := (mem_star_iff hv hne).1
      ⟨s, hs, Finset.singleton_subset_iff.2 hvs, hzs⟩
    refine ⟨r, r0, r1, k, hk, ?_⟩
    rw [e, bar_singleton]; module
  let Φ : Sp 3 → Dbl ℝ := fun z => g z • γ (v + (1 - coord K z v)⁻¹ • (z - v))
  have back : ∀ k ∈ link K {v}, ∀ r : ℝ, 0 < r → r ≤ 1 →
      v + (1 - coord K (v + r • (k - v)) v)⁻¹ • (v + r • (k - v) - v) = k := by
    intro k hk r r0 r1
    rw [(ray k hk r r0.le r1).2, sub_sub_cancel, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ r0.ne', one_smul, add_sub_cancel]
  have val : ∀ k ∈ link K {v}, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      Φ (v + r • (k - v)) = (r * g k) • γ k := by
    intro k hk r r0 r1
    change g _ • γ _ = _
    rw [hom k r r0]
    rcases r0.eq_or_lt with rfl | rpos
    · simp
    · rw [back k hk r rpos r1]
  have nrm : ∀ z ∈ K.space ∩ {x | g x ≤ 1}, ‖Φ z‖ = g z := by
    intro z hz
    obtain ⟨r, r0, r1, k, hk, rfl⟩ := polar z hz
    rw [val k hk r r0 r1, norm_smul, nγ k hk, mul_one,
      Real.norm_of_nonneg (mul_nonneg r0 (by linarith [out k hk])), hom k r r0]
  have cont : ContinuousOn Φ (K.space ∩ {x | g x ≤ 1}) := by
    intro z hz
    by_cases hzv : z = v
    · have e0 : Φ v = 0 := by change g v • _ = 0; rw [gv, zero_smul]
      change Tendsto Φ (𝓝[K.space ∩ {x | g x ≤ 1}] z) (𝓝 (Φ z))
      rw [hzv, e0]
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun y hy => (nrm y hy).le) ?_
      have := hg.continuousAt (x := v)
      rw [ContinuousAt, gv] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have hmem : (K.space ∩ {x | g x ≤ 1}) \ {v} ∈ 𝓝[K.space ∩ {x | g x ≤ 1}] z := by
        rw [sdiff_eq]
        exact inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hzv)
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
      have nz : ∀ y ∈ (K.space ∩ {x | g x ≤ 1}) \ {v}, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
          ∃ k ∈ link K {v}, y = v + r • (k - v) := by
        rintro y ⟨hy, hyv⟩
        obtain ⟨r, r0, r1, k, hk, rfl⟩ := polar y hy
        exact ⟨r, r0.lt_of_ne fun e => hyv (by simp [← e]), r1, k, hk, rfl⟩
      have c1 : ContinuousOn (fun z => v + (1 - coord K z v)⁻¹ • (z - v))
          ((K.space ∩ {x | g x ≤ 1}) \ {v}) := by
        refine continuousOn_const.add (ContinuousOn.smul (ContinuousOn.inv₀ (continuousOn_const.sub
          ((continuousOn_coord hK v).mono fun y hy => hy.1.1)) ?_)
          (continuousOn_id.sub continuousOn_const))
        intro y hy
        obtain ⟨r, r0, r1, k, hk, rfl⟩ := nz y hy
        change 1 - coord K _ v ≠ 0
        rw [(ray k hk r r0.le r1).2, sub_sub_cancel]
        exact r0.ne'
      have m1 : MapsTo (fun z => v + (1 - coord K z v)⁻¹ • (z - v))
          ((K.space ∩ {x | g x ≤ 1}) \ {v}) (link K {v}) := by
        intro y hy
        obtain ⟨r, r0, r1, k, hk, rfl⟩ := nz y hy
        change v + _ • _ ∈ _
        rw [back k hk r r0 r1]
        exact hk
      exact (hg.continuousOn.smul (hγ.comp c1 m1)) z ⟨hz, hzv⟩
  have inj : InjOn Φ (K.space ∩ {x | g x ≤ 1}) := by
    intro z hz z' hz' e
    obtain ⟨r, r0, r1, k, hk, rfl⟩ := polar z hz
    obtain ⟨r', r0', r1', k', hk', rfl⟩ := polar z' hz'
    have gk := out k hk
    have gk' := out k' hk'
    rw [val k hk r r0 r1, val k' hk' r' r0' r1'] at e
    have en : r * g k = r' * g k' := by
      have := congrArg norm e
      rwa [norm_smul, norm_smul, nγ k hk, nγ k' hk', mul_one, mul_one,
        Real.norm_of_nonneg (mul_nonneg r0 (by linarith)),
        Real.norm_of_nonneg (mul_nonneg r0' (by linarith))] at this
    rcases r0.eq_or_lt with rfl | rpos
    · have : r' = 0 := by
        rw [zero_mul] at en
        rcases mul_eq_zero.1 en.symm with h | h
        · exact h
        · linarith
      rw [this]; simp
    · have c0 : r * g k ≠ 0 := (mul_pos rpos (by linarith)).ne'
      rw [← en] at e
      have ek : k = k' := hγi hk hk' (smul_right_injective (Dbl ℝ) c0 e)
      subst ek
      rw [mul_right_cancel₀ (by linarith : g k ≠ 0) en]
  refine ⟨Φ, cont, inj, Subset.antisymm ?_ fun w hw => ?_, nrm⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 ((nrm z hz).trans_le hz.2)
  · have hw1 := mem_closedBall_zero_iff.1 hw
    by_cases hw0 : w = 0
    · refine ⟨v, ⟨SimplicialComplex.mem_space_iff.2 ⟨{v}, hv, by simp⟩, ?_⟩, ?_⟩
      · change g v ≤ 1; rw [gv]; exact zero_le_one
      · change g v • _ = w; rw [gv, zero_smul, hw0]
    · have nw : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hs : ‖w‖⁻¹ • w ∈ sphere (0 : Dbl ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nw.ne']
      rw [← hγs] at hs
      obtain ⟨k, hk, ek⟩ := hs
      have gk := out k hk
      have g0 : 0 < g k := by linarith
      have r0 : 0 ≤ ‖w‖ / g k := by positivity
      have r1 : ‖w‖ / g k ≤ 1 := by rw [div_le_one g0]; linarith
      refine ⟨v + (‖w‖ / g k) • (k - v), ⟨(ray k hk _ r0 r1).1, ?_⟩, ?_⟩
      · change g _ ≤ 1
        rw [hom k _ r0, div_mul_cancel₀ _ g0.ne']; exact hw1
      · rw [val k hk _ r0 r1, div_mul_cancel₀ _ g0.ne', ek, smul_smul, mul_inv_cancel₀ nw.ne',
          one_smul]

end DetCofPos.Alexander
