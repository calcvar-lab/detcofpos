import DetCofPos.Alexander.SphereCut
import DetCofPos.Alexander.Cyl

/-!
# Cutting a sphere along a vertical cylinder

The elementary step of the proof of Proposition 3.2 of [Alex].

* `IsPlaneDisc P`: `P` is a polygonal disc of the plane. Four properties are part of the
  definition: the frontier, the complement and the interior of `P` are connected, and `P` is the
  closure of its interior. They hold for each polygonal disc, but this is not proved here.
* `Band`: a disc `P` and an interval `[lo, hi]`, with the cylinder `Band.cyl = P × [lo, hi]`, its
  lateral part `Band.lat`, the open lateral part `Band.gap` and the two bases `Band.lids`.
* `IsBandCx T b`: the cylinder and its bases are subcomplexes of `T`.
* `sph_eq_shell`: a sphere of `T` that contains the boundary of a cylinder is equal to it.
* `band_cut`: let `S` be a sphere that meets the cylinder in its lateral part. The two bases cut `S`
  into three spheres: the boundary of the cylinder and two disjoint spheres `S₁` and `S₂`. If `S₁`
  and `S₂` are filled, then `S` is filled.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

variable {T K S : SimplicialComplex ℝ (Sp 3)} {P : Set (Sp 2)} {α β : ℝ}

/-- A polygonal disc of the plane. -/
structure IsPlaneDisc (P : Set (Sp 2)) : Prop where
  poly : ∃ K : SimplicialComplex ℝ (Sp 2), K.faces.Finite ∧ K.space = P
  chart : Nonempty (SqChart P)
  regular : P ⊆ closure (interior P)
  curve : IsPreconnected (frontier P)
  outer : IsPreconnected Pᶜ
  inner : IsPreconnected (interior P)

namespace IsPlaneDisc

variable (h : IsPlaneDisc P)
include h

theorem isCompact : IsCompact P := by
  obtain ⟨K, hK, rfl⟩ := h.poly
  exact hK.isCompact_biUnion fun s _ => (Finset.finite_toSet s).isCompact_convexHull ℝ

theorem isPreconnected : IsPreconnected P := by
  obtain ⟨C⟩ := h.chart
  have e : C.g '' sq = P := by
    ext x
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ C.g_maps hz, fun hx => ⟨C.h x, C.h_maps hx, C.gh x hx⟩⟩
  rw [← e]
  exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected.image _ C.g_cont

theorem nonempty : P.Nonempty := by
  obtain ⟨C⟩ := h.chart
  exact ⟨C.g 0, C.g_maps ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩

theorem frontier_nonempty : (frontier P).Nonempty :=
  nonempty_frontier_iff.2 ⟨h.nonempty, fun e => noncompact_univ (Sp 2) (e ▸ h.isCompact)⟩

theorem frontier_sub : frontier P ⊆ P := h.isCompact.isClosed.frontier_subset

end IsPlaneDisc

/-! ### Cylinders -/

/-- A disc of the plane and an interval of heights. -/
structure Band where
  P : Set (Sp 2)
  lo : ℝ
  hi : ℝ

namespace Band

variable (b : Band)

/-- The cylinder. -/
def cyl : Set (Sp 3) := {x | hor x ∈ b.P ∧ b.lo ≤ x 2 ∧ x 2 ≤ b.hi}

/-- The lateral part. -/
def lat : Set (Sp 3) := {x | hor x ∈ frontier b.P ∧ b.lo ≤ x 2 ∧ x 2 ≤ b.hi}

/-- The lateral part without its two boundary curves. -/
def gap : Set (Sp 3) := {x | hor x ∈ frontier b.P ∧ b.lo < x 2 ∧ x 2 < b.hi}

/-- The two bases. -/
def lids : Set (Sp 3) := {x | hor x ∈ b.P ∧ (x 2 = b.lo ∨ x 2 = b.hi)}

/-- The boundary of the cylinder. -/
def shell : Set (Sp 3) := b.lat ∪ b.lids

end Band

theorem emb_hor (x : Sp 3) : emb (pt (hor x) (x 2)) = x := by
  ext i; fin_cases i <;> rfl

theorem continuous_embpt : Continuous fun p : Sp 2 × ℝ => emb (pt p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_apply (A := fun _ : Fin 2 => ℝ) 0).comp
      (continuous_fst (X := Sp 2) (Y := ℝ))
  · exact (continuous_apply (A := fun _ : Fin 2 => ℝ) 1).comp
      (continuous_fst (X := Sp 2) (Y := ℝ))
  · exact continuous_snd

theorem level_eq (A : Set (Sp 2)) (h : ℝ) :
    {x : Sp 3 | hor x ∈ A ∧ x 2 = h} = (fun x => emb (pt x h)) '' A := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨hor x, h1, by rw [← h2]; exact emb_hor x⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨by rw [hor_emb]; exact hw, rfl⟩

theorem Band.cyl_eq (b : Band) : b.cyl = emb '' Alexander.cyl b.P b.lo b.hi := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨pt (hor x) (x 2), ⟨h1, h2⟩, emb_hor x⟩
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨by rw [hor_emb]; exact h1, h2⟩

theorem Band.shell_eq (b : Band) (hP : IsClosed b.P) (hb : b.lo ≤ b.hi) :
    b.shell = emb '' bdCyl b.P (frontier b.P) b.lo b.hi := by
  ext x
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨pt (hor x) (x 2), ⟨⟨hP.frontier_subset h1, h2⟩, Or.inr (Or.inr h1)⟩, emb_hor x⟩
    · refine ⟨pt (hor x) (x 2), ⟨⟨h1, ?_⟩, h2.imp_right Or.inl⟩, emb_hor x⟩
      rcases h2 with h2 | h2
      · exact ⟨h2.ge, h2.trans_le hb⟩
      · exact ⟨hb.trans h2.ge, h2.le⟩
  · rintro ⟨q, ⟨⟨h1, h2⟩, h3 | h3 | h3⟩, rfl⟩
    · exact Or.inr ⟨by rw [hor_emb]; exact h1, Or.inl h3⟩
    · exact Or.inr ⟨by rw [hor_emb]; exact h1, Or.inr h3⟩
    · exact Or.inl ⟨by rw [hor_emb]; exact h3, h2⟩

theorem Band.frontier_cyl (b : Band) (hP : IsClosed b.P) : frontier b.cyl ⊆ b.shell := by
  have h2 : Continuous fun x : Sp 3 => x 2 := continuous_apply 2
  have hcl : IsClosed b.cyl := (hP.preimage hor.continuous).inter
    ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))
  intro x hx
  obtain ⟨hx1, hx2, hx3⟩ := hcl.frontier_subset hx
  by_contra hcon
  have k1 : hor x ∉ frontier b.P := fun h => hcon (Or.inl ⟨h, hx2, hx3⟩)
  have k2 : x 2 ≠ b.lo := fun h => hcon (Or.inr ⟨hx1, Or.inl h⟩)
  have k3 : x 2 ≠ b.hi := fun h => hcon (Or.inr ⟨hx1, Or.inr h⟩)
  have k4 : hor x ∈ interior b.P := by
    by_contra h; exact k1 ⟨subset_closure hx1, h⟩
  have ho : IsOpen {y : Sp 3 | hor y ∈ interior b.P ∧ b.lo < y 2 ∧ y 2 < b.hi} :=
    (isOpen_interior.preimage hor.continuous).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))
  refine hx.2 (mem_interior.2 ⟨_, fun y hy => ?_, ho, k4, hx2.lt_of_ne' k2, hx3.lt_of_ne k3⟩)
  exact ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩

theorem mem_closure_product {A : Set (Sp 2)} {I : Set ℝ} {X : Set (Sp 3)}
    (h : ∀ y : Sp 3, hor y ∈ A → y 2 ∈ I → y ∈ X) {x : Sp 3} (hx : hor x ∈ closure A)
    (hx' : x 2 ∈ closure I) : x ∈ closure X := by
  have h1 : (hor x, x 2) ∈ closure (A ×ˢ I) := by rw [closure_prod_eq]; exact ⟨hx, hx'⟩
  have h2 := map_mem_closure continuous_embpt h1 (t := X) fun p hp =>
    h _ (by rw [hor_emb]; exact hp.1) hp.2
  rwa [emb_hor] at h2

theorem Band.lat_sub_closure (b : Band) (hb : b.lo < b.hi) : b.lat ⊆ closure b.gap :=
  fun x hx => mem_closure_product (X := b.gap) (A := frontier b.P) (I := Ioo b.lo b.hi)
    (fun _ h h' => ⟨h, h'⟩) (subset_closure hx.1) (by rw [closure_Ioo hb.ne]; exact hx.2)

theorem Band.cyl_sub_closure (b : Band) (hP : b.P ⊆ closure (interior b.P)) (hb : b.lo < b.hi) :
    b.cyl ⊆ closure (interior b.cyl) := by
  have h2 : Continuous fun x : Sp 3 => x 2 := continuous_apply 2
  have ho : IsOpen {y : Sp 3 | hor y ∈ interior b.P ∧ b.lo < y 2 ∧ y 2 < b.hi} :=
    (isOpen_interior.preimage hor.continuous).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))
  have hsub : {y : Sp 3 | hor y ∈ interior b.P ∧ b.lo < y 2 ∧ y 2 < b.hi} ⊆ b.cyl :=
    fun z hz => ⟨interior_subset hz.1, hz.2.1.le, hz.2.2.le⟩
  exact fun x hx => mem_closure_product (X := interior b.cyl) (A := interior b.P)
    (I := Ioo b.lo b.hi) (fun y h h' => interior_maximal hsub ho ⟨h, h'⟩) (hP hx.1)
    (by rw [closure_Ioo hb.ne]; exact hx.2)

theorem isPreconnected_product {A : Set (Sp 2)} {I : Set ℝ} (hA : IsPreconnected A)
    (hI : IsPreconnected I) : IsPreconnected {x : Sp 3 | hor x ∈ A ∧ x 2 ∈ I} := by
  have e : {x : Sp 3 | hor x ∈ A ∧ x 2 ∈ I} = (fun p : Sp 2 × ℝ => emb (pt p.1 p.2)) '' A ×ˢ I := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hor x, x 2), ⟨h1, h2⟩, emb_hor x⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨by rw [hor_emb]; exact h1, h2⟩
  rw [e]
  exact (hA.prod hI).image _ continuous_embpt.continuousOn

/-- A connected set in the union of two closed sets, outside their intersection, is in one of
them. -/
theorem subset_or_of_closed {E : Type*} [TopologicalSpace E] {A X Y : Set E}
    (hA : IsPreconnected A) (hX : IsClosed X) (hY : IsClosed Y) (h : A ⊆ X ∪ Y)
    (h' : ∀ x ∈ A, x ∈ X → x ∉ Y) : A ⊆ X ∨ A ⊆ Y := by
  by_contra! hcon
  obtain ⟨⟨x, hx, hxX⟩, y, hy, hyY⟩ := And.intro (not_subset.1 hcon.1) (not_subset.1 hcon.2)
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hA X Y hX hY h
    ⟨y, hy, (h hy).resolve_right hyY⟩ ⟨x, hx, (h hx).resolve_left hxX⟩
  exact h' z hz hz1 hz2

/-! ### Faces and spaces -/

theorem bar_mem_space {X : SimplicialComplex ℝ (Sp 3)} {s : Finset (Sp 3)} (hs : s ∈ X.faces) :
    bar s ∈ X.space :=
  SimplicialComplex.mem_space_iff.2 ⟨s, hs, bar_mem (X.nonempty_of_mem_faces hs)⟩

theorem mem_of_bar {X : SimplicialComplex ℝ (Sp 3)} (hX : X.faces ⊆ T.faces) {s : Finset (Sp 3)}
    (hs : s ∈ T.faces) (h : bar s ∈ X.space) : s ∈ X.faces :=
  mem_of_pos hX (T.nonempty_of_mem_faces hs) h (bar_openAt hs subset_rfl).2

/-- A triangle in the boundary of `K` is in the frontier of the space of `K`. -/
theorem sep_frontier (hT : T.faces.Finite) (hK : K.faces ⊆ T.faces) {τ : Finset (Sp 3)}
    (hτ : τ ∈ T.faces) (h3 : τ.card = 3) (hc : bar τ ∈ interior T.space) (hs : Sep hT K.faces τ) :
    convexHull ℝ (τ : Set (Sp 3)) ⊆ frontier K.space := by
  intro x hx
  obtain ⟨u, u', -, hu, hsep⟩ := sep_iff hT hτ h3 hc
  have h1 := (hsep _).1 hs
  have mem : ∀ v ∈ K.faces, τ ⊆ v → x ∈ K.space := fun v hv hτv =>
    SimplicialComplex.mem_space_iff.2 ⟨v, hv, hull_mono hτv hx⟩
  have hxK : x ∈ K.space := by
    obtain ⟨v, -, -, hv, hτv⟩ := hs.exists_tetra
    exact mem v hv hτv
  refine ⟨subset_closure hxK, fun hxi => ?_⟩
  have key : ∀ v, v ∈ T.faces → τ ⊆ v → v ∈ K.faces := by
    intro v hv hτv
    have hvn := T.nonempty_of_mem_faces hv
    have h2 : Tendsto (fun d : ℝ => (1 - d) • x + d • bar v) (𝓝[>] 0) (𝓝 x) := by
      have h3 : Continuous fun d : ℝ => (1 - d) • x + d • bar v := by fun_prop
      have h4 := h3.tendsto 0
      rw [sub_zero, one_smul, zero_smul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    obtain ⟨d, hd, hd0, hd1⟩ := ((h2.eventually (isOpen_interior.mem_nhds hxi)).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    refine mem_of_pos hK hvn (interior_subset hd) fun w hw => ?_
    rw [coord_combo hv (hull_mono hτv hx) (bar_mem hvn) (by linarith) hd0.le (by ring),
      coord_bar hv hw]
    have h5 : (0 : ℝ) < (v.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hvn.card_pos)
    have := mul_nonneg (by linarith : 0 ≤ 1 - d) (coord_nonneg T x w)
    have := mul_pos hd0 h5
    linarith
  obtain ⟨a1, -, a3⟩ := (hu u).2 (Or.inl rfl)
  obtain ⟨b1, -, b3⟩ := (hu u').2 (Or.inr rfl)
  exact h1.1 (key u a1 a3) (key u' b1 b3)

/-- A complex whose space is the closure of its interior is a union of tetrahedra. -/
theorem pure_of_regular (hT : T.faces.Finite) (hK : K.faces ⊆ T.faces)
    (hint : K.space ⊆ interior T.space) (hr : K.space ⊆ closure (interior K.space)) :
    ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t := by
  intro s hs
  have hb := bar_mem_space hs
  obtain ⟨V, hV, hVo, hbV⟩ := _root_.eventually_nhds_iff.1
    (near_carrier hT (hint hb) (bar_openAt (hK hs) subset_rfl).2)
  obtain ⟨z, ⟨hzV, hzK⟩, u, hu, h4, hzu, hpos⟩ := exists_open_tetra hT (hVo.inter isOpen_interior)
    (mem_closure_iff.1 (hr hb) V hVo hbV) fun z hz => (hV z hz.1).1
  exact ⟨u, mem_of_pos hK (T.nonempty_of_mem_faces hu) (interior_subset hzK) hpos, h4,
    subset_of_pos hu hzu (hV z hzV).2⟩

/-- **A sphere that contains the boundary of a cylinder is equal to it.** -/
theorem sph_eq_shell (hT : T.faces.Finite) (σ : IsSphCx T S) {b : Band} (hP : IsClosed b.P)
    (hK : K.faces ⊆ T.faces) (hKs : K.space = b.cyl) (hint : K.space ⊆ interior T.space)
    (hne : ∃ s ∈ K.faces, s.card = 4) (hb : b.shell ⊆ S.space) :
    S.space ⊆ b.shell ∧ ∀ τ : Finset (Sp 3), τ.card = 3 → (τ ∈ bdryTri K ↔ τ ∈ S.faces) := by
  classical
  have sub : ∀ τ : Finset (Sp 3), τ.card = 3 → Sep hT K.faces τ →
      τ ∈ S.faces ∧ convexHull ℝ (τ : Set (Sp 3)) ⊆ b.shell := by
    intro τ h3 hs
    obtain ⟨v, -, -, hv, hτv⟩ := hs.exists_tetra
    have hτ := K.down_closed hv hτv (Finset.card_pos.1 (by omega))
    have h1 := (sep_frontier hT hK (hK hτ) h3 (bar_int hint hτ) hs).trans
      (hKs ▸ b.frontier_cyl hP)
    exact ⟨mem_of_bar σ.sub (hK hτ) (hb (h1 (bar_mem (K.nonempty_of_mem_faces hτ)))), h1⟩
  -- a triangle of the boundary of the cylinder
  obtain ⟨τ₀, h30, hs0⟩ : ∃ τ : Finset (Sp 3), τ.card = 3 ∧ Sep hT K.faces τ := by
    by_contra! hcon
    obtain ⟨s, hs, h4⟩ := hne
    refine closed_empty (Q := K.faces) hT ?_ ?_ s (hK hs) h4 hs
    · rintro x ⟨u, -, -, hu, hx⟩
      exact hint (SimplicialComplex.mem_space_iff.2 ⟨u, hu, hx⟩)
    · intro τ hτ h3 u hu hu4 hτu huK u' hu' hu4' hτu'
      by_contra huK'
      refine hcon τ h3 ?_
      have hτK := K.down_closed huK hτu (T.nonempty_of_mem_faces hτ)
      obtain ⟨v, v', -, hv, hsep⟩ := sep_iff hT hτ h3 (bar_int hint hτK)
      rw [hsep]
      rcases (hv u).1 ⟨hu, hu4, hτu⟩ with rfl | rfl <;>
        rcases (hv u').1 ⟨hu', hu4', hτu'⟩ with rfl | rfl <;> tauto
  have all : ∀ τ ∈ S.faces, τ.card = 3 → Sep hT K.faces τ := by
    intro τ hτ h3
    refine σ.connected hT (A := {τ | Sep hT K.faces τ}) (fun e he h2 t ht t' ht' k k' a a' hA => ?_)
      (sub τ₀ h30 hs0).1 h30 hτ h3 hs0
    by_cases htt : t = t'
    · exact htt ▸ hA
    obtain ⟨v, v', hv, hvv⟩ := σ.two_tri hT he h2
    have hpair : ∀ u, u ∈ S.faces → u.card = 3 → e ⊆ u → u = t ∨ u = t' := by
      intro u h4 h5 h6
      have c1 := (hvv u).1 ⟨h4, h5, h6⟩
      have c2 := (hvv t).1 ⟨ht, k, a⟩
      have c3 := (hvv t').1 ⟨ht', k', a'⟩
      rcases c1 with rfl | rfl <;> rcases c2 with rfl | rfl <;> rcases c3 with rfl | rfl <;> tauto
    by_contra hno
    have hno : ¬ Sep hT K.faces t' := hno
    have hA : Sep hT K.faces t := hA
    have h7 : {τ ∈ triSet hT | e ⊆ τ ∧ Sep hT K.faces τ} = {t} := by
      ext u
      rw [Finset.mem_filter, Finset.mem_singleton, mem_triSet]
      constructor
      · rintro ⟨⟨-, h5⟩, h6, h8⟩
        rcases hpair u (sub u h5 h8).1 h5 h6 with h | h
        · exact h
        · exact absurd (h ▸ h8) hno
      · rintro rfl; exact ⟨⟨σ.sub ht, k⟩, a, hA⟩
    have h8 := even_sep hT K.faces h2
    rw [h7, Finset.card_singleton] at h8
    exact absurd h8 (by decide)
  refine ⟨fun x hx => ?_, fun τ h3 => ?_⟩
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, h3, hst⟩ := σ.exists_tri hT hs
    exact (sub t h3 (all t ht h3)).2 (hull_mono hst hxs)
  · rw [bdryTri_iff_sep hT hK hint h3]
    exact ⟨fun h => (sub τ h3 h).1, fun h => all τ h h3⟩

/-! ### The cut -/

/-- The cylinder and its two bases are subcomplexes of `T`, in the interior of `T.space`. -/
structure IsBandCx (T : SimplicialComplex ℝ (Sp 3)) (b : Band) : Prop where
  disc : IsPlaneDisc b.P
  lt : b.lo < b.hi
  top : ∃ U c, IsDiscCx T U c ∧ U.space = {x | hor x ∈ b.P ∧ x 2 = b.hi} ∧
    c.space = {x | hor x ∈ frontier b.P ∧ x 2 = b.hi}
  bot : ∃ U c, IsDiscCx T U c ∧ U.space = {x | hor x ∈ b.P ∧ x 2 = b.lo} ∧
    c.space = {x | hor x ∈ frontier b.P ∧ x 2 = b.lo}
  cylCx : ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = b.cyl
  int : b.cyl ⊆ interior T.space

/-- The constant of `band_cut`. -/
noncomputable def bandConst (N : ℝ) : ℝ :=
  thetaConst N * thetaConst N * Real.exp (600 * N ^ 2)

/-- `theta_fill_cut`, where `D₁` is the side that contains a given connected set. -/
theorem cut_toward {D B : SimplicialComplex ℝ (Sp 3)} {N R : ℝ} (hT : T.faces.Finite)
    (hTc : IsPreconnected T.spaceᶜ) (σ : IsSphCx T S) (d : IsDiscCx T D B)
    (hBS : B.faces ⊆ S.faces) (hDS : ∀ s ∈ D.faces, s ∈ S.faces → s ∈ B.faces)
    (hS : S.space ⊆ interior T.space) (hD : D.space ⊆ interior T.space) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) {A : Set (Sp 3)} (hA : IsPreconnected A) (hAS : A ⊆ S.space)
    (hAB : ∀ x ∈ A, x ∉ B.space) :
    ∃ D₁ D₂, IsTheta T D D₁ D₂ B ∧ S.space = D₁.space ∪ D₂.space ∧ A ⊆ D₁.space ∧
      ∀ L₁ L₂ : ℝ,
        Filled (Dbl ℝ) (bdConst N) L₁ (inside (D₁.space ∪ D.space)) (D₁.space ∪ D.space) →
        Filled (Dbl ℝ) (bdConst N) L₂ (inside (D₂.space ∪ D.space)) (D₂.space ∪ D.space) →
        Filled (Dbl ℝ) (bdConst N) (thetaConst N * (L₁ * L₂)) (inside S.space) S.space := by
  obtain ⟨D₁, D₂, θ, h, hfill⟩ := theta_fill_cut hT hTc σ d hBS hDS hS hD hN1 hN hR hRN hc
  have e := space_of_iff h
  rcases subset_or_of_closed hA (isCompact_space (hT.subset θ.d₁.sub)).isClosed
    (isCompact_space (hT.subset θ.d₂.sub)).isClosed (e ▸ hAS)
    fun x hx h1 h2 => hAB x hx (θ.inter.2.2 ▸ ⟨h1, h2⟩) with h1 | h1
  · exact ⟨D₁, D₂, θ, e, h1, hfill⟩
  · exact ⟨D₂, D₁, θ.swap, by rw [e, union_comm], h1, fun L₁ L₂ h₁ h₂ => by
      rw [mul_comm L₁]; exact hfill L₂ L₁ h₂ h₁⟩

/-- **The cut along a cylinder.** The sphere `S` meets the cylinder in its lateral part. -/
theorem band_cut {N R : ℝ} (hT : T.faces.Finite) (hTc : IsPreconnected T.spaceᶜ) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) (σ : IsSphCx T S) (hS : S.space ⊆ interior T.space)
    {b : Band} (hb : IsBandCx T b) (hSb : S.space ∩ b.cyl = b.lat) :
    ∃ S₁ S₂, IsSphCx T S₁ ∧ IsSphCx T S₂ ∧ Disjoint S₁.space S₂.space ∧
      S₁.space ∪ S₂.space = (S.space \ b.gap) ∪ b.lids ∧
      ∀ L₁ L₂ : ℝ, Filled (Dbl ℝ) (bdConst N) L₁ (inside S₁.space) S₁.space →
        Filled (Dbl ℝ) (bdConst N) L₂ (inside S₂.space) S₂.space →
        Filled (Dbl ℝ) (bdConst N) (bandConst N * (L₁ * L₂)) (inside S.space) S.space := by
  obtain ⟨U, cU, dU, hU, hcU⟩ := hb.top
  obtain ⟨W, cW, dW, hW, hcW⟩ := hb.bot
  obtain ⟨K, hK, hKs⟩ := hb.cylCx
  have hP := hb.disc.isCompact.isClosed
  have hlt := hb.lt
  have latS : b.lat ⊆ S.space := fun x hx => (hSb.symm ▸ hx : x ∈ S.space ∩ b.cyl).1
  have Slat : ∀ x ∈ S.space, x ∈ b.cyl → x ∈ b.lat := fun x h h' => hSb ▸ ⟨h, h'⟩
  have Ucyl : ∀ x ∈ U.space, x ∈ b.cyl := fun x hx => by
    rw [hU] at hx; exact ⟨hx.1, hlt.le.trans hx.2.ge, hx.2.le⟩
  have Wcyl : ∀ x ∈ W.space, x ∈ b.cyl := fun x hx => by
    rw [hW] at hx; exact ⟨hx.1, hx.2.ge, hx.2.trans_le hlt.le⟩
  have Uint : U.space ⊆ interior T.space := fun x hx => hb.int (Ucyl x hx)
  have Wint : W.space ⊆ interior T.space := fun x hx => hb.int (Wcyl x hx)
  -- the first cut
  have gap_conn : IsPreconnected b.gap := isPreconnected_product hb.disc.curve isPreconnected_Ioo
  have gap_lat : b.gap ⊆ b.lat := fun x hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩
  obtain ⟨D₁, D₂, θ, e, hgap, fill₁⟩ := cut_toward hT hTc σ dU
    (fun s hs => mem_of_bar σ.sub (dU.sub (dU.bdSub hs)) (latS (by
      have := bar_mem_space hs
      rw [hcU] at this; exact ⟨this.1, hlt.le.trans this.2.ge, this.2.le⟩)))
    (fun s hs hs' => mem_of_bar (fun _ h => dU.sub (dU.bdSub h)) (dU.sub hs) (by
      have h1 := bar_mem_space hs
      have h2 := Slat _ (bar_mem_space hs') (Ucyl _ h1)
      rw [hU] at h1; rw [hcU]; exact ⟨h2.1, h1.2⟩))
    hS Uint hN1 hN hR hRN hc gap_conn (gap_lat.trans latS)
    (fun x hx h => by rw [hcU] at h; exact hx.2.2.ne h.2)
  have cl : ∀ {X : SimplicialComplex ℝ (Sp 3)}, X.faces ⊆ T.faces → IsClosed X.space :=
    fun h => (isCompact_space (hT.subset h)).isClosed
  have lat₁ : b.lat ⊆ D₁.space :=
    (b.lat_sub_closure hlt).trans (closure_minimal hgap (cl θ.d₁.sub))
  have D₁S : D₁.space ⊆ S.space := e ▸ subset_union_left
  have D₂S : D₂.space ⊆ S.space := e ▸ subset_union_right
  -- the second cut
  set Y := joinCx T D₁ U with hY
  have hYs : Y.space = D₁.space ∪ U.space := space_of_iff fun s => mem_joinCx θ.d₁.sub dU.sub
  have hYi : Y.space ⊆ interior T.space := hYs ▸ union_subset (D₁S.trans hS) Uint
  set A : Set (Sp 3) := {x | hor x ∈ frontier b.P ∧ x 2 ∈ Ioc b.lo b.hi} ∪
    {x | hor x ∈ b.P ∧ x 2 ∈ ({b.hi} : Set ℝ)} with hA
  have A_conn : IsPreconnected A := by
    obtain ⟨w, hw⟩ := hb.disc.frontier_nonempty
    refine IsPreconnected.union (emb (pt w b.hi)) ?_ ?_
      (isPreconnected_product hb.disc.curve isPreconnected_Ioc)
      (isPreconnected_product hb.disc.isPreconnected isPreconnected_singleton)
    · exact ⟨by rw [hor_emb]; exact hw, hlt, le_rfl⟩
    · exact ⟨by rw [hor_emb]; exact hb.disc.frontier_sub hw, rfl⟩
  have A_low : ∀ x ∈ A, b.lo < x 2 := by
    rintro x (h | h)
    · exact h.2.1
    · exact hlt.trans_eq (mem_singleton_iff.1 h.2).symm
  obtain ⟨E₁, E₂, θ', e', hAE, fill₂⟩ := cut_toward hT hTc θ.sph.1 dW
    (fun s hs => mem_of_bar θ.sph.1.sub (dW.sub (dW.bdSub hs)) (by
      have h1 := bar_mem_space hs
      rw [hcW] at h1
      rw [← hY, hYs]; exact Or.inl (lat₁ ⟨h1.1, h1.2.ge, h1.2.trans_le hlt.le⟩)))
    (fun s hs hs' => mem_of_bar (fun _ h => dW.sub (dW.bdSub h)) (dW.sub hs) (by
      have h1 := bar_mem_space hs
      have h2 := bar_mem_space hs'
      rw [← hY, hYs] at h2
      have h3 := Wcyl _ h1
      rw [hW] at h1; rw [hcW]
      rcases h2 with h2 | h2
      · exact ⟨(Slat _ (D₁S h2) h3).1, h1.2⟩
      · rw [hU] at h2; exact absurd (h1.2.symm.trans h2.2) hlt.ne))
    hYi Wint hN1 hN hR hRN hc A_conn (by
      rw [← hY, hYs]
      rintro x (h | h)
      · exact Or.inl (lat₁ ⟨h.1, h.2.1.le, h.2.2⟩)
      · exact Or.inr (by rw [hU]; exact ⟨h.1, h.2⟩))
    (fun x hx h => by rw [hcW] at h; exact (A_low x hx).ne' h.2)
  rw [← hY] at e' fill₂
  have UE : ∀ x ∈ U.space, x ∈ E₁.space := fun x hx => by
    rw [hU] at hx; exact hAE (Or.inr ⟨hx.1, hx.2⟩)
  have E₂U : ∀ x ∈ E₂.space, x ∉ U.space := fun x h h' => by
    have h1 : x ∈ cW.space := θ'.inter.2.2 ▸ ⟨UE x h', h⟩
    rw [hcW] at h1; rw [hU] at h'; exact hlt.ne (h1.2.symm.trans h'.2)
  have gapE : b.gap ⊆ E₁.space := fun x hx => hAE (Or.inl ⟨hx.1, hx.2.1, hx.2.2.le⟩)
  -- the boundary of the cylinder
  have latE : b.lat ⊆ E₁.space :=
    (b.lat_sub_closure hlt).trans (closure_minimal gapE (cl θ'.d₁.sub))
  have h3s : (joinCx T E₁ W).space = E₁.space ∪ W.space :=
    space_of_iff fun s => mem_joinCx θ'.d₁.sub dW.sub
  have hKi : K.space ⊆ interior T.space := hKs ▸ hb.int
  have hpure := pure_of_regular hT hK hKi (by rw [hKs]; exact b.cyl_sub_closure hb.disc.regular hlt)
  have shell_sub : b.shell ⊆ E₁.space ∪ W.space := by
    rintro x (h | ⟨h, h' | h'⟩)
    · exact Or.inl (latE h)
    · exact Or.inr (by rw [hW]; exact ⟨h, h'⟩)
    · exact Or.inl (UE x (by rw [hU]; exact ⟨h, h'⟩))
  obtain ⟨k1, k2⟩ := sph_eq_shell hT θ'.sph.1 hP hK hKs hKi (by
    obtain ⟨w, hw⟩ := hb.disc.nonempty
    have h1 : emb (pt w b.lo) ∈ K.space := by
      rw [hKs]; exact ⟨by rw [hor_emb]; exact hw, le_rfl, hlt.le⟩
    obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 h1
    obtain ⟨t, ht, h4, -⟩ := hpure s hs
    exact ⟨t, ht, h4⟩) (h3s ▸ shell_sub)
  rw [h3s] at k1
  have r : IsRegion T K E₁ W :=
    ⟨hK, hKi, hpure, fun τ h3 => (k2 τ h3).trans (mem_joinCx θ'.d₁.sub dW.sub)⟩
  have fill₃ := cyl_fill hT dW θ'.d₁ θ'.h₁ hN1 hN hR hRN hc hb.disc.frontier_sub hlt
    (γ := b.lo) ⟨le_rfl, hlt.le⟩ hK dW.sub dU.sub (hKs.trans b.cyl_eq) (hW.trans (level_eq _ _))
    (hU.trans (level_eq _ _)) (hW.trans (level_eq _ _)) (hcW.trans (level_eq _ _))
    ((Subset.antisymm k1 shell_sub).trans (b.shell_eq hP hlt.le))
  rw [r.space_eq_inside hT θ'.d₁ dW θ'.h₁] at fill₃
  -- the two spheres
  have s1 : (joinCx T D₂ U).space = D₂.space ∪ U.space :=
    space_of_iff fun s => mem_joinCx θ.d₂.sub dU.sub
  have s2 : (joinCx T E₂ W).space = E₂.space ∪ W.space :=
    space_of_iff fun s => mem_joinCx θ'.d₂.sub dW.sub
  have E₂Y : ∀ x ∈ E₂.space, x ∈ D₁.space := fun x hx => by
    have h1 : x ∈ Y.space := e' ▸ Or.inr hx
    rw [hYs] at h1
    exact h1.resolve_right (E₂U x hx)
  have D₂c : ∀ x ∈ D₂.space, x ∈ D₁.space → x ∈ U.space ∧ x 2 = b.hi := fun x h h' => by
    have h1 : x ∈ cU.space := θ.inter.2.2 ▸ ⟨h', h⟩
    rw [hcU] at h1
    exact ⟨by rw [hU]; exact ⟨hb.disc.frontier_sub h1.1, h1.2⟩, h1.2⟩
  refine ⟨joinCx T D₂ U, joinCx T E₂ W, θ.sph.2, θ'.sph.2, ?_, ?_, fun L₁ L₂ h₁ h₂ => ?_⟩
  · rw [s1, s2, disjoint_left]
    rintro x (h | h) (h' | h')
    · exact E₂U x h' (D₂c x h (E₂Y x h')).1
    · have h1 := lat₁ (Slat x (D₂S h) (Wcyl x h'))
      rw [hW] at h'
      exact hlt.ne (h'.2.symm.trans (D₂c x h h1).2)
    · exact E₂U x h' h
    · rw [hU] at h; rw [hW] at h'
      exact hlt.ne (h'.2.symm.trans h.2)
  · rw [s1, s2]
    apply Subset.antisymm
    · rintro x ((h | h) | (h | h))
      · exact Or.inl ⟨D₂S h, fun hg => hg.2.2.ne (D₂c x h (hgap hg)).2⟩
      · rw [hU] at h; exact Or.inr ⟨h.1, Or.inr h.2⟩
      · refine Or.inl ⟨D₁S (E₂Y x h), fun hg => ?_⟩
        have h1 : x ∈ cW.space := θ'.inter.2.2 ▸ ⟨gapE hg, h⟩
        rw [hcW] at h1; exact hg.2.1.ne' h1.2
      · rw [hW] at h; exact Or.inr ⟨h.1, Or.inl h.2⟩
    · have lid : b.lids ⊆ U.space ∪ W.space := by
        rintro x ⟨h, h' | h'⟩
        · exact Or.inr (by rw [hW]; exact ⟨h, h'⟩)
        · exact Or.inl (by rw [hU]; exact ⟨h, h'⟩)
      have lid' : ∀ x ∈ b.lids, x ∈ D₂.space ∪ U.space ∪ (E₂.space ∪ W.space) := fun x hx =>
        (lid hx).elim (fun h => Or.inl (Or.inr h)) fun h => Or.inr (Or.inr h)
      rintro x (⟨h, hg⟩ | h)
      · rw [e] at h
        rcases h with h | h
        · have h1 : x ∈ Y.space := hYs ▸ Or.inl h
          rw [e'] at h1
          rcases h1 with h1 | h1
          · rcases k1 (Or.inl h1) with h2 | h2
            · refine lid' x ⟨hb.disc.frontier_sub h2.1, ?_⟩
              by_contra! hcon
              exact hg ⟨h2.1, h2.2.1.lt_of_ne' hcon.1, h2.2.2.lt_of_ne hcon.2⟩
            · exact lid' x h2
          · exact Or.inr (Or.inl h1)
        · exact Or.inl (Or.inl h)
      · exact lid' x h
  · rw [s1] at h₁; rw [s2] at h₂
    have h3 := fill₂ _ _ fill₃ h₂
    rw [hYs] at h3
    have h4 := fill₁ _ _ h3 h₁
    have e4 : thetaConst N * (thetaConst N * (Real.exp (600 * N ^ 2) * L₂) * L₁) =
        bandConst N * (L₁ * L₂) := by unfold bandConst; ring
    rwa [e4] at h4

end DetCofPos.Alexander
