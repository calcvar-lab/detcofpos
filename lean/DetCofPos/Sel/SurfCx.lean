import DetCofPos.Sel.KuhnBox
import DetCofPos.Sel.ModelSph
import DetCofPos.Sel.FlagSphere
import DetCofPos.Sel.KuhnSphere

/-!
# The surface around a finite set of points of the lattice

`A` is a finite set of points of the lattice, in the cube `[-n, n]³` with its neighbours. The
surface `surfCx A n` is the subcomplex of the barycentric subdivision of the Kuhn triangulation of
the cube given by the chains of mixed simplices, that is, with vertices in `A` and outside `A`.

* `isSphCx_surfCx`: if `A` is not empty and connected, if its complement is connected and if every
  cocycle modulo 2 on `A` is trivial, then the surface is a triangulated sphere.

This is step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing. The set `A` of
the proof is not built here.
-/

open Set Metric Geometry

namespace DetCofPos

variable {A : Finset Lat} {n : ℕ}

/-- The simplex of the space given by a clique. -/
def cpt (s : Finset Lat) : Finset (Sp 3) := s.map ⟨Alexander.latPt, Alexander.latPt_inj⟩

/-- Its barycentre. -/
noncomputable def bpt (s : Finset Lat) : Sp 3 := Alexander.bar (cpt s)

theorem cpt_subset {s t : Finset Lat} : cpt s ⊆ cpt t ↔ s ⊆ t := Finset.map_subset_map

theorem cpt_inj : Function.Injective cpt := Finset.map_injective _

/-- `A` and its neighbours lie in the cube. -/
def BoxNbd (A : Finset Lat) (n : ℕ) : Prop := ∀ x ∈ A, ∀ y, Adj y x → Alexander.InBox n y

theorem Mixed.cpt_mem (hA : BoxNbd A n) {s : Finset Lat} (hs : Mixed A s) :
    cpt s ∈ (Alexander.boxCx n).faces := by
  obtain ⟨h, ⟨x, hx, hxA⟩, -⟩ := hs
  exact Alexander.mem_boxCx.2 ⟨s, ⟨x, hx⟩, h, fun z hz => hA x hxA z (h z hz x hx), rfl⟩

theorem bpt_inj (hA : BoxNbd A n) {s t : Finset Lat} (hs : Mixed A s) (ht : Mixed A t)
    (h : bpt s = bpt t) : s = t :=
  cpt_inj (Alexander.bar_inj (hs.cpt_mem hA) (ht.cpt_mem hA) h)

/-- The triangulation of the cube that contains the surface. -/
noncomputable abbrev cubeCx (n : ℕ) : SimplicialComplex ℝ (Sp 3) :=
  Alexander.sdCx (Alexander.boxCx n)

/-- A chain of cliques gives a simplex of `cubeCx n`. -/
theorem chain_mem {c : Finset (Finset Lat)} (h1 : c.Nonempty)
    (h2 : ∀ s ∈ c, cpt s ∈ (Alexander.boxCx n).faces) (h3 : Alexander.IsChainF c) :
    c.image bpt ∈ (cubeCx n).faces := by
  classical
  refine Alexander.mem_sdCx.2 ⟨c.image cpt, h1.image _, ?_, ?_, by rw [Finset.image_image]; rfl⟩
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
    exact h2 u hu
  · intro s hs t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
    rw [cpt_subset, cpt_subset]
    exact h3 u hu v hv

/-- **The surface.** -/
noncomputable def surfCx (A : Finset Lat) (n : ℕ) : SimplicialComplex ℝ (Sp 3) where
  faces := {t | t ∈ (cubeCx n).faces ∧ ∀ x ∈ t, ∃ s, Mixed A s ∧ x = bpt s}
  indep hs := (cubeCx n).indep hs.1
  isRelLowerSet_faces _ hs := ⟨(cubeCx n).nonempty_of_mem_faces hs.1, fun _ hts hne =>
    ⟨(cubeCx n).down_closed hs.1 hts hne, fun x hx => hs.2 x (hts hx)⟩⟩
  inter_subset_convexHull hs ht := (cubeCx n).inter_subset_convexHull hs.1 ht.1

/-- The simplices of the surface are the chains of mixed cliques. -/
theorem mem_surfCx (hA : BoxNbd A n) {t : Finset (Sp 3)} : t ∈ (surfCx A n).faces ↔
    ∃ c : Finset (Finset Lat), c.Nonempty ∧ (∀ s ∈ c, Mixed A s) ∧ Alexander.IsChainF c ∧
      t = c.image bpt := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨c, c1, c2, c3, rfl⟩ := Alexander.mem_sdCx.1 h1
    choose! f hf hf' using h2
    have e : ∀ u ∈ c, cpt (f (Alexander.bar u)) = u := fun u hu =>
      Alexander.bar_inj ((hf _ (Finset.mem_image_of_mem _ hu)).cpt_mem hA) (c2 u hu)
        (hf' _ (Finset.mem_image_of_mem _ hu)).symm
    refine ⟨c.image fun u => f (Alexander.bar u), c1.image _, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
      exact hf _ (Finset.mem_image_of_mem _ hu)
    · intro s hs t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      rw [← cpt_subset, ← cpt_subset (s := f (Alexander.bar v)), e u hu, e v hv]
      exact c3 u hu v hv
    · rw [Finset.image_image]
      exact Finset.image_congr fun u hu => by
        rw [Function.comp, bpt, e u hu]
  · rintro ⟨c, c1, c2, c3, rfl⟩
    refine ⟨chain_mem c1 (fun s hs => (c2 s hs).cpt_mem hA) c3, fun x hx => ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨s, c2 s hs, rfl⟩

/-! ### Chains of mixed cliques -/

theorem clq_card_aux : ∀ c : Finset (Fin 8), (∀ i ∈ c, ∀ j ∈ c, Adj (cor i) (cor j)) →
    c.card ≤ 4 := by decide +kernel

theorem mixed_card {s : Finset Lat} (hs : Mixed A s) : s.card = 2 ∨ s.card = 3 ∨ s.card = 4 := by
  classical
  obtain ⟨h, ⟨x, hx, hxA⟩, y, hy, hyA⟩ := hs
  have h2 : 2 ≤ s.card := by
    rw [← Finset.card_pair (fun e => hyA (e ▸ hxA) : x ≠ y)]
    exact Finset.card_le_card (by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
  have h4 : s.card ≤ 4 := by
    obtain ⟨z, c, -, rfl, h3⟩ := h.exists_corS ⟨x, hx⟩
    rw [card_corS]
    exact clq_card_aux c h3
  omega

/-- A chain of mixed cliques lies in a flag. -/
theorem exists_flag {c : Finset (Finset Lat)} (h1 : c.Nonempty) (h2 : ∀ s ∈ c, Mixed A s)
    (h3 : Alexander.IsChainF c) : ∃ v ∈ mxS A 2, ∃ e ∈ mxS A 3, ∃ f ∈ mxS A 4, v ⊆ e ∧ e ⊆ f ∧
      c ⊆ {v, e, f} := by
  classical
  -- a tetrahedron above the chain
  obtain ⟨m, hm, hmax⟩ := h3.exists_max h1
  have up3 : ∀ t ∈ mxS A 3, ∃ f ∈ mxS A 4, t ⊆ f := fun t ht => by
    obtain ⟨q, q', -, hq, -, h⟩ := two_tets ht
    exact ⟨q, hq, (h q hq).2 (Or.inl rfl)⟩
  have up2 : ∀ v ∈ mxS A 2, ∃ f ∈ mxS A 4, v ⊆ f := fun v hv => by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (mem_mxS.1 hv).1
    have ha := (mem_mxS.1 hv).2.1 x (by simp) y (by simp)
    obtain ⟨z, z1, z2, -, -⟩ := exists_ring hxy ha
    obtain ⟨a1, a2, a3, a4⟩ := (z1 (z 0)).2 ⟨0, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := (z1 (z 1)).2 ⟨1, rfl⟩
    obtain ⟨c1, c2⟩ := (z2 0 1).2 (Or.inl rfl)
    refine ⟨{x, y, z 0, z 1}, mem_mx_of_subset hv (fun w hw => ?_) ?_ ?_, fun w hw => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    · intro u hu w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
        first | exact Adj.refl' _ | assumption | exact Adj.symm ‹_›
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      · exact c1
      · exact ⟨a2.symm, b2.symm⟩
      · exact ⟨hxy, a1.symm, b1.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  obtain ⟨f, hf, hmf⟩ : ∃ f ∈ mxS A 4, m ⊆ f := by
    rcases mixed_card (h2 m hm) with h | h | h
    · exact up2 m (mem_mxS.2 ⟨h, h2 m hm⟩)
    · exact up3 m (mem_mxS.2 ⟨h, h2 m hm⟩)
    · exact ⟨m, mem_mxS.2 ⟨h, h2 m hm⟩, subset_rfl⟩
  -- an edge below the chain
  obtain ⟨l, hl, hmin⟩ : ∃ l ∈ c, ∀ s ∈ c, l ⊆ s := by
    obtain ⟨l, hl, hmin⟩ := c.exists_min_image Finset.card h1
    exact ⟨l, hl, fun s hs => (h3 l hl s hs).elim id fun h' =>
      (Finset.eq_of_subset_of_card_le h' (hmin s hs)).symm.subset⟩
  obtain ⟨v, hv, hvl⟩ := exists_edge (mem_mxS.2 ⟨rfl, h2 l hl⟩)
  have sub : ∀ s ∈ c, v ⊆ s ∧ s ⊆ f := fun s hs => ⟨hvl.trans (hmin s hs), (hmax s hs).trans hmf⟩
  -- a triangle between them
  obtain ⟨e, he, hve, hef, hc⟩ : ∃ e ∈ mxS A 3, v ⊆ e ∧ e ⊆ f ∧ ∀ s ∈ c, s.card = 3 → s = e := by
    by_cases h : ∃ e ∈ c, e.card = 3
    · obtain ⟨e, he, hce⟩ := h
      refine ⟨e, mem_mxS.2 ⟨hce, h2 e he⟩, (sub e he).1, (sub e he).2, fun s hs hcs => ?_⟩
      exact (h3 s hs e he).elim (fun h => Finset.eq_of_subset_of_card_le h (by omega))
        fun h => (Finset.eq_of_subset_of_card_le h (by omega)).symm
    · push Not at h
      obtain ⟨a, b, -, -, -, -, m1, -, h4⟩ := between hv hf ((sub l hl).1.trans (sub l hl).2)
      obtain ⟨h5, h6⟩ := (h4 _ m1).2 (Or.inl rfl)
      exact ⟨_, m1, h5, h6, fun s hs hcs => absurd hcs (h s hs)⟩
  refine ⟨v, hv, e, he, f, hf, hve, hef, fun s hs => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨h4, h5⟩ := sub s hs
  have cv := (mem_mxS.1 hv).1
  have cf := (mem_mxS.1 hf).1
  rcases mixed_card (h2 s hs) with h | h | h
  · exact Or.inl (Finset.eq_of_subset_of_card_le h4 (by omega)).symm
  · exact Or.inr (Or.inl (hc s hs h))
  · exact Or.inr (Or.inr (Finset.eq_of_subset_of_card_le h5 (by omega)))

/-! ### The surface is a sphere -/

theorem PolySphere.flEnds_inj {F E V : Type*} [Fintype F] [Fintype E] [DecidableEq F]
    [DecidableEq E] [DecidableEq V] (P : PolySphere F E V) : Function.Injective P.flEnds := by
  have key : ∀ u u', P.flEnds u = P.flEnds u' → ∀ x ∈ P.flEnds u, x ∈ P.flEnds u' :=
    fun u u' h x hx => h ▸ hx
  rintro (⟨⟨a, b⟩, h1⟩ | ⟨⟨a, b⟩, h1⟩ | ⟨⟨a, b⟩, h1⟩)
    (⟨⟨c, d⟩, h2⟩ | ⟨⟨c, d⟩, h2⟩ | ⟨⟨c, d⟩, h2⟩) h <;>
    have k := key _ _ h <;>
    simp only [flEnds, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or, and_false, false_and] at k <;>
    obtain ⟨rfl, rfl⟩ := k <;> rfl

/-- Two vertices of a flag are the ends of one of its edges. -/
theorem PolySphere.fl_pair {F E V : Type*} [Fintype F] [Fintype E] [DecidableEq F]
    [DecidableEq E] [DecidableEq V] (P : PolySphere F E V) (t : P.Flag) {u : Finset (V ⊕ E ⊕ F)}
    (hu : u ⊆ {Sum.inl t.1.1, Sum.inr (Sum.inl t.1.2.1), Sum.inr (Sum.inr t.1.2.2)})
    (hc : u.card = 2) : ∃ e ∈ P.flEdges t, u = P.flEnds e := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hc
  have hx := hu (Finset.mem_insert_self x {y})
  have hy := hu (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have m1 : ∀ e ∈ P.flEdges t, ∀ u, u = P.flEnds e → ∃ e ∈ P.flEdges t, u = P.flEnds e :=
    fun e he u h => ⟨e, he, h⟩
  have e1 := m1 (Sum.inl ⟨(t.1.1, t.1.2.1), t.2.1⟩) (by simp [flEdges])
  have e2 := m1 (Sum.inr (Sum.inl ⟨(t.1.2.1, t.1.2.2), t.2.2⟩)) (by simp [flEdges])
  have e3 := m1 (Sum.inr (Sum.inr ⟨(t.1.1, t.1.2.2), _, t.2.2, t.2.1⟩)) (by simp [flEdges])
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hxy
      | exact e1 _ rfl
      | exact e2 _ rfl
      | exact e3 _ rfl
      | exact e1 _ (Finset.pair_comm _ _)
      | exact e2 _ (Finset.pair_comm _ _)
      | exact e3 _ (Finset.pair_comm _ _)

section

variable (A)

instance : DecidableEq (mxS A 2 ⊕ mxS A 3 ⊕ mxS A 4) :=
  @instDecidableEqSum _ _ _ instDecidableEqSum

/-- The clique of a vertex of the subdivision. -/
def flagV : mxS A 2 ⊕ mxS A 3 ⊕ mxS A 4 → Finset Lat
  | Sum.inl v => v.1
  | Sum.inr (Sum.inl e) => e.1
  | Sum.inr (Sum.inr f) => f.1

variable {A}

theorem flagV_mixed (x : mxS A 2 ⊕ mxS A 3 ⊕ mxS A 4) : Mixed A (flagV A x) := by
  rcases x with v | v | v <;> exact (mem_mxS.1 v.2).2

theorem flagV_inj : Function.Injective (flagV A) := by
  have k2 : ∀ s : mxS A 2, s.1.card = 2 := fun s => (mem_mxS.1 s.2).1
  have k3 : ∀ s : mxS A 3, s.1.card = 3 := fun s => (mem_mxS.1 s.2).1
  have k4 : ∀ s : mxS A 4, s.1.card = 4 := fun s => (mem_mxS.1 s.2).1
  rintro (v | v | v) (w | w | w) h <;> simp only [flagV] at h
  · rw [Subtype.ext h]
  · have h1 := k2 v; have h2 := k3 w; rw [h] at h1; omega
  · have h1 := k2 v; have h2 := k4 w; rw [h] at h1; omega
  · have h1 := k3 v; have h2 := k2 w; rw [h] at h1; omega
  · rw [Subtype.ext h]
  · have h1 := k3 v; have h2 := k4 w; rw [h] at h1; omega
  · have h1 := k4 v; have h2 := k2 w; rw [h] at h1; omega
  · have h1 := k4 v; have h2 := k3 w; rw [h] at h1; omega
  · rw [Subtype.ext h]

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
-- the decidable equalities on sums and products of types of cliques are long to find
/-- **The surface is a sphere.** -/
theorem isSphCx_surfCx (hbox : BoxNbd A n) (hne : A.Nonempty) (h1 : LatConn (A : Set Lat))
    (h2 : LatConn (A : Set Lat)ᶜ) (hA : ∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) :
    Alexander.IsSphCx (cubeCx n) (surfCx A n) := by
  set P := kuhnSphere hne h1 h2 hA with hP
  have P1 : ∀ q t, t ∈ P.edges q ↔ t.1 ⊆ q.1 := fun q t => by simp [hP, kuhnSphere]
  have P2 : ∀ t v, v ∈ P.ends t ↔ v.1 ⊆ t.1 := fun t v => by simp [hP, kuhnSphere]
  have hχ : Fintype.card (mxS A 3) + 2 ≤ Fintype.card (mxS A 2) + Fintype.card (mxS A 4) := by
    have a1 := card_level (A := A)
    have a2 := solid_level hne hA
    simp only [Fintype.card_coe]
    omega
  have hV : ∀ v, ∃ e, v ∈ P.ends e := fun v => by
    obtain ⟨v', hv', e, he, f, hf, h3, h4, h5⟩ := exists_flag (A := A) (c := {v.1})
      (Finset.singleton_nonempty _) (fun s hs => by
        rw [Finset.mem_singleton.1 hs]; exact (mem_mxS.1 v.2).2) (fun s hs t ht => by
        rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 ht]; exact Or.inl subset_rfl)
    refine ⟨⟨e, he⟩, (P2 _ _).2 ?_⟩
    have h6 := h5 (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h6
    have k2 := (mem_mxS.1 v.2).1
    have k3 := (mem_mxS.1 he).1
    have k4 := (mem_mxS.1 hf).1
    rcases h6 with h6 | h6 | h6
    · rw [h6]; exact h3
    · rw [h6] at k2; omega
    · rw [h6] at k2; omega
  let j : mxS A 2 ⊕ mxS A 3 ⊕ mxS A 4 ↪ Sp 3 := ⟨fun x => bpt (flagV A x), fun x y h =>
    flagV_inj (bpt_inj hbox (flagV_mixed x) (flagV_mixed y) h)⟩
  let tri : P.Flag → Finset (mxS A 2 ⊕ mxS A 3 ⊕ mxS A 4) := fun t =>
    {Sum.inl t.1.1, Sum.inr (Sum.inl t.1.2.1), Sum.inr (Sum.inr t.1.2.2)}
  -- a chain of cliques from a set of vertices
  have face : ∀ u : Finset (mxS A 2 ⊕ mxS A 3 ⊕ mxS A 4), u.Nonempty →
      Alexander.IsChainF (u.image (flagV A)) → u.map j ∈ (surfCx A n).faces := fun u hu hc => by
    refine (mem_surfCx hbox).2 ⟨u.image (flagV A), hu.image _, fun s hs => ?_, hc, ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
      exact flagV_mixed x
    · rw [Finset.image_image, Finset.map_eq_image]; rfl
  have chain : ∀ t : P.Flag, Alexander.IsChainF ((tri t).image (flagV A)) := fun t => by
    have a1 := (P2 _ _).1 t.2.1
    have a2 := (P1 _ _).1 t.2.2
    have a3 := a1.trans a2
    intro s hs u hu
    simp only [tri, Finset.image_insert, Finset.image_singleton, flagV, Finset.mem_insert,
      Finset.mem_singleton] at hs hu
    rcases hs with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;>
      first | exact Or.inl subset_rfl | exact Or.inl ‹_› | exact Or.inr ‹_›
  -- every face lies in a triangle
  have pure : ∀ s ∈ (surfCx A n).faces, ∃ t : P.Flag, s ⊆ (tri t).map j := fun s hs => by
    obtain ⟨c, c1, c2, c3, rfl⟩ := (mem_surfCx hbox).1 hs
    obtain ⟨v, hv, e, he, f, hf, h3, h4, h5⟩ := exists_flag c1 c2 c3
    refine ⟨⟨(⟨v, hv⟩, ⟨e, he⟩, ⟨f, hf⟩), (P2 _ _).2 h3, (P1 _ _).2 h4⟩, fun x hx => ?_⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    have h6 := h5 hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at h6
    rcases h6 with rfl | rfl | rfl
    · exact Finset.mem_map.2 ⟨Sum.inl ⟨s, hv⟩, by simp [tri], rfl⟩
    · exact Finset.mem_map.2 ⟨Sum.inr (Sum.inl ⟨s, he⟩), by simp [tri], rfl⟩
    · exact Finset.mem_map.2 ⟨Sum.inr (Sum.inr ⟨s, hf⟩), by simp [tri], rfl⟩
  have ctri : ∀ t, (tri t).card = 3 := fun t => Finset.card_eq_three.2
    ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  have sub : ∀ (t : P.Flag) (u : P.FlEdge), u ∈ P.flEdges t ↔ P.flEnds u ⊆ tri t := by
    intro t u
    rcases u with u | u | u
    · rw [P.mem_flEdges_ve]
      simp [tri, PolySphere.flEnds, Finset.insert_subset_iff, eq_comm]
    · rw [P.mem_flEdges_ef]
      simp [tri, PolySphere.flEnds, Finset.insert_subset_iff, eq_comm]
    · rw [P.mem_flEdges_vf]
      simp [tri, PolySphere.flEnds, Finset.insert_subset_iff, eq_comm]
  refine Alexander.isSphCx_of_model (fun s hs => hs.1)
    ((Alexander.sdCx_finite (Alexander.boxCx_finite n)).subset fun s hs => hs.1)
    (P.flagSphere hV hχ) j tri sub ?_ ?_ (fun s => ⟨?_, ?_⟩) (fun s => ⟨?_, ?_⟩) pure ?_
  · intro t t' h
    have a1 : Sum.inl t.1.1 ∈ tri t' := h ▸ by simp [tri]
    have a2 : Sum.inr (Sum.inl t.1.2.1) ∈ tri t' := h ▸ by simp [tri]
    have a3 : Sum.inr (Sum.inr t.1.2.2) ∈ tri t' := h ▸ by simp [tri]
    simp only [tri, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, or_false, false_or] at a1 a2 a3
    exact Subtype.ext (Prod.ext a1 (Prod.ext a2 a3))
  · exact P.flEnds_inj
  · rintro ⟨hs, hc⟩
    obtain ⟨t, ht⟩ := pure s hs
    exact ⟨t, Finset.eq_of_subset_of_card_le ht (by rw [Finset.card_map, ctri, hc])⟩
  · rintro ⟨t, rfl⟩
    exact ⟨face _ (by simp [tri]) (chain t), by rw [Finset.card_map, ctri]⟩
  · rintro ⟨hs, hc⟩
    obtain ⟨t, ht⟩ := pure s hs
    obtain ⟨u, hu, rfl⟩ := Finset.subset_map_iff.1 ht
    rw [Finset.card_map] at hc
    obtain ⟨e, -, he⟩ := P.fl_pair t hu hc
    exact ⟨e, by rw [he]; rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨?_, by rw [Finset.card_map]; exact (P.flagSphere hV hχ).ends_card u⟩
    obtain ⟨t, t', -, hh⟩ := P.fl_two_faces u
    have h3 := (sub t u).1 ((hh t).2 (Or.inl rfl))
    refine face _ (Finset.card_pos.1 ?_) ((chain t).mono (Finset.image_subset_image h3))
    rw [(P.flagSphere hV hχ).ends_card u]; norm_num
  · obtain ⟨x, hx, hmax⟩ := A.exists_max_image (fun x => x 0) hne
    have hy : up x 0 ∉ A := fun h => by
      have := hmax _ h
      simp [up] at this
    have hm : Mixed A {x, up x 0} := mixed_pair.2 ⟨Or.inl (step_up x 0), Or.inl ⟨hx, hy⟩⟩
    exact ⟨_, (mem_surfCx hbox).2 ⟨{{x, up x 0}}, Finset.singleton_nonempty _, fun s hs => by
      rw [Finset.mem_singleton.1 hs]; exact hm, fun s hs t ht => by
      rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 ht]; exact Or.inl subset_rfl, rfl⟩⟩

end

end DetCofPos
