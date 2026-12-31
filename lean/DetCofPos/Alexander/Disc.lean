import DetCofPos.Alexander.Cycle
import DetCofPos.Disc.Sphere

/-!
# Charts of triangulated discs

Lemma 2.1 of [Alex]. `K` is a finite simplicial complex whose space is a disc, with `m` triangles.
On each triangle, the norm and the `ℓ¹` distance of the barycentric coordinates are comparable with
constant `R` (`Ctrl`).

* `filled_disc`: `K.space` has a chart of distortion at most `(4608 R³ (m + 2)⁴) ^ m`, whose
  restriction to the boundary has distortion at most `8 R (m + 2) ^ 2`.
* `disc_const_le`: this is at most `exp (20 m ^ 2)` if `R ≤ exp m`.
* `exists_discChart`, `exists_discChart_ext`: charts as in `fill_union` and `fill_remove`, with
  prescribed values on the boundary for the second one.

The triangles are added in the order of `PolySphere.exists_erase_circuit`. The proof differs from
the note: the values on the boundary are not normalized at each step. The charts of the discs are
glued along arcs by `fill_union'` with `W = ℝ`, and the constant of the boundary does not change.
-/

open Set Metric Geometry

namespace DetCofPos

open Alexander

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)

/-- The union of the triangles of `A`. -/
def triSp (A : Finset (Option (triSet hK))) : Set E :=
  {w | ∃ t : triSet hK, some t ∈ A ∧ w ∈ convexHull ℝ (t.1 : Set E)}

/-- The union of the triangles of `A`, and of `X₀` if the outer polygon is in `A`. -/
def capSp (X₀ : Set E) (A : Finset (Option (triSet hK))) : Set E :=
  {w | none ∈ A ∧ w ∈ X₀} ∪ triSp hK A

/-- A finite complex whose triangles, with one outer polygon `none`, form a `PolySphere`. The
complex of a triangulated disc is an example: `SqChart.toPoly`. -/
structure PolyCx (hK : K.faces.Finite) where
  /-- the incidence structure -/
  edges : Option (triSet hK) → Finset (edgeSet hK)
  mem_some' : ∀ (t : triSet hK) (e : edgeSet hK), e ∈ edges (some t) ↔ e.1 ⊆ t.1
  /-- every simplex is in a triangle -/
  pure : ∀ s ∈ K.faces, ∃ t ∈ triSet hK, s ⊆ t
  /-- the sphere -/
  P : PolySphere (Option (triSet hK)) (edgeSet hK) E
  P_edges : P.edges = edges
  P_ends : P.ends = fun e => e.1

namespace PolyCx

variable {hK} (C : PolyCx hK) {R : ℝ}

/-- The sphere, with the edges and the ends in the form of the data. -/
def polySphere : PolySphere (Option (triSet hK)) (edgeSet hK) E where
  edges := C.edges
  ends e := e.1
  ends_card := by simpa only [C.P_ends] using C.P.ends_card
  two_faces := by simpa only [C.P_edges] using C.P.two_faces
  two_edges := by simpa only [C.P_edges, C.P_ends] using C.P.two_edges
  edges_nonempty := by simpa only [C.P_edges] using C.P.edges_nonempty
  polygon := by simpa only [C.P_edges, C.P_ends] using C.P.polygon
  connected := by simpa only [C.P_edges] using C.P.connected
  link := by simpa only [C.P_edges, C.P_ends] using C.P.link
  bounds := by simpa only [C.P_edges, C.P_ends] using C.P.bounds

theorem mem_some {t : triSet hK} {e : edgeSet hK} :
    e ∈ C.polySphere.edges (some t) ↔ e.1 ⊆ t.1 := C.mem_some' t e

/-- `p` is the boundary curve of `A`. -/
structure IsCurve (A : Finset (Option (triSet hK))) (p : List E) : Prop where
  nodup : p.Nodup
  three_le : 3 ≤ p.length
  edge : ∀ s ∈ cyc p, s ∈ edgeSet hK
  mem : ∀ e : edgeSet hK, e ∈ C.polySphere.bd A ↔ e.1 ∈ cyc p

/-- `p` is the boundary curve of `A`, with a bound on its length. -/
structure IsBdCurve (A : Finset (Option (triSet hK))) (p : List E) : Prop
    extends C.IsCurve A p where
  le : p.length ≤ A.card + 2

/-- `X₀` meets the triangles of `K` in simplices of the boundary of the disc. -/
structure IsCap (X₀ : Set E) : Prop where
  sub : ∀ e ∈ C.polySphere.edges none, convexHull ℝ (e.1 : Set E) ⊆ X₀
  meet : ∀ t : triSet hK, ∀ w ∈ X₀, w ∈ convexHull ℝ (t.1 : Set E) → ∃ s ⊆ t.1,
    w ∈ convexHull ℝ (s : Set E) ∧ (∀ x ∈ s, ∃ e ∈ C.polySphere.edges none, x ∈ e.1) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ e ∈ C.polySphere.edges none, e.1 = {a, b}

include C

theorem ctrl_edge (hc : ∀ t ∈ triSet hK, Ctrl K R t) {e : Finset E} (he : e ∈ edgeSet hK) :
    e ∈ K.faces ∧ Ctrl K R e := by
  have h1 := ((mem_edgeSet hK).1 he).1
  obtain ⟨t, ht, h⟩ := C.pure _ h1
  exact ⟨h1, (hc t ht).face h1 h⟩

theorem triangle_curve (hR : 1 ≤ R) (hc : ∀ t ∈ triSet hK, Ctrl K R t) (t : triSet hK) :
    ∃ p, C.IsBdCurve {some t} p ∧
      Filled ℝ (18 * R) (6 * R) (triSp hK {some t}) (sp (cyc p)) := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨htK, h3⟩ := (mem_triSet hK).1 ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  have hcyc : ∀ s, s ∈ cyc [a, b, c] ↔ s = {a, b} ∨ s = {b, c} ∨ s = {a, c} := fun s => by
    simp [cyc, chainE, Finset.pair_comm c a]
  have hs : ∀ s, s ∈ cyc [a, b, c] → s ⊆ {a, b, c} ∧ s ∈ edgeSet hK := by
    intro s h
    have h1 : s ⊆ {a, b, c} := by
      rcases (hcyc s).1 h with rfl | rfl | rfl <;> (intro v; simp; tauto)
    refine ⟨h1, (mem_edgeSet hK).2 ⟨K.down_closed htK h1 ?_, ?_⟩⟩
    · rcases (hcyc s).1 h with rfl | rfl | rfl <;> simp
    · rcases (hcyc s).1 h with rfl | rfl | rfl
      exacts [Finset.card_pair hab, Finset.card_pair hbc, Finset.card_pair hac]
  refine ⟨[a, b, c], ⟨⟨by simp [hab, hac, hbc], le_rfl, fun s h => (hs s h).2, ?_⟩, by simp⟩, ?_⟩
  · intro e
    rw [PolySphere.bd_singleton]
    refine (C.mem_some).trans ⟨fun h => ?_, fun h => (hs _ h).1⟩
    exact (hcyc _).2 (pair_cases h ((mem_edgeSet hK).1 e.2).2)
  · have h1 := filled_triangle hR hab hac hbc htK (hc _ ht)
    have h2 : triSp hK {some ⟨{a, b, c}, ht⟩} =
        convexHull ℝ (({a, b, c} : Finset E) : Set E) := by
      ext w; simp [triSp]
    have h3 : sp (cyc [a, b, c]) = sp [{a, b}, {b, c}, {a, c}] := by
      ext w; simp only [mem_sp, hcyc]; simp
    rw [h2, h3]; exact h1

/-- One more triangle. The set `X₀` takes the place of the outer polygon. -/
theorem add_triangle_cap {X₀ : Set E} (hR : 1 ≤ R) (hc : ∀ t ∈ triSet hK, Ctrl K R t)
    {A : Finset (Option (triSet hK))} {t : triSet hK} (htA : some t ∈ A)
    (hX : none ∈ A → C.IsCap X₀)
    (hA : (A.erase (some t)).Nonempty) (hb : C.polySphere.Circuit (C.polySphere.bd A))
    (hb' : C.polySphere.Circuit (C.polySphere.bd (A.erase (some t))))
    {M L : ℝ} (hM3 : 3 ≤ M) {p : List E} (hpM : (p.length : ℝ) + 1 ≤ M)
    (hp : C.IsCurve (A.erase (some t)) p)
    (hF : Filled ℝ (8 * R * M ^ 2) L (capSp hK X₀ (A.erase (some t))) (sp (cyc p))) :
    ∃ p', C.IsCurve A p' ∧ p'.length ≤ p.length + 1 ∧
      Filled ℝ (8 * R * M ^ 2) (4608 * R ^ 3 * M ^ 4 * L) (capSp hK X₀ A) (sp (cyc p')) := by
  set P := C.polySphere with hP
  set A' := A.erase (some t) with hA'
  have htA' : some t ∉ A' := Finset.notMem_erase _ _
  obtain ⟨htK, ht3⟩ := (mem_triSet hK).1 t.2
  -- the new boundary
  have hbd : ∀ e : edgeSet hK, e ∈ P.bd A ↔
      (e.1 ∈ cyc p ∧ ¬ e.1 ⊆ t.1) ∨ (e.1 ⊆ t.1 ∧ e.1 ∉ cyc p) := by
    intro e
    have h1 : e ∈ P.edges (some t) ↔ e.1 ⊆ t.1 := C.mem_some
    rw [P.bd_eq_symmDiff_erase htA, Finset.mem_symmDiff, h1, ← hA', hp.mem e]
  -- an edge of `t` in a triangle of `A'` is on the curve
  have hcont : ∀ e : edgeSet hK, e.1 ⊆ t.1 → ∀ φ ∈ A', e ∈ P.edges φ → e.1 ∈ cyc p :=
    fun e he φ hφ h => (hp.mem e).1
      (P.mem_bd.2 ⟨φ, hφ, some t, htA', h, (C.mem_some).2 he⟩)
  have hcont' : ∀ s (hs : s ∈ cyc p), ∃ φ ∈ A', (⟨s, hp.edge s hs⟩ : edgeSet hK) ∈ P.edges φ := by
    intro s hs
    obtain ⟨φ, hφ, -, -, h, -⟩ := P.mem_bd.1 ((hp.mem ⟨s, hp.edge s hs⟩).2 hs)
    exact ⟨φ, hφ, h⟩
  have edge_at : ∀ (t : triSet hK) (x : E), x ∈ t.1 → ∃ e ∈ P.edges (some t), x ∈ e.1 := by
    intro t x hxt
    have h1 := card_edges_at hK t.2 hxt
    obtain ⟨e, he⟩ := Finset.card_pos.1
      (by omega : 0 < {e ∈ edgeSet hK | x ∈ e ∧ e ⊆ t.1}.card)
    rw [Finset.mem_filter] at he
    exact ⟨⟨e, he.1⟩, (C.mem_some).2 he.2.2, he.2.1⟩
  obtain ⟨⟨⟨e₀, he₀, φ₀, hφ₀, he₀'⟩, hvert⟩, -⟩ := P.attach_erase hb htA hA hb'
  have he₀t : e₀.1 ⊆ t.1 := (C.mem_some).1 he₀
  have he₀p : e₀.1 ∈ cyc p := hcont e₀ he₀t φ₀ hφ₀ he₀'
  -- a vertex of `t` in a triangle of `A'` is on an edge of the contact
  have hv : ∀ x ∈ t.1, ∀ φ ∈ A', (∃ e ∈ P.edges φ, x ∈ e.1) → ∃ s ∈ cyc p, s ⊆ t.1 ∧ x ∈ s := by
    intro x hx φ' hφ' hx'
    obtain ⟨e, he, hxe, φ, hφ, heφ⟩ := hvert x (edge_at t x hx) ⟨φ', hφ', hx'⟩
    have h1 := (C.mem_some).1 he
    exact ⟨e.1, hcont e h1 φ hφ heφ, h1, hxe⟩
  have hvp : ∀ x ∈ t.1, x ∈ p → ∃ s ∈ cyc p, s ⊆ t.1 ∧ x ∈ s := by
    intro x hx hxp
    obtain ⟨q, hq⟩ := exists_rot_vertex hxp
    have hlen := hq.perm.length_eq
    have h3 := hp.three_le
    cases q with
    | nil => simp at hlen; omega
    | cons b q =>
      have h1 : ({x, b} : Finset E) ∈ cyc p := (mem_cyc_rotated hq _).2 (by simp [cyc, chainE])
      obtain ⟨φ', hφ', h2⟩ := hcont' _ h1
      exact hv x hx φ' hφ' ⟨_, h2, by simp⟩
  have hsupp : ∀ s ∈ cyc p, s ⊆ t.1 →
      convexHull ℝ (s : Set E) ⊆ capSp hK X₀ A' ∩ convexHull ℝ (t.1 : Set E) := by
    intro s hs hst w hw
    obtain ⟨φ, hφ, h⟩ := hcont' s hs
    refine ⟨?_, hull_mono hst hw⟩
    rcases φ with _ | t'
    · exact Or.inl ⟨hφ, (hX (Finset.mem_of_mem_erase hφ)).sub _ h hw⟩
    · exact Or.inr ⟨t', hφ, hull_mono ((C.mem_some).1 h) hw⟩
  have hmeet : ∀ w ∈ capSp hK X₀ A' ∩ convexHull ℝ (t.1 : Set E), ∃ φ ∈ A', ∃ s ⊆ t.1,
      w ∈ convexHull ℝ (s : Set E) ∧ (∀ x ∈ s, ∃ e ∈ P.edges φ, x ∈ e.1) ∧
        ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ e ∈ P.edges φ, e.1 = {a, b} := by
    rintro w ⟨⟨hn, hw⟩ | ⟨t', ht', hw⟩, hw'⟩
    · exact ⟨none, hn, (hX (Finset.mem_of_mem_erase hn)).meet t w hw hw'⟩
    · refine ⟨some t', ht', t'.1 ∩ t.1, Finset.inter_subset_right, ?_, fun x hx =>
        edge_at t' x (Finset.mem_inter.1 hx).1, fun a ha b hb hab => ?_⟩
      · rw [Finset.coe_inter, ← K.convexHull_inter_convexHull ((mem_triSet hK).1 t'.2).1 htK]
        exact ⟨hw, hw'⟩
      · have h1 := (Finset.mem_inter.1 ha).1
        have h2 := (Finset.mem_inter.1 hb).1
        exact ⟨⟨{a, b}, edge_of_triangle hK t'.2 h1 h2 hab.symm⟩,
          (C.mem_some).2 (pair_subset h1 h2), rfl⟩
  have hsp : capSp hK X₀ A = capSp hK X₀ A' ∪ convexHull ℝ (t.1 : Set E) := by
    ext w
    constructor
    · rintro (⟨hn, hw⟩ | ⟨t', ht', hw⟩)
      · exact Or.inl (Or.inl ⟨Finset.mem_erase.2 ⟨by simp, hn⟩, hw⟩)
      · by_cases h : t' = t
        · exact Or.inr (h ▸ hw)
        · exact Or.inl (Or.inr ⟨t', Finset.mem_erase.2 ⟨by simpa using h, ht'⟩, hw⟩)
    · rintro ((⟨hn, hw⟩ | ⟨t', ht', hw⟩) | hw)
      · exact Or.inl ⟨Finset.mem_of_mem_erase hn, hw⟩
      · exact Or.inr ⟨t', Finset.mem_of_mem_erase ht', hw⟩
      · exact Or.inr ⟨t, htA, hw⟩
  have hedge2 : ∀ e : edgeSet hK, e.1.card = 2 := fun e => ((mem_edgeSet hK).1 e.2).2
  have hsubE : ∀ a b : E, a ≠ b → a ∈ t.1 → b ∈ t.1 → ({a, b} : Finset E) ∈ edgeSet hK :=
    fun a b hab ha hb => edge_of_triangle hK t.2 ha hb hab.symm
  obtain ⟨x, q, y, hr, hexy⟩ := exists_rot_edge (by have := hp.three_le; omega) he₀p
  have hnd := (hr.nodup_iff).1 hp.nodup
  have hyx : y ≠ x := by rintro rfl; simp at hnd
  have hlen := hr.perm.length_eq
  simp only [List.length_cons, List.length_append, List.length_nil] at hlen
  obtain ⟨z, hyz, hxz, htz⟩ := exists_third hyx ht3 (hexy ▸ he₀t)
  have htz : t.1 = {x, y, z} := by rw [htz, Finset.insert_comm]
  by_cases hz : z ∈ p
  swap
  · -- the contact is one edge
    have hq : q ≠ [] := by rintro rfl; have := hp.three_le; simp at hlen; omega
    have hz' : z ∉ x :: (q ++ [y]) := fun h => hz ((hr.mem_iff).2 h)
    have hchain : ∀ s ∈ chainE (x :: (q ++ [y])), s ∈ edgeSet hK := fun s hs =>
      hp.edge s ((mem_cyc_rotated hr s).2 (mem_cyc_concat.2 (Or.inl hs)))
    have hzs : ∀ s ∈ cyc p, z ∉ s := fun s hs h => hz (mem_of_mem_cyc hs h)
    have hstep := filled_step hR hM3 (q₁ := []) (q₂ := [z]) (A := capSp hK X₀ A') hq hnd hz'
      (by have : (q.length : ℝ) + 2 = p.length := by rw [hlen]; push_cast; ring
          linarith)
      (fun s hs => C.ctrl_edge hc (hchain s hs)) (htz ▸ htK) (htz ▸ hc _ t.2)
      (Or.inl ⟨rfl, rfl⟩) (sp_cyc_concat hr ▸ hF) (by
        rw [← htz]
        have h1 : sp (chainE (x :: (([] : List E) ++ [y]))) =
            convexHull ℝ (({x, y} : Finset E) : Set E) := by simp [chainE, sp]
        rw [h1]
        refine Subset.antisymm (fun w hw => ?_) ?_
        · obtain ⟨φ', hφ', s', hs', hw', h2, -⟩ := hmeet w hw
          refine hull_mono (fun v hv' => ?_) hw'
          have h3 := hs' hv'
          have h4 := h3
          rw [htz] at h3
          simp only [Finset.mem_insert, Finset.mem_singleton] at h3 ⊢
          rcases h3 with h3 | h3 | rfl
          · exact Or.inl h3
          · exact Or.inr h3
          · obtain ⟨s, hs, -, hvs⟩ := hv v h4 φ' hφ' (h2 _ hv')
            exact absurd hvs (hzs s hs)
        · have := hsupp _ he₀p he₀t
          rwa [hexy, Finset.pair_comm] at this)
    rw [← htz, ← hsp] at hstep
    have hrefl : (z :: x :: (q ++ [y])) ~r (z :: x :: (q ++ [y])) := List.IsRotated.refl _
    have ex : x ∈ t.1 := by rw [htz]; simp
    have ey : y ∈ t.1 := by rw [htz]; simp
    have ez : z ∈ t.1 := by rw [htz]; simp
    have hsub : ∀ {a b : E}, a ∈ t.1 → b ∈ t.1 → ({a, b} : Finset E) ⊆ t.1 := pair_subset
    refine ⟨z :: x :: (q ++ [y]), ⟨List.nodup_cons.2 ⟨hz', hnd⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [List.length_cons, List.length_append, List.length_nil]; omega
    · intro s hs
      rcases mem_cyc_cons.1 hs with rfl | h | rfl
      exacts [hsubE z x hxz.symm ez ex, hchain s h, hsubE y z hyz ey ez]
    · intro e
      rw [hbd e, mem_cyc_cons]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases mem_cyc_concat.1 ((mem_cyc_rotated hr _).1 h1) with h3 | h3
          · exact Or.inr (Or.inl h3)
          · exact absurd (h3 ▸ hsub ey ex) h2
        · rcases pair_cases (htz ▸ h1) (hedge2 e) with h3 | h3 | h3
          · refine absurd ?_ h2
            rw [h3, Finset.pair_comm, ← hexy]; exact he₀p
          · exact Or.inr (Or.inr h3)
          · exact Or.inl (h3.trans (Finset.pair_comm _ _))
      · rintro (h1 | h1 | h1)
        · exact Or.inr ⟨h1 ▸ hsub ez ex, fun h => hzs _ h (by rw [h1]; simp)⟩
        · have h2 : e.1 ∈ cyc p := (mem_cyc_rotated hr _).2 (mem_cyc_concat.2 (Or.inl h1))
          refine Or.inl ⟨h2, fun h => ?_⟩
          rcases pair_cases (htz ▸ h) (hedge2 e) with h3 | h3 | h3
          · exact ends_not_subset hq hnd h1 (by rw [h3])
          · exact hzs _ h2 (by rw [h3]; simp)
          · exact hzs _ h2 (by rw [h3]; simp)
        · exact Or.inr ⟨h1 ▸ hsub ey ez, fun h => hzs _ h (by rw [h1]; simp)⟩
    · simp only [List.length_cons, List.length_append, List.length_nil]; omega
    · rw [sp_cyc_cons hrefl]; exact hstep
  · -- the contact is made of two edges
    have hzt : z ∈ t.1 := by rw [htz]; simp
    obtain ⟨s₁, hs₁, hs₁t, hzs₁⟩ := hvp z hzt hz
    have hs₁2 : s₁.card = 2 := ((mem_edgeSet hK).1 (hp.edge s₁ hs₁)).2
    have hne : e₀.1 ≠ s₁ := by
      intro h
      rw [← h, hexy] at hzs₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzs₁
      exact hzs₁.elim hyz.symm hxz.symm
    obtain ⟨w, hw0, hw1⟩ : ∃ w, w ∈ e₀.1 ∧ w ∈ s₁ := by
      rcases pair_cases (htz ▸ hs₁t) hs₁2 with h | h | h
      · exact ⟨x, by rw [hexy]; simp, by rw [h]; simp⟩
      · exact ⟨y, by rw [hexy]; simp, by rw [h]; simp⟩
      · exact ⟨x, by rw [hexy]; simp, by rw [h]; simp⟩
    clear hnd hyx hlen hyz hxz htz hexy hz hzt hzs₁ hr
    obtain ⟨r, hr⟩ := exists_rot_vertex (mem_of_mem_cyc he₀p hw0)
    have hlen := hr.perm.length_eq
    have hp3 := hp.three_le
    obtain ⟨x, q, y, rfl⟩ : ∃ x q y, r = x :: (q ++ [y]) := by
      cases r with
      | nil => simp at hlen; omega
      | cons x r =>
        rcases List.eq_nil_or_concat r with rfl | ⟨q, y, rfl⟩
        · simp at hlen; omega
        · exact ⟨x, q, y, by simp⟩
    simp only [List.length_cons, List.length_append, List.length_nil] at hlen
    have hnd := (hr.nodup_iff).1 hp.nodup
    obtain ⟨hwr, hnr⟩ := List.nodup_cons.1 hnd
    have hxy : x ≠ y := by rintro rfl; simp at hnr
    have hxw : x ≠ w := by rintro rfl; simp at hwr
    have hyw : y ≠ w := by rintro rfl; simp at hwr
    have a0 := edges_at_head hnd ((mem_cyc_rotated hr _).1 he₀p) hw0
    have a1 := edges_at_head hnd ((mem_cyc_rotated hr _).1 hs₁) hw1
    have hwx : ({w, x} : Finset E) ∈ cyc p := (mem_cyc_rotated hr _).2 (mem_cyc_cons.2 (Or.inl rfl))
    have hyw' : ({y, w} : Finset E) ∈ cyc p :=
      (mem_cyc_rotated hr _).2 (mem_cyc_cons.2 (Or.inr (Or.inr rfl)))
    have hboth : ({w, x} : Finset E) ⊆ t.1 ∧ ({y, w} : Finset E) ⊆ t.1 := by
      rcases a0 with a0 | a0 <;> rcases a1 with a1 | a1
      · exact absurd (a0.trans a1.symm) hne
      · exact ⟨a0 ▸ he₀t, a1 ▸ hs₁t⟩
      · exact ⟨a1 ▸ hs₁t, a0 ▸ he₀t⟩
      · exact absurd (a0.trans a1.symm) hne
    have ex : x ∈ t.1 := hboth.1 (by simp)
    have ew : w ∈ t.1 := hboth.1 (by simp)
    have ey : y ∈ t.1 := hboth.2 (by simp)
    have htz : t.1 = {x, y, w} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl <;> assumption
      · rw [ht3, card_triple hxy hxw hyw]
    -- the third edge is not on the curve
    have hthird : ({x, y} : Finset E) ∉ cyc p := by
      intro h
      have hsub : P.edges (some t) ⊆ P.bd A' := by
        intro e he
        refine (hp.mem e).2 ?_
        rcases pair_cases (htz ▸ (C.mem_some).1 he) (hedge2 e) with h3 | h3 | h3
        · rw [h3]; exact h
        · rw [h3]; exact hyw'
        · rw [h3, Finset.pair_comm]; exact hwx
      rcases hb'.2.2 _ hsub (P.evenSet_edges _) with h1 | h1
      · exact (P.edges_nonempty (some t)).ne_empty h1
      · apply hb.1.ne_empty
        rw [P.bd_eq_symmDiff_erase htA, h1, symmDiff_self]; rfl
    have hq : q ≠ [] := by
      rintro rfl
      exact hthird ((mem_cyc_rotated hr _).2 (mem_cyc_cons.2 (Or.inr (Or.inl (by simp [chainE])))))
    have hchain : ∀ s ∈ chainE (x :: (q ++ [y])), s ∈ cyc p := fun s hs =>
      (mem_cyc_rotated hr s).2 (mem_cyc_cons.2 (Or.inr (Or.inl hs)))
    have hstep := filled_step hR hM3 (q₁ := [w]) (q₂ := []) (A := capSp hK X₀ A') hq hnr hwr
      (by have : (q.length : ℝ) + 3 = p.length := by rw [hlen]; push_cast; ring
          linarith)
      (fun s hs => C.ctrl_edge hc (hp.edge s (hchain s hs))) (htz ▸ htK) (htz ▸ hc _ t.2)
      (Or.inr ⟨rfl, rfl⟩) (sp_cyc_cons hr ▸ hF) (by
        rw [← htz]
        have h1 : sp (chainE (x :: ([w] ++ [y]))) =
            convexHull ℝ (({w, x} : Finset E) : Set E) ∪
              convexHull ℝ (({y, w} : Finset E) : Set E) := by
          rw [Finset.pair_comm w x, Finset.pair_comm y w]; simp [chainE, sp]
        rw [h1]
        refine Subset.antisymm (fun v hv' => ?_)
          (union_subset (hsupp _ hwx hboth.1) (hsupp _ hyw' hboth.2))
        obtain ⟨φ', hφ', s', hs', hv'', -, h1'⟩ := hmeet v hv'
        have h2 : ¬ (x ∈ s' ∧ y ∈ s') := fun h => by
          obtain ⟨e, he, hexy⟩ := h1' x h.1 y h.2 hxy
          exact hthird (hexy ▸ hcont e (hexy ▸ pair_subset ex ey) φ' hφ' he)
        by_cases hx' : x ∈ s'
        · refine Or.inl (hull_mono (fun u hu => ?_) hv'')
          have h3 := hu
          have h4 := hs' hu
          rw [htz] at h4
          simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
          rcases h4 with h4 | rfl | h4
          exacts [Or.inr h4, absurd ⟨hx', h3⟩ h2, Or.inl h4]
        · refine Or.inr (hull_mono (fun u hu => ?_) hv'')
          have h3 := hu
          have h4 := hs' hu
          rw [htz] at h4
          simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
          rcases h4 with rfl | h4 | h4
          exacts [absurd h3 hx', Or.inl h4, Or.inr h4])
    rw [← htz, ← hsp] at hstep
    refine ⟨x :: (q ++ [y]), ⟨hnr, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have := List.length_pos_iff.2 hq
      simp only [List.length_cons, List.length_append, List.length_nil]; omega
    · intro s hs
      rcases mem_cyc_concat.1 hs with h | rfl
      exacts [hp.edge s (hchain s h), hsubE y x hxy.symm ey ex]
    · intro e
      rw [hbd e, mem_cyc_concat]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rcases mem_cyc_cons.1 ((mem_cyc_rotated hr _).1 h1) with h3 | h3 | h3
          exacts [absurd (h3 ▸ hboth.1) h2, Or.inl h3, absurd (h3 ▸ hboth.2) h2]
        · rcases pair_cases (htz ▸ h1) (hedge2 e) with h3 | h3 | h3
          · exact Or.inr (h3.trans (Finset.pair_comm _ _))
          · exact absurd (h3 ▸ hyw') h2
          · exact absurd (by rw [h3, Finset.pair_comm]; exact hwx) h2
      · rintro (h1 | h1)
        · refine Or.inl ⟨hchain _ h1, fun h => ?_⟩
          rcases pair_cases (htz ▸ h) (hedge2 e) with h3 | h3 | h3
          · exact ends_not_subset hq hnr h1 (by rw [h3])
          · exact hwr (subset_of_mem_chainE h1 w (by rw [h3]; simp))
          · exact hwr (subset_of_mem_chainE h1 w (by rw [h3]; simp))
        · exact Or.inr ⟨h1 ▸ pair_subset ey ex, by rw [h1, Finset.pair_comm]; exact hthird⟩
    · simp only [List.length_cons, List.length_append, List.length_nil]; omega
    · rw [sp_cyc_concat (List.IsRotated.refl _)]; exact hstep

/-- One more triangle. -/
theorem add_triangle (hR : 1 ≤ R) (hc : ∀ t ∈ triSet hK, Ctrl K R t)
    {A : Finset (Option (triSet hK))} {t : triSet hK} (htA : some t ∈ A) (hnone : none ∉ A)
    (hA : (A.erase (some t)).Nonempty) (hb : C.polySphere.Circuit (C.polySphere.bd A))
    (hb' : C.polySphere.Circuit (C.polySphere.bd (A.erase (some t))))
    {M L : ℝ} (hM : (A.card : ℝ) + 2 ≤ M) {p : List E}
    (hp : C.IsBdCurve (A.erase (some t)) p)
    (hF : Filled ℝ (8 * R * M ^ 2) L (triSp hK (A.erase (some t))) (sp (cyc p))) :
    ∃ p', C.IsBdCurve A p' ∧
      Filled ℝ (8 * R * M ^ 2) (4608 * R ^ 3 * M ^ 4 * L) (triSp hK A) (sp (cyc p')) := by
  have e : ∀ A' : Finset (Option (triSet hK)), capSp hK ∅ A' = triSp hK A' := fun A' => by
    ext w; simp [capSp]
  have hcard : A.card = (A.erase (some t)).card + 1 := (Finset.card_erase_add_one htA).symm
  have hA0 : 0 < (A.erase (some t)).card := Finset.card_pos.2 hA
  have hle := hp.le
  have hM3 : 3 ≤ M := by
    have : (1 : ℝ) ≤ A.card := by exact_mod_cast (by omega : 1 ≤ A.card)
    linarith
  have hpM : (p.length : ℝ) + 1 ≤ M := by
    have : ((p.length + 1 : ℕ) : ℝ) ≤ ((A.card + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at this; linarith
  obtain ⟨p', hp', hl, h⟩ := C.add_triangle_cap (X₀ := ∅) hR hc htA (fun h => absurd h hnone) hA
    hb hb' hM3 hpM hp.toIsCurve (by rw [e]; exact hF)
  rw [e] at h
  exact ⟨p', ⟨hp', by omega⟩, h⟩

/-- The induction on the number of triangles. -/
theorem filled_curve (hR : 1 ≤ R) (hc : ∀ t ∈ triSet hK, Ctrl K R t) {M : ℝ} (n : ℕ) :
    ∀ A : Finset (Option (triSet hK)), A.card = n + 1 → none ∉ A →
      C.polySphere.Circuit (C.polySphere.bd A) → (A.card : ℝ) + 2 ≤ M →
      ∃ p, C.IsBdCurve A p ∧ Filled ℝ (8 * R * M ^ 2) ((4608 * R ^ 3 * M ^ 4) ^ (n + 1))
        (triSp hK A) (sp (cyc p)) := by
  induction n with
  | zero =>
    intro A hA hnone _ hM
    obtain ⟨φ, rfl⟩ := Finset.card_eq_one.1 hA
    rcases φ with _ | t
    · exact absurd (Finset.mem_singleton_self _) hnone
    obtain ⟨p, hp, hF⟩ := C.triangle_curve hR hc t
    rw [Finset.card_singleton] at hM
    have hM3 : 3 ≤ M := by push_cast at hM; linarith
    have h1 : 9 ≤ M ^ 2 := by nlinarith
    have h2 : 1 ≤ M ^ 4 := one_le_pow₀ (by linarith)
    have h3 : R ≤ R ^ 3 := le_self_pow₀ hR (by norm_num)
    refine ⟨p, hp, hF.mono (by nlinarith) ?_⟩
    rw [zero_add, pow_one]
    nlinarith [mul_le_mul h3 h2 zero_le_one (by positivity)]
  | succ n ih =>
    intro A hA hnone hb hM
    obtain ⟨φ, hφ, hb'⟩ := C.polySphere.exists_erase_circuit hb (by omega)
    rcases φ with _ | t
    · exact absurd hφ hnone
    have hcard : (A.erase (some t)).card = n + 1 := by
      rw [Finset.card_erase_of_mem hφ]; omega
    have hcard' : ((A.erase (some t)).card : ℝ) ≤ A.card := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    obtain ⟨p, hp, hF⟩ := ih _ hcard (fun h => hnone (Finset.mem_of_mem_erase h)) hb'
      (by linarith)
    obtain ⟨p', hp', hF'⟩ := C.add_triangle hR hc hφ hnone
      (Finset.card_pos.1 (by omega)) hb hb' hM hp hF
    exact ⟨p', hp', hF'.mono le_rfl (le_of_eq (pow_succ' _ _).symm)⟩

end PolyCx

namespace SqChart

variable (C : SqChart K.space) {R : ℝ}

/-- The data of a triangulated disc. -/
noncomputable def toPoly : PolyCx hK where
  edges := polyEdges hK
  mem_some' _ _ := mem_polyEdges_some hK
  pure _ hs := C.exists_triangle_of_mem hK hs
  P := C.polySphere hK
  P_edges := rfl
  P_ends := rfl

theorem toPoly_polySphere : (C.toPoly hK).polySphere = C.polySphere hK := rfl

/-- `p` is the boundary curve of `A`. -/
abbrev IsCurve (A : Finset (Option (triSet hK))) (p : List E) : Prop := (C.toPoly hK).IsCurve A p

/-- `p` is the boundary curve of `A`, with a bound on its length. -/
abbrev IsBdCurve (A : Finset (Option (triSet hK))) (p : List E) : Prop :=
  (C.toPoly hK).IsBdCurve A p

/-- `X₀` meets the triangles of `K` in simplices of the boundary of the disc. -/
abbrev IsCap (X₀ : Set E) : Prop := (C.toPoly hK).IsCap X₀

theorem triangle_curve (hR : 1 ≤ R) (hc : ∀ t ∈ triSet hK, Ctrl K R t) (t : triSet hK) :
    ∃ p, C.IsBdCurve hK {some t} p ∧
      Filled ℝ (18 * R) (6 * R) (triSp hK {some t}) (sp (cyc p)) :=
  (C.toPoly hK).triangle_curve hR hc t

/-- One more triangle. The set `X₀` takes the place of the outer polygon. -/
theorem add_triangle_cap {X₀ : Set E} (hR : 1 ≤ R) (hc : ∀ t ∈ triSet hK, Ctrl K R t)
    {A : Finset (Option (triSet hK))} {t : triSet hK} (htA : some t ∈ A)
    (hX : none ∈ A → C.IsCap hK X₀)
    (hA : (A.erase (some t)).Nonempty) (hb : (C.polySphere hK).Circuit ((C.polySphere hK).bd A))
    (hb' : (C.polySphere hK).Circuit ((C.polySphere hK).bd (A.erase (some t))))
    {M L : ℝ} (hM3 : 3 ≤ M) {p : List E} (hpM : (p.length : ℝ) + 1 ≤ M)
    (hp : C.IsCurve hK (A.erase (some t)) p)
    (hF : Filled ℝ (8 * R * M ^ 2) L (capSp hK X₀ (A.erase (some t))) (sp (cyc p))) :
    ∃ p', C.IsCurve hK A p' ∧ p'.length ≤ p.length + 1 ∧
      Filled ℝ (8 * R * M ^ 2) (4608 * R ^ 3 * M ^ 4 * L) (capSp hK X₀ A) (sp (cyc p')) :=
  (C.toPoly hK).add_triangle_cap hR hc htA hX hA hb hb' hM3 hpM hp hF

/-- The induction on the number of triangles. -/
theorem filled_curve (hR : 1 ≤ R) (hc : ∀ t ∈ triSet hK, Ctrl K R t) {M : ℝ} (n : ℕ)
    (A : Finset (Option (triSet hK))) (hA : A.card = n + 1) (hn : none ∉ A)
    (hb : (C.polySphere hK).Circuit ((C.polySphere hK).bd A)) (hM : (A.card : ℝ) + 2 ≤ M) :
    ∃ p, C.IsBdCurve hK A p ∧ Filled ℝ (8 * R * M ^ 2) ((4608 * R ^ 3 * M ^ 4) ^ (n + 1))
      (triSp hK A) (sp (cyc p)) :=
  (C.toPoly hK).filled_curve hR hc n A hA hn hb hM

end SqChart

/-- The boundary of the disc: the union of the edges that belong to one triangle only. -/
def bdSp : Set E :=
  {w | ∃ e ∈ edgeSet hK, (trisOf hK e).card = 1 ∧ w ∈ convexHull ℝ (e : Set E)}

/-- The bound of `filled_disc` for `m` triangles. -/
noncomputable def discConst (R : ℝ) (m : ℕ) : ℝ := (4608 * R ^ 3 * ((m : ℝ) + 2) ^ 4) ^ m

/-- **Lemma 2.1 of [Alex], without prescribed values.** -/
theorem filled_disc (C : SqChart K.space) {R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ t ∈ triSet hK, Ctrl K R t) :
    Filled ℝ (8 * R * (((triSet hK).card : ℝ) + 2) ^ 2) (discConst R (triSet hK).card) K.space
      (bdSp hK) := by
  set P := C.polySphere hK with hP
  set A : Finset (Option (triSet hK)) := {none}ᶜ with hA
  have hmem : ∀ t : triSet hK, some t ∈ A := fun t => by simp [hA]
  have hnone : none ∉ A := by simp [hA]
  have hcard : A.card = (triSet hK).card := by
    rw [hA, Finset.card_compl, Fintype.card_option, Finset.card_singleton, Fintype.card_coe]
    rfl
  have hbd : P.bd A = P.edges none := by rw [hA, P.bd_compl, P.bd_singleton]
  have hb : P.Circuit (P.bd A) := by
    rw [hbd]; exact ⟨P.edges_nonempty none, P.evenSet_edges none, P.polygon none⟩
  have hpos : 0 < A.card := by
    obtain ⟨e, he⟩ := hb.1
    obtain ⟨φ, hφ, -⟩ := P.mem_bd.1 he
    exact Finset.card_pos.2 ⟨φ, hφ⟩
  obtain ⟨p, hp, hF⟩ := C.filled_curve hK hR hc (M := ((triSet hK).card : ℝ) + 2) (A.card - 1) A
    (by omega) hnone hb (by rw [hcard])
  have h1 : triSp hK A = K.space := by
    ext w
    constructor
    · rintro ⟨t, -, hw⟩
      exact SimplicialComplex.mem_space_iff.2 ⟨t.1, ((mem_triSet hK).1 t.2).1, hw⟩
    · intro hw
      obtain ⟨s, hs, hw⟩ := SimplicialComplex.mem_space_iff.1 hw
      obtain ⟨t, ht, hst⟩ := C.exists_triangle_of_mem hK hs
      exact ⟨⟨t, ht⟩, hmem _, hull_mono hst hw⟩
  have h2 : sp (cyc p) = bdSp hK := by
    ext w
    rw [mem_sp]
    have h3 : ∀ e : edgeSet hK, e.1 ∈ cyc p ↔ (trisOf hK e.1).card = 1 := fun e => by
      rw [← hp.mem e, C.toPoly_polySphere, ← hP, hbd]; exact mem_polyEdges_none hK
    constructor
    · rintro ⟨s, hs, hw⟩
      exact ⟨s, hp.edge s hs, (h3 ⟨s, hp.edge s hs⟩).1 hs, hw⟩
    · rintro ⟨s, hs, h4, hw⟩
      exact ⟨s, (h3 ⟨s, hs⟩).2 h4, hw⟩
  rw [h1, h2, Nat.sub_add_cancel hpos, hcard] at hF
  exact hF

/-- The bounds of `filled_disc` are at most `exp (20 m ^ 2)` and `exp (8 m)` if `R ≤ exp m`. -/
theorem disc_const_le {R : ℝ} (hR : 1 ≤ R) {m : ℕ} (hm : 1 ≤ m) (hRm : R ≤ Real.exp m) :
    discConst R m ≤ Real.exp (20 * (m : ℝ) ^ 2) ∧
      8 * R * ((m : ℝ) + 2) ^ 2 ≤ Real.exp (8 * m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) + 2 ≤ 3 * Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
  have h0 : 0 < Real.exp m := Real.exp_pos _
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h13 : (373248 : ℝ) ≤ Real.exp 13 := by
    have h2 : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (2.71828 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [h2]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h3 13)
  have h5 : (72 : ℝ) ≤ Real.exp 5 := by
    have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he 5)
  constructor
  · have h2 : 4608 * R ^ 3 * ((m : ℝ) + 2) ^ 4 ≤ Real.exp (20 * m) := by
      calc 4608 * R ^ 3 * ((m : ℝ) + 2) ^ 4
          ≤ 4608 * Real.exp m ^ 3 * (3 * Real.exp m) ^ 4 := by gcongr
        _ = 373248 * Real.exp m ^ 7 := by ring
        _ ≤ Real.exp 13 * Real.exp m ^ 7 := by gcongr
        _ = Real.exp (13 + 7 * m) := by
            rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (20 * m) := Real.exp_le_exp.2 (by linarith)
    calc discConst R m ≤ Real.exp (20 * m) ^ m := pow_le_pow_left₀ (by positivity) h2 m
      _ = Real.exp (20 * (m : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
  · calc 8 * R * ((m : ℝ) + 2) ^ 2 ≤ 8 * Real.exp m * (3 * Real.exp m) ^ 2 := by gcongr
      _ = 72 * Real.exp m ^ 3 := by ring
      _ ≤ Real.exp 5 * Real.exp m ^ 3 := by gcongr
      _ = Real.exp (5 + 3 * m) := by rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (8 * m) := Real.exp_le_exp.2 (by linarith)

/-! ### Disc charts for the gluing lemmas -/

namespace Alexander

/-- The unit ball of `Dbl ℝ` is a square, and its norm is affine on four triangles. -/
theorem isPolyNorm_dbl : IsPolyNorm 4 (Dbl ℝ) := by
  have key : ∀ (σ : Bool) (u : ℝ), (if σ then 0 ≤ u else u ≤ 0) → |u| = (if σ then 1 else -1) * u :=
    fun σ u h => by
      cases σ
      · simp only [Bool.false_eq_true, if_false] at h ⊢; rw [abs_of_nonpos h]; ring
      · simp only [if_true] at h ⊢; rw [abs_of_nonneg h]; ring
  have conv : ∀ (σ : Bool) (u v a b : ℝ), 0 ≤ a → 0 ≤ b → (if σ then 0 ≤ u else u ≤ 0) →
      (if σ then 0 ≤ v else v ≤ 0) → (if σ then 0 ≤ a * u + b * v else a * u + b * v ≤ 0) := by
    intro σ u v a b ha hb hu hv
    cases σ
    · simp only [Bool.false_eq_true, if_false] at hu hv ⊢; nlinarith
    · simp only [if_true] at hu hv ⊢; nlinarith
  have closed : ∀ (σ : Bool) (f : Dbl ℝ → ℝ), Continuous f →
      IsClosed {x : Dbl ℝ | if σ then 0 ≤ f x else f x ≤ 0} := by
    intro σ f hf
    cases σ
    · simpa using isClosed_le hf continuous_const
    · simpa using isClosed_le continuous_const hf
  have hball : IsCompact (closedBall (0 : Dbl ℝ) 1) := by
    have h : IsCompact ((closedBall (0 : ℝ) 1) ×ˢ (closedBall (0 : ℝ) 1)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    refine (h.image (continuous_pt (W := ℝ))).of_isClosed_subset isClosed_closedBall ?_
    intro x hx
    rw [mem_closedBall_zero_iff, norm_dbl] at hx
    refine ⟨(x.fst, x.snd), ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_zero_iff]; linarith [abs_nonneg x.snd]
    · rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; linarith [norm_nonneg x.fst]
  refine ⟨by norm_num, Bool × Bool, inferInstance, fun σ => {x | x ∈ closedBall (0 : Dbl ℝ) 1 ∧
    (if σ.1 then 0 ≤ x.fst else x.fst ≤ 0) ∧ (if σ.2 then 0 ≤ x.snd else x.snd ≤ 0)}, by
      norm_num, ?_, ?_⟩
  · ext x
    rw [mem_iUnion]
    refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
    rcases le_total 0 x.fst with h1 | h1 <;> rcases le_total 0 x.snd with h2 | h2
    exacts [⟨(true, true), h, by simpa using h1, by simpa using h2⟩,
      ⟨(true, false), h, by simpa using h1, by simpa using h2⟩,
      ⟨(false, true), h, by simpa using h1, by simpa using h2⟩,
      ⟨(false, false), h, by simpa using h1, by simpa using h2⟩]
  · rintro ⟨σ, τ⟩
    have hconv : Convex ℝ {x : Dbl ℝ | x ∈ closedBall (0 : Dbl ℝ) 1 ∧
        (if σ then 0 ≤ x.fst else x.fst ≤ 0) ∧ (if τ then 0 ≤ x.snd else x.snd ≤ 0)} := by
      rintro x ⟨hx, h1, h2⟩ y ⟨hy, h3, h4⟩ a b ha hb hab
      exact ⟨convex_closedBall _ _ hx hy ha hb hab, conv σ _ _ a b ha hb h1 h3,
        conv τ _ _ a b ha hb h2 h4⟩
    refine ⟨hball.inter_right ((closed σ _ (by fun_prop)).inter (closed τ _ (by fun_prop))),
      hconv, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := hconv hx hy ha hb hab
    dsimp only
    rw [norm_dbl, norm_dbl, norm_dbl, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      key σ _ hz.2.1, key τ _ hz.2.2, key σ _ hx.2.1, key τ _ hx.2.2, key σ _ hy.2.1,
      key τ _ hy.2.2]
    change _ * (a * x.fst + b * y.fst) + _ * (a * x.snd + b * y.snd) = a * _ + b * _
    ring

end Alexander

/-- A chart of a triangulated disc, in the form used by `fill_union` and `fill_remove`. -/
theorem exists_discChart (C : SqChart K.space) {R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ t ∈ triSet hK, Ctrl K R t) :
    ∃ δ : E → Dbl ℝ, IsDiscChart (discConst R (triSet hK).card) (bdSp hK) K.space δ ∧
      IsDist (8 * R * (((triSet hK).card : ℝ) + 2) ^ 2) δ (bdSp hK) (sphere 0 1) := by
  obtain ⟨hS, f, hf, hfS⟩ := filled_disc hK C hR hc
  exact ⟨f, ⟨hS, hf, hfS.image⟩, hfS⟩

/-- **Lemma 2.1 of [Alex].** The values `τ` on the boundary are prescribed. The distortion of `τ`
appears with exponent one. -/
theorem exists_discChart_ext (C : SqChart K.space) {R Rτ : ℝ} (hR : 1 ≤ R)
    (hc : ∀ t ∈ triSet hK, Ctrl K R t) {τ : E → Dbl ℝ} (hτ : IsDist Rτ τ (bdSp hK) (sphere 0 1)) :
    ∃ δ : E → Dbl ℝ, IsDiscChart
      (3 * (Rτ * (8 * R * (((triSet hK).card : ℝ) + 2) ^ 2)) * discConst R (triSet hK).card)
      (bdSp hK) K.space δ ∧ EqOn δ τ (bdSp hK) := by
  have h := filled_disc hK C hR hc
  obtain ⟨f, hf, hfτ⟩ := h.refill hτ
  exact ⟨f, ⟨h.1, hf, by rw [hfτ.image_eq, hτ.image]⟩, hfτ⟩

/-- **Lemma 2.1 of [Alex], with the bound of the note**: `Rτ exp (C m ^ 2)`, here with `C = 30`, if
the triangles are controlled by `R ≤ exp m`. -/
theorem exists_discChart_exp (C : SqChart K.space) {R Rτ : ℝ} (hR : 1 ≤ R)
    (hRm : R ≤ Real.exp (triSet hK).card) (hm : 1 ≤ (triSet hK).card)
    (hc : ∀ t ∈ triSet hK, Ctrl K R t) {τ : E → Dbl ℝ} (hτ : IsDist Rτ τ (bdSp hK) (sphere 0 1)) :
    ∃ δ : E → Dbl ℝ, IsDiscChart (Rτ * Real.exp (30 * ((triSet hK).card : ℝ) ^ 2)) (bdSp hK)
      K.space δ ∧ EqOn δ τ (bdSp hK) := by
  obtain ⟨δ, hδ, he⟩ := exists_discChart_ext hK C hR hc hτ
  refine ⟨δ, ⟨hδ.sub, hδ.dist.mono ?_, hδ.bdry⟩, he⟩
  obtain ⟨h1, h2⟩ := disc_const_le hR hm hRm
  set m : ℝ := ((triSet hK).card : ℝ) with hmdef
  have hm1 : 1 ≤ m := by rw [hmdef]; exact_mod_cast hm
  have hτ0 := hτ.pos
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc 3 * (Rτ * (8 * R * (m + 2) ^ 2)) * discConst R (triSet hK).card
      ≤ Real.exp 2 * (Rτ * Real.exp (8 * m)) * Real.exp (20 * m ^ 2) := by
        have : 0 ≤ discConst R (triSet hK).card := by unfold discConst; positivity
        gcongr
    _ = Rτ * Real.exp (2 + 8 * m + 20 * m ^ 2) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ Rτ * Real.exp (30 * m ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hτ0.le

end DetCofPos
