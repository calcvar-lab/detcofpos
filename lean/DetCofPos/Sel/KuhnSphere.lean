import DetCofPos.Sel.KuhnSolid
import DetCofPos.PolygonOrder

/-!
# The mixed cliques form a sphere

`A` is a nonempty finite set of points of `ℤ³`. We suppose that `A` and its complement are connected
for the adjacency of the lattice, and that every cocycle modulo two on `A` is a coboundary. Then the
mixed tetrahedra, triangles and edges are the polygons, the edges and the vertices of a sphere, in
the sense of the structure `PolySphere`: `kuhnSphere`. The proof uses only counting and linear
algebra modulo two.

This is the end of the combinatorial part of step (B5) of the proof of Theorem 2.1 of [v2] without
the theorem of Bing. The geometric realization of this sphere is not in this file.
-/

open Set

namespace DetCofPos

/-- `N` is connected for the adjacency. -/
def LatConn (N : Set Lat) : Prop :=
  ∀ s : Lat → ZMod 2, (∀ x ∈ N, ∀ y ∈ N, Adj x y → s x = s y) → ∀ x ∈ N, ∀ y ∈ N, s x = s y

variable {A : Finset Lat}

/-- **The tetrahedra around an edge.** A function that does not change through the triangles that
contain the edge is constant on the tetrahedra that contain it. -/
theorem link_const {x y : Lat} (hxy : x ≠ y) (P : Finset Lat → Prop)
    (h : ∀ z a b, z ≠ x → z ≠ y → Clq {x, y, z, a} → Clq {x, y, z, b} →
      ({x, y, z, a} : Finset Lat).card = 4 → ({x, y, z, b} : Finset Lat).card = 4 →
      P {x, y, z, a} → P {x, y, z, b})
    {q q' : Finset Lat} (hq : Clq q) (hc : q.card = 4) (hq' : Clq q') (hc' : q'.card = 4)
    (hx : x ∈ q) (hy : y ∈ q) (hx' : x ∈ q') (hy' : y ∈ q') (hP : P q) : P q' := by
  obtain ⟨r, r1, r2, r3, r4⟩ := exists_ring hxy (hq x hx y hy)
  -- every tetrahedron is given by two consecutive terms
  have form : ∀ q : Finset Lat, Clq q → q.card = 4 → x ∈ q → y ∈ q →
      ∃ j, q = {x, y, r j, r (j + 1)} := by
    intro q hq hc hx hy
    have h2 : ((q.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy.symm, hy⟩),
        Finset.card_erase_of_mem hx, hc]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
    have mem : ∀ v ∈ ({a, b} : Finset Lat), v ≠ y ∧ v ≠ x ∧ v ∈ q := fun v hv => by
      rw [← he] at hv; simpa using hv
    have e : q = {x, y, a, b} := by
      rw [← he, Finset.insert_erase (Finset.mem_erase.2 ⟨hxy.symm, hy⟩), Finset.insert_erase hx]
    obtain ⟨a1, a2, a3⟩ := mem a (by simp)
    obtain ⟨b1, b2, b3⟩ := mem b (by simp)
    obtain ⟨j, rfl⟩ := (r1 a).1 ⟨a2, a1, hq a a3 x hx, hq a a3 y hy⟩
    obtain ⟨k, rfl⟩ := (r1 b).1 ⟨b2, b1, hq b b3 x hx, hq b b3 y hy⟩
    rcases (r2 j k).1 ⟨hab, hq _ a3 _ b3⟩ with h | h
    · exact ⟨j, by rw [← h]; exact e⟩
    · refine ⟨k, ?_⟩
      rw [← h, e, Finset.pair_comm (r j)]
  have tet : ∀ j, Clq {x, y, r j, r (j + 1)} ∧ ({x, y, r j, r (j + 1)} : Finset Lat).card = 4 := by
    intro j
    obtain ⟨a1, a2, a3, a4⟩ := (r1 _).2 ⟨j, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := (r1 _).2 ⟨j + 1, rfl⟩
    obtain ⟨c1, c2⟩ := (r2 j (j + 1)).2 (Or.inl rfl)
    constructor
    · intro u hu v hv
      have hxy' := hq x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first | exact Adj.refl' _ | assumption | (apply Adj.symm; assumption)
    · rw [Finset.card_insert_of_notMem (by simp [hxy, a1.symm, b1.symm]),
        Finset.card_insert_of_notMem (by simp [a2.symm, b2.symm]), Finset.card_pair c1]
  have step : ∀ j, P {x, y, r j, r (j + 1)} → P {x, y, r (j + 1), r (j + 1 + 1)} := by
    intro j hj
    obtain ⟨b1, b2, b3, b4⟩ := (r1 _).2 ⟨j + 1, rfl⟩
    have t1 := tet j
    have t2 := tet (j + 1)
    rw [Finset.pair_comm (r j)] at hj t1
    exact h _ _ _ b1 b2 t1.1 t2.1 t1.2 t2.2 hj
  obtain ⟨j, rfl⟩ := form q hq hc hx hy
  obtain ⟨k, rfl⟩ := form q' hq' hc' hx' hy'
  have all : ∀ (m : ℕ) (hm : m < 12), P {x, y, r (j + ⟨m, hm⟩), r (j + ⟨m, hm⟩ + 1)} := by
    intro m
    induction m with
    | zero =>
      intro hm
      have e : j + ⟨0, hm⟩ = j := add_zero j
      rw [e]; exact hP
    | succ m ih =>
      intro hm
      have e : j + ⟨m + 1, hm⟩ = j + ⟨m, by omega⟩ + 1 := by
        rw [add_assoc]; congr 1; ext; simp only [Fin.val_add, Fin.val_one]; omega
      rw [e]; exact step _ (ih _)
  have e := all (k - j).val (k - j).2
  rwa [Fin.eta, add_sub_cancel] at e

/-- The labels of the vertices of a mixed clique. -/
theorem mixed_iff {s : Finset Lat} (hs : Clq s) :
    Mixed A s ↔ (∃ x ∈ s, x ∈ A) ∧ ∃ x ∈ s, x ∉ A := by
  rw [Mixed, and_iff_right hs]

theorem Mixed.mono {s t : Finset Lat} (h : Mixed A s) (hst : s ⊆ t) (ht : Clq t) : Mixed A t :=
  ⟨ht, h.2.1.imp fun _ hx => ⟨hst hx.1, hx.2⟩, h.2.2.imp fun _ hx => ⟨hst hx.1, hx.2⟩⟩

theorem mem_mx_of_subset {j k : ℕ} {s t : Finset Lat} (h : s ∈ mxS A j) (hst : s ⊆ t) (ht : Clq t)
    (hc : t.card = k) : t ∈ mxS A k :=
  mem_mxS.2 ⟨hc, (mem_mxS.1 h).2.mono hst ht⟩

theorem mixed_pair {x y : Lat} :
    Mixed A {x, y} ↔ Adj x y ∧ ((x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)) := by
  constructor
  · rintro ⟨h1, ⟨a, ha, ha'⟩, b, hb, hb'⟩
    refine ⟨h1 x (by simp) y (by simp), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact Adj.refl' _ | exact h1 | exact h1.symm
    · rcases h2 with h2 | h2
      · exact ⟨⟨x, by simp, h2.1⟩, y, by simp, h2.2⟩
      · exact ⟨⟨y, by simp, h2.1⟩, x, by simp, h2.2⟩

/-- A function on the mixed edges whose sum on the triangles vanishes is constant. -/
theorem mixed_const (h1 : LatConn (A : Set Lat)) (h2 : LatConn (A : Set Lat)ᶜ)
    {f : Finset Lat → ZMod 2} (h0 : ∀ s, s ∉ mxS A 2 → f s = 0)
    (hf : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → Clq {x, y, z} →
      f {y, z} + (f {x, z} + f {x, y}) = 0) {s s' : Finset Lat} (hs : s ∈ mxS A 2)
    (hs' : s' ∈ mxS A 2) : f s = f s' := by
  have hc : IsCoc univ fun x y => f {x, y} := isCoc_of_triangles
    (fun x => h0 _ fun h => by have := (mem_mxS.1 h).1; simp at this)
    fun x _ y _ z _ => hf x y z
  obtain ⟨σ, hσ⟩ := lattice_trivial hc
  have same : ∀ x y, Adj x y → (x ∈ A ↔ y ∈ A) → σ x = σ y := fun x y a h => by
    have := hσ x trivial y trivial a
    beta_reduce at this
    rw [h0 _ fun h' => by have := (mixed_pair.1 (mem_mxS.1 h').2).2; tauto] at this
    exact (lat_aux2 _ _ this).symm
  have c1 := h1 σ fun x hx y hy a => same x y a (iff_of_true hx hy)
  have c2 := h2 σ fun x hx y hy a => same x y a (iff_of_false hx hy)
  have form : ∀ s ∈ mxS A 2, ∃ x ∈ A, ∃ y, y ∉ A ∧ f s = σ x + σ y := by
    intro s hs
    obtain ⟨hc, hm⟩ := mem_mxS.1 hs
    obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.1 hc
    obtain ⟨a, h | h⟩ := mixed_pair.1 hm
    · exact ⟨x, h.1, y, h.2, (hσ x trivial y trivial a).symm⟩
    · exact ⟨y, h.1, x, h.2, by rw [add_comm]; exact (hσ x trivial y trivial a).symm⟩
  obtain ⟨x, hx, y, hy, e⟩ := form s hs
  obtain ⟨x', hx', y', hy', e'⟩ := form s' hs'
  rw [e, e', c1 x hx x' hx', c2 y hy y' hy']

/-! ### Labels of a simplex -/

theorem param {k : ℕ} {s : Finset Lat} (hs : s.card = k) :
    ∃ f : Fin k → Lat, Function.Injective f ∧ s = Finset.univ.image f := by
  classical
  refine ⟨fun i => (s.equivFinOfCardEq hs).symm i, fun i j h =>
    (s.equivFinOfCardEq hs).symm.injective (Subtype.ext h), ?_⟩
  ext x
  constructor
  · intro hx
    exact Finset.mem_image.2 ⟨s.equivFinOfCardEq hs ⟨x, hx⟩, Finset.mem_univ _, by simp⟩
  · intro hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ((s.equivFinOfCardEq hs).symm i).2

theorem erase_param {k : ℕ} {f : Fin k → Lat} (hf : Function.Injective f) (i : Fin k) :
    (Finset.univ.image f).erase (f i) = (Finset.univ.erase i).image f := by
  rw [Finset.image_erase hf]

theorem mixed_param {k : ℕ} {f : Fin k → Lat} (hq : Clq (Finset.univ.image f))
    (c : Finset (Fin k)) : Mixed A (c.image f) ↔
      (∃ i ∈ c, decide (f i ∈ A) = true) ∧ ∃ i ∈ c, decide (f i ∈ A) = false := by
  rw [mixed_iff (hq.mono (Finset.image_subset_image (Finset.subset_univ c)))]
  simp only [Finset.exists_mem_image, decide_eq_true_eq, decide_eq_false_iff_not]

theorem lab3 : ∀ b : Fin 3 → Bool, ((∃ i ∈ Finset.univ, b i = true) ∧
    ∃ i ∈ Finset.univ, b i = false) →
    (Finset.univ.filter fun i => (∃ k ∈ Finset.univ.erase i, b k = true) ∧
      ∃ k ∈ Finset.univ.erase i, b k = false).card = 2 := by decide +kernel

theorem lab4 : ∀ b : Fin 4 → Bool, ((∃ i ∈ Finset.univ, b i = true) ∧
    ∃ i ∈ Finset.univ, b i = false) →
    ∃ i, (∃ k ∈ Finset.univ.erase i, b k = true) ∧
      ∃ k ∈ Finset.univ.erase i, b k = false := by decide +kernel

/-- A set of vertices with two labels. -/
def twoLab (b : Fin 4 → Bool) (c : Finset (Fin 4)) : Bool :=
  decide ((∃ i ∈ c, b i = true) ∧ ∃ i ∈ c, b i = false)

theorem lab4' : ∀ b Z : Fin 4 → Bool,
    (∀ i j, i ≠ j → twoLab b ((Finset.univ.erase i).erase j) = true → Z i = Z j) →
    ∀ i j, twoLab b (Finset.univ.erase i) = true → twoLab b (Finset.univ.erase j) = true →
      Z i = Z j := by decide +kernel

/-- A mixed triangle has two mixed edges. -/
theorem card_mixed_edges {t : Finset Lat} (ht : t ∈ mxS A 3) :
    ((mxS A 2).filter (· ⊆ t)).card = 2 := by
  classical
  obtain ⟨hc, hm⟩ := mem_mxS.1 ht
  obtain ⟨f, hf, rfl⟩ := param hc
  have h := lab3 _ ((mixed_param hm.1 Finset.univ).1 hm)
  have e : (mxS A 2).filter (· ⊆ Finset.univ.image f) =
      (Finset.univ.filter fun i => (∃ k ∈ Finset.univ.erase i, decide (f k ∈ A) = true) ∧
        ∃ k ∈ Finset.univ.erase i, decide (f k ∈ A) = false).image
        fun i => (Finset.univ.image f).erase (f i) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_image (s := Finset.filter _ _), Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w, hw, rfl⟩ := exists_erase h2 (by rw [hc, (mem_mxS.1 h1).1])
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      refine ⟨i, ?_, rfl⟩
      have := (mem_mxS.1 h1).2
      rw [erase_param hf] at this
      exact (mixed_param hm.1 _).1 this
    · rintro ⟨i, hi, rfl⟩
      refine ⟨mem_mxS.2 ⟨?_, ?_⟩, Finset.erase_subset _ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hc]
      · rw [erase_param hf]; exact (mixed_param hm.1 _).2 hi
  rw [e, Finset.card_image_of_injOn, h]
  intro i _ j _ hij
  exact hf (erase_injOn _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ j))) hij)

/-- The triangles between a mixed edge and a tetrahedron. -/
theorem between {v q : Finset Lat} (hv : v ∈ mxS A 2) (hq : q ∈ mxS A 4) (hvq : v ⊆ q) :
    ∃ a b, a ≠ b ∧ a ∈ q ∧ b ∈ q ∧ v = (q.erase a).erase b ∧ q.erase a ∈ mxS A 3 ∧
      q.erase b ∈ mxS A 3 ∧ ∀ t ∈ mxS A 3, (v ⊆ t ∧ t ⊆ q) ↔ t = q.erase a ∨ t = q.erase b := by
  obtain ⟨c2, m2⟩ := mem_mxS.1 hv
  obtain ⟨c4, m4⟩ := mem_mxS.1 hq
  have hd : (q \ v).card = 2 := by rw [Finset.card_sdiff_of_subset hvq, c4, c2]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hd
  have ha : a ∈ q ∧ a ∉ v := Finset.mem_sdiff.1 (he ▸ by simp)
  have hb : b ∈ q ∧ b ∉ v := Finset.mem_sdiff.1 (he ▸ by simp)
  have hv' : v = (q.erase a).erase b := by
    ext x
    have hx : x ∈ q \ v ↔ x = a ∨ x = b := by rw [he]; simp
    rw [Finset.mem_sdiff] at hx
    simp only [Finset.mem_erase]
    have := @hvq x
    tauto
  have sub : ∀ w, w ∉ v → v ⊆ q.erase w := fun w hw x hx =>
    Finset.mem_erase.2 ⟨fun h => hw (h ▸ hx), hvq hx⟩
  have mx : ∀ w ∈ q, w ∉ v → q.erase w ∈ mxS A 3 := fun w hw hwv =>
    mem_mx_of_subset hv (sub w hwv) (m4.1.mono (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hw, c4])
  refine ⟨a, b, hab, ha.1, hb.1, hv', mx a ha.1 ha.2, mx b hb.1 hb.2, fun t ht => ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨w, hw, rfl⟩ := exists_erase h2 (by rw [c4, (mem_mxS.1 ht).1])
    have : w ∈ q \ v := Finset.mem_sdiff.2 ⟨hw, fun h => Finset.notMem_erase w q (h1 h)⟩
    rw [he] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨sub _ ha.2, Finset.erase_subset _ _⟩
    · exact ⟨sub _ hb.2, Finset.erase_subset _ _⟩

/-- A triangle is contained in exactly two tetrahedra. -/
theorem two_tets {t : Finset Lat} (ht : t ∈ mxS A 3) : ∃ q q', q ≠ q' ∧ q ∈ mxS A 4 ∧ q' ∈ mxS A 4 ∧
    ∀ s ∈ mxS A 4, t ⊆ s ↔ s = q ∨ s = q' := by
  obtain ⟨c3, m3⟩ := mem_mxS.1 ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 c3
  have hx : x ∈ ({x, y, z} : Finset Lat) := by simp
  have hy : y ∈ ({x, y, z} : Finset Lat) := by simp
  have hz : z ∈ ({x, y, z} : Finset Lat) := by simp
  obtain ⟨a, b, hab, h⟩ := exists_two hxy hxz hyz (m3.1 x hx y hy) (m3.1 x hx z hz) (m3.1 y hy z hz)
  have not : ∀ w, w = a ∨ w = b → w ∉ ({x, y, z} : Finset Lat) := fun w hw => by
    have := (h w).2 hw
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have mx : ∀ w, w = a ∨ w = b → insert w ({x, y, z} : Finset Lat) ∈ mxS A 4 := fun w hw => by
    refine mem_mx_of_subset ht (Finset.subset_insert _ _) ?_
      (by rw [Finset.card_insert_of_notMem (not w hw), c3])
    obtain ⟨-, -, -, a1, a2, a3⟩ := (h w).2 hw
    have aw : ∀ v ∈ ({x, y, z} : Finset Lat), Adj w v := fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with e | e | e <;> rw [e] <;> assumption
    intro u hu v hv
    have m1 := m3.1
    rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hv with rfl | hv
    · exact Adj.refl' _
    · exact aw v hv
    · exact (aw u (by assumption)).symm
    · exact m1 u hu v hv
  refine ⟨_, _, fun e => ?_, mx a (Or.inl rfl), mx b (Or.inr rfl), fun s hs => ⟨fun hts => ?_, ?_⟩⟩
  · have : a ∈ insert b ({x, y, z} : Finset Lat) := e ▸ Finset.mem_insert_self _ _
    exact not a (Or.inl rfl) ((Finset.mem_insert.1 this).resolve_left hab)
  · obtain ⟨c4, m4⟩ := mem_mxS.1 hs
    obtain ⟨w, hw, he⟩ := exists_erase hts (by rw [c4, c3])
    have hwt : w ∉ ({x, y, z} : Finset Lat) := he ▸ Finset.notMem_erase w s
    have e : s = insert w ({x, y, z} : Finset Lat) := by rw [he, Finset.insert_erase hw]
    have hw' := (h w).1 ⟨fun e => hwt (e ▸ hx), fun e => hwt (e ▸ hy), fun e => hwt (e ▸ hz),
      m4.1 w hw x (hts hx), m4.1 w hw y (hts hy), m4.1 w hw z (hts hz)⟩
    rcases hw' with rfl | rfl
    · exact Or.inl e
    · exact Or.inr e
  · rintro (rfl | rfl) <;> exact Finset.subset_insert _ _

/-! ### The sphere -/

theorem card_sub (W : Finset (Finset Lat)) (p : Finset Lat → Prop) [DecidablePred p] :
    (Finset.univ.filter fun t : W => p t.1).card = (W.filter p).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort W]

/-- A mixed clique contains a mixed edge. -/
theorem exists_edge {k : ℕ} {q : Finset Lat} (hq : q ∈ mxS A k) : ∃ v ∈ mxS A 2, v ⊆ q := by
  obtain ⟨-, h, ⟨x, hx, hxA⟩, y, hy, hyA⟩ := mem_mxS.1 hq
  refine ⟨{x, y}, mem_mxS.2 ⟨Finset.card_pair fun e => hyA (e ▸ hxA),
    mixed_pair.2 ⟨h x hx y hy, Or.inl ⟨hxA, hyA⟩⟩⟩, fun w hw => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> assumption

/-- The form of `link_const` for the mixed cliques. -/
theorem link_closed {v : Finset Lat} (hv : v ∈ mxS A 2) (P : Finset Lat → Prop)
    (h : ∀ t ∈ mxS A 3, v ⊆ t → ∀ q ∈ mxS A 4, ∀ q' ∈ mxS A 4, t ⊆ q → t ⊆ q' → P q → P q')
    {q q' : Finset Lat} (hq : q ∈ mxS A 4) (hq' : q' ∈ mxS A 4) (hvq : v ⊆ q) (hvq' : v ⊆ q')
    (hP : P q) : P q' := by
  obtain ⟨c2, m2⟩ := mem_mxS.1 hv
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 c2
  obtain ⟨c4, m4⟩ := mem_mxS.1 hq
  obtain ⟨c4', m4'⟩ := mem_mxS.1 hq'
  refine link_const hxy P (fun z a b hzx hzy ca cb da db hPa => ?_) m4.1 c4 m4'.1 c4'
    (hvq (by simp)) (hvq (by simp)) (hvq' (by simp)) (hvq' (by simp)) hP
  have s1 : ∀ a, ({x, y} : Finset Lat) ⊆ {x, y, z, a} := fun a w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  have s2 : ∀ a, ({x, y, z} : Finset Lat) ⊆ {x, y, z, a} := fun a w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  have s3 : ({x, y} : Finset Lat) ⊆ {x, y, z} := fun w hw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  have ht : ({x, y, z} : Finset Lat) ∈ mxS A 3 := mem_mx_of_subset hv s3 (ca.mono (s2 a))
    (Finset.card_eq_three.2 ⟨x, y, z, hxy, hzx.symm, hzy.symm, rfl⟩)
  exact h _ ht s3 _ (mem_mx_of_subset hv (s1 a) ca da) _ (mem_mx_of_subset hv (s1 b) cb db)
    (s2 a) (s2 b) hPa

theorem three_labels : ∀ (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] (u : ZMod 2),
    (if (b ∧ ¬ c) ∨ (c ∧ ¬ b) then u else 0) + ((if (a ∧ ¬ c) ∨ (c ∧ ¬ a) then u else 0) +
      if (a ∧ ¬ b) ∨ (b ∧ ¬ a) then u else 0) = 0 := by
  intro a b c _ _ _ u
  have t := zmod_two_add_self u
  by_cases a <;> by_cases b <;> by_cases c <;> simp_all

/-- **The surface is connected.** -/
theorem tets_connected (h1 : LatConn (A : Set Lat)) (h2 : LatConn (A : Set Lat)ᶜ)
    (P : Finset Lat → Prop)
    (h : ∀ t ∈ mxS A 3, ∀ q ∈ mxS A 4, ∀ q' ∈ mxS A 4, t ⊆ q → t ⊆ q' → P q → P q')
    {q q' : Finset Lat} (hq : q ∈ mxS A 4) (hq' : q' ∈ mxS A 4) (hP : P q) : P q' := by
  classical
  set g : Finset Lat → ZMod 2 := fun v =>
    if v ∈ mxS A 2 then (if ∃ q ∈ mxS A 4, v ⊆ q ∧ P q then 1 else 0) else 0 with hg
  have g1 : ∀ v ∈ mxS A 2, ∀ q ∈ mxS A 4, v ⊆ q → g v = if P q then 1 else 0 := by
    intro v hv q hq hvq
    simp only [hg, if_pos hv]
    congr 1
    refine propext ⟨?_, fun hP => ⟨q, hq, hvq, hP⟩⟩
    rintro ⟨q', hq', hvq', hP'⟩
    exact link_closed hv P (fun t ht _ => h t ht) hq' hq hvq' hvq hP'
  have g2 : ∀ {v v'}, v ∈ mxS A 2 → v' ∈ mxS A 2 → g v = g v' := by
    refine mixed_const h1 h2 (fun s hs => by simp only [hg, if_neg hs])
      fun x y z hxy hxz hyz hcl => ?_
    by_cases ht : ({x, y, z} : Finset Lat) ∈ mxS A 3
    · obtain ⟨q, _, -, hq, -, hh⟩ := two_tets ht
      have htq : ({x, y, z} : Finset Lat) ⊆ q := (hh q hq).2 (Or.inl rfl)
      have val : ∀ a b : Lat, a ≠ b → a ∈ ({x, y, z} : Finset Lat) →
          b ∈ ({x, y, z} : Finset Lat) → g {a, b} =
            if (a ∈ A ∧ ¬ b ∈ A) ∨ (b ∈ A ∧ ¬ a ∈ A) then (if P q then 1 else 0) else 0 := by
        intro a b hab ha hb
        have iff : ({a, b} : Finset Lat) ∈ mxS A 2 ↔ (a ∈ A ∧ ¬ b ∈ A) ∨ (b ∈ A ∧ ¬ a ∈ A) := by
          rw [mem_mxS, mixed_pair]
          exact ⟨fun h => h.2.2, fun h => ⟨Finset.card_pair hab, hcl a ha b hb, h⟩⟩
        by_cases hm : ({a, b} : Finset Lat) ∈ mxS A 2
        · rw [if_pos (iff.1 hm)]
          refine g1 _ hm q hq fun w hw => htq ?_
          rcases Finset.mem_insert.1 hw with e | e
          · rw [e]; exact ha
          · rw [Finset.mem_singleton.1 e]; exact hb
        · rw [if_neg fun h => hm (iff.2 h)]
          simp only [hg]
          rw [if_neg hm]
      rw [val y z hyz (by simp) (by simp), val x z hxz (by simp) (by simp),
        val x y hxy (by simp) (by simp)]
      exact three_labels (x ∈ A) (y ∈ A) (z ∈ A) _
    · have z0 : ∀ v ⊆ ({x, y, z} : Finset Lat), g v = 0 := fun v hv => by
        simp only [hg]
        rw [if_neg fun hm => ht (mem_mx_of_subset hm hv hcl
          (Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩))]
      rw [z0 {y, z} (Finset.subset_insert _ _), z0 {x, z} (fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto),
        z0 {x, y} (fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)]
      rfl
  obtain ⟨v, hv, hvq⟩ := exists_edge hq
  obtain ⟨v', hv', hvq'⟩ := exists_edge hq'
  have e := g2 hv hv'
  rw [g1 v hv q hq hvq, g1 v' hv' q' hq' hvq', if_pos hP] at e
  by_contra hcon
  rw [if_neg hcon] at e
  exact one_ne_zero e

/-- The boundary of a mixed tetrahedron is a single polygon. -/
theorem tet_polygon {q : Finset Lat} (hq : q ∈ mxS A 4) (Z : Finset Lat → Prop)
    (h : ∀ v ∈ mxS A 2, ∀ t ∈ mxS A 3, ∀ t' ∈ mxS A 3, t ≠ t' → v ⊆ t → v ⊆ t' → t ⊆ q → t' ⊆ q →
      (Z t ↔ Z t')) {t t' : Finset Lat} (ht : t ∈ mxS A 3) (ht' : t' ∈ mxS A 3) (htq : t ⊆ q)
    (htq' : t' ⊆ q) : Z t ↔ Z t' := by
  classical
  obtain ⟨c4, m4⟩ := mem_mxS.1 hq
  obtain ⟨f, hf, rfl⟩ := param c4
  have lab : ∀ c : Finset (Fin 4), twoLab (fun i => decide (f i ∈ A)) c = true ↔
      Mixed A (c.image f) := fun c => by
    rw [mixed_param m4.1 c, twoLab, decide_eq_true_iff]
  have fm : ∀ i, f i ∈ Finset.univ.image f := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have key := lab4' (fun i => decide (f i ∈ A))
    (fun i => decide (Z ((Finset.univ.image f).erase (f i)))) fun i j hij hm => by
      rw [lab] at hm
      have hv : ((Finset.univ.erase i).erase j).image f ∈ mxS A 2 := mem_mxS.2 ⟨by
        rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem
          (Finset.mem_univ _)]; simp, hm⟩
      have s1 : ((Finset.univ.erase i).erase j).image f ⊆ (Finset.univ.erase i).image f :=
        Finset.image_subset_image (Finset.erase_subset _ _)
      have s2 : ((Finset.univ.erase i).erase j).image f ⊆ (Finset.univ.erase j).image f :=
        Finset.image_subset_image (Finset.erase_subset_erase _ (Finset.erase_subset _ _))
      have c3 : ∀ i : Fin 4, ((Finset.univ.erase i).image f).card = 3 := fun i => by
        rw [Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
      have s3 : ∀ i, (Finset.univ.erase i).image f ⊆ Finset.univ.image f := fun i =>
        Finset.image_subset_image (Finset.erase_subset _ _)
      rw [decide_eq_decide, erase_param hf, erase_param hf]
      refine h _ hv _ (mem_mx_of_subset hv s1 (m4.1.mono (s3 i)) (c3 i)) _
        (mem_mx_of_subset hv s2 (m4.1.mono (s3 j)) (c3 j)) (fun e => hij ?_) s1 s2 (s3 i) (s3 j)
      rw [← erase_param hf, ← erase_param hf] at e
      exact hf (erase_injOn _ (Finset.mem_coe.2 (fm i)) (Finset.mem_coe.2 (fm j)) e)
  have face : ∀ t ∈ mxS A 3, t ⊆ Finset.univ.image f → ∃ i, t = (Finset.univ.image f).erase (f i) ∧
      twoLab (fun i => decide (f i ∈ A)) (Finset.univ.erase i) = true := by
    intro t ht htq
    obtain ⟨w, hw, rfl⟩ := exists_erase htq (by rw [c4, (mem_mxS.1 ht).1])
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    refine ⟨i, rfl, ?_⟩
    rw [lab, ← erase_param hf]
    exact (mem_mxS.1 ht).2
  obtain ⟨i, rfl, hi⟩ := face t ht htq
  obtain ⟨j, rfl, hj⟩ := face t' ht' htq'
  exact decide_eq_decide.1 (key i j hi hj)

/-- **Every cycle bounds.** -/
theorem cycle_bounds (hne : A.Nonempty) (h1 : LatConn (A : Set Lat)) (h2 : LatConn (A : Set Lat)ᶜ)
    (hA : ∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) (z : mxS A 3 → ZMod 2)
    (hz : ∀ v : mxS A 2, ∑ t : mxS A 3, (if v.1 ⊆ t.1 then z t else 0) = 0) :
    ∃ f : mxS A 4 → ZMod 2, ∀ t : mxS A 3, ∀ q q' : mxS A 4, q ≠ q' → t.1 ⊆ q.1 → t.1 ⊆ q'.1 →
      f q + f q' = z t := by
  classical
  have k2 : ∀ s ∈ mxS A 2, s.card = 2 := fun s hs => (mem_mxS.1 hs).1
  have k3 : ∀ s ∈ mxS A 3, s.card = 3 := fun s hs => (mem_mxS.1 hs).1
  have k4 : ∀ s ∈ mxS A 4, s.card = 4 := fun s hs => (mem_mxS.1 hs).1
  -- the sum over the two tetrahedra of a triangle
  have two : ∀ (f : mxS A 4 → ZMod 2) (t : mxS A 3) (q q' : mxS A 4), q ≠ q' → t.1 ⊆ q.1 →
      t.1 ⊆ q'.1 → (inc (mxS A 4) (mxS A 3)).transpose.mulVec f t = f q + f q' := by
    intro f t q q' hqq hq hq'
    obtain ⟨a, b, -, -, -, hab⟩ := two_tets t.2
    have e : (mxS A 4).filter (t.1 ⊆ ·) = {q.1, q'.1} := by
      have a1 := (hab q.1 q.2).1 hq
      have a2 := (hab q'.1 q'.2).1 hq'
      have a3 : q.1 ≠ q'.1 := fun h => hqq (Subtype.ext h)
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨b1, b2⟩
        have b3 := (hab s b1).1 b2
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases b3 with b3 | b3 <;>
          first
          | exact absurd (a1.trans a2.symm) a3
          | exact Or.inl (b3.trans a1.symm)
          | exact Or.inr (b3.trans a2.symm)
      · rintro (rfl | rfl)
        exacts [⟨q.2, hq⟩, ⟨q'.2, hq'⟩]
    rw [inc_transpose, e, Finset.sum_pair fun h => hqq (Subtype.ext h), ext0_mem, ext0_mem]
  have zo : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  suffices hs : ∃ f, (inc (mxS A 4) (mxS A 3)).transpose.mulVec f = z by
    obtain ⟨f, hf⟩ := hs
    exact ⟨f, fun t q q' h a b => by rw [← two f t q q' h a b, hf]⟩
  refine surface_exact (inc (mxS A 3) (mxS A 2)).transpose
    (inc (mxS A 4) (mxS A 3)).transpose ?_ ?_ ?_ ?_ ?_
  · have h0 : inc (mxS A 4) (mxS A 3) * inc (mxS A 3) (mxS A 2) = 0 :=
      inc_mul (fun q hq t ht => by rw [k4 q hq, k3 t ht])
        (fun q hq e he t het htq hc => mem_mx_of_subset he het ((mem_mxS.1 hq).2.1.mono htq)
          (by rw [hc, k2 e he])) fun q hq t ht => by rw [k4 q hq, k2 t ht]
    rw [← Matrix.transpose_mul, h0, Matrix.transpose_zero]
  · -- the surface is connected
    intro f hf
    have hcl : ∀ u : ZMod 2, ∀ t ∈ mxS A 3, ∀ q ∈ mxS A 4, ∀ q' ∈ mxS A 4, t ⊆ q → t ⊆ q' →
        ext0 f q = u → ext0 f q' = u := by
      intro u t ht q hq q' hq' h3 h4 h5
      by_cases e : q = q'
      · rw [← e]; exact h5
      · have h6 := two f ⟨t, ht⟩ ⟨q, hq⟩ ⟨q', hq'⟩ (fun h => e (congrArg Subtype.val h)) h3 h4
        rw [hf, Pi.zero_apply] at h6
        rw [← h5, ext0_mem f ⟨q, hq⟩, ext0_mem f ⟨q', hq'⟩]
        exact lat_aux2 _ _ h6.symm
    by_cases hq : ∃ q, f q = 1
    · obtain ⟨q, hq⟩ := hq
      refine Or.inr (funext fun q' => ?_)
      have := tets_connected h1 h2 (fun q => ext0 f q = 1) (hcl 1) q.2 q'.2 (by rw [ext0_mem, hq])
      rwa [ext0_mem] at this
    · exact Or.inl (funext fun q => (zo _).resolve_right fun h => hq ⟨q, h⟩)
  · -- the edges are connected
    intro g hg
    rw [Matrix.transpose_transpose] at hg
    have hc : ∀ {v v'}, v ∈ mxS A 2 → v' ∈ mxS A 2 → ext0 g v = ext0 g v' := by
      refine mixed_const h1 h2 (fun s hs => ext0_not g hs) fun x y z hxy hxz hyz hcl => ?_
      by_cases ht : ({x, y, z} : Finset Lat) ∈ mxS A 3
      · have := congrFun hg ⟨_, ht⟩
        rw [inc_mulVec g _ fun s hs => by rw [k3 _ ht, k2 s hs]] at this
        rw [← erase_triple hxy hxz hyz]; exact this
      · have z0 : ∀ v ⊆ ({x, y, z} : Finset Lat), ext0 g v = 0 := fun v hv =>
          ext0_not g fun hm => ht (mem_mx_of_subset hm hv hcl
            (Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩))
        rw [z0 {y, z} (Finset.subset_insert _ _), z0 {x, z} (fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto),
          z0 {x, y} (fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto)]
        rfl
    by_cases hq : ∃ v, g v = 1
    · obtain ⟨v, hv⟩ := hq
      refine Or.inr (funext fun v' => ?_)
      have := hc v'.2 v.2
      rwa [ext0_mem, ext0_mem, hv] at this
    · exact Or.inl (funext fun q => (zo _).resolve_right fun h => hq ⟨q, h⟩)
  · -- the Euler characteristic
    simp only [Fintype.card_coe]
    have e1 := card_level (A := A)
    have e2 := solid_level hne hA
    omega
  · funext v
    rw [Pi.zero_apply, ← hz v]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [inc, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]

/-- **The mixed cliques form a sphere.** -/
noncomputable def kuhnSphere (hne : A.Nonempty) (h1 : LatConn (A : Set Lat))
    (h2 : LatConn (A : Set Lat)ᶜ)
    (hA : ∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) :
    PolySphere (mxS A 4) (mxS A 3) (mxS A 2) where
  edges q := Finset.univ.filter fun t => t.1 ⊆ q.1
  ends t := Finset.univ.filter fun v => v.1 ⊆ t.1
  ends_card t := by rw [card_sub (mxS A 2) (· ⊆ t.1), card_mixed_edges t.2]
  two_faces t := by
    obtain ⟨q, q', hne, hq, hq', h⟩ := two_tets t.2
    refine ⟨⟨q, hq⟩, ⟨q', hq'⟩, fun e => hne (congrArg Subtype.val e), fun s => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
    exact h s.1 s.2
  two_edges q v := by
    rintro ⟨t, ht, hv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht hv
    obtain ⟨a, b, hab, ha, hb, -, m1, m2, h⟩ := between v.2 q.2 (hv.trans ht)
    refine Finset.card_eq_two.2 ⟨⟨_, m1⟩, ⟨_, m2⟩, fun e => hab ?_, ?_⟩
    · exact erase_injOn q.1 (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (congrArg Subtype.val e)
    · ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
      rw [and_comm]; exact h t.1 t.2
  edges_nonempty q := by
    obtain ⟨v, hv, hvq⟩ := exists_edge q.2
    obtain ⟨a, b, -, -, -, -, m1, -, -⟩ := between hv q.2 hvq
    exact ⟨⟨_, m1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.erase_subset _ _⟩⟩
  polygon q z hz hev := by
    have sub : ∀ t ∈ z, t.1 ⊆ q.1 := fun t ht => (Finset.mem_filter.1 (hz ht)).2
    have key : ∀ t ∈ mxS A 3, ∀ t' ∈ mxS A 3, t ⊆ q.1 → t' ⊆ q.1 →
        ((∃ h : t ∈ mxS A 3, (⟨t, h⟩ : mxS A 3) ∈ z) ↔
          ∃ h : t' ∈ mxS A 3, (⟨t', h⟩ : mxS A 3) ∈ z) := by
      refine fun t ht t' ht' => tet_polygon q.2 (fun t => ∃ h, (⟨t, h⟩ : mxS A 3) ∈ z)
        (fun v hv t ht t' ht' hne h3 h4 h5 h6 => ?_) ht ht'
      have odd : ∀ t ∈ mxS A 3, ∀ t' ∈ mxS A 3, t ≠ t' → v ⊆ t → v ⊆ t' → t ⊆ q.1 → t' ⊆ q.1 →
          (∃ h, (⟨t, h⟩ : mxS A 3) ∈ z) → ∃ h, (⟨t', h⟩ : mxS A 3) ∈ z := by
        rintro t ht t' ht' hne h3 h4 h5 h6 ⟨ht, hm⟩
        by_contra hcon
        have hcon' : (⟨t', ht'⟩ : mxS A 3) ∉ z := fun h => hcon ⟨ht', h⟩
        obtain ⟨a, b, -, -, -, -, -, -, hab⟩ := between hv q.2 (h3.trans h5)
        have e : (z.filter fun e => (⟨v, hv⟩ : mxS A 2) ∈
            Finset.univ.filter fun v : mxS A 2 => v.1 ⊆ e.1) = {⟨t, ht⟩} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨a1, a2⟩
            have b1 := (hab s.1 s.2).1 ⟨a2, sub s a1⟩
            have b2 := (hab t ht).1 ⟨h3, h5⟩
            have b3 := (hab t' ht').1 ⟨h4, h6⟩
            have b4 : s.1 ≠ t' := fun h => hcon' (by
              have : s = ⟨t', ht'⟩ := Subtype.ext h
              rwa [← this])
            refine Subtype.ext ?_
            rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;> rcases b3 with b3 | b3 <;>
              first
              | exact b1.trans b2.symm
              | exact absurd (b1.trans b3.symm) b4
              | exact absurd (b2.trans b3.symm) hne
          · rintro rfl; exact ⟨hm, h3⟩
        have := hev ⟨v, hv⟩
        rw [e, Finset.card_singleton] at this
        exact absurd this (by decide)
      exact ⟨odd t ht t' ht' hne h3 h4 h5 h6, odd t' ht' t ht hne.symm h4 h3 h6 h5⟩
    rcases z.eq_empty_or_nonempty with h | ⟨t, ht⟩
    · exact Or.inl h
    · refine Or.inr (Finset.Subset.antisymm hz fun t' ht' => ?_)
      obtain ⟨_, hh⟩ := (key t.1 t.2 t'.1 t'.2 (sub t ht) (Finset.mem_filter.1 ht').2).1 ⟨t.2, ht⟩
      exact hh
  connected 𝒜 h := by
    rcases 𝒜.eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · exact Or.inl h0
    · refine Or.inr (Finset.eq_univ_of_forall fun q' => ?_)
      obtain ⟨_, hh⟩ := tets_connected h1 h2 (fun q => ∃ h, (⟨q, h⟩ : mxS A 4) ∈ 𝒜)
        (fun t ht q hq q' hq' h3 h4 ⟨_, h5⟩ => ⟨hq', h ⟨t, ht⟩ _ h5 _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)⟩) q.2 q'.2 ⟨q.2, hq⟩
      exact hh
  link v 𝒜 h0 h := by
    rcases 𝒜.eq_empty_or_nonempty with h' | ⟨q, hq⟩
    · exact Or.inl h'
    · refine Or.inr fun q' hq' => ?_
      have sub : ∀ q : mxS A 4, (∃ e ∈ Finset.univ.filter fun t : mxS A 3 => t.1 ⊆ q.1,
          v ∈ Finset.univ.filter fun v : mxS A 2 => v.1 ⊆ e.1) → v.1 ⊆ q.1 := by
        rintro q ⟨e, he, hv⟩
        exact (Finset.mem_filter.1 hv).2.trans (Finset.mem_filter.1 he).2
      obtain ⟨_, hh⟩ := link_closed v.2 (fun q => ∃ h, (⟨q, h⟩ : mxS A 4) ∈ 𝒜)
        (fun t ht hvt q hq q' hq' h3 h4 ⟨_, h5⟩ => ⟨hq', h ⟨t, ht⟩
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvt⟩) _ h5 _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩)⟩) q.2 q'.2 (sub q (h0 q hq)) (sub q' hq')
        ⟨q.2, hq⟩
      exact hh
  bounds z hz := by
    classical
    obtain ⟨f, hf⟩ := cycle_bounds hne h1 h2 hA (fun t => if t ∈ z then 1 else 0) fun v => by
      have e : ∑ t : mxS A 3, (if v.1 ⊆ t.1 then (if t ∈ z then (1 : ZMod 2) else 0) else 0) =
          ((z.filter fun e => v ∈ Finset.univ.filter fun v : mxS A 2 => v.1 ⊆ e.1).card :
            ZMod 2) := by
        rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (· ∈ z), Finset.sum_eq_zero (s := Finset.filter (fun t => t ∉ z) _) fun t ht => by
            rw [if_neg (Finset.mem_filter.1 ht).2, ite_self], add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
        refine Finset.sum_congr rfl fun t ht => ?_
        simp [ht]
      rw [e]
      exact (ZMod.natCast_eq_zero_iff_even).2 (hz v)
    refine ⟨Finset.univ.filter fun q => f q = 1, fun t => ?_⟩
    obtain ⟨q, q', hqq, hq, hq', h⟩ := two_tets t.2
    have a1 := (h q hq).2 (Or.inl rfl)
    have a2 := (h q' hq').2 (Or.inr rfl)
    have fin : ∀ u u' : ZMod 2, u + u' = 1 → (u = 1 ∧ u' ≠ 1) ∨ (u' = 1 ∧ u ≠ 1) := by decide
    have fin' : ∀ u u' : ZMod 2, u = 1 → u' ≠ 1 → u + u' = 1 := by decide
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ht
      have h3 := hf t ⟨q, hq⟩ ⟨q', hq'⟩ (fun e => hqq (congrArg Subtype.val e)) a1 a2
      rw [if_pos ht] at h3
      rcases fin _ _ h3 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact ⟨_, b1, _, b2, a1, a2⟩
      · exact ⟨_, b1, _, b2, a2, a1⟩
    · rintro ⟨φ, h3, ψ, h4, h5, h6⟩
      have h7 := hf t φ ψ (fun e => h4 (e ▸ h3)) h5 h6
      rw [fin' _ _ h3 h4] at h7
      by_contra h8
      rw [if_neg h8] at h7
      exact one_ne_zero h7

end DetCofPos
