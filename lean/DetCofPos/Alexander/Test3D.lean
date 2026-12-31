import DetCofPos.Alexander.Kuhn
import DetCofPos.Alexander.Band

/-!
# Test of Proposition 2.6 and Lemma 2.8 of [Alex] in dimension three

Let `P` be the triangle of vertices `(0,0)`, `(1,0)`, `(1,1)`. The prisms `P × [0,1]` and
`P × [1,2]` are regions of the Kuhn triangulation. Their common basis `P × {1}` and the rest of the
two boundaries are three discs that satisfy the hypotheses of `theta_fill`. Both prisms are `Filled`
by `cyl_fill`, and `theta_fill` gives the union (`theta_test`). With another order of the three
discs, `theta_fill` removes the upper prism from the union (`theta_test_remove`). No hypothesis is
left in these two theorems.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-! ### The control of a finite complex -/

/-! ### The parts of the prisms -/

/-- The three sides of the triangle; `none` is the whole triangle. -/
def Side (o : Option (Fin 3)) (x : Sp 3) : Prop :=
  match o with
  | none => True
  | some 0 => x 1 = 0
  | some 1 => x 1 = x 0
  | some 2 => x 0 = 1

/-- The part of `P × [a, b]` over a side. -/
def part (o : Option (Fin 3)) (a b : ℕ) : Set (Sp 3) :=
  {x | (0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧ ((a : ℝ) ≤ x 2 ∧ x 2 ≤ b) ∧ Side o x}

theorem convex_part (o : Option (Fin 3)) (a b : ℕ) : Convex ℝ (part o a b) := by
  rintro x ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩ y ⟨⟨k1, k2, k3⟩, ⟨k4, k5⟩, k6⟩ s t hs ht hst
  have e : t = 1 - s := by linarith
  subst e
  have f : ∀ i, (s • x + (1 - s) • y) i = s * x i + (1 - s) * y i := fun i => rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  any_goals simp only [f]; nlinarith
  rcases o with _ | o
  · trivial
  · fin_cases o
    · change x 1 = 0 at h6; change y 1 = 0 at k6
      change s * x 1 + (1 - s) * y 1 = 0
      rw [h6, k6]; ring
    · change x 1 = x 0 at h6; change y 1 = y 0 at k6
      change s * x 1 + (1 - s) * y 1 = s * x 0 + (1 - s) * y 0
      rw [h6, k6]
    · change x 0 = 1 at h6; change y 0 = 1 at k6
      change s * x 0 + (1 - s) * y 0 = 1
      rw [h6, k6]; ring

/-- The points `⌈x - θ⌉` stay in the part. -/
theorem ceil_part {o : Option (Fin 3)} {a b : ℕ} {x v : Sp 3} (hx : x ∈ part o a b) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ < 1) (hv : IsLat v) (hc : IsCeil x θ v) : v ∈ part o a b := by
  obtain ⟨z, hz, -⟩ := hv
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := hx
  have c0 := hc 0; have c1 := hc 1; have c2 := hc 2
  rw [hz] at c0 c1 c2
  have lt : ∀ m n : ℤ, (m : ℝ) < n + 1 → m ≤ n := fun m n h => by
    have : m < n + 1 := by exact_mod_cast h
    omega
  have b1 : 0 ≤ z 1 := lt _ _ (by push_cast; linarith)
  have b2 : z 1 ≤ z 0 := lt _ _ (by linarith)
  have b3 : z 0 ≤ 1 := lt _ _ (by push_cast; linarith)
  have b4 : (a : ℤ) ≤ z 2 := lt _ _ (by push_cast; linarith)
  have b5 : z 2 ≤ b := lt _ _ (by push_cast; linarith)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  any_goals simp only [hz]; exact_mod_cast ‹_›
  rcases o with _ | o
  · trivial
  · fin_cases o
    · change x 1 = 0 at a6
      have : z 1 ≤ 0 := lt _ _ (by push_cast; linarith)
      change v 1 = 0
      rw [hz]; exact_mod_cast le_antisymm this b1
    · change x 1 = x 0 at a6
      have : z 0 ≤ z 1 := lt _ _ (by linarith)
      change v 1 = v 0
      rw [hz, hz]; exact_mod_cast le_antisymm b2 this
    · change x 0 = 1 at a6
      have : 1 ≤ z 0 := lt _ _ (by push_cast; linarith)
      change v 0 = 1
      rw [hz]; exact_mod_cast le_antisymm b3 this

/-- A list of parts. -/
abbrev Parts := List (Option (Fin 3) × ℕ × ℕ)

/-- The simplices contained in one of the parts. -/
def cx (l : Parts) : SimplicialComplex ℝ (Sp 3) where
  faces := {s | s ∈ kuhn.faces ∧ ∃ p ∈ l, (s : Set (Sp 3)) ⊆ part p.1 p.2.1 p.2.2}
  isRelLowerSet_faces := fun _ ⟨h, p, hp, h1⟩ => ⟨kuhn.nonempty_of_mem_faces h, fun _ hts ht =>
    ⟨kuhn.down_closed h hts ht, p, hp, (Finset.coe_subset.2 hts).trans h1⟩⟩
  indep := fun h => kuhn.indep h.1
  inter_subset_convexHull := fun h h' => kuhn.inter_subset_convexHull h.1 h'.1

theorem cx_sub (l : Parts) : (cx l).faces ⊆ kuhn.faces := fun _ h => h.1

theorem part_int {o : Option (Fin 3)} {a b : ℕ} (hb : b ≤ 2) {x : Sp 3} (hx : x ∈ part o a b)
    (i : Fin 3) : -1 < x i ∧ x i < 3 := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, -⟩ := hx
  have h1 : (b : ℝ) ≤ 2 := by exact_mod_cast hb
  have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  fin_cases i
  · change -1 < x 0 ∧ x 0 < 3; constructor <;> linarith
  · change -1 < x 1 ∧ x 1 < 3; constructor <;> linarith
  · change -1 < x 2 ∧ x 2 < 3; constructor <;> linarith

theorem cx_space {l : Parts} (hl : ∀ p ∈ l, p.2.2 ≤ 2) :
    (cx l).space = {x | ∃ p ∈ l, x ∈ part p.1 p.2.1 p.2.2} := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨-, p, hp, h⟩, hx⟩
    exact ⟨p, hp, convexHull_min h (convex_part _ _ _) hx⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨s, hs, hw, hpos⟩ := exists_carrier
      (mem_kuhn_space fun i => ⟨(part_int (hl p hp) hx i).1, (part_int (hl p hp) hx i).2.le⟩)
    refine ⟨s, ⟨hs, p, hp, fun v hv => ?_⟩, hw.mem⟩
    obtain ⟨θ, h0, h1, h2⟩ := vertex_eq hs.2.2 hw hv ((hpos v).2 hv)
    exact ceil_part hx h0 h1 (hs.2.1 v hv) h2

theorem cx_int {l : Parts} (hl : ∀ p ∈ l, p.2.2 ≤ 2) : (cx l).space ⊆ interior kuhn.space := by
  have ho : IsOpen {x : Sp 3 | ∀ i, -1 < x i ∧ x i < 3} := by
    have : {x : Sp 3 | ∀ i, -1 < x i ∧ x i < 3} = Set.pi univ fun _ => Ioo (-1) 3 := by
      ext x; simp
    rw [this]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have h1 : {x : Sp 3 | ∀ i, -1 < x i ∧ x i < 3} ⊆ interior kuhn.space :=
    interior_maximal (fun x hx => mem_kuhn_space fun i => ⟨(hx i).1, (hx i).2.le⟩) ho
  rw [cx_space hl]
  rintro x ⟨p, hp, hx⟩
  exact h1 (part_int (hl p hp) hx)

/-! ### Reduction to a finite computation -/

/-- The labels of the vertices: a vertex of the triangle and a height. -/
abbrev Lab := Fin 3 × Fin 3

/-- The vertex of a label. -/
noncomputable def vt (p : Lab) : Sp 3 :=
  ![if 1 ≤ p.1 then 1 else 0, if 2 ≤ p.1 then 1 else 0, ((p.2 : ℕ) : ℝ)]

/-- `Adj` on the labels. -/
def adj (p q : Lab) : Bool := p.1 ≤ q.1 && p.2 ≤ q.2 && (q.2 : ℕ) ≤ (p.2 : ℕ) + 1

/-- `part` on the labels. -/
def inPart (a : Option (Fin 3) × ℕ × ℕ) (p : Lab) : Bool :=
  a.2.1 ≤ (p.2 : ℕ) && (p.2 : ℕ) ≤ a.2.2 &&
    match a.1 with
    | none => true
    | some 0 => p.1 ≤ 1
    | some 1 => p.1 ≠ 1
    | some 2 => 1 ≤ p.1

/-- The faces of `cx l` on the labels. -/
def face (l : Parts) (t : Finset Lab) : Prop :=
  t.Nonempty ∧ (∀ p ∈ t, ∀ q ∈ t, (adj p q || adj q p) = true) ∧
    ∃ a ∈ l, ∀ p ∈ t, inPart a p = true

instance (l : Parts) (t : Finset Lab) : Decidable (face l t) := by unfold face; infer_instance

theorem adj_iff (p q : Lab) : Adj (vt p) (vt q) ↔ adj p q = true := by
  have h : Adj (vt p) (vt q) ↔ (vt p 0 ≤ vt q 0 ∧ vt q 0 ≤ vt p 0 + 1) ∧
      (vt p 1 ≤ vt q 1 ∧ vt q 1 ≤ vt p 1 + 1) ∧ (vt p 2 ≤ vt q 2 ∧ vt q 2 ≤ vt p 2 + 1) := by
    unfold Adj; rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]; simp
  rw [h]
  obtain ⟨j, k⟩ := p
  obtain ⟨j', k'⟩ := q
  have e : vt (j, k) 2 ≤ vt (j', k') 2 ∧ vt (j', k') 2 ≤ vt (j, k) 2 + 1 ↔
      (k : ℕ) ≤ (k' : ℕ) ∧ (k' : ℕ) ≤ (k : ℕ) + 1 := by
    change ((k : ℕ) : ℝ) ≤ ((k' : ℕ) : ℝ) ∧ ((k' : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) + 1 ↔ _
    norm_cast
  rw [e]
  simp only [adj, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, and_assoc]
  fin_cases j <;> fin_cases j' <;> simp [vt]

theorem part_iff (a : Option (Fin 3) × ℕ × ℕ) (p : Lab) :
    vt p ∈ part a.1 a.2.1 a.2.2 ↔ inPart a p = true := by
  obtain ⟨o, a, b⟩ := a
  obtain ⟨j, k⟩ := p
  have e : (a : ℝ) ≤ vt (j, k) 2 ∧ vt (j, k) 2 ≤ b ↔ a ≤ (k : ℕ) ∧ (k : ℕ) ≤ b := by
    change (a : ℝ) ≤ ((k : ℕ) : ℝ) ∧ ((k : ℕ) : ℝ) ≤ b ↔ _
    norm_cast
  have e1 : 0 ≤ vt (j, k) 1 ∧ vt (j, k) 1 ≤ vt (j, k) 0 ∧ vt (j, k) 0 ≤ 1 := by
    fin_cases j <;> simp [vt]
  have e2 : vt (j, k) ∈ part o a b ↔ (a ≤ (k : ℕ) ∧ (k : ℕ) ≤ b) ∧ Side o (vt (j, k)) := by
    rw [← e]; exact ⟨fun h => h.2, fun h => ⟨e1, h⟩⟩
  rw [e2]
  simp only [inPart, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  rcases o with _ | o
  · simp [Side]
  · fin_cases o <;> fin_cases j <;> simp [Side, vt]

theorem vt_inj : Function.Injective vt := by
  rintro ⟨j, k⟩ ⟨j', k'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 : ((k : ℕ) : ℝ) = ((k' : ℕ) : ℝ) := congrFun h 2
  have h2 : k = k' := Fin.ext (by exact_mod_cast h2)
  refine Prod.ext ?_ h2
  revert h0 h1
  fin_cases j <;> fin_cases j' <;> simp [vt]

theorem vt_lat (p : Lab) : IsLat (vt p) := by
  obtain ⟨j, k⟩ := p
  refine ⟨![if 1 ≤ j then 1 else 0, if 2 ≤ j then 1 else 0, ((k : ℕ) : ℤ)], fun i => ?_,
    fun i => ?_⟩
  · fin_cases i <;> simp [vt]
  · have := k.2
    fin_cases i
    · change -1 ≤ (if 1 ≤ j then (1 : ℤ) else 0) ∧ (if 1 ≤ j then (1 : ℤ) else 0) ≤ 3
      split_ifs <;> norm_num
    · change -1 ≤ (if 2 ≤ j then (1 : ℤ) else 0) ∧ (if 2 ≤ j then (1 : ℤ) else 0) ≤ 3
      split_ifs <;> norm_num
    · change -1 ≤ ((k : ℕ) : ℤ) ∧ ((k : ℕ) : ℤ) ≤ 3
      omega

theorem exists_lab {o : Option (Fin 3)} {a b : ℕ} (hb : b ≤ 2) {v : Sp 3} (hv : IsLat v)
    (h : v ∈ part o a b) : ∃ p, vt p = v := by
  obtain ⟨z, hz, -⟩ := hv
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, -⟩ := h
  have h1 : (b : ℝ) ≤ 2 := by exact_mod_cast hb
  have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have a4 : (0 : ℝ) ≤ v 2 := h2.trans a4
  have a5 : v 2 ≤ 2 := a5.trans h1
  rw [hz] at a1 a2 a3 a4 a5
  rw [hz] at a2
  have b1 : 0 ≤ z 1 := by exact_mod_cast a1
  have b2 : z 1 ≤ z 0 := by exact_mod_cast a2
  have b3 : z 0 ≤ 1 := by exact_mod_cast a3
  have b4 : 0 ≤ z 2 := by exact_mod_cast a4
  have b5 : z 2 ≤ 2 := by exact_mod_cast a5
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, ((k : ℕ) : ℤ) = z 2 := ⟨⟨(z 2).toNat, by omega⟩, by simp; omega⟩
  have hk' : ((k : ℕ) : ℝ) = z 2 := by exact_mod_cast hk
  have key : ∀ j : Fin 3, (if 1 ≤ j then (1 : ℝ) else 0) = z 0 →
      (if 2 ≤ j then (1 : ℝ) else 0) = z 1 → ∃ p, vt p = v := fun j h3 h4 =>
    ⟨(j, k), by
      ext i; rw [hz]
      fin_cases i
      exacts [h3, h4, hk']⟩
  rcases (by omega : z 0 = 0 ∧ z 1 = 0 ∨ z 0 = 1 ∧ z 1 = 0 ∨ z 0 = 1 ∧ z 1 = 1) with
    ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact key 0 (by rw [h3]; simp) (by rw [h4]; simp)
  · exact key 1 (by rw [h3]; simp) (by rw [h4]; simp)
  · exact key 2 (by rw [h3]; simp) (by rw [h4]; simp)

/-- The embedding of the labels. -/
noncomputable def vE : Lab ↪ Sp 3 := ⟨vt, vt_inj⟩

theorem face_iff (l : Parts) (t : Finset Lab) : t.map vE ∈ (cx l).faces ↔ face l t := by
  constructor
  · rintro ⟨⟨h1, -, h2⟩, a, ha, h3⟩
    refine ⟨Finset.map_nonempty.1 h1, fun p hp q hq => ?_, a, ha, fun p hp => ?_⟩
    · have := h2 _ (Finset.mem_map_of_mem vE hp) _ (Finset.mem_map_of_mem vE hq)
      rw [Bool.or_eq_true, ← adj_iff, ← adj_iff]; exact this
    · rw [← part_iff]; exact h3 (Finset.mem_coe.2 (Finset.mem_map_of_mem vE hp))
  · rintro ⟨h1, h2, a, ha, h3⟩
    refine ⟨⟨Finset.map_nonempty.2 h1, ?_, ?_⟩, a, ha, ?_⟩
    · intro v hv
      obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hv
      exact vt_lat p
    · intro u hu v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hv
      have := h2 p hp q hq
      rwa [Bool.or_eq_true, ← adj_iff, ← adj_iff] at this
    · intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
      exact (part_iff a p).2 (h3 p hp)

theorem exists_face {l : Parts} (hl : ∀ p ∈ l, p.2.2 ≤ 2) {s : Finset (Sp 3)}
    (hs : s ∈ (cx l).faces) : ∃ t : Finset Lab, t.map vE = s := by
  classical
  obtain ⟨⟨-, h1, -⟩, a, ha, h2⟩ := hs
  refine ⟨Finset.univ.filter fun p => vt p ∈ s, ?_⟩
  ext v
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact (Finset.mem_filter.1 hp).2
  · intro hv
    obtain ⟨p, rfl⟩ := exists_lab (hl a ha) (h1 v hv) (h2 (Finset.mem_coe.2 hv))
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hv⟩, rfl⟩

/-- The simplices with one more vertex. -/
theorem count {l : Parts} (hl : ∀ p ∈ l, p.2.2 ≤ 2) (t : Finset Lab) {m : ℕ} (ht : t.card = m) :
    {u ∈ (cx l).faces | u.card = m + 1 ∧ t.map vE ⊆ u}.ncard =
      (Finset.univ.filter fun p => p ∉ t ∧ face l (insert p t)).card := by
  have e : {u ∈ (cx l).faces | u.card = m + 1 ∧ t.map vE ⊆ u} =
      (fun p => (insert p t).map vE) ''
        ((Finset.univ.filter fun p => p ∉ t ∧ face l (insert p t) : Finset Lab) : Set Lab) := by
    ext u
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨u, rfl⟩ := exists_face hl h1
      rw [Finset.card_map] at h2
      have h3 := Finset.map_subset_map.1 h3
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1
        (show (u \ t).card = 1 by rw [Finset.card_sdiff_of_subset h3]; omega)
      have hu : insert p t = u := by
        rw [Finset.insert_eq, ← hp, Finset.sdiff_union_of_subset h3]
      have hpt : p ∉ t := (Finset.mem_sdiff.1 (hp ▸ Finset.mem_singleton_self p)).2
      refine ⟨p, ?_, by dsimp only; rw [hu]⟩
      rw [Finset.mem_coe, Finset.mem_filter, hu]
      exact ⟨Finset.mem_univ p, hpt, (face_iff l u).1 h1⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      refine ⟨(face_iff l _).2 h2, ?_, Finset.map_subset_map.2 (Finset.subset_insert p t)⟩
      rw [Finset.card_map, Finset.card_insert_of_notMem h1, ht]
  rw [e, InjOn.ncard_image, ncard_coe_finset]
  intro p hp q hq h
  have h := Finset.map_injective _ h
  have hp := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2.1
  have : p ∈ insert q t := h ▸ Finset.mem_insert_self p t
  exact (Finset.mem_insert.1 this).resolve_right hp

/-! ### The complexes -/

/-- The common disc `P × {1}`. -/
def lD : Parts := [(none, 1, 1)]
/-- Its boundary. -/
def lB : Parts := [(some 0, 1, 1), (some 1, 1, 1), (some 2, 1, 1)]
/-- The rest of the boundary of the lower prism. -/
def lD₁ : Parts := [(none, 0, 0), (some 0, 0, 1), (some 1, 0, 1), (some 2, 0, 1)]
/-- The rest of the boundary of the upper prism. -/
def lD₂ : Parts := [(none, 2, 2), (some 0, 1, 2), (some 1, 1, 2), (some 2, 1, 2)]
/-- The lower prism. -/
def lK₁ : Parts := [(none, 0, 1)]
/-- The upper prism. -/
def lK₂ : Parts := [(none, 1, 2)]

theorem cx_le {l l' : Parts} (h : ∀ t : Finset Lab, face l t → face l' t)
    (hl : ∀ p ∈ l, p.2.2 ≤ 2) : (cx l).faces ⊆ (cx l').faces := fun s hs => by
  obtain ⟨t, rfl⟩ := exists_face hl hs
  exact (face_iff _ _).2 (h t ((face_iff _ _).1 hs))

theorem isDiscCx_of {l : Parts} (hl : ∀ p ∈ l, p.2.2 ≤ 2) (hc : Nonempty (SqChart (cx l).space))
    (h1 : ∀ t : Finset Lab, face lB t → face l t)
    (h2 : ∀ p q : Lab, p ≠ q → face l {p, q} → (face lB {p, q} ↔ (Finset.univ.filter fun r =>
      r ∉ ({p, q} : Finset Lab) ∧ face l (insert r {p, q})).card = 1)) :
    IsDiscCx kuhn (cx l) (cx lB) := by
  have hB : ∀ p ∈ lB, p.2.2 ≤ 2 := by decide
  refine ⟨cx_sub l, hc, cx_le h1 hB, ?_, ?_⟩
  · intro e he h
    obtain ⟨t, rfl⟩ := exists_face hl he
    rw [Finset.card_map] at h
    rw [count hl t h, face_iff]
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h
    exact h2 p q hpq ((face_iff _ _).1 he)
  · intro s hs
    obtain ⟨t, rfl⟩ := exists_face hB hs
    have key : ∀ t : Finset Lab, face lB t → ∃ p q : Lab, p ≠ q ∧ face lB {p, q} ∧ t ⊆ {p, q} := by
      decide +kernel
    obtain ⟨p, q, hpq, h3, h4⟩ := key t ((face_iff _ _).1 hs)
    exact ⟨_, (face_iff _ _).2 h3, by rw [Finset.card_map, Finset.card_pair hpq],
      Finset.map_subset_map.2 h4⟩

theorem isRegion_of {l l₁ l₂ : Parts} (hl : ∀ p ∈ l, p.2.2 ≤ 2) (hl₁ : ∀ p ∈ l₁, p.2.2 ≤ 2)
    (hD : ∀ p ∈ l₂, p.2.2 ≤ 2)
    (h1 : ∀ t : Finset Lab, face l t → ∃ u ∈ Finset.univ.powersetCard 4, face l u ∧ t ⊆ u)
    (h2 : ∀ t ∈ (Finset.univ : Finset Lab).powersetCard 3, (face l t ∧
      (Finset.univ.filter fun r => r ∉ t ∧ face l (insert r t)).card = 1) ↔
        face l₁ t ∨ face l₂ t) :
    IsRegion kuhn (cx l) (cx l₁) (cx l₂) := by
  refine ⟨cx_sub l, cx_int hl, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, rfl⟩ := exists_face hl hs
    obtain ⟨u, hu, h3, h4⟩ := h1 t ((face_iff _ _).1 hs)
    exact ⟨_, (face_iff _ _).2 h3, by rw [Finset.card_map, (Finset.mem_powersetCard.1 hu).2],
      Finset.map_subset_map.2 h4⟩
  · intro τ hτ
    have key : ∀ t : Finset Lab, t.map vE = τ →
        (τ ∈ bdryTri (cx l) ↔ τ ∈ (cx l₁).faces ∨ τ ∈ (cx l₂).faces) := by
      rintro t rfl
      rw [Finset.card_map] at hτ
      rw [face_iff, face_iff, ← h2 t (Finset.mem_powersetCard.2 ⟨Finset.subset_univ t, hτ⟩),
        ← count hl t hτ, ← face_iff]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [Finset.card_map, hτ], h.2⟩⟩
    constructor
    · intro h
      obtain ⟨t, ht⟩ := exists_face hl h.1
      exact (key t ht).1 h
    · rintro (h | h)
      · obtain ⟨t, ht⟩ := exists_face hl₁ h
        exact (key t ht).2 (Or.inl h)
      · obtain ⟨t, ht⟩ := exists_face hD h
        exact (key t ht).2 (Or.inr h)

/-! ### The three discs -/

theorem cx_compact {l : Parts} : IsCompact (cx l).space := by
  have e : (cx l).space = ⋃ s ∈ (cx l).faces, convexHull ℝ (s : Set (Sp 3)) := by
    ext x; rw [SimplicialComplex.mem_space_iff]; simp
  rw [e]
  exact (kuhn_finite.subset (cx_sub l)).isCompact_biUnion fun s _ =>
    (Finset.finite_toSet s).isCompact_convexHull ℝ

/-- The triangle `P`, with its centre at the origin. -/
def triQ : Set (ℝ × ℝ) := {z | -(1 / 3) ≤ z.2 ∧ z.2 ≤ z.1 + 1 / 3 ∧ z.1 ≤ 1 / 3}

/-- A set with a continuous injection onto the triangle is a disc. -/
theorem chart_of_triQ {X : Set (Sp 3)} (hX : IsCompact X) {φ : Sp 3 → ℝ × ℝ}
    (hc : ContinuousOn φ X) (hi : InjOn φ X) (hs : φ '' X = triQ) : Nonempty (SqChart X) := by
  have hconv : Convex ℝ triQ := by
    rintro x ⟨h1, h2, h3⟩ y ⟨k1, k2, k3⟩ s t hs ht hst
    have e : t = 1 - s := by linarith
    subst e
    refine ⟨?_, ?_, ?_⟩
    · change _ ≤ s * x.2 + (1 - s) * y.2; nlinarith
    · change s * x.2 + (1 - s) * y.2 ≤ s * x.1 + (1 - s) * y.1 + 1 / 3; nlinarith
    · change s * x.1 + (1 - s) * y.1 ≤ _; nlinarith
  have hcpt : IsCompact triQ := hs ▸ hX.image_of_continuousOn hc
  have hint : (interior triQ).Nonempty := by
    refine ⟨0, mem_interior.2 ⟨{z | -(1 / 3) < z.2 ∧ z.2 < z.1 + 1 / 3 ∧ z.1 < 1 / 3},
      fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩, ?_, by norm_num⟩⟩
    exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd (continuous_fst.add continuous_const)).inter
        (isOpen_lt continuous_fst continuous_const))
  obtain ⟨g, -, hg, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint
    hcpt.isBounded
  rw [hcpt.isClosed.closure_eq] at hg
  exact nonempty_sqChart_of hX (φ := g ∘ φ) (g.continuous.comp_continuousOn hc)
    (g.injective.comp_injOn hi) (by rw [image_comp, hs, hg])

/-- The projection of the box without a lid onto the plane, from a point of its axis. The depth is
`τ (x 2 - 1)`. -/
noncomputable def lid (τ : ℝ) (x : Sp 3) : ℝ × ℝ :=
  ((x 0 - 2 / 3) / (1 + τ * (x 2 - 1)), (x 1 - 1 / 3) / (1 + τ * (x 2 - 1)))

theorem chart_lid {X : Set (Sp 3)} (hX : IsCompact X) (τ : ℝ) (hτ : τ ≠ 0)
    (h : ∀ x, x ∈ X ↔ (0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧
      (0 ≤ τ * (x 2 - 1) ∧ τ * (x 2 - 1) ≤ 1) ∧
        (τ * (x 2 - 1) = 1 ∨ x 1 = 0 ∨ x 1 = x 0 ∨ x 0 = 1)) : Nonempty (SqChart X) := by
  refine chart_of_triQ hX (φ := lid τ) ?_ ?_ ?_
  · have h1 : ∀ x ∈ X, 1 + τ * (x 2 - 1) ≠ 0 := fun x hx => by
      have := ((h x).1 hx).2.1.1; linarith
    exact ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) h1)
      (ContinuousOn.div (by fun_prop) (by fun_prop) h1)
  · -- two points on the same ray
    have key : ∀ x y, x ∈ X → y ∈ X → lid τ x = lid τ y → τ * (y 2 - 1) ≤ τ * (x 2 - 1) := by
      intro x y hx hy e
      obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6⟩ := (h x).1 hx
      obtain ⟨⟨b1, b2, b3⟩, ⟨b4, b5⟩, -⟩ := (h y).1 hy
      have e0 := congrArg Prod.fst e
      have e1 := congrArg Prod.snd e
      simp only [lid] at e0 e1
      set s := τ * (x 2 - 1)
      set s' := τ * (y 2 - 1)
      rw [div_eq_div_iff (by linarith) (by linarith)] at e0 e1
      by_contra hlt
      push Not at hlt
      rcases a6 with a6 | a6 | a6 | a6
      · linarith
      · rw [a6] at e1; nlinarith
      · rw [a6] at e1; nlinarith
      · rw [a6] at e0; nlinarith
    intro x hx y hy e
    have hs := le_antisymm (key y x hy hx e.symm) (key x y hx hy e)
    have h2 : x 2 = y 2 := by linarith [mul_left_cancel₀ hτ hs]
    have hp : 1 + τ * (y 2 - 1) ≠ 0 := by have := ((h y).1 hy).2.1.1; linarith
    have e0 := congrArg Prod.fst e
    have e1 := congrArg Prod.snd e
    simp only [lid, hs] at e0 e1
    rw [div_left_inj' hp] at e0 e1
    have e0 : x 0 = y 0 := by linarith
    have e1 : x 1 = y 1 := by linarith
    ext i; fin_cases i
    exacts [e0, e1, h2]
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, -⟩ := (h x).1 hx
      simp only [lid]
      set s := τ * (x 2 - 1)
      have hp : 0 < 1 + s := by linarith
      refine ⟨?_, ?_, ?_⟩
      · change _ ≤ (x 1 - 1 / 3) / (1 + s); rw [le_div_iff₀ hp]; linarith
      · change (x 1 - 1 / 3) / (1 + s) ≤ (x 0 - 2 / 3) / (1 + s) + 1 / 3
        rw [div_add' _ _ _ hp.ne', div_le_div_iff_of_pos_right hp]; linarith
      · change (x 0 - 2 / 3) / (1 + s) ≤ _; rw [div_le_iff₀ hp]; linarith
    · rintro ⟨h1, h2, h3⟩
      -- the point at depth `r - 1` on the ray of `z`
      have mk : ∀ r : ℝ, 1 ≤ r → r ≤ 2 → -(1 / 3) ≤ r * z.2 → r * z.2 ≤ r * z.1 + 1 / 3 →
          r * z.1 ≤ 1 / 3 → (r = 2 ∨ r * z.2 = -(1 / 3) ∨ r * z.2 = r * z.1 + 1 / 3 ∨
            r * z.1 = 1 / 3) → z ∈ lid τ '' X := by
        intro r r1 r2 c1 c2 c3 c4
        have e2 : τ * (((r - 1) / τ + 1) - 1) = r - 1 := by field_simp; ring
        refine ⟨![r * z.1 + 2 / 3, r * z.2 + 1 / 3, (r - 1) / τ + 1], (h _).2 ?_, ?_⟩
        · change (0 ≤ r * z.2 + 1 / 3 ∧ r * z.2 + 1 / 3 ≤ r * z.1 + 2 / 3 ∧ r * z.1 + 2 / 3 ≤ 1) ∧
            (0 ≤ τ * (((r - 1) / τ + 1) - 1) ∧ τ * (((r - 1) / τ + 1) - 1) ≤ 1) ∧
            (τ * (((r - 1) / τ + 1) - 1) = 1 ∨ r * z.2 + 1 / 3 = 0 ∨
              r * z.2 + 1 / 3 = r * z.1 + 2 / 3 ∨ r * z.1 + 2 / 3 = 1)
          rw [e2]
          refine ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
          rcases c4 with c | c | c | c
          · exact Or.inl (by linarith)
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (Or.inl (by linarith)))
          · exact Or.inr (Or.inr (Or.inr (by linarith)))
        · have hr : r ≠ 0 := by linarith
          have e3 : 1 + (r - 1) = r := by ring
          refine Prod.ext ?_ ?_
          · change (r * z.1 + 2 / 3 - 2 / 3) / (1 + τ * (((r - 1) / τ + 1) - 1)) = z.1
            rw [e2, e3, add_sub_cancel_right, mul_div_cancel_left₀ _ hr]
          · change (r * z.2 + 1 / 3 - 1 / 3) / (1 + τ * (((r - 1) / τ + 1) - 1)) = z.2
            rw [e2, e3, add_sub_cancel_right, mul_div_cancel_left₀ _ hr]
      -- the gauge of the triangle
      set g := max (-(3 * z.2)) (max (3 * (z.2 - z.1)) (3 * z.1)) with hg
      have g1 : -(3 * z.2) ≤ g := le_max_left _ _
      have g2 : 3 * (z.2 - z.1) ≤ g := (le_max_left _ _).trans (le_max_right _ _)
      have g3 : 3 * z.1 ≤ g := (le_max_right _ _).trans (le_max_right _ _)
      have g4 : g ≤ 1 := max_le (by linarith) (max_le (by linarith) (by linarith))
      rcases le_total g (1 / 2) with hg' | hg'
      · exact mk 2 one_le_two le_rfl (by linarith) (by linarith) (by linarith) (Or.inl rfl)
      · have hg0 : 0 < g := by linarith
        have r1 : 1 ≤ g⁻¹ := (one_le_inv₀ hg0).2 g4
        have r2 : g⁻¹ ≤ 2 := by rw [inv_le_comm₀ hg0 two_pos]; linarith
        have hi : g⁻¹ * g = 1 := inv_mul_cancel₀ hg0.ne'
        have hi0 : 0 ≤ g⁻¹ := by positivity
        have m1 := mul_le_mul_of_nonneg_left g1 hi0
        have m2 := mul_le_mul_of_nonneg_left g2 hi0
        have m3 := mul_le_mul_of_nonneg_left g3 hi0
        rw [hi] at m1 m2 m3
        refine mk g⁻¹ r1 r2 (by linarith) (by linarith) (by linarith) (Or.inr ?_)
        rcases max_choice (-(3 * z.2)) (max (3 * (z.2 - z.1)) (3 * z.1)) with c | c
        · refine Or.inl ?_
          have m := congrArg (g⁻¹ * ·) (hg.trans c)
          simp only [hi] at m; linarith
        · rcases max_choice (3 * (z.2 - z.1)) (3 * z.1) with c' | c'
          · refine Or.inr (Or.inl ?_)
            have m := congrArg (g⁻¹ * ·) (hg.trans (c.trans c'))
            simp only [hi] at m; linarith
          · refine Or.inr (Or.inr ?_)
            have m := congrArg (g⁻¹ * ·) (hg.trans (c.trans c'))
            simp only [hi] at m; linarith

theorem disc_D : IsDiscCx kuhn (cx lD) (cx lB) := by
  refine isDiscCx_of (by decide) ?_ (by decide +kernel) (by decide +kernel)
  have hX : ∀ x, x ∈ (cx lD).space ↔ (0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧ x 2 = 1 := by
    intro x
    rw [cx_space (by decide)]
    simp only [lD, List.mem_singleton, exists_eq_left, mem_ofPred_eq, part, Side, Nat.cast_one,
      and_true]
    exact and_congr_right fun _ => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  refine chart_of_triQ cx_compact (φ := fun x => (x 0 - 2 / 3, x 1 - 1 / 3)) (by fun_prop) ?_ ?_
  · intro x hx y hy e
    have e0 : x 0 - 2 / 3 = y 0 - 2 / 3 := congrArg Prod.fst e
    have e1 : x 1 - 1 / 3 = y 1 - 1 / 3 := congrArg Prod.snd e
    have e0 : x 0 = y 0 := by linarith
    have e1 : x 1 = y 1 := by linarith
    have e2 : x 2 = y 2 := ((hX x).1 hx).2.trans ((hX y).1 hy).2.symm
    ext i; fin_cases i
    exacts [e0, e1, e2]
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨⟨a1, a2, a3⟩, -⟩ := (hX x).1 hx
      refine ⟨?_, ?_, ?_⟩
      · change _ ≤ x 1 - 1 / 3; linarith
      · change x 1 - 1 / 3 ≤ x 0 - 2 / 3 + 1 / 3; linarith
      · change x 0 - 2 / 3 ≤ _; linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨![z.1 + 2 / 3, z.2 + 1 / 3, 1], (hX _).2 ⟨?_, rfl⟩, ?_⟩
      · change 0 ≤ z.2 + 1 / 3 ∧ z.2 + 1 / 3 ≤ z.1 + 2 / 3 ∧ z.1 + 2 / 3 ≤ 1
        exact ⟨by linarith, by linarith, by linarith⟩
      · exact Prod.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)

/-- The points of the two boxes without a lid. -/
theorem mem_D₁ (x : Sp 3) : x ∈ (cx lD₁).space ↔ (0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧
    (0 ≤ x 2 ∧ x 2 ≤ 1) ∧ (x 2 = 0 ∨ x 1 = 0 ∨ x 1 = x 0 ∨ x 0 = 1) := by
  rw [cx_space (by decide)]
  simp only [lD₁, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    mem_ofPred_eq, part, Side, Nat.cast_one, Nat.cast_zero, and_true]
  constructor
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    exacts [⟨h, ⟨h1, by linarith⟩, Or.inl (le_antisymm h2 h1)⟩, ⟨h, h1, Or.inr (Or.inl h2)⟩,
      ⟨h, h1, Or.inr (Or.inr (Or.inl h2))⟩, ⟨h, h1, Or.inr (Or.inr (Or.inr h2))⟩]
  · rintro ⟨h, h1, h2 | h2 | h2 | h2⟩
    exacts [Or.inl ⟨h, h2.ge, h2.le⟩, Or.inr (Or.inl ⟨h, h1, h2⟩),
      Or.inr (Or.inr (Or.inl ⟨h, h1, h2⟩)), Or.inr (Or.inr (Or.inr ⟨h, h1, h2⟩))]

theorem mem_D₂ (x : Sp 3) : x ∈ (cx lD₂).space ↔ (0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧
    (1 ≤ x 2 ∧ x 2 ≤ 2) ∧ (x 2 = 2 ∨ x 1 = 0 ∨ x 1 = x 0 ∨ x 0 = 1) := by
  rw [cx_space (by decide)]
  simp only [lD₂, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    mem_ofPred_eq, part, Side, Nat.cast_one, Nat.cast_ofNat, and_true]
  constructor
  · rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩)
    exacts [⟨h, ⟨by linarith, h2⟩, Or.inl (le_antisymm h2 h1)⟩, ⟨h, h1, Or.inr (Or.inl h2)⟩,
      ⟨h, h1, Or.inr (Or.inr (Or.inl h2))⟩, ⟨h, h1, Or.inr (Or.inr (Or.inr h2))⟩]
  · rintro ⟨h, h1, h2 | h2 | h2 | h2⟩
    exacts [Or.inl ⟨h, h2.ge, h2.le⟩, Or.inr (Or.inl ⟨h, h1, h2⟩),
      Or.inr (Or.inr (Or.inl ⟨h, h1, h2⟩)), Or.inr (Or.inr (Or.inr ⟨h, h1, h2⟩))]

theorem disc_D₁ : IsDiscCx kuhn (cx lD₁) (cx lB) := by
  refine isDiscCx_of (by decide) ?_ (by decide +kernel) (by decide +kernel)
  refine chart_lid cx_compact (-1) (by norm_num) fun x => (mem_D₁ x).trans ?_
  refine and_congr_right fun _ => and_congr ?_ (or_congr_left ?_)
  · constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · constructor <;> intro h <;> linarith

theorem disc_D₂ : IsDiscCx kuhn (cx lD₂) (cx lB) := by
  refine isDiscCx_of (by decide) ?_ (by decide +kernel) (by decide +kernel)
  refine chart_lid cx_compact 1 one_ne_zero fun x => (mem_D₂ x).trans ?_
  refine and_congr_right fun _ => and_congr ?_ (or_congr_left ?_)
  · constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · constructor <;> intro h <;> linarith

theorem cx_common {l l' : Parts} (hl : ∀ p ∈ l, p.2.2 ≤ 2)
    (h : ∀ t : Finset Lab, face l t → face l' t → face lB t) :
    ∀ s ∈ (cx l).faces, s ∈ (cx l').faces → s ∈ (cx lB).faces := fun s hs hs' => by
  obtain ⟨t, rfl⟩ := exists_face hl hs
  exact (face_iff _ _).2 (h t ((face_iff _ _).1 hs) ((face_iff _ _).1 hs'))

/-- **The hypotheses of Proposition 2.6 hold for the three discs.** -/
theorem theta_prisms : IsTheta kuhn (cx lD) (cx lD₁) (cx lD₂) (cx lB) :=
  ⟨disc_D, disc_D₁, disc_D₂, cx_common (by decide) (by decide +kernel),
    cx_common (by decide) (by decide +kernel), cx_common (by decide) (by decide +kernel)⟩

theorem region_K₁ : IsRegion kuhn (cx lK₁) (cx lD₁) (cx lD) :=
  isRegion_of (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem region_K₂ : IsRegion kuhn (cx lK₂) (cx lD₂) (cx lD) :=
  isRegion_of (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The union of the two prisms. -/
theorem region_K : IsRegion kuhn (cx [(none, 0, 2)]) (cx lD₁) (cx lD₂) :=
  isRegion_of (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-! ### The prisms are cylinders -/

/-- The triangle `P`. -/
def triP : Set (Sp 2) := {x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1}

/-- The boundary of `P`. -/
def triC : Set (Sp 2) := {x ∈ triP | x 1 = 0 ∨ x 1 = x 0 ∨ x 0 = 1}

theorem mem_emb {S : Set (Dbl (Sp 2))} {x : Sp 3} : x ∈ emb '' S ↔ pt (hor x) (x 2) ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hor_emb, emb_two]; exact hq
  · exact fun h => ⟨_, h, emb_hor x⟩

theorem mem_section {S : Set (Sp 2)} {γ : ℝ} {x : Sp 3} :
    x ∈ (fun y => emb (pt y γ)) '' S ↔ hor x ∈ S ∧ x 2 = γ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by rw [hor_emb]; exact hy, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, h, emb_hor x⟩

theorem space_slab {a b : ℕ} (hb : b ≤ 2) :
    (cx [(none, a, b)]).space = emb '' cyl triP a b := by
  ext x
  rw [mem_emb, cx_space (by simpa using hb)]
  simp only [List.mem_singleton, exists_eq_left, mem_ofPred_eq, part, Side, and_true]
  rfl

theorem space_section {a : ℕ} (ha : a ≤ 2) {γ : ℝ} (hγ : γ = a) :
    (cx [(none, a, a)]).space = (fun x => emb (pt x γ)) '' triP := by
  ext x
  rw [mem_section, space_slab ha, mem_emb, hγ]
  exact and_congr_right fun _ => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem space_B : (cx lB).space = (fun x => emb (pt x 1)) '' triC := by
  ext x
  rw [mem_section, cx_space (by decide)]
  simp only [lB, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    mem_ofPred_eq, part, Side, Nat.cast_one]
  change _ ↔ ((0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (x 1 = 0 ∨ x 1 = x 0 ∨ x 0 = 1)) ∧ x 2 = 1
  have e : 1 ≤ x 2 ∧ x 2 ≤ 1 ↔ x 2 = 1 :=
    ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  rw [e]; tauto

theorem bd_K₁ : (cx lD₁).space ∪ (cx lD).space = emb '' bdCyl triP triC 0 1 := by
  ext x
  rw [mem_union, mem_D₁, mem_emb, lD, space_section (γ := 1) one_le_two (by simp), mem_section]
  change _ ∨ (0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧ x 2 = 1 ↔
    ((0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1) ∧ (x 2 = 0 ∨ x 2 = 1 ∨
      (0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (x 1 = 0 ∨ x 1 = x 0 ∨ x 0 = 1))
  have e : x 2 = 1 → 0 ≤ x 2 ∧ x 2 ≤ 1 := fun h => by rw [h]; norm_num
  tauto

theorem bd_K₂ : (cx lD₂).space ∪ (cx lD).space = emb '' bdCyl triP triC 1 2 := by
  ext x
  rw [mem_union, mem_D₂, mem_emb, lD, space_section (γ := 1) one_le_two (by simp), mem_section]
  change _ ∨ (0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧ x 2 = 1 ↔
    ((0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧ 1 ≤ x 2 ∧ x 2 ≤ 2) ∧ (x 2 = 1 ∨ x 2 = 2 ∨
      (0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (x 1 = 0 ∨ x 1 = x 0 ∨ x 0 = 1))
  have e : x 2 = 1 → 1 ≤ x 2 ∧ x 2 ≤ 2 := fun h => by rw [h]; norm_num
  tauto

/-- **The test.** All the hypotheses of `cyl_fill` and `theta_fill` hold for the two prisms, and
the prism `P × [0, 2]` is `Filled` with the bound of Proposition 2.6. -/
theorem theta_test : ∃ N : ℝ, 1 ≤ N ∧
    Filled (Dbl ℝ) (bdConst N) (Real.exp (600 * N ^ 2)) (cx lK₁).space
      ((cx lD₁).space ∪ (cx lD).space) ∧
    Filled (Dbl ℝ) (bdConst N) (Real.exp (600 * N ^ 2)) (cx lK₂).space
      ((cx lD₂).space ∪ (cx lD).space) ∧
    Filled (Dbl ℝ) (bdConst N)
      (thetaConst N * (Real.exp (600 * N ^ 2) * Real.exp (600 * N ^ 2)))
      (emb '' cyl triP 0 2) ((cx lD₁).space ∪ (cx lD₂).space) := by
  obtain ⟨R, hR, hc⟩ := exists_ctrl kuhn_finite
  set N : ℝ := R + kuhn.faces.ncard with hN
  have h0 : (0 : ℝ) ≤ kuhn.faces.ncard := Nat.cast_nonneg _
  have hN1 : 1 ≤ N := by linarith
  have hcard : (kuhn.faces.ncard : ℝ) ≤ N := by linarith
  have hRN : R ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
  have θ := theta_prisms
  have hD : (cx lD).space = (fun x => emb (pt x 1)) '' triP :=
    space_section one_le_two (by simp)
  have hcP : triC ⊆ triP := fun x hx => hx.1
  have f₁ := cyl_fill kuhn_finite θ.d θ.d₁ θ.h₁ hN1 hcard hR hRN hc hcP zero_lt_one (γ := 1)
    ⟨zero_le_one, le_rfl⟩ (cx_sub lK₁) (cx_sub [(none, 0, 0)]) (cx_sub lD)
    (by simpa [lK₁] using space_slab (a := 0) one_le_two) (space_section (by norm_num) (by simp))
    hD hD space_B bd_K₁
  have f₂ := cyl_fill kuhn_finite θ.d θ.d₂ θ.h₂ hN1 hcard hR hRN hc hcP one_lt_two (γ := 1)
    ⟨le_rfl, one_le_two⟩ (cx_sub lK₂) (cx_sub lD) (cx_sub [(none, 2, 2)])
    (by simpa [lK₂] using space_slab (a := 1) (b := 2) le_rfl) hD (space_section le_rfl (by simp))
    hD space_B bd_K₂
  obtain ⟨r, f⟩ := theta_fill kuhn_finite θ region_K₁ region_K₂ hN1 hcard hR hRN hc f₁ f₂
  have e : (diffCx kuhn (cx lK₁) (cx lK₂)).space = (cx [(none, 0, 2)]).space := by
    unfold SimplicialComplex.space
    rw [r.unique kuhn_finite region_K]
  rw [e, space_slab le_rfl] at f
  exact ⟨N, hN1, f₁, f₂, by simpa using f⟩

/-- The prism `P × [0, 2]` is `B(S)`, where `S` is its boundary. -/
theorem inside_test : inside ((cx lD₁).space ∪ (cx lD₂).space) = emb '' cyl triP 0 2 := by
  rw [← region_K.space_eq_inside kuhn_finite disc_D₁ disc_D₂ theta_prisms.h₁₂, space_slab le_rfl]
  simp

/-- The space of the complex is the cube. -/
theorem kuhn_space : kuhn.space = Icc (fun _ => -1) fun _ => 3 := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    refine convexHull_min (fun v hv => ?_) (convex_Icc _ _) hxs
    obtain ⟨z, h1, h2⟩ := hs.2.1 v hv
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change (-1 : ℝ) ≤ v i
      rw [h1]; exact_mod_cast (h2 i).1
    · change v i ≤ (3 : ℝ)
      rw [h1]; exact_mod_cast (h2 i).2
  · have h1 : Filter.Tendsto (fun d : ℝ => (1 - d) • x + d • fun _ : Fin 3 => (1 : ℝ))
        (nhdsWithin 0 (Ioi 0)) (nhds x) := by
      have h2 : Continuous fun d : ℝ => (1 - d) • x + d • fun _ : Fin 3 => (1 : ℝ) := by fun_prop
      have h3 := h2.tendsto 0
      rw [sub_zero, one_smul, zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine (isCompact_space kuhn_finite).isClosed.mem_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with d hd
    refine mem_kuhn_space fun i => ?_
    have a : -1 ≤ x i := hx.1 i
    have b : x i ≤ 3 := hx.2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    constructor <;> nlinarith [hd.1, hd.2]

/-- **The test of the existence theorem.** The region given by `exists_region` for the boundary of
`P × [0, 2]` is this prism. -/
theorem region_test : ∃ K, IsRegion kuhn K (cx lD₁) (cx lD₂) ∧
    K.faces = (cx [(none, 0, 2)]).faces := by
  have hc : IsPreconnected kuhn.spaceᶜ :=
    isPreconnected_compl_of_convex (isCompact_space kuhn_finite) (kuhn_space ▸ convex_Icc _ _)
  obtain ⟨K, r⟩ := exists_region kuhn_finite hc disc_D₁ disc_D₂ theta_prisms.h₁₂
    (union_subset (cx_int (by decide)) (cx_int (by decide)))
  exact ⟨K, r, r.unique kuhn_finite region_K⟩

/-- **The test of the second case.** The upper prism is removed from `P × [0, 2]`. The regions have
a common tetrahedron, so `theta_fill` uses Lemma 2.5 here. -/
theorem theta_test_remove : ∃ N L : ℝ, 1 ≤ N ∧
    (∃ s, s.card = 4 ∧ s ∈ (cx [(none, 0, 2)]).faces ∧ s ∈ (cx lK₂).faces) ∧
    Filled (Dbl ℝ) (bdConst N) (thetaConst N * (L * Real.exp (600 * N ^ 2)))
      (emb '' cyl triP 0 1) ((cx lD₁).space ∪ (cx lD).space) := by
  obtain ⟨R, hR, hc⟩ := exists_ctrl kuhn_finite
  set N : ℝ := R + kuhn.faces.ncard with hN
  have h0 : (0 : ℝ) ≤ kuhn.faces.ncard := Nat.cast_nonneg _
  have hN1 : 1 ≤ N := by linarith
  have hcard : (kuhn.faces.ncard : ℝ) ≤ N := by linarith
  have hRN : R ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
  have θ := theta_prisms
  have θ' : IsTheta kuhn (cx lD₂) (cx lD₁) (cx lD) (cx lB) :=
    ⟨θ.d₂, θ.d₁, θ.d, θ.h₁₂, fun s h h' => θ.h₂ s h' h, θ.h₁⟩
  have hD : (cx lD).space = (fun x => emb (pt x 1)) '' triP :=
    space_section one_le_two (by simp)
  have hcP : triC ⊆ triP := fun x hx => hx.1
  have f₁ := cyl_fill kuhn_finite θ.d θ.d₁ θ.h₁ hN1 hcard hR hRN hc hcP zero_lt_one (γ := 1)
    ⟨zero_le_one, le_rfl⟩ (cx_sub lK₁) (cx_sub [(none, 0, 0)]) (cx_sub lD)
    (by simpa [lK₁] using space_slab (a := 0) one_le_two) (space_section (by norm_num) (by simp))
    hD hD space_B bd_K₁
  have f₂ := cyl_fill kuhn_finite θ.d θ.d₂ θ.h₂ hN1 hcard hR hRN hc hcP one_lt_two (γ := 1)
    ⟨le_rfl, one_le_two⟩ (cx_sub lK₂) (cx_sub lD) (cx_sub [(none, 2, 2)])
    (by simpa [lK₂] using space_slab (a := 1) (b := 2) le_rfl) hD (space_section le_rfl (by simp))
    hD space_B bd_K₂
  obtain ⟨r, f⟩ := theta_fill kuhn_finite θ region_K₁ region_K₂ hN1 hcard hR hRN hc f₁ f₂
  have e : (diffCx kuhn (cx lK₁) (cx lK₂)).space = (cx [(none, 0, 2)]).space := by
    unfold SimplicialComplex.space
    rw [r.unique kuhn_finite region_K]
  rw [e] at f
  rw [union_comm] at f₂
  obtain ⟨r', f'⟩ := theta_fill kuhn_finite θ' region_K region_K₂.symm hN1 hcard hR hRN hc f f₂
  have e' : (diffCx kuhn (cx [(none, 0, 2)]) (cx lK₂)).space = (cx [(none, 0, 1)]).space := by
    unfold SimplicialComplex.space
    rw [r'.unique kuhn_finite region_K₁]; rfl
  rw [e', space_slab one_le_two] at f'
  refine ⟨N, _, hN1, ?_, by simpa using f'⟩
  have key : ∃ t ∈ (Finset.univ : Finset Lab).powersetCard 4,
      face [(none, 0, 2)] t ∧ face lK₂ t := by decide +kernel
  obtain ⟨t, ht, h1, h2⟩ := key
  exact ⟨t.map vE, by rw [Finset.card_map, (Finset.mem_powersetCard.1 ht).2],
    (face_iff _ _).2 h1, (face_iff _ _).2 h2⟩

end DetCofPos.Alexander
