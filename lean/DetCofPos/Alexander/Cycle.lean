import DetCofPos.Alexander.Arc

/-!
# Closed polygonal curves and the attachment of a triangle

* `cyc p`: the edges of the closed curve that visits the vertices of the list `p`.
* `exists_rot_edge`, `exists_rot_vertex`: the starting point can be chosen.
* `filled_step`: a triangle is attached to a `Filled` set along one or two edges.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

section Lists

variable {E : Type*} [DecidableEq E]

/-- The edges of a closed curve. -/
def cyc : List E → List (Finset E)
  | [] => []
  | a :: l => chainE (a :: l ++ [a])

theorem chainE_append : ∀ (l : List E) (a : E) (r : List E),
    chainE (l ++ a :: r) = chainE (l ++ [a]) ++ chainE (a :: r)
  | [], a, r => by simp [chainE]
  | [b], a, r => by simp [chainE]
  | b :: c :: l, a, r => by
    have := chainE_append (c :: l) a r
    simp only [List.cons_append, chainE] at this ⊢
    rw [this]

theorem mem_cyc_concat {x y : E} {q : List E} {e : Finset E} :
    e ∈ cyc (x :: (q ++ [y])) ↔ e ∈ chainE (x :: (q ++ [y])) ∨ e = {y, x} := by
  have h := chainE_append (x :: q) y [x]
  have h2 : x :: (q ++ [y]) ++ [x] = x :: q ++ y :: [x] := by simp
  rw [cyc, h2, h, List.mem_append]
  simp [chainE]

theorem mem_cyc_rotate_one (a : E) (l : List E) (e : Finset E) :
    e ∈ cyc (a :: l) ↔ e ∈ cyc (l ++ [a]) := by
  cases l with
  | nil => rfl
  | cons b l =>
    rw [List.cons_append, mem_cyc_concat, cyc]
    simp only [List.cons_append, chainE, List.mem_cons]
    exact or_comm

theorem mem_cyc_rotated {p p' : List E} (h : p ~r p') (e : Finset E) : e ∈ cyc p ↔ e ∈ cyc p' := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing p with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    cases p with
    | nil => simp
    | cons a l => rw [List.rotate_cons_succ, mem_cyc_rotate_one, ih]

omit [DecidableEq E] in
theorem exists_rot_vertex {p : List E} {z : E} (h : z ∈ p) : ∃ q, p ~r z :: q := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem h
  exact ⟨r ++ l, List.isRotated_append⟩

theorem exists_split : ∀ {l : List E} {e : Finset E}, e ∈ chainE l →
    ∃ l₁ u v r, l = l₁ ++ u :: v :: r ∧ e = {u, v}
  | [], _, h => by simp [chainE] at h
  | [_], _, h => by simp [chainE] at h
  | a :: b :: l, e, h => by
    rw [chainE, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], a, b, l, rfl, rfl⟩
    · obtain ⟨l₁, u, v, r, h1, h2⟩ := exists_split h
      exact ⟨a :: l₁, u, v, r, by rw [h1]; rfl, h2⟩

theorem exists_rot_edge {p : List E} (hp : 2 ≤ p.length) {e : Finset E} (h : e ∈ cyc p) :
    ∃ x q y, p ~r x :: (q ++ [y]) ∧ e = {y, x} := by
  cases p with
  | nil => simp at hp
  | cons a p =>
    obtain ⟨l₁, u, v, r, h1, h2⟩ := exists_split h
    rcases List.eq_nil_or_concat r with rfl | ⟨r', w, rfl⟩
    · have h3 : a :: p ++ [a] = (l₁ ++ [u]) ++ [v] := by rw [h1]; simp
      obtain ⟨h4, h5⟩ := List.append_inj' h3 rfl
      have h5 : a = v := by simpa using h5
      cases l₁ with
      | nil => rw [h4] at hp; simp at hp
      | cons b l₁ =>
        have h6 : a = b := (List.cons.inj h4).1
        refine ⟨a, l₁, u, ?_, by rw [h2, h5]⟩
        rw [h4, h6]; exact List.IsRotated.refl _
    · have h3 : a :: p ++ [a] = (l₁ ++ u :: v :: r') ++ [w] := by rw [h1]; simp
      obtain ⟨h4, -⟩ := List.append_inj' h3 rfl
      refine ⟨v, r' ++ l₁, u, ?_, h2⟩
      have h5 : a :: p = (l₁ ++ [u]) ++ (v :: r') := by rw [h4]; simp
      have h6 : v :: (r' ++ l₁ ++ [u]) = (v :: r') ++ (l₁ ++ [u]) := by simp
      rw [h5, h6]; exact List.isRotated_append

/-- The two ends of a path with an inner vertex are not joined by an edge of the path. -/
theorem ends_not_subset {x y : E} {q : List E} (hq : q ≠ []) (hn : (x :: (q ++ [y])).Nodup)
    {s : Finset E} (hs : s ∈ chainE (x :: (q ++ [y]))) : ¬ ({x, y} : Finset E) ⊆ s := by
  intro h
  have hx : x ∈ s := h (by simp)
  have hy : y ∈ s := h (by simp)
  cases q with
  | nil => exact hq rfl
  | cons c q =>
    rw [List.cons_append, chainE, List.mem_cons] at hs
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rcases hs with rfl | hs
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact h1 (by simp)
      · simp at h2
    · exact h1 (subset_of_mem_chainE hs x hx)

/-- The edges at the first vertex. -/
theorem edges_at_head {w x y : E} {q : List E} (hn : (w :: x :: (q ++ [y])).Nodup)
    {s : Finset E} (hs : s ∈ cyc (w :: x :: (q ++ [y]))) (hw : w ∈ s) :
    s = {w, x} ∨ s = {y, w} := by
  have h1 : w :: x :: (q ++ [y]) = w :: ((x :: q) ++ [y]) := by simp
  rw [h1, mem_cyc_concat, List.cons_append, chainE, List.mem_cons] at hs
  rcases hs with (h | h) | h
  · exact Or.inl h
  · exact absurd (subset_of_mem_chainE h w hw) (List.nodup_cons.1 hn).1
  · exact Or.inr h

theorem mem_cyc_cons {w x y : E} {q : List E} {s : Finset E} :
    s ∈ cyc (w :: x :: (q ++ [y])) ↔
      s = {w, x} ∨ s ∈ chainE (x :: (q ++ [y])) ∨ s = {y, w} := by
  have h1 : w :: x :: (q ++ [y]) = w :: ((x :: q) ++ [y]) := by simp
  rw [h1, mem_cyc_concat, List.cons_append, chainE, List.mem_cons, or_assoc]

theorem mem_of_mem_cyc {p : List E} {s : Finset E} (hs : s ∈ cyc p) {v : E} (hv : v ∈ s) :
    v ∈ p := by
  cases p with
  | nil => simp [cyc] at hs
  | cons a l =>
    have := subset_of_mem_chainE hs v hv
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      at this ⊢
    tauto

end Lists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {R : ℝ}

theorem sp_cyc_concat {p q : List E} {x y : E} (h : p ~r x :: (q ++ [y])) :
    sp (cyc p) = sp (chainE (x :: (q ++ [y]))) ∪ sp (chainE (x :: (([] : List E) ++ [y]))) := by
  ext w
  simp only [mem_union, mem_sp, mem_cyc_rotated h, mem_cyc_concat]
  simp only [List.nil_append, chainE, List.mem_singleton, Finset.pair_comm y x]
  constructor
  · rintro ⟨s, h1 | h1, h2⟩
    exacts [Or.inl ⟨s, h1, h2⟩, Or.inr ⟨s, h1, h2⟩]
  · rintro (⟨s, h1, h2⟩ | ⟨s, h1, h2⟩)
    exacts [⟨s, Or.inl h1, h2⟩, ⟨s, Or.inr h1, h2⟩]

theorem sp_cyc_cons {p q : List E} {x y w : E} (h : p ~r w :: x :: (q ++ [y])) :
    sp (cyc p) = sp (chainE (x :: (q ++ [y]))) ∪ sp (chainE (x :: ([w] ++ [y]))) := by
  ext v
  simp only [mem_union, mem_sp, mem_cyc_rotated h, mem_cyc_cons]
  simp only [List.cons_append, List.nil_append, chainE, List.mem_cons, List.not_mem_nil,
    or_false, Finset.pair_comm y w, Finset.pair_comm x w]
  constructor
  · rintro ⟨s, h1 | h1 | h1, h2⟩
    exacts [Or.inr ⟨s, Or.inl h1, h2⟩, Or.inl ⟨s, h1, h2⟩, Or.inr ⟨s, Or.inr h1, h2⟩]
  · rintro (⟨s, h1, h2⟩ | ⟨s, h1 | h1, h2⟩)
    exacts [⟨s, Or.inr (Or.inl h1), h2⟩, ⟨s, Or.inl h1, h2⟩, ⟨s, Or.inr (Or.inr h1), h2⟩]

/-- Two paths with the same ends and no other common vertex meet at their ends only. -/
theorem paths_inter {x y : E} {q q' : List E} (hq : q ≠ []) (hn : (x :: (q ++ [y])).Nodup)
    (h : ∀ v ∈ q, v ∉ q') (hx : ∀ v ∈ q, v ≠ x ∧ v ≠ y)
    (h1 : ∀ s ∈ chainE (x :: (q ++ [y])), s ∈ K.faces)
    (h2 : ∀ s ∈ chainE (x :: (q' ++ [y])), s ∈ K.faces) :
    sp (chainE (x :: (q ++ [y]))) ∩ sp (chainE (x :: (q' ++ [y]))) ⊆ {x, y} := by
  rintro w ⟨hw, hw'⟩
  obtain ⟨s, hs, hws⟩ := mem_sp.1 hw
  obtain ⟨s', hs', hws'⟩ := mem_sp.1 hw'
  have h3 : w ∈ convexHull ℝ ((s ∩ s' : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull (h1 s hs) (h2 s' hs')]
    exact ⟨hws, hws'⟩
  have h4 : ∀ v ∈ s ∩ s', v = x ∨ v = y := by
    intro v hv
    have a1 := subset_of_mem_chainE hs v (Finset.mem_inter.1 hv).1
    have a2 := subset_of_mem_chainE hs' v (Finset.mem_inter.1 hv).2
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at a1 a2
    by_contra! h5
    have b1 : v ∈ q := by tauto
    have b2 : v ∈ q' := by tauto
    exact h v b1 b2
  have h5 := ends_not_subset hq hn hs
  by_cases hxs : x ∈ s
  · have hys : y ∉ s := fun h6 => h5 (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption)
    have h6 : s ∩ s' ⊆ {x} := fun v hv => by
      rcases h4 v hv with rfl | rfl
      · simp
      · exact absurd (Finset.mem_inter.1 hv).1 hys
    have h7 := hull_mono h6 h3
    rw [Finset.coe_singleton, convexHull_singleton] at h7
    exact Or.inl h7
  · have h6 : s ∩ s' ⊆ {y} := fun v hv => by
      rcases h4 v hv with rfl | rfl
      · exact absurd (Finset.mem_inter.1 hv).1 hxs
      · simp
    have h7 := hull_mono h6 h3
    rw [Finset.coe_singleton, convexHull_singleton] at h7
    exact Or.inr h7

omit [DecidableEq E] in
theorem Filled.mono {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {Pb Pb' L L' : ℝ}
    {A S : Set E} (h : Filled W Pb L A S) (h1 : Pb ≤ Pb') (h2 : L ≤ L') : Filled W Pb' L' A S := by
  obtain ⟨hS, f, hf, hfS⟩ := h
  exact ⟨hS, f, hf.mono h2, hfS.mono h1⟩

/-- **A triangle `{x, y, z}` is attached** along the path `x q₁ y`, where `{q₁, q₂} = {∅, z}`. The
new boundary is made of the old path `x q y` and of the path `x q₂ y`. -/
theorem filled_step (hR : 1 ≤ R) {M L : ℝ} (hM : 3 ≤ M) {A : Set E} {x y z : E}
    {q q₁ q₂ : List E} (hq : q ≠ []) (hn : (x :: (q ++ [y])).Nodup) (hzp : z ∉ x :: (q ++ [y]))
    (hqM : (q.length : ℝ) + 1 ≤ M)
    (he : ∀ e ∈ chainE (x :: (q ++ [y])), e ∈ K.faces ∧ Ctrl K R e)
    (hT : {x, y, z} ∈ K.faces) (hcT : Ctrl K R {x, y, z})
    (h12 : (q₁ = [] ∧ q₂ = [z]) ∨ (q₁ = [z] ∧ q₂ = []))
    (hA : Filled ℝ (8 * R * M ^ 2) L A
      (sp (chainE (x :: (q ++ [y]))) ∪ sp (chainE (x :: (q₁ ++ [y])))))
    (hAT : A ∩ convexHull ℝ (({x, y, z} : Finset E) : Set E) = sp (chainE (x :: (q₁ ++ [y])))) :
    Filled ℝ (8 * R * M ^ 2) (4608 * R ^ 3 * M ^ 4 * L)
      (A ∪ convexHull ℝ (({x, y, z} : Finset E) : Set E))
      (sp (chainE (x :: (q ++ [y]))) ∪ sp (chainE (x :: (q₂ ++ [y])))) := by
  have hxy : x ≠ y := by rintro rfl; simp at hn
  have hxz : x ≠ z := by rintro rfl; simp at hzp
  have hyz : y ≠ z := by rintro rfl; simp at hzp
  have hqx : ∀ v ∈ q, v ≠ x ∧ v ≠ y := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rintro rfl; exact (List.nodup_cons.1 hn).1 (by simp [hv])
    · rintro rfl
      exact List.disjoint_of_nodup_append (List.nodup_cons.1 hn).2 hv (by simp)
  have hzq : ∀ v ∈ q, v ≠ z := by rintro v hv rfl; exact hzp (by simp [hv])
  -- the edges of the triangle
  have face : ∀ s : Finset E, s.Nonempty → s ⊆ {x, y, z} → s ∈ K.faces ∧ Ctrl K R s :=
    fun s h h' => ⟨K.down_closed hT h' h, hcT.face (K.down_closed hT h' h) h'⟩
  have e0 : ∀ e ∈ chainE (x :: (([] : List E) ++ [y])), e ∈ K.faces ∧ Ctrl K R e := by
    intro e h
    simp only [List.nil_append, chainE, List.mem_singleton] at h
    subst h
    exact face _ (by simp) (by intro v; simp; tauto)
  have e1 : ∀ e ∈ chainE (x :: ([z] ++ [y])), e ∈ K.faces ∧ Ctrl K R e := by
    intro e h
    simp only [List.cons_append, List.nil_append, chainE, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl <;> exact face _ (by simp) (by intro v; simp; tauto)
  have n0 : (x :: (([] : List E) ++ [y])).Nodup := by simp [hxy]
  have n1 : (x :: ([z] ++ [y])).Nodup := by simp [hxy, hxz, hyz.symm]
  have hP : 1 ≤ R * M ^ 2 := by nlinarith
  obtain ⟨δ, d, dx, dy⟩ := exists_pathChart hR hn he hqM
  obtain ⟨δ₀, d₀, dx₀, dy₀⟩ := exists_pathChart hR n0 e0 (M := M) (by simp; linarith)
  obtain ⟨δ₁, d₁, dx₁, dy₁⟩ := exists_pathChart hR n1 e1 (M := M) (by simp; linarith)
  have eqc : ∀ {f g : E → ℝ}, f x = -1 → f y = 1 → g x = -1 → g y = 1 → EqOn f g {x, y} := by
    intro f g a1 a2 a3 a4 v hv
    rcases hv with rfl | rfl
    · rw [a1, a3]
    · rw [a2, a4]
  -- the intersections
  have i0 : sp (chainE (x :: (q ++ [y]))) ∩ sp (chainE (x :: (([] : List E) ++ [y]))) = {x, y} :=
    (paths_inter hq hn (by simp) hqx (fun s hs => (he s hs).1) fun s hs => (e0 s hs).1).antisymm
      (subset_inter d.sub d₀.sub)
  have i1 : sp (chainE (x :: (q ++ [y]))) ∩ sp (chainE (x :: ([z] ++ [y]))) = {x, y} :=
    (paths_inter hq hn (by simpa using hzq) hqx (fun s hs => (he s hs).1)
      fun s hs => (e1 s hs).1).antisymm (subset_inter d.sub d₁.sub)
  have i2 : sp (chainE (x :: ([z] ++ [y]))) ∩ sp (chainE (x :: (([] : List E) ++ [y]))) = {x, y} :=
    (paths_inter (by simp) n1 (by simp) (by simp [hxz.symm, hyz.symm]) (fun s hs => (e1 s hs).1)
      fun s hs => (e0 s hs).1).antisymm (subset_inter d₁.sub d₀.sub)
  -- the triangle
  have hS : sp [{x, y}, {y, z}, {x, z}] = sp (chainE (x :: ([z] ++ [y]))) ∪
      sp (chainE (x :: (([] : List E) ++ [y]))) := by
    ext w
    simp only [List.cons_append, List.nil_append, chainE, sp_cons, mem_union]
    rw [Finset.pair_comm z y]
    simp only [sp, List.not_mem_nil, iUnion_false, iUnion_empty, mem_empty_iff_false]
    tauto
  have hFT := filled_triangle hR hxy hxz hyz hT hcT
  rw [hS] at hFT
  have hFT := hFT.mono (Pb' := 8 * R * M ^ 2) (by
    have : 9 ≤ M ^ 2 := by nlinarith
    nlinarith) le_rfl
  have hconst : 12 * 2 ^ 2 * (2 * R * M ^ 2) * (8 * R * M ^ 2) * (L * (6 * R)) =
      4608 * R ^ 3 * M ^ 4 * L := by ring
  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (fill_union' isPolyNorm_real hA hFT hAT d₀ d d₁ i0 i2 i1 (eqc dx dy dx₀ dy₀)
      (eqc dx₁ dy₁ dx₀ dy₀)).mono (by linarith) hconst.le
  · rw [union_comm (sp (chainE (x :: ([z] ++ [y]))))] at hFT
    exact (fill_union' isPolyNorm_real hA hFT hAT d₁ d d₀ i1 (by rw [inter_comm, i2]) i0
      (eqc dx dy dx₁ dy₁) (eqc dx₀ dy₀ dx₁ dy₁)).mono (by linarith) hconst.le

end DetCofPos.Alexander
