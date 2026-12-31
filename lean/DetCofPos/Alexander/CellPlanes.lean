import DetCofPos.Alexander.TowerRat

/-!
# Integral planes for a sphere and boxes with rational data

The assumptions on integral planes of `IsTower.remove_vertices` are proved for rational data.

* `cellClosed_le`, `cellClosed_ge`, `cellClosed_eq`: a half-space and a plane of the family are
  unions of closed cells.
* `exists_int_affFn`: a rational affine function is a positive multiple of an integral one.
* `exists_planes`: integral planes for a finite family of rational affine functions.
* `exists_simplex_funs`: a simplex with rational vertices is defined by at most eight rational
  affine functions: the dual functions of its vertices are nonnegative, and four equations say that
  the point is the combination of the vertices with these coefficients.
* `exists_tower_planes`: the planes for the domain, the simplices of the sphere and the boxes.
* `IsTower.remove_vertices_rat`: Steps 3 and 4 without assumptions on planes.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {Q : ℝ} {k : ℕ}

section Cells

variable {σ : Type} {C : σ → Fin 4 → ℤ}

theorem ff_lin_con (C : σ → Fin 4 → ℤ) (i : σ) (x : Sp 3) :
    ff (lin C) (con C) i x = affFn (fun l => (C i l : ℝ)) x := by
  rw [ff, lin_apply, Fin.sum_univ_three]
  rfl

theorem CellClosed.iInter {ι : Sort*} {Y : ι → Set (Sp 3)} (h : ∀ i, CellClosed C (Y i)) :
    CellClosed C (⋂ i, Y i) := fun x hx y hy =>
  mem_iInter.2 fun i => h i x (mem_iInter.1 hx i) y hy

/-- A closed half-space of the family is a union of closed cells. -/
theorem cellClosed_le (C : σ → Fin 4 → ℤ) (i : σ) :
    CellClosed C {x | affFn (fun l => (C i l : ℝ)) x ≤ 0} := by
  intro x hx y hy
  have h := hy i
  rw [ff_lin_con, ff_lin_con] at h
  change affFn (fun l => (C i l : ℝ)) x ≤ 0 at hx
  change affFn (fun l => (C i l : ℝ)) y ≤ 0
  rcases h with h | h
  · exact h.le
  · by_contra hk
    rw [not_le] at hk
    nlinarith [mul_nonneg hk.le (neg_nonneg.2 hx)]

theorem cellClosed_ge (C : σ → Fin 4 → ℤ) (i : σ) :
    CellClosed C {x | 0 ≤ affFn (fun l => (C i l : ℝ)) x} := by
  intro x hx y hy
  have h := hy i
  rw [ff_lin_con, ff_lin_con] at h
  change 0 ≤ affFn (fun l => (C i l : ℝ)) x at hx
  change 0 ≤ affFn (fun l => (C i l : ℝ)) y
  rcases h with h | h
  · exact h.ge
  · by_contra hk
    rw [not_le] at hk
    nlinarith [mul_nonneg (neg_nonneg.2 hk.le) hx]

theorem cellClosed_eq (C : σ → Fin 4 → ℤ) (i : σ) :
    CellClosed C {x | affFn (fun l => (C i l : ℝ)) x = 0} := by
  intro x hx y hy
  have h := hy i
  rw [ff_lin_con, ff_lin_con] at h
  change affFn (fun l => (C i l : ℝ)) x = 0 at hx
  change affFn (fun l => (C i l : ℝ)) y = 0
  rcases h with h | h
  · exact h
  · rw [hx, mul_zero] at h
    exact absurd h (lt_irrefl _)

end Cells

/-- A rational affine function is a positive multiple of an integral one. -/
theorem exists_int_affFn {c : Fin 4 → ℝ} (hc : ∀ l, Wt Q k (c l)) :
    ∃ (d : Fin 4 → ℤ) (m : ℤ), 0 < m ∧ (∀ l, |(d l : ℝ)| ≤ ((2 * Q) ^ k / 2) ^ 4) ∧
      ∀ x, affFn (fun l => (d l : ℝ)) x = m * affFn c x := by
  classical
  have W1 : (1 : ℝ) ≤ (2 * Q) ^ k / 2 := (hc 0).one_le
  have hc' : ∀ l, ∃ p q : ℤ, 0 < q ∧ (q : ℝ) ≤ (2 * Q) ^ k / 2 ∧
      |(p : ℝ)| ≤ (2 * Q) ^ k / 2 ∧ (q : ℝ) * c l = p := hc
  choose p q q0 qW pW e using hc'
  let E : Fin 4 → ℤ := fun l => ∏ j ∈ Finset.univ.erase l, q j
  have mE : ∀ l, ∏ j, q j = q l * E l := fun l =>
    (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ l)).symm
  have E0 : ∀ l, (0 : ℝ) ≤ E l := fun l => by
    exact_mod_cast Finset.prod_nonneg fun (j : Fin 4) _ => (q0 j).le
  have EW : ∀ l, (E l : ℝ) ≤ ((2 * Q) ^ k / 2) ^ 3 := by
    intro l
    have e1 : (E l : ℝ) = ∏ j ∈ Finset.univ.erase l, (q j : ℝ) := by
      simp only [E]; push_cast; rfl
    rw [e1]
    refine (Finset.prod_le_prod (fun j _ => by exact_mod_cast (q0 j).le)
      fun j _ => qW j).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  refine ⟨fun l => p l * E l, ∏ j, q j, Finset.prod_pos fun j _ => q0 j, fun l => ?_,
    fun x => ?_⟩
  · push_cast
    rw [abs_mul, abs_of_nonneg (E0 l)]
    calc |(p l : ℝ)| * (E l : ℝ) ≤ (2 * Q) ^ k / 2 * ((2 * Q) ^ k / 2) ^ 3 :=
          mul_le_mul (pW l) (EW l) (E0 l) (by linarith)
      _ = ((2 * Q) ^ k / 2) ^ 4 := by ring
  · have hd : ∀ l, ((p l * E l : ℤ) : ℝ) = ((∏ j, q j : ℤ) : ℝ) * c l := by
      intro l
      rw [mE l]; push_cast
      linear_combination -(E l : ℝ) * e l
    simp only [affFn]
    rw [hd 0, hd 1, hd 2, hd 3]
    ring

/-- **Integral planes for a finite family of rational affine functions.** Each half-space and each
plane of the family is a union of closed cells. -/
theorem exists_planes {σ : Type} {F : σ → Fin 4 → ℝ} (hF : ∀ i l, Wt Q k (F i l)) :
    ∃ C : σ → Fin 4 → ℤ, (∀ i l, |(C i l : ℝ)| ≤ ((2 * Q) ^ k / 2) ^ 4) ∧
      ∀ i, CellClosed C {x | affFn (F i) x ≤ 0} ∧ CellClosed C {x | 0 ≤ affFn (F i) x} ∧
        CellClosed C {x | affFn (F i) x = 0} := by
  choose d m m0 dW e using fun i => exists_int_affFn (hF i)
  refine ⟨d, dW, fun i => ?_⟩
  have m0' : (0 : ℝ) < m i := by exact_mod_cast m0 i
  have e1 : {x | affFn (F i) x ≤ 0} = {x | affFn (fun l => (d i l : ℝ)) x ≤ 0} :=
    Set.ext fun x => by
      change affFn (F i) x ≤ 0 ↔ affFn (fun l => (d i l : ℝ)) x ≤ 0
      rw [e i x]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have e2 : {x | 0 ≤ affFn (F i) x} = {x | 0 ≤ affFn (fun l => (d i l : ℝ)) x} :=
    Set.ext fun x => by
      change 0 ≤ affFn (F i) x ↔ 0 ≤ affFn (fun l => (d i l : ℝ)) x
      rw [e i x]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have e3 : {x | affFn (F i) x = 0} = {x | affFn (fun l => (d i l : ℝ)) x = 0} :=
    Set.ext fun x => by
      change affFn (F i) x = 0 ↔ affFn (fun l => (d i l : ℝ)) x = 0
      rw [e i x, mul_eq_zero]
      exact ⟨Or.inr, fun h => h.resolve_left m0'.ne'⟩
  rw [e1, e2, e3]
  exact ⟨cellClosed_le d i, cellClosed_ge d i, cellClosed_eq d i⟩

/-! ### Boxes -/

/-- The six functions of a box with rational data. -/
theorem exists_box_funs (hQ : 1 ≤ Q) {o ρ : Sp 3} (ho : ∀ l, Wt Q k (o l))
    (hρ : ∀ l, Wt Q k (ρ l)) :
    ∃ F : Fin 3 × Bool → Fin 4 → ℝ, (∀ i l, Wt Q (2 * k + 1) (F i l)) ∧
      ∀ j ε x, affFn (F (j, ε)) x = x j - (o j + sg ε * ρ j) := by
  have h : ∀ i : Fin 3 × Bool, ∃ c : Fin 4 → ℝ, (∀ l, Wt Q (2 * k + 1) (c l)) ∧
      ∀ x : Sp 3, 1 * x i.1 + -(o i.1 + sg i.2 * ρ i.1) = affFn c x := fun i =>
    exists_affFn_coord hQ i.1 ((Wt.one hQ).mono hQ (by omega))
      (((ho i.1).add ((Wt.sg hQ i.2).mul (hρ i.1))).neg.mono hQ (by omega))
  choose F F1 F2 using h
  exact ⟨F, F1, fun j ε x => by rw [← F2 (j, ε) x]; ring⟩

/-- A box, its sides and the union of five of its sides are unions of closed cells, if the six
functions of the box are in the family. -/
theorem cellClosed_box {σ : Type} {C : σ → Fin 4 → ℤ} {o ρ : Sp 3} {F : σ → Fin 4 → ℝ}
    (hC : ∀ i, CellClosed C {x | affFn (F i) x ≤ 0} ∧ CellClosed C {x | 0 ≤ affFn (F i) x} ∧
      CellClosed C {x | affFn (F i) x = 0})
    (e : Fin 3 × Bool → σ) (he : ∀ j ε x, affFn (F (e (j, ε))) x = x j - (o j + sg ε * ρ j)) :
    CellClosed C (box o ρ Finset.univ) ∧ (∀ j ε, CellClosed C (side o ρ j ε)) ∧
      CellClosed C (boxRest o ρ) := by
  have eb : box o ρ Finset.univ = ⋂ j : Fin 3, ({x | affFn (F (e (j, true))) x ≤ 0} ∩
      {x | 0 ≤ affFn (F (e (j, false))) x}) := by
    ext x
    simp only [mem_iInter, mem_inter_iff]
    change ((∀ j ∈ Finset.univ, |x j - o j| ≤ ρ j) ∧ ∀ j ∉ Finset.univ, x j = o j) ↔
      ∀ j, affFn (F (e (j, true))) x ≤ 0 ∧ 0 ≤ affFn (F (e (j, false))) x
    constructor
    · rintro ⟨h, -⟩ j
      have := abs_le.1 (h j (Finset.mem_univ j))
      rw [he, he]
      simp only [sg]
      constructor <;> simp <;> linarith [this.1, this.2]
    · intro h
      refine ⟨fun j _ => ?_, fun j hj => absurd (Finset.mem_univ j) hj⟩
      have := h j
      rw [he, he] at this
      simp only [sg] at this
      rw [abs_le]
      constructor <;> [skip; skip] <;> simp at this <;> linarith [this.1, this.2]
  have hb : CellClosed C (box o ρ Finset.univ) := by
    rw [eb]
    exact CellClosed.iInter fun j => (hC _).1.inter (hC _).2.1
  have hs : ∀ j ε, CellClosed C (side o ρ j ε) := by
    intro j ε
    have es : side o ρ j ε = box o ρ Finset.univ ∩ {x | affFn (F (e (j, ε))) x = 0} := by
      ext x
      change (x ∈ box o ρ Finset.univ ∧ x j = o j + sg ε * ρ j) ↔
        (x ∈ box o ρ Finset.univ ∧ affFn (F (e (j, ε))) x = 0)
      rw [he, sub_eq_zero]
    rw [es]
    exact hb.inter (hC _).2.2
  exact ⟨hb, hs, fun x hx y hy => by
    obtain ⟨j, ε, hne, hx⟩ := hx
    exact ⟨j, ε, hne, hs j ε x hx y hy⟩⟩

theorem boxO_wt (hQ : 1 ≤ Q) {q : Sp 2} {a b : ℝ} (wq : ∀ j, Wt Q k (q j)) (wa : Wt Q k a)
    (wb : Wt Q k b) (l : Fin 3) : Wt Q (2 * k + 2) (boxO q a b l) := by
  fin_cases l
  exacts [(wq 0).mono hQ (by omega), (wq 1).mono hQ (by omega),
    ((wa.add wb).div (Wt.two hQ)).mono hQ (by omega)]

theorem boxR_wt (hQ : 1 ≤ Q) {r' a b : ℝ} (wr' : Wt Q k r') (wa : Wt Q k a) (wb : Wt Q k b)
    (l : Fin 3) : Wt Q (2 * k + 2) (boxR r' a b l) := by
  fin_cases l
  exacts [wr'.mono hQ (by omega), wr'.mono hQ (by omega),
    ((wb.sub wa).div (Wt.two hQ)).mono hQ (by omega)]

/-! ### Simplices -/

variable {T : SimplicialComplex ℝ (Sp 3)}

/-- The weight of the functions that define a simplex whose vertices have weight `k`. -/
def simpW (k : ℕ) : ℕ := 4 * (k + coordW k) + 2

theorem affFn_single (j : Fin 4) (y : Sp 3) :
    affFn (Pi.single j 1) y = (![y 0, y 1, y 2, 1] : Fin 4 → ℝ) j := by
  fin_cases j <;> simp [affFn]

/-- **A simplex with rational vertices is defined by rational affine functions.** The dual
functions of the vertices are nonnegative, and four equations say that the point is the
combination of the vertices with these coefficients. -/
theorem exists_simplex_funs {s : Finset (Sp 3)} (hs : s ∈ T.faces) (hQ : 1 ≤ Q)
    (hw : ∀ v ∈ s, ∀ l, Wt Q k (v l)) :
    ∃ F : (s ⊕ Fin 4) → Fin 4 → ℝ, (∀ i l, Wt Q (simpW k) (F i l)) ∧
      ∀ y, y ∈ convexHull ℝ (s : Set (Sp 3)) ↔
        (∀ v : s, 0 ≤ affFn (F (Sum.inl v)) y) ∧ ∀ j, affFn (F (Sum.inr j)) y = 0 := by
  classical
  have hc4 : s.card ≤ 4 := card_le_four hs
  obtain ⟨v₀, hv₀⟩ := T.nonempty_of_mem_faces hs
  have k1 : 1 ≤ k := (hw v₀ hv₀ 0).pos
  have ex := fun v (hv : v ∈ s) => exists_dual_affFn hs hQ hw hv
  choose! c c1 c2 using ex
  let rr : Sp 3 → Fin 4 → ℝ := fun v => ![v 0, v 1, v 2, 1]
  have wrr : ∀ v ∈ s, ∀ j, Wt Q k (rr v j) := by
    intro v hv j
    fin_cases j
    exacts [hw v hv 0, hw v hv 1, hw v hv 2, (Wt.one hQ).mono hQ k1]
  let G : Fin 4 → Fin 4 → ℝ := fun j m =>
    ∑ v ∈ s, rr v j * c v m - (Pi.single j 1 : Fin 4 → ℝ) m
  have wG : ∀ j m, Wt Q (simpW k) (G j m) := by
    intro j m
    have h1 : Wt Q (4 * (k + coordW k) + 1) (∑ v ∈ s, rr v j * c v m) :=
      (Wt.finset_sum hQ fun v hv => (wrr v hv j).mul (c1 v hv m)).mono hQ
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc4) 1)
    have h2 : Wt Q 1 ((Pi.single j 1 : Fin 4 → ℝ) m) := by
      rw [Pi.single_apply]
      split_ifs
      exacts [Wt.one hQ, Wt.zero hQ]
    exact (h1.sub h2).mono hQ (by unfold simpW; omega)
  have gE : ∀ j y, affFn (G j) y = ∑ v ∈ s, rr v j * affFn (c v) y - rr y j := by
    intro j y
    have h1 : ∑ v ∈ s, rr v j * affFn (c v) y = (∑ v ∈ s, rr v j * c v 0) * y 0 +
        (∑ v ∈ s, rr v j * c v 1) * y 1 + (∑ v ∈ s, rr v j * c v 2) * y 2 +
        ∑ v ∈ s, rr v j * c v 3 := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by unfold affFn; ring
    have e3 : rr y j = affFn (Pi.single j 1) y := (affFn_single j y).symm
    rw [h1, e3]
    simp only [affFn, G]
    ring
  refine ⟨Sum.elim (fun v => c v.1) G, ?_, fun y => ⟨fun hy => ⟨fun v => ?_, fun j => ?_⟩,
    fun h => ?_⟩⟩
  · rintro (v | j) l
    · exact (c1 v.1 v.2 l).mono hQ (by unfold simpW; omega)
    · exact wG j l
  · change 0 ≤ affFn (c v.1) y
    rw [affFn_dual_coord hs v.2 (c2 v.1 v.2) hy]
    exact coord_nonneg T y v.1
  · have W := coord_weight hs hy
    have hb : ∀ l : Fin 3, ∑ v ∈ s, coord T y v * v l = y l := fun l => by
      simpa [Finset.sum_apply] using congrFun W.bary l
    change affFn (G j) y = 0
    rw [gE, Finset.sum_congr rfl fun v hv => by rw [affFn_dual_coord hs hv (c2 v hv) hy],
      sub_eq_zero]
    fin_cases j
    · exact (Finset.sum_congr rfl fun v _ => mul_comm _ _).trans (hb 0)
    · exact (Finset.sum_congr rfl fun v _ => mul_comm _ _).trans (hb 1)
    · exact (Finset.sum_congr rfl fun v _ => mul_comm _ _).trans (hb 2)
    · exact (Finset.sum_congr rfl fun v _ => one_mul _).trans W.sum
  · obtain ⟨hf, hg⟩ := h
    have key : ∀ j, ∑ v ∈ s, rr v j * affFn (c v) y = rr y j := fun j => by
      have := hg j
      change affFn (G j) y = 0 at this
      rwa [gE, sub_eq_zero] at this
    refine Finset.mem_convexHull'.2 ⟨fun v => affFn (c v) y, fun v hv => hf ⟨v, hv⟩, ?_, ?_⟩
    · exact (Finset.sum_congr rfl fun v _ => (one_mul _).symm).trans (key 3)
    · ext l
      rw [Finset.sum_apply]
      fin_cases l
      · exact (Finset.sum_congr rfl fun v _ => by
          change affFn (c v) y * v 0 = v 0 * affFn (c v) y; ring).trans (key 0)
      · exact (Finset.sum_congr rfl fun v _ => by
          change affFn (c v) y * v 1 = v 1 * affFn (c v) y; ring).trans (key 1)
      · exact (Finset.sum_congr rfl fun v _ => by
          change affFn (c v) y * v 2 = v 2 * affFn (c v) y; ring).trans (key 2)

/-! ### The planes of a stack of windows -/

/-- **Integral planes for the domain, the sphere and the boxes.** All the data are rational of
weight `k`. -/
theorem exists_tower_planes (hQ : 1 ≤ Q) {P : SimplicialComplex ℝ (Sp 3)} (hP : P.faces.Finite)
    (wP : ∀ s ∈ P.faces, ∀ w ∈ s, ∀ l, Wt Q k (w l)) {c : Sp 2} {r lo hi : ℝ} (hr : 0 ≤ r)
    (wc : ∀ i, Wt Q k (c i)) (wr : Wt Q k r) (wlo : Wt Q k lo) (whi : Wt Q k hi) {n : ℕ}
    {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} (hr' : ∀ i ≤ n, 0 ≤ r' i)
    (wq : ∀ i ≤ n, ∀ j, Wt Q k (q i j)) (wr' : ∀ i ≤ n, Wt Q k (r' i))
    (wa : ∀ i ≤ n, Wt Q k (a i)) (wb : ∀ i ≤ n, Wt Q k (b i)) :
    ∃ (σ : Type) (_ : Fintype σ) (C : σ → Fin 4 → ℤ),
      (∀ i l, |(C i l : ℝ)| ≤ ((2 * Q) ^ simpW k / 2) ^ 4) ∧
      (Fintype.card σ : ℝ) ≤ 8 * P.faces.ncard + 6 * (n + 2) ∧
      CellClosed C (wall (closedBall c r) lo hi) ∧
      (∀ s ∈ P.faces, CellClosed C (convexHull ℝ (s : Set (Sp 3)))) ∧
      ∀ i ≤ n, CellClosed C (wall (closedBall (q i) (r' i)) (a i) (b i)) ∧
        CellClosed C (side (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) 2 true) ∧
        CellClosed C (boxRest (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))) := by
  classical
  have := hP.fintype
  -- the functions of the simplices
  have h1 := fun s : P.faces => exists_simplex_funs s.2 hQ (wP s.1 s.2)
  choose F1 F1w F1e using h1
  -- the functions of a box
  have hb : ∀ (q : Sp 2) (r' a b : ℝ), (∀ j, Wt Q k (q j)) → Wt Q k r' → Wt Q k a → Wt Q k b →
      ∃ F : Fin 3 × Bool → Fin 4 → ℝ, (∀ i l, Wt Q (simpW k) (F i l)) ∧
        ∀ j ε x, affFn (F (j, ε)) x = x j - (boxO q a b j + sg ε * boxR r' a b j) := by
    intro q r' a b wq wr' wa wb
    obtain ⟨F, F1, F2⟩ := exists_box_funs hQ (boxO_wt hQ wq wa wb) (boxR_wt hQ wr' wa wb)
    exact ⟨F, fun i l => (F1 i l).mono hQ (by unfold simpW coordW; omega), F2⟩
  obtain ⟨F2, F2w, F2e⟩ := hb c r lo hi wc wr wlo whi
  have h3 := fun i : Fin (n + 1) => hb (q i) (r' i) (a i) (b i) (wq i (Nat.lt_succ_iff.1 i.2))
    (wr' i (Nat.lt_succ_iff.1 i.2)) (wa i (Nat.lt_succ_iff.1 i.2)) (wb i (Nat.lt_succ_iff.1 i.2))
  choose F3 F3w F3e using h3
  let F : ((Σ s : P.faces, (s.1 ⊕ Fin 4)) ⊕ (Fin 3 × Bool)) ⊕ (Fin (n + 1) × (Fin 3 × Bool)) →
      Fin 4 → ℝ := Sum.elim (Sum.elim (fun p => F1 p.1 p.2) F2) (fun p => F3 p.1 p.2)
  have Fw : ∀ i l, Wt Q (simpW k) (F i l) := by
    rintro ((⟨s, i⟩ | i) | ⟨i, j⟩) l
    exacts [F1w s i l, F2w i l, F3w i j l]
  obtain ⟨C, C1, C2⟩ := exists_planes Fw
  refine ⟨_, inferInstance, C, C1, ?_, ?_, fun s hs => ?_, fun i hi => ?_⟩
  · have e0 : Fintype.card P.faces = P.faces.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have e1 : Fintype.card (Σ s : P.faces, (s.1 ⊕ Fin 4)) ≤ 8 * P.faces.ncard := by
      rw [Fintype.card_sigma, ← e0]
      calc ∑ s : P.faces, Fintype.card (s.1 ⊕ Fin 4) ≤ ∑ _s : P.faces, 8 :=
            Finset.sum_le_sum fun s _ => by
              rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
              have := card_le_four s.2
              omega
        _ = 8 * Fintype.card P.faces := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have e2 : Fintype.card (((Σ s : P.faces, (s.1 ⊕ Fin 4)) ⊕ (Fin 3 × Bool)) ⊕
        (Fin (n + 1) × (Fin 3 × Bool))) =
        Fintype.card (Σ s : P.faces, (s.1 ⊕ Fin 4)) + 6 + (n + 1) * 6 := by
      simp [Fintype.card_sum, Fintype.card_prod]
    rw [e2]
    have := (Nat.cast_le (α := ℝ)).2 e1
    push_cast at this ⊢
    linarith
  · rw [← box_wall hr]
    exact (cellClosed_box C2 (fun p => Sum.inl (Sum.inr p)) F2e).1
  · have es : convexHull ℝ (s : Set (Sp 3)) =
        (⋂ v : s, {y | 0 ≤ affFn (F (Sum.inl (Sum.inl ⟨⟨s, hs⟩, Sum.inl v⟩))) y}) ∩
        ⋂ j : Fin 4, {y | affFn (F (Sum.inl (Sum.inl ⟨⟨s, hs⟩, Sum.inr j⟩))) y = 0} := by
      ext y
      rw [F1e ⟨s, hs⟩ y, mem_inter_iff, mem_iInter, mem_iInter]
      rfl
    rw [es]
    exact (CellClosed.iInter fun v => (C2 _).2.1).inter (CellClosed.iInter fun j => (C2 _).2.2)
  · have hbox := cellClosed_box (o := boxO (q i) (a i) (b i)) (ρ := boxR (r' i) (a i) (b i)) C2
      (fun p => Sum.inr (⟨i, Nat.lt_succ_of_le hi⟩, p)) (F3e ⟨i, Nat.lt_succ_of_le hi⟩)
    exact ⟨box_wall (hr' i hi) ▸ hbox.1, hbox.2.1 2 true, hbox.2.2⟩

variable {T T' : ℕ → SimplicialComplex ℝ (Sp 3)} {N R₀ δ r : ℝ} {c : Sp 2}
  {v : ℕ → Sp 3} {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {n : ℕ}

theorem simpW_le_towW (k : ℕ) : simpW k ≤ towW (coordW k) := by
  have h := winW_le_towW (coordW k)
  have hk : k ≤ coordW k := by unfold coordW; omega
  unfold winW at h
  unfold simpW
  generalize coordW k = m at *
  omega

/-- **Steps 3 and 4 of Section 4 of [Alex] for rational data, without assumptions on planes.** The
vertices of the triangulations and of the sphere and the parameters of the windows are rational of
weight `k`. The integral planes of `IsTower.remove_vertices` are produced. -/
theorem IsTower.remove_vertices_rat {P T₀ : SimplicialComplex ℝ (Sp 3)}
    (h : IsTower P.space T T' N R₀ δ c r v q r' a b n) {lo hi : ℝ} (hlo : lo < a 0)
    (hhi : b n < hi) (I : Finset ℕ) (hI : ∀ i ∈ I, i ≤ n) {Q₀ Q : ℝ} {k : ℕ} (hQ₀ : 1 ≤ Q₀)
    (hT : ∀ i ≤ n, ∀ s ∈ (T i).faces, ∀ w ∈ s, ∀ l, Wt Q₀ k (w l))
    (hT' : ∀ i < n, ∀ s ∈ (T' i).faces, ∀ w ∈ s, ∀ l, Wt Q₀ k (w l))
    (wP : ∀ s ∈ P.faces, ∀ w ∈ s, ∀ l, Wt Q₀ k (w l))
    (wc : ∀ i, Wt Q₀ k (c i)) (wr : Wt Q₀ k r) (wlo : Wt Q₀ k lo) (whi : Wt Q₀ k hi)
    (wv : ∀ i ≤ n, ∀ l, Wt Q₀ k (v i l)) (wq : ∀ i ≤ n, ∀ j, Wt Q₀ k (q i j))
    (wr' : ∀ i ≤ n, Wt Q₀ k (r' i)) (wa : ∀ i ≤ n, Wt Q₀ k (a i)) (wb : ∀ i ≤ n, Wt Q₀ k (b i))
    (hQ : towQ Q₀ (coordW k) N n ≤ Q) (hQn : 8 * (P.faces.ncard : ℝ) + 6 * (n + 2) ≤ Q)
    (hT₀ : T₀.faces.Finite) (sph : IsSphCx T₀ P)
    (hS : P.space ⊆ interior (wall (closedBall c r) lo hi))
    (hv : ∀ i ∈ I, ∃ T₀' P' : SimplicialComplex ℝ (Sp 3), T₀'.faces.Finite ∧ IsSphCx T₀' P' ∧
      P'.space = P.space ∧ {v i} ∈ P'.faces ∧
      ∀ s ∈ P'.faces, (convexHull ℝ (s : Set (Sp 3)) ∩
        wall (closedBall (q i) (r' i)) (a i) (b i)).Nonempty → v i ∈ s)
    (hδ : Real.exp (-imgN Q (towR N R₀ δ n)) ≤ δ)
    (hR₀ : R₀ ≤ Real.exp (imgN Q (towR N R₀ δ n))) :
    ∃ (H : Sp 3 → Sp 3) (T₁ S₁ S' : SimplicialComplex ℝ (Sp 3)),
      IsDist (towR N R₀ δ n) H (wall (closedBall c r) lo hi) (wall (closedBall c r) lo hi) ∧
      (∀ x ∈ wall (closedBall c r) lo hi, H x 2 = x 2) ∧
      (∀ i ≤ n, IsWinMap (T i) c r (v i) (q i) (r' i) (a i) (b i) H ∧
        IsDist (winConst N R₀ δ) H (wall (closedBall c r) (a i) (b i))
          (wall (closedBall c r) (a i) (b i))) ∧
      (∀ i < n, IsBand (closedBall c r)
        (H '' (P.space ∩ wall (closedBall c r) (b i) (a (i + 1)))) (b i) (a (i + 1))
        ((a (i + 1) - b i) / 4) (bandC' N R₀ δ)) ∧
      Good T₁ (imgN Q (towR N R₀ δ n)) (towR N R₀ δ n * (96 * (48 * Q ^ 6) ^ 5)) ∧
      T₁.space = wall (closedBall c r) lo hi ∧
      (∀ s ∈ T₁.faces, ∀ w ∈ s, IsRat (192 * Q ^ 7) w) ∧
      IsSphCx T₁ S₁ ∧ S₁.space = H '' P.space ∧ S₁.space ⊆ interior T₁.space ∧
      IsSides S₁.space (inside S₁.space) ∧ IsSphCx T₁ S' ∧ S'.space ⊆ interior T₁.space ∧
      S'.space = (S₁.space \ ⋃ i ∈ I,
          box (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i)) Finset.univ) ∪
        (inside S₁.space ∩ ⋃ i ∈ I,
          boxBd (boxO (q i) (a i) (b i)) (boxR (r' i) (a i) (b i))) ∧
      ∀ L : ℝ, Filled (Dbl ℝ) (bdConst (imgN Q (towR N R₀ δ n))) L (inside S'.space) S'.space →
        Filled (Dbl ℝ) (bdConst (imgN Q (towR N R₀ δ n)))
          (Real.exp (40000200 * imgN Q (towR N R₀ δ n) ^ 2 * I.card) * L)
          (inside S₁.space) S₁.space := by
  have hr' : ∀ i ≤ n, 0 ≤ r' i := fun i hi => by
    have w := h.win i hi
    linarith [w.near 0, abs_nonneg (hor (v i) 0 - q i 0), w.pos]
  have hr : 0 ≤ r := by
    have w := h.win 0 (Nat.zero_le n)
    linarith [w.inside 0, abs_nonneg (q 0 0 - c 0), hr' 0 (Nat.zero_le n)]
  obtain ⟨σ, _, C, C1, C2, cA, cP, cB⟩ := exists_tower_planes hQ₀ (hT₀.subset sph.sub) wP hr
    wc wr wlo whi hr' wq wr' wa wb
  -- the bound on the planes follows from the bound on the map
  have W1 : (1 : ℝ) ≤ 2 * Q₀ := by linarith
  have hp : (2 * Q₀) ^ simpW k ≤ (2 * Q₀) ^ towW (coordW k) :=
    pow_le_pow_right₀ W1 (simpW_le_towW k)
  have hp0 : (1 : ℝ) ≤ (2 * Q₀) ^ simpW k / 2 := by
    have k1 : 1 ≤ simpW k := by unfold simpW; omega
    have : (2 * Q₀) ^ 1 ≤ (2 * Q₀) ^ simpW k := pow_le_pow_right₀ W1 k1
    rw [pow_one] at this
    linarith
  have hC : ((2 * Q₀) ^ simpW k / 2) ^ 4 ≤ Q := by
    refine le_trans ?_ ((le_max_right _ _).trans hQ)
    calc ((2 * Q₀) ^ simpW k / 2) ^ 4 ≤ ((2 * Q₀) ^ simpW k / 2) ^ 12 :=
          pow_le_pow_right₀ hp0 (by norm_num)
      _ ≤ ((2 * Q₀) ^ towW (coordW k) / 2) ^ 12 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 12
  exact h.remove_vertices hlo hhi I hI hQ₀
    (RatTower.of_vertices hQ₀ hT hT' wc wr wv wq wr' wa wb) hQ hT₀ sph hS
    (fun i l => (C1 i l).trans hC) (C2.trans hQn) cA cP cB hv hδ hR₀

end DetCofPos.Alexander
