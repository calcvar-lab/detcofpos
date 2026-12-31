import DetCofPos.Sel.GridPot

/-!
# The filling given by a topological sphere separates

Let `S` be locally constant outside the compact set `F` of a `GridTop`. A lattice point of an edge
that is not a point of the pattern corresponds to the points of the same edge that have the same
position with respect to the points of `F` (`GridTop.Cmp`).

* `GridTop.exists_net`: for a topological sphere `F`, there is a finite set `N` of lattice points,
  without first cohomology, in the cubes that meet `F`, and a function on the complement of `N`,
  constant along the axes, with the value `S (v / n)` at each vertex `mm w * v`.

This ends step (B4) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set Topology

namespace DetCofPos

theorem loc_np' (m : ℤ) (z : Lat) (k : Fin 3) (σ : Fin 4) {p : ℤ} (h0 : 0 ≤ p) (h1 : p ≤ m)
    (hm : 0 < m) :
    loc m z (np m (fe z k σ).1 (fe z k σ).2 p) = bdL (fi k) (fj k) m (qv m σ p) := by
  have h2 := fi_ne_fj k
  funext l
  fin_cases σ <;> simp only [loc, np, fe, qv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, bdL] <;>
    by_cases a : l = fi k <;> by_cases b : l = fj k <;>
    first
    | exact absurd (a.symm.trans b) h2
    | (simp only [up_val, a, b, h2, h2.symm, if_true, if_false, mul_add, mul_one, bdX, bdY]
       omega)

theorem qv_qv (m : ℤ) {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ 4 * m) :
    ∃ σ p, 0 ≤ p ∧ p ≤ m ∧ qv m σ p = a := by
  by_cases a1 : a ≤ m
  · exact ⟨0, a, h0, a1, rfl⟩
  by_cases a2 : a ≤ 2 * m
  · exact ⟨1, a - m, by omega, by omega, by simp [qv]⟩
  by_cases a3 : a ≤ 3 * m
  · exact ⟨2, 3 * m - a, by omega, by omega, by simp [qv]⟩
  · exact ⟨3, 4 * m - a, by omega, by omega, by simp [qv]⟩

/-- The parameters of two points in different sides. -/
theorem cmp_sides {m : ℤ} {σ' σ : Fin 4} (hs : σ' ≠ σ) {r p : ℤ} (r0 : 0 < r) (r1 : r < m)
    (p0 : 0 < p) (p1 : p < m) {τ τ' : ℝ} (h : τ ∈ Ioo (0 : ℝ) 1) (h' : τ' ∈ Ioo (0 : ℝ) 1) :
    qv m σ' r ≠ qv m σ p ∧ (qv m σ' r < qv m σ p ↔ bdTh σ' τ < bdTh σ τ') := by
  obtain ⟨a0, a1⟩ := h
  obtain ⟨b0, b1⟩ := h'
  rcases lt_or_gt_of_ne hs with hl | hl
  · have h1 : qv m σ' r < qv m σ p := by
      revert hl; fin_cases σ' <;> fin_cases σ <;> simp [qv] <;> omega
    have h2 : bdTh σ' τ < bdTh σ τ' := by
      have : ((σ' : ℕ) : ℝ) + 1 ≤ ((σ : ℕ) : ℝ) := by exact_mod_cast hl
      simp only [bdTh]; linarith
    exact ⟨h1.ne, iff_of_true h1 h2⟩
  · have h1 : qv m σ p < qv m σ' r := by
      revert hl; fin_cases σ' <;> fin_cases σ <;> simp [qv] <;> omega
    have h2 : bdTh σ τ' < bdTh σ' τ := by
      have : ((σ : ℕ) : ℝ) + 1 ≤ ((σ' : ℕ) : ℝ) := by exact_mod_cast hl
      simp only [bdTh]; linarith
    exact ⟨h1.ne', iff_of_false h1.not_gt h2.not_gt⟩

/-- The parameters of a point in a side and of a corner. -/
theorem cmp_level {m : ℤ} (hm : 0 < m) {σ' σ : Fin 4} {q : ℤ}
    (h : (σ' : ℕ) * m < q ∧ q < ((σ' : ℕ) + 1) * m) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    q ≠ (σ : ℕ) * m ∧ (q < (σ : ℕ) * m ↔ bdTh σ' τ < bdTh σ 0) := by
  rcases lt_or_ge σ' σ with hl | hl
  · have a : (((σ' : ℕ) : ℤ) + 1) * m ≤ ((σ : ℕ) : ℤ) * m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hm.le
    have b : ((σ' : ℕ) : ℝ) + 1 ≤ ((σ : ℕ) : ℝ) := by exact_mod_cast hl
    exact ⟨by omega, iff_of_true (by omega) (by simp only [bdTh]; linarith)⟩
  · have a : ((σ : ℕ) : ℤ) * m ≤ ((σ' : ℕ) : ℤ) * m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hm.le
    have b : ((σ : ℕ) : ℝ) ≤ ((σ' : ℕ) : ℝ) := by exact_mod_cast hl
    exact ⟨by omega, iff_of_false (by omega) (by simp only [bdTh]; linarith)⟩

namespace GridTop

variable {n w : ℕ} (𝓣 : GridTop n w)

/-- A lattice point of an edge and a point of the same edge, outside `F`, with the same position
with respect to the points of `F`. -/
def Cmp (x : Lat) (P : Sp 3) : Prop := ∃ z i p t, 0 ≤ p ∧ p ≤ mm w ∧ x = np (mm w) z i p ∧
  P = gp n z i t ∧ (p = 0 → t = 0) ∧ (p = mm w → t = 1) ∧ (0 < p → p < mm w → t ∈ Ioo (0 : ℝ) 1) ∧
  P ∉ 𝓣.F ∧ ∀ t' ∈ 𝓣.Ed z i, 𝓣.pos z i t' ≠ p ∧ (𝓣.pos z i t' < p ↔ t' < t)

theorem exists_cmp {z x : Lat} {k : Fin 3} (hx : loc (mm w) z x ∈ Lay (fI k) (mm w) 0)
    (hN : x ∉ 𝓣.N1) : ∃ P, 𝓣.Cmp x P := by
  classical
  have hm := mm_pos w
  obtain ⟨a, a0, a1, ha⟩ := exists_bdL (fi_ne_fj k) hm hx
  obtain ⟨σ, p, p0, p1, rfl⟩ := qv_qv (mm w) a0 a1.le
  rw [← loc_np' (mm w) z k σ p0 p1 hm] at ha
  have hx' : x = np (mm w) (fe z k σ).1 (fe z k σ).2 p := by
    rw [← unl_loc (mm w) z x, ← ha, unl_loc]
  generalize (fe z k σ).1 = z' at hx'
  generalize (fe z k σ).2 = i at hx'
  have hp : ∀ t' ∈ 𝓣.Ed z' i, 𝓣.pos z' i t' ≠ p := fun t' ht' e =>
    hN ⟨z', i, t', ht', by rw [e]; exact hx'⟩
  by_cases e0 : p = 0
  · refine ⟨_, z', i, p, 0, p0, p1, hx', rfl, fun _ => rfl, fun h => by omega,
      fun h _ => by omega, ?_, fun t' ht' => ⟨hp t' ht', ?_⟩⟩
    · convert 𝓣.vert z' using 2; funext l; simp [gp]
    · have := 𝓣.pos_mem' ht'
      exact iff_of_false (by omega) (not_lt.2 ht'.1.1.le)
  by_cases e1 : p = mm w
  · refine ⟨_, z', i, p, 1, p0, p1, hx', rfl, fun h => absurd h e0, fun _ => rfl,
      fun _ h => by omega, ?_, fun t' ht' => ⟨hp t' ht', ?_⟩⟩
    · convert 𝓣.vert (up z' i) using 2; funext l; simp only [gp]; rw [up_cast]
    · have := 𝓣.pos_mem' ht'
      exact iff_of_true (by omega) ht'.1.2
  · let E := (𝓣.finite_Ed z' i).toFinset
    have mE : ∀ t, t ∈ E ↔ t ∈ 𝓣.Ed z' i := fun t => (𝓣.finite_Ed z' i).mem_toFinset
    obtain ⟨t, h1, h2⟩ := Order.exists_between_finsets
      (insert 0 (E.filter fun t => 𝓣.pos z' i t < p))
      (insert 1 (E.filter fun t => p < 𝓣.pos z' i t)) (by
        intro u hu v hv
        rcases Finset.mem_insert.1 hu with rfl | hu <;>
          rcases Finset.mem_insert.1 hv with rfl | hv
        · exact zero_lt_one
        · exact ((mE _).1 (Finset.mem_filter.1 hv).1).1.1
        · exact ((mE _).1 (Finset.mem_filter.1 hu).1).1.2
        · obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
          obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
          by_contra hcon
          rcases (not_lt.1 hcon).lt_or_eq with h | h
          · have := 𝓣.pos_lt ((mE _).1 v1) h; omega
          · rw [h] at v2; omega)
    have t0 : 0 < t := h1 0 (Finset.mem_insert_self _ _)
    have t1 : t < 1 := h2 1 (Finset.mem_insert_self _ _)
    have side : ∀ t' ∈ 𝓣.Ed z' i, (𝓣.pos z' i t' < p ∧ t' < t) ∨ (p < 𝓣.pos z' i t' ∧ t < t') := by
      intro t' ht'
      rcases lt_or_gt_of_ne (hp t' ht') with h | h
      · exact Or.inl ⟨h, h1 t' (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨(mE _).2 ht', h⟩))⟩
      · exact Or.inr ⟨h, h2 t' (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨(mE _).2 ht', h⟩))⟩
    refine ⟨_, z', i, p, t, p0, p1, hx', rfl, fun h => absurd h e0, fun h => absurd h e1,
      fun _ _ => ⟨t0, t1⟩, fun hF => ?_, fun t' ht' => ⟨hp t' ht', ?_⟩⟩
    · rcases side t ⟨⟨t0, t1⟩, hF⟩ with h | h <;> exact lt_irrefl _ h.2
    · rcases side t' ht' with h | h
      · exact iff_of_true h.1 h.2
      · exact iff_of_false (by omega) (not_lt.2 h.2.le)

/-- At a vertex, the corresponding point is the vertex. -/
theorem cmp_vertex {v : Lat} {P : Sp 3} (h : 𝓣.Cmp (fun l => mm w * v l) P) :
    P = fun l => (v l : ℝ) / n := by
  have hm := mm_pos w
  obtain ⟨z, i, p, t, p0, p1, hx, rfl, h0, h1, -⟩ := h
  have hl : ∀ l, l ≠ i → v l = z l := fun l hl => by
    have := congrFun hx l
    simp only [np, if_neg hl, add_zero] at this
    exact mul_left_cancel₀ hm.ne' this
  have hi := congrFun hx i
  simp only [np, if_true] at hi
  by_cases e0 : p = 0
  · have : v i = z i := mul_left_cancel₀ hm.ne' (by rw [hi, e0, add_zero])
    funext l
    simp only [gp]
    by_cases h : l = i
    · subst h; rw [if_pos rfl, h0 e0, this, add_zero]
    · rw [if_neg h, hl l h, add_zero]
  · have e1 : p = mm w := by
      by_contra e1
      rcases cell_eq (m := mm w) (a := z i) (b := v i) (u := p) (by omega) (by omega) p0
        (by omega) with h | h
      · rw [h] at hi; omega
      · omega
    have : v i = z i + 1 := mul_left_cancel₀ hm.ne' (by rw [hi, e1]; ring)
    funext l
    simp only [gp]
    by_cases h : l = i
    · subst h; rw [if_pos rfl, h1 e1, this]; push_cast; rfl
    · rw [if_neg h, hl l h, add_zero]

-- the goals after `simp` are equalities between identical conditionals
set_option linter.flexible false in
/-- **The parameters of two corresponding points on the boundary of a face.** -/
theorem cmp_face {z x : Lat} {k : Fin 3} {P : Sp 3} (hx : loc (mm w) z x ∈ Lay (fI k) (mm w) 0)
    (h : 𝓣.Cmp x P) : ∃ (a : ℤ) (θ : ℝ), (0 ≤ a ∧ a ≤ 4 * mm w) ∧ (0 ≤ θ ∧ θ ≤ 4) ∧
      loc (mm w) z x = bdL (fi k) (fj k) (mm w) a ∧ P = fp n z k (bdR θ) ∧
      ∀ p ∈ (𝓣.ft z k).E, (𝓣.ft z k).q p.1 p.2 ≠ a ∧
        ((𝓣.ft z k).q p.1 p.2 < a ↔ bdTh p.1 p.2 < θ) := by
  have hm := mm_pos w
  have hf := fi_ne_fj k
  obtain ⟨z', i, p, t, p0, p1, hx', rfl, h0, h1, h01, hPF, hE⟩ := id h
  by_cases hp : 0 < p ∧ p < mm w
  · -- inside an edge
    obtain ⟨σ, hσ⟩ := exists_side hp.1 hp.2 (by rw [← hx']; exact hx.1)
    have ht := h01 hp.1 hp.2
    have ht' := rv_mem (σ := σ) ht
    have e1 := loc_np (mm w) z k σ hp.1 hp.2
    rw [hσ] at e1
    refine ⟨qv (mm w) σ p, bdTh σ (rv σ t), ?_, ?_, by rw [hx']; exact e1, ?_, ?_⟩
    · fin_cases σ <;> simp [qv] <;> omega
    · have := ht'.1; have := ht'.2
      fin_cases σ <;> simp [bdTh] at * <;> constructor <;> linarith
    · rw [bdR_bdTh σ ⟨ht'.1.le, ht'.2.le⟩, fp_edgePt, hσ, rv_rv]
    · rintro ⟨σ', τ⟩ hp'
      have e2 := 𝓣.mem_E.1 hp'
      have e3 := 𝓣.pos_mem' e2
      have e4 := hp'.1
      simp only at e2 e3 e4
      simp only [ft]
      by_cases hs : σ' = σ
      · subst hs
        rw [hσ] at e2 e3 ⊢
        obtain ⟨g1, g2⟩ := hE _ e2
        have g3 : rv σ' τ ≠ t := fun h => hPF (h ▸ e2.2)
        generalize 𝓣.pos z' i (rv σ' τ) = r at *
        have g4 : p < r ↔ t < rv σ' τ := by
          constructor
          · intro h; exact lt_of_le_of_ne (not_lt.1 fun h' => by have := g2.2 h'; omega) g3.symm
          · intro h
            have : ¬ r < p := fun h' => lt_asymm h (g2.1 h')
            omega
        fin_cases σ'
        · simp only [qv, bdTh, rv, Fin.zero_eta, Matrix.cons_val_zero] at g2 ⊢
          exact ⟨g1, by rw [g2, add_lt_add_iff_left]⟩
        · simp only [qv, bdTh, rv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at g2 ⊢
          exact ⟨by omega, by rw [add_lt_add_iff_left, add_lt_add_iff_left, g2]⟩
        · simp only [qv, bdTh, rv, Fin.reduceFinMk, Matrix.cons_val] at g4 ⊢
          refine ⟨by omega, ?_⟩
          rw [add_lt_add_iff_left, sub_lt_sub_iff_left, g4]
          constructor <;> intro h <;> linarith
        · simp only [qv, bdTh, rv, Fin.reduceFinMk, Matrix.cons_val] at g4 ⊢
          refine ⟨by omega, ?_⟩
          rw [add_lt_add_iff_left, sub_lt_sub_iff_left, g4]
          constructor <;> intro h <;> linarith
      · generalize 𝓣.pos (fe z k σ').1 (fe z k σ').2 (rv σ' τ) = r at *
        exact cmp_sides hs e3.1 e3.2 hp.1 hp.2 e4 ht'
  · -- a corner of the face
    obtain ⟨v, hv, hP⟩ : ∃ v : Lat, x = (fun l => mm w * v l) ∧
        gp n z' i t = fun l => (v l : ℝ) / n := by
      have h2 : p = 0 ∨ p = mm w := by omega
      rcases h2 with h2 | h2
      · refine ⟨z', ?_, ?_⟩
        · rw [hx', h2]; funext l; simp [np]
        · rw [h0 h2]; funext l; simp [gp]
      · refine ⟨up z' i, ?_, ?_⟩
        · rw [hx', h2]; funext l; simp only [np, up_val]; split_ifs <;> ring
        · rw [h1 h2]; funext l; simp only [gp]; rw [up_cast]
    rw [hv] at hx
    have hr := fun l => InB.range hx.1 hm.le l
    have hk := InB.out hx.1 (i := k) fun h => mem_fI.1 h rfl
    simp only [loc] at hr hk
    have vk : v k = z k := mul_left_cancel₀ hm.ne' (by omega)
    have vl : ∀ l, v l = z l ∨ v l = z l + 1 := fun l => by
      have := hr l
      exact (cell_eq (m := mm w) (a := v l) (b := z l) (u := 0) (by omega) (by omega) le_rfl hm).imp
        id And.left
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin 4,
        v = ![z, up z (fi k), up (up z (fj k)) (fi k), up z (fj k)] σ := by
      have ext3 : ∀ u : Lat, v k = u k → v (fi k) = u (fi k) → v (fj k) = u (fj k) → v = u :=
        fun u a b c => funext fun l => by
          rcases fin3_dir k l with h | h | h <;> rw [h] <;> assumption
      have n1 := (fi_ne k).symm
      have n2 := (fj_ne k).symm
      rcases vl (fi k) with a | a <;> rcases vl (fj k) with b | b
      · exact ⟨0, ext3 _ vk a b⟩
      · refine ⟨3, ext3 _ ?_ ?_ ?_⟩ <;> simp [up_val, n2, hf, vk, a, b]
      · refine ⟨1, ext3 _ ?_ ?_ ?_⟩ <;> simp [up_val, n1, hf.symm, vk, a, b]
      · refine ⟨2, ext3 _ ?_ ?_ ?_⟩ <;> simp [up_val, n1, n2, hf, hf.symm, vk, a, b]
    have x1 : x = np (mm w) (fe z k σ).1 (fe z k σ).2 (![0, 0, mm w, mm w] σ) := by
      rw [hv, hσ]
      funext l
      fin_cases σ <;> simp [np, fe, up_val, mul_add] <;>
        first | exact ite_self _ | congr
    have x2 : gp n z' i t = gp n (fe z k σ).1 (fe z k σ).2 (rv σ 0) := by
      rw [hP, hσ]
      funext l
      fin_cases σ <;> simp [gp, fe, rv, up_cast]
    have x3 : loc (mm w) z x = bdL (fi k) (fj k) (mm w) (qv (mm w) σ (![0, 0, mm w, mm w] σ)) := by
      rw [x1]
      refine loc_np' (mm w) z k σ ?_ ?_ hm <;> fin_cases σ <;> simp <;> omega
    refine ⟨_, bdTh σ 0, ?_, ?_, x3, ?_, ?_⟩
    · fin_cases σ <;> simp [qv] <;> omega
    · fin_cases σ <;> simp [bdTh] <;> norm_num
    · rw [x2, bdR_bdTh σ ⟨le_rfl, zero_le_one⟩, fp_edgePt]
    · rintro ⟨σ', τ⟩ hp'
      have e3 := 𝓣.pos_mem' (𝓣.mem_E.1 hp')
      obtain ⟨v0, v1⟩ := hp'.1
      simp only at e3 v0 v1
      simp only [ft]
      generalize 𝓣.pos (fe z k σ').1 (fe z k σ').2 (rv σ' τ) = r at *
      have b1 : (σ' : ℕ) * mm w < qv (mm w) σ' r ∧ qv (mm w) σ' r < ((σ' : ℕ) + 1) * mm w := by
        fin_cases σ' <;> simp [qv] <;> omega
      have b2 : qv (mm w) σ (![0, 0, mm w, mm w] σ) = (σ : ℕ) * mm w := by
        fin_cases σ <;> simp [qv] <;> omega
      rw [b2]
      exact cmp_level hm b1 v0 v1

/-- **The label of the lattice points of the edges.** -/
theorem cmp_label {S : Sp 3 → ZMod 2} (hS : ContinuousOn S 𝓣.Fᶜ) {z x y : Lat} {k : Fin 3}
    {P P' : Sp 3} (hx : loc (mm w) z x ∈ Lay (fI k) (mm w) 0)
    (hy : loc (mm w) z y ∈ Lay (fI k) (mm w) 0) (h : 𝓣.Cmp x P) (h' : 𝓣.Cmp y P')
    (hc : ∀ c, Conn (Lay (fI k) (mm w) 0 \ (𝓣.faces.Q z k).Γ c) (loc (mm w) z x)
      (loc (mm w) z y)) : S P = S P' := by
  obtain ⟨a, θ, ha, hθ, e1, rfl, ca⟩ := 𝓣.cmp_face hx h
  obtain ⟨b, θ', hb, hθ', e1', rfl, cb⟩ := 𝓣.cmp_face hy h'
  have nF : ∀ {x P}, 𝓣.Cmp x P → P ∉ 𝓣.F := fun h => by
    obtain ⟨z, i, p, t, -, -, -, rfl, -, -, -, h, -⟩ := h; exact h
  refine (𝓣.ft z k).label (fi_ne_fj k) (χ := fun u => S (fp n z k u)) ?_ ha hb hθ hθ'
    (fun h1 => nF h h1.2) (fun h1 => nF h' h1.2) ca cb fun C => ?_
  · refine hS.comp (continuous_fp n z k).continuousOn ?_
    rintro u ⟨h1, h2⟩ h3
    exact h2 ⟨h1, h3⟩
  · have := hc C
    rw [e1, e1'] at this
    exact this

theorem vertex_not_N1 (v : Lat) : (fun l => mm w * v l) ∉ 𝓣.N1 := by
  have hm := mm_pos w
  rintro ⟨z, i, t, ht, hz⟩
  have hp := 𝓣.pos_mem' ht
  have := congrFun hz i
  simp only [np, if_true] at this
  rcases cell_eq (m := mm w) (a := z i) (b := v i) (u := 𝓣.pos z i t) (by omega) (by omega)
    hp.1.le hp.2 with h | h
  · rw [h] at this; omega
  · omega

theorem vertex_lay (w : ℕ) (v : Lat) (k : Fin 3) :
    loc (mm w) v (fun l => mm w * v l) ∈ Lay (fI k) (mm w) 0 := by
  have hm := mm_pos w
  have e0 : loc (mm w) v (fun l => mm w * v l) = 0 := by funext l; simp [loc]
  rw [e0]
  refine ⟨fun l => ?_, fi k, mem_fI.2 (fi_ne k), Or.inl (by simp)⟩
  split_ifs <;> simp [hm.le]

/-- **The filling separates.** -/
theorem exists_label {S : Sp 3 → ZMod 2} (hS : ContinuousOn S 𝓣.Fᶜ)
    {e : ∀ z, Comps (𝓣.faces.cube z).B → ℤ} (he : 𝓣.faces.IsDep e) :
    ∃ χ : Lat → ZMod 2, LocF (𝓣.faces.N e)ᶜ χ ∧
      ∀ v : Lat, χ (fun l => mm w * v l) = S fun l => (v l : ℝ) / n := by
  classical
  have hm := mm_pos w
  let χ : Lat → ZMod 2 := fun x => if h : ∃ P, 𝓣.Cmp x P then S h.choose else 0
  have hχ : ∀ {z k x P}, loc (mm w) z x ∈ Lay (fI k) (mm w) 0 → x ∉ 𝓣.N1 → 𝓣.Cmp x P →
      χ x = S P := by
    intro z k x P hx hN hP
    have h : ∃ P, 𝓣.Cmp x P := ⟨P, hP⟩
    simp only [χ, dif_pos h]
    refine 𝓣.cmp_label hS hx hx h.choose_spec hP fun c => Conn.refl _ _
  obtain ⟨χ', h1, h2⟩ := GridFaces.exists_grid_label he (χ := χ) (by
    intro z k x y hx hy hxN hyN hc
    obtain ⟨P, hP⟩ := 𝓣.exists_cmp hx hxN
    obtain ⟨P', hP'⟩ := 𝓣.exists_cmp hy hyN
    rw [hχ hx hxN hP, hχ hy hyN hP']
    exact 𝓣.cmp_label hS hx hy hP hP' hc)
  refine ⟨χ', h1, fun v => ?_⟩
  have hx := vertex_lay w v 0
  have hN := 𝓣.vertex_not_N1 v
  obtain ⟨P, hP⟩ := 𝓣.exists_cmp hx hN
  rw [h2 v 0 _ hx hN, hχ hx hN hP, 𝓣.cmp_vertex hP]

/-- The vertices of the cubes are not in the filling. -/
theorem vertex_not_N {e : ∀ z, Comps (𝓣.faces.cube z).B → ℤ} (he : 𝓣.faces.IsDep e) (v : Lat) :
    (fun l => mm w * v l) ∉ 𝓣.faces.N e := by
  have hm := mm_pos w
  intro h
  have e0 : loc (mm w) v (fun l => mm w * v l) = 0 := by funext l; simp [loc]
  have hL : loc (mm w) v (fun l => mm w * v l) ∈ Lay Finset.univ (mm w) 0 := by
    rw [e0]; exact ⟨fun l => by simp [hm.le], 0, Finset.mem_univ _, Or.inl rfl⟩
  have hB := (GridFaces.mem_N_boundary he hL).1 h
  have o : loc (mm w) v (fun l => mm w * v l) ∈ OnF (mm w) ((0 : Fin 3), false) := by
    rw [e0]; exact ⟨fun l => by simp [hm.le], by simp⟩
  obtain ⟨c, hc⟩ := (𝓣.faces.mem_B o).1 hB
  have hL' := vertex_lay w v 0
  exact 𝓣.vertex_not_N1 v ((𝓣.faces.edge v 0 _ hL').1
    ⟨c, (Pattern.P_boundary (𝓣.faces.hd v 0) hL').1 hc⟩)

/-- The filling is contained in the cubes that meet `F`. -/
theorem N_sub {e : ∀ z, Comps (𝓣.faces.cube z).B → ℤ} {x : Lat} (hx : x ∈ 𝓣.faces.N e) :
    ∃ z, loc (mm w) z x ∈ InB Finset.univ (mm w) 0 ∧ (𝓣.F ∩ gridCube n z).Nonempty := by
  obtain ⟨z, C, hC⟩ := hx
  refine ⟨z, GridFaces.PC_sub hC, ?_⟩
  obtain ⟨y, hy⟩ := C.ne
  have hyB := C.sub hy
  obtain ⟨s, hs⟩ := CubeFaces.exists_onF ((𝓣.faces.cube z).B_sub hyB)
  rw [← loc_unl (mm w) z y] at hs hyB
  obtain ⟨c, -⟩ := (𝓣.faces.mem_B hs).1 hyB
  obtain ⟨p, hp, e⟩ := (show (𝓣.ft (fz z s) s.1).Cp from c).2
  exact ⟨_, hp.2.2, fp_mem_cube 𝓣.hn z s hp.2.1⟩

/-- **The discrete copy of a topological sphere.** -/
theorem exists_net {ρ : ℝ} (hρ : 0 < ρ) {f : Sp 3 → Sp 3} (hf : ContinuousOn f (sph ρ))
    (hi : InjOn f (sph ρ)) (hF : 𝓣.F = f '' sph ρ) {S : Sp 3 → ZMod 2}
    (hS : ContinuousOn S 𝓣.Fᶜ) :
    ∃ (N : Set Lat) (χ : Lat → ZMod 2), KTriv N ∧ LocF Nᶜ χ ∧
      (∀ v : Lat, (fun l => mm w * v l) ∉ N ∧
        χ (fun l => mm w * v l) = S fun l => (v l : ℝ) / n) ∧
      ∀ x ∈ N, ∃ z, (∀ l, mm w * z l ≤ x l ∧ x l ≤ mm w * (z l + 1)) ∧
        (𝓣.F ∩ gridCube n z).Nonempty := by
  obtain ⟨e, he⟩ := 𝓣.exists_dep
  obtain ⟨χ, h1, h2⟩ := 𝓣.exists_label hS he
  refine ⟨𝓣.faces.N e, χ, 𝓣.kTriv hρ hf hi hF he, h1, fun v => ⟨𝓣.vertex_not_N he v, h2 v⟩,
    fun x hx => ?_⟩
  obtain ⟨z, h3, h4⟩ := 𝓣.N_sub hx
  refine ⟨z, fun l => ?_, h4⟩
  have := InB.in h3 (Finset.mem_univ l)
  simp only [loc] at this
  constructor
  · omega
  · rw [mul_add, mul_one]; omega

end GridTop

end DetCofPos
