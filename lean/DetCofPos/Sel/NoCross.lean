import DetCofPos.Sel.SphereCocycle

/-!
# Two disjoint connected sets of a square do not cross

`no_cross`: let `K` and `K'` be disjoint compact connected subsets of the unit square. If `K`
contains two points `c`, `d` of the boundary and `K'` contains two points `a`, `b` of the boundary,
then `c`, `d` do not separate `a` from `b` on the boundary. The statement is given with the
parameter `σ + τ` of the boundary, where `σ` is the side and `τ` the position on the side; the
corners are excluded.

The proof uses only that the cocycles modulo two of a square are trivial. Two disjoint paths `γ`,
`γ'` give a map `γ s - γ' t` from the square to the plane without the origin, and the two closed
sets where one coordinate of this map vanishes are disjoint.

This is a part of step (4b) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set Topology Metric

namespace DetCofPos

/-- A function that is locally constant outside two disjoint closed sets of the square is the sum of
a function that is locally constant outside the first one and of a function that is locally constant
outside the second one. -/
theorem exists_split {C C' : Set (ℝ × ℝ)} (hC : IsClosed C) (hC' : IsClosed C')
    (hd : Disjoint C C') {χ : ℝ × ℝ → ZMod 2}
    (hχ : ContinuousOn χ (rect 0 1 0 1 \ (C ∪ C'))) :
    ∃ s s' : ℝ × ℝ → ZMod 2, ContinuousOn s (rect 0 1 0 1 \ C) ∧
      ContinuousOn s' (rect 0 1 0 1 \ C') ∧
      ∀ z ∈ rect 0 1 0 1, z ∉ C → z ∉ C' → s z + s' z = χ z := by
  classical
  set A : Bool → Set (ℝ × ℝ) := fun b => cond b Cᶜ C'ᶜ with hA
  have hAo : ∀ b, IsOpen (A b) := fun b => by
    cases b
    · exact hC'.isOpen_compl
    · exact hC.isOpen_compl
  have hD : Detects A := detects_of_isOpen hAo fun z => by
    by_cases hz : z ∈ C
    · exact ⟨false, fun h => disjoint_left.1 hd hz h⟩
    · exact ⟨true, hz⟩
  have hs : Solvable A (fun b b' z => if b = b' then 0 else χ z) (id '' rect 0 1 0 1) := by
    refine solvable_square hD continuousOn_id (injOn_id _) fun z _ => ?_
    rw [image_id]
    have main : ∀ (b : Bool), z ∈ A b → ∃ U ∈ 𝓝 z, Solvable A
        (fun b b' z => if b = b' then 0 else χ z) (U ∩ rect 0 1 0 1) := by
      intro b hb
      refine ⟨A b, (hAo b).mem_nhds hb, fun b' w => if b' = b then 0 else χ w, fun b' => ?_,
        fun b₁ b₂ w hw h1 h2 => ?_⟩
      · by_cases h : b' = b
        · simp only [if_pos h]; exact continuousOn_const
        · simp only [if_neg h]
          refine hχ.mono fun w hw => ⟨hw.2.2, ?_⟩
          have h3 : ∀ b, w ∈ A b := fun a => by
            by_cases ha : a = b
            · exact ha ▸ hw.2.1
            · have : a = b' := by revert h ha; cases a <;> cases b <;> cases b' <;> simp
              exact this ▸ hw.1
          rintro (h4 | h4)
          · exact h3 true h4
          · exact h3 false h4
      · by_cases e1 : b₁ = b <;> by_cases e2 : b₂ = b
        · simp [e1, e2]
        · simp [e1, e2, Ne.symm e2]
        · simp [e1, e2]
        · have : b₁ = b₂ := by revert e1 e2; cases b <;> cases b₁ <;> cases b₂ <;> simp
          simp only [if_neg e1, if_neg e2, if_pos this]; exact zmod_two_add_self _
    by_cases hz : z ∈ C
    · exact main false fun h => disjoint_left.1 hd hz h
    · exact main true hz
  rw [image_id] at hs
  obtain ⟨s, s1, s2⟩ := hs
  refine ⟨s true, s false, (s1 true).mono fun z hz => ⟨hz.2, hz.1⟩,
    (s1 false).mono fun z hz => ⟨hz.2, hz.1⟩, fun z hz h h' => ?_⟩
  have := s2 true false z hz h h'
  simpa using this

/-! ### Paths near a connected set of the square -/

/-- The nearest point of `[0, 1]`. -/
noncomputable def clamp1 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem abs_clamp1 {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) (x : ℝ) : |clamp1 x - k| ≤ |x - k| := by
  obtain ⟨h0, h1⟩ := hk
  unfold clamp1
  rcases le_total x 0 with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, abs_le]
    rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
  · rcases le_total x 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right zero_le_one, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

theorem clamp1_of_mem {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) : clamp1 k = k := by
  unfold clamp1; rw [min_eq_right hk.2, max_eq_right hk.1]

theorem clamp1_mem (x : ℝ) : clamp1 x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem isPreconnected_thickening {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (thickening δ K) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simpa using isPreconnected_empty
  · refine isPreconnected_of_forall x fun y hy => ?_
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 hy
    refine ⟨K ∪ ball z δ, union_subset (self_subset_thickening hδ K) fun w hw =>
      mem_thickening_iff.2 ⟨z, hz, hw⟩, Or.inl hx, Or.inr hyz,
      hK.union z hz (mem_ball_self hδ) (convex_ball z δ).isPreconnected⟩

/-- A path of the square near `K` between two points of `K`. -/
theorem exists_near_path {K : Set (ℝ × ℝ)} (hK : IsPreconnected K) (hR : K ⊆ rect 0 1 0 1) {δ : ℝ}
    (hδ : 0 < δ) {c d : ℝ × ℝ} (hc : c ∈ K) (hd : d ∈ K) :
    ∃ γ : ℝ → ℝ × ℝ, Continuous γ ∧ γ 0 = c ∧ γ 1 = d ∧
      ∀ s, γ s ∈ rect 0 1 0 1 ∧ γ s ∈ thickening δ K := by
  have h1 : IsPathConnected (thickening δ K) := isOpen_thickening.isConnected_iff_isPathConnected.1
    ⟨⟨c, self_subset_thickening hδ K hc⟩, isPreconnected_thickening hK hδ⟩
  obtain ⟨γ, hγ⟩ := h1.joinedIn c (self_subset_thickening hδ K hc) d
    (self_subset_thickening hδ K hd)
  have fix : ∀ z ∈ K, (clamp1 z.1, clamp1 z.2) = z := fun z hz =>
    Prod.ext (clamp1_of_mem (hR hz).1) (clamp1_of_mem (hR hz).2)
  have cc : Continuous clamp1 := by unfold clamp1; fun_prop
  refine ⟨fun s => (clamp1 (γ.extend s).1, clamp1 (γ.extend s).2), ?_, ?_, ?_,
    fun s => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have := γ.continuous_extend
    fun_prop
  · beta_reduce; rw [γ.extend_zero]; exact fix c hc
  · beta_reduce; rw [γ.extend_one]; exact fix d hd
  · exact clamp1_mem _
  · exact clamp1_mem _
  · obtain ⟨t, ht⟩ : γ.extend s ∈ range γ := by rw [← γ.extend_range]; exact mem_range_self s
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 (hγ t)
    refine mem_thickening_iff.2 ⟨z, hz, lt_of_le_of_lt ?_ hyz⟩
    rw [ht, Prod.dist_eq, Prod.dist_eq]
    exact max_le_max (by simpa [Real.dist_eq] using abs_clamp1 (hR hz).1 _)
      (by simpa [Real.dist_eq] using abs_clamp1 (hR hz).2 _)

/-! ### The boundary of the square -/

/-- The point at the position `τ` of the side `σ`. -/
def edgePt (σ : Fin 4) (τ : ℝ) : ℝ × ℝ := ![(τ, 0), (1, τ), (1 - τ, 1), (0, 1 - τ)] σ

/-- The parameter of the boundary. -/
def bdTh (σ : Fin 4) (τ : ℝ) : ℝ := (σ : ℕ) + τ

open Classical in
/-- `1` if the property holds, else `0`. -/
noncomputable def ind2 (P : Prop) : ZMod 2 := if P then 1 else 0

theorem ind2_pos {P : Prop} (h : P) : ind2 P = 1 := if_pos h
theorem ind2_neg {P : Prop} (h : ¬ P) : ind2 P = 0 := if_neg h

/-- The potentials on the half planes, when the first point is fixed on a side. -/
def eP : Fin 4 → Bool × Bool := ![(false, false), (false, true), (true, false), (false, false)]

/-- The potentials on the half planes, when the second point is fixed on a side. -/
def eQ : Fin 4 → Bool × Bool := ![(true, false), (false, false), (false, false), (false, true)]

/-- The comparison of the potentials `e` and `e'` at `v`. -/
noncomputable def cmp (e e' : Bool × Bool) (v : ℝ × ℝ) : ZMod 2 := by
  classical
  exact if v.1 ≠ 0 then ind2 (e.1 = true ∧ 0 < v.1) + ind2 (e'.1 = true ∧ 0 < v.1)
    else ind2 (e.2 = true ∧ 0 < v.2) + ind2 (e'.2 = true ∧ 0 < v.2)

set_option linter.flexible false in -- the cases of the sides are closed by `grind`
theorem corner_cmp (σ σ' : Fin 4) {τ τ' : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hτ' : τ' ∈ Ioo (0 : ℝ) 1)
    (hne : edgePt σ τ ≠ edgePt σ' τ') :
    cmp (eP σ) (eQ σ') (edgePt σ τ - edgePt σ' τ') =
      ind2 (bdTh σ τ < bdTh σ' τ') + ![1, 1, 0, 0] σ := by
  obtain ⟨h0, h1⟩ := hτ
  obtain ⟨h0', h1'⟩ := hτ'
  have one : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases σ <;> fin_cases σ' <;>
    simp [cmp, eP, eQ, edgePt, bdTh, ind2] at hne ⊢ <;> grind

/-- A continuous function on the part of a set where a condition holds, given by the sign of a
coordinate. -/
theorem continuousOn_ind2 {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    (b : Bool) (S : Set X) :
    ContinuousOn (fun z => ind2 (b = true ∧ 0 < f z)) (S \ {z | f z = 0}) := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hz' : f z ≠ 0 := hz.2
  rcases lt_or_gt_of_ne hz' with h | h
  · refine (continuousAt_const (y := (0 : ZMod 2))).congr ?_
    filter_upwards [hf.continuousAt.eventually_lt_const h] with w hw
    exact (ind2_neg fun h' => absurd h'.2 (not_lt.2 hw.le)).symm
  · refine (continuousAt_const (y := ind2 (b = true))).congr ?_
    filter_upwards [hf.continuousAt.eventually_const_lt h] with w hw
    simp [ind2, hw]

set_option linter.flexible false in -- the cases of the sides are closed by `grind`
theorem fix_eP (σ : Fin 4) (τ : ℝ) {w : ℝ × ℝ} (hw : w ∈ rect 0 1 0 1)
    (h1 : (edgePt σ τ - w).1 ≠ 0) (h2 : (edgePt σ τ - w).2 ≠ 0) :
    ind2 (0 < (edgePt σ τ - w).1) * ind2 (0 < (edgePt σ τ - w).2) =
      ind2 ((eP σ).1 = true ∧ 0 < (edgePt σ τ - w).1) +
        ind2 ((eP σ).2 = true ∧ 0 < (edgePt σ τ - w).2) := by
  obtain ⟨x, y⟩ := w
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hw
  simp only at hx hx' hy hy'
  fin_cases σ <;> simp [eP, edgePt, ind2] at h1 h2 ⊢ <;> grind

set_option linter.flexible false in -- the cases of the sides are closed by `grind`
theorem fix_eQ (σ : Fin 4) (τ : ℝ) {w : ℝ × ℝ} (hw : w ∈ rect 0 1 0 1)
    (h1 : (w - edgePt σ τ).1 ≠ 0) (h2 : (w - edgePt σ τ).2 ≠ 0) :
    ind2 (0 < (w - edgePt σ τ).1) * ind2 (0 < (w - edgePt σ τ).2) =
      ind2 ((eQ σ).1 = true ∧ 0 < (w - edgePt σ τ).1) +
        ind2 ((eQ σ).2 = true ∧ 0 < (w - edgePt σ τ).2) := by
  obtain ⟨x, y⟩ := w
  obtain ⟨⟨hx, hx'⟩, hy, hy'⟩ := hw
  simp only at hx hx' hy hy'
  fin_cases σ <;> simp [eQ, edgePt, ind2] at h1 h2 ⊢ <;> grind

/-- **Two disjoint connected sets of a square do not cross.** -/
theorem no_cross {K K' : Set (ℝ × ℝ)} (hK : IsCompact K) (hK' : IsCompact K')
    (cK : IsPreconnected K) (cK' : IsPreconnected K') (hR : K ⊆ rect 0 1 0 1)
    (hR' : K' ⊆ rect 0 1 0 1) (hd : Disjoint K K') {σc σd σa σb : Fin 4} {τc τd τa τb : ℝ}
    (tc : τc ∈ Ioo (0 : ℝ) 1) (td : τd ∈ Ioo (0 : ℝ) 1) (ta : τa ∈ Ioo (0 : ℝ) 1)
    (tb : τb ∈ Ioo (0 : ℝ) 1) (hc : edgePt σc τc ∈ K) (hd' : edgePt σd τd ∈ K)
    (ha : edgePt σa τa ∈ K') (hb : edgePt σb τb ∈ K') :
    ind2 (bdTh σc τc < bdTh σa τa) + ind2 (bdTh σc τc < bdTh σb τb) +
      (ind2 (bdTh σd τd < bdTh σa τa) + ind2 (bdTh σd τd < bdTh σb τb)) = 0 := by
  obtain ⟨δ, hδ, hdis⟩ := hd.exists_thickenings hK hK'.isClosed
  obtain ⟨γ, cγ, γ0, γ1, hγ⟩ := exists_near_path cK hR hδ hc hd'
  obtain ⟨γ', cγ', γ0', γ1', hγ'⟩ := exists_near_path cK' hR' hδ ha hb
  let v : ℝ × ℝ → ℝ × ℝ := fun z => γ z.1 - γ' z.2
  have cv : Continuous v := by simp only [v]; fun_prop
  have cv1 : Continuous fun z => (v z).1 := by fun_prop
  have cv2 : Continuous fun z => (v z).2 := by fun_prop
  have v0 : ∀ z, v z ≠ 0 := fun z h =>
    disjoint_left.1 hdis (hγ z.1).2 (by rw [sub_eq_zero.1 h]; exact (hγ' z.2).2)
  have vor : ∀ z, (v z).1 = 0 → (v z).2 ≠ 0 := fun z h h' => v0 z (Prod.ext h h')
  let χ : ℝ × ℝ → ZMod 2 := fun z => ind2 (0 < (v z).1) * ind2 (0 < (v z).2)
  obtain ⟨s, s', hs, hs', hss⟩ := exists_split (C := {z | (v z).1 = 0}) (C' := {z | (v z).2 = 0})
    (χ := χ) (isClosed_eq cv1 continuous_const) (isClosed_eq cv2 continuous_const)
    (disjoint_left.2 fun z h h' => vor z h h') (by
      have h1 : ContinuousOn (fun z => ind2 (true = true ∧ 0 < (v z).1))
          (rect 0 1 0 1 \ ({z | (v z).1 = 0} ∪ {z | (v z).2 = 0})) :=
        (continuousOn_ind2 cv1 true (rect 0 1 0 1)).mono fun z hz => ⟨hz.1, fun h => hz.2 (.inl h)⟩
      have h2 : ContinuousOn (fun z => ind2 (true = true ∧ 0 < (v z).2))
          (rect 0 1 0 1 \ ({z | (v z).1 = 0} ∪ {z | (v z).2 = 0})) :=
        (continuousOn_ind2 cv2 true (rect 0 1 0 1)).mono fun z hz => ⟨hz.1, fun h => hz.2 (.inr h)⟩
      refine (h1.mul h2).congr fun z _ => ?_
      simp [χ])
  classical
  -- the comparison with the potentials of a half plane is constant on a side
  let k : Bool × Bool → ℝ × ℝ → ZMod 2 := fun e z =>
    if (v z).1 ≠ 0 then s z + ind2 (e.1 = true ∧ 0 < (v z).1)
    else s' z + ind2 (e.2 = true ∧ 0 < (v z).2)
  have side : ∀ (e : Bool × Bool) (P : Set (ℝ × ℝ)), IsPreconnected P → P ⊆ rect 0 1 0 1 →
      (∀ z ∈ P, (v z).1 ≠ 0 → (v z).2 ≠ 0 →
        χ z = ind2 (e.1 = true ∧ 0 < (v z).1) + ind2 (e.2 = true ∧ 0 < (v z).2)) →
      ∀ x ∈ P, ∀ y ∈ P, k e x = k e y := by
    intro e P hP hPR hχ x hx y hy
    have e1 : ∀ z ∈ P, (v z).1 ≠ 0 → k e z = s z + ind2 (e.1 = true ∧ 0 < (v z).1) :=
      fun z _ h => if_pos h
    have e2 : ∀ z ∈ P, (v z).2 ≠ 0 → k e z = s' z + ind2 (e.2 = true ∧ 0 < (v z).2) := by
      intro z hz h
      by_cases h1 : (v z).1 = 0
      · exact if_neg (not_not.2 h1)
      · rw [e1 z hz h1]
        have h3 := hss z (hPR hz) h1 h
        rw [hχ z hz h1 h] at h3
        exact (by decide : ∀ p q u w : ZMod 2, p + q = u + w → p + u = q + w) _ _ _ _ h3
    refine hP.constant (fun z hz => ?_) hx hy
    by_cases h : (v z).1 = 0
    · have h2 := vor z h
      have c := (hs' z ⟨hPR hz, h2⟩).add (continuousOn_ind2 cv2 e.2 (rect 0 1 0 1) z ⟨hPR hz, h2⟩)
      have c' : ContinuousWithinAt (k e) (P ∩ {z | (v z).2 ≠ 0}) z :=
        (c.mono fun w hw => ⟨hPR hw.1, hw.2⟩).congr (fun w hw => e2 w hw.1 hw.2) (e2 z hz h2)
      exact (continuousWithinAt_inter ((isOpen_ne_fun cv2 continuous_const).mem_nhds h2)).1 c'
    · have c := (hs z ⟨hPR hz, h⟩).add (continuousOn_ind2 cv1 e.1 (rect 0 1 0 1) z ⟨hPR hz, h⟩)
      have c' : ContinuousWithinAt (k e) (P ∩ {z | (v z).1 ≠ 0}) z :=
        (c.mono fun w hw => ⟨hPR hw.1, hw.2⟩).congr (fun w hw => e1 w hw.1 hw.2) (e1 z hz h)
      exact (continuousWithinAt_inter ((isOpen_ne_fun cv1 continuous_const).mem_nhds h)).1 c'
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have pre : ∀ {A B : Set ℝ}, IsPreconnected A → IsPreconnected B → IsPreconnected (A ×ˢ B) :=
    fun h h' => h.prod h'
  have q1 : k (eP σc) (0, 0) = k (eP σc) (0, 1) := by
    refine side _ ({0} ×ˢ Icc 0 1) (pre isPreconnected_singleton isPreconnected_Icc) ?_ ?_
      (_, _) ⟨rfl, i0⟩ (_, _) ⟨rfl, i1⟩
    · rintro ⟨x, y⟩ ⟨rfl, hy⟩; exact ⟨i0, hy⟩
    · rintro ⟨x, y⟩ ⟨rfl, -⟩; simp only [v, χ, γ0]
      exact fun h1 h2 => fix_eP σc τc (hγ' y).1 h1 h2
  have q2 : k (eP σd) (1, 0) = k (eP σd) (1, 1) := by
    refine side _ ({1} ×ˢ Icc 0 1) (pre isPreconnected_singleton isPreconnected_Icc) ?_ ?_
      (_, _) ⟨rfl, i0⟩ (_, _) ⟨rfl, i1⟩
    · rintro ⟨x, y⟩ ⟨rfl, hy⟩; exact ⟨i1, hy⟩
    · rintro ⟨x, y⟩ ⟨rfl, -⟩; simp only [v, χ, γ1]
      exact fun h1 h2 => fix_eP σd τd (hγ' y).1 h1 h2
  have q3 : k (eQ σa) (0, 0) = k (eQ σa) (1, 0) := by
    refine side _ (Icc 0 1 ×ˢ {0}) (pre isPreconnected_Icc isPreconnected_singleton) ?_ ?_
      (_, _) ⟨i0, rfl⟩ (_, _) ⟨i1, rfl⟩
    · rintro ⟨x, y⟩ ⟨hx, rfl⟩; exact ⟨hx, i0⟩
    · rintro ⟨x, y⟩ ⟨-, rfl⟩; simp only [v, χ, γ0']
      exact fun h1 h2 => fix_eQ σa τa (hγ x).1 h1 h2
  have q4 : k (eQ σb) (0, 1) = k (eQ σb) (1, 1) := by
    refine side _ (Icc 0 1 ×ˢ {1}) (pre isPreconnected_Icc isPreconnected_singleton) ?_ ?_
      (_, _) ⟨i0, rfl⟩ (_, _) ⟨i1, rfl⟩
    · rintro ⟨x, y⟩ ⟨hx, rfl⟩; exact ⟨hx, i1⟩
    · rintro ⟨x, y⟩ ⟨-, rfl⟩; simp only [v, χ, γ1']
      exact fun h1 h2 => fix_eQ σb τb (hγ x).1 h1 h2
  -- the corners
  have cor : ∀ e e' z, k e z + k e' z = cmp e e' (v z) := fun e e' z => by
    simp only [k, cmp]
    split_ifs
    · exact (by decide : ∀ p q r : ZMod 2, p + q + (p + r) = q + r) _ _ _
    · exact (by decide : ∀ p q r : ZMod 2, p + q + (p + r) = q + r) _ _ _
  have ne : ∀ z : ℝ × ℝ, γ z.1 ≠ γ' z.2 := fun z h => v0 z (sub_eq_zero.2 h)
  have c1 := cor (eP σc) (eQ σa) (0, 0)
  have c2 := cor (eP σc) (eQ σb) (0, 1)
  have c3 := cor (eP σd) (eQ σa) (1, 0)
  have c4 := cor (eP σd) (eQ σb) (1, 1)
  have n1 := ne (0, 0); have n2 := ne (0, 1); have n3 := ne (1, 0); have n4 := ne (1, 1)
  simp only [v, γ0, γ1, γ0', γ1'] at c1 c2 c3 c4 n1 n2 n3 n4
  rw [corner_cmp σc σa tc ta n1] at c1
  rw [corner_cmp σc σb tc tb n2] at c2
  rw [corner_cmp σd σa td ta n3] at c3
  rw [corner_cmp σd σb td tb n4] at c4
  rw [q1] at c1; rw [q2] at c3; rw [q3] at c1; rw [q4] at c2
  generalize k (eP σc) (0, 1) = x1 at *
  generalize k (eP σd) (1, 1) = x2 at *
  generalize k (eQ σa) (1, 0) = x3 at *
  generalize k (eQ σb) (1, 1) = x4 at *
  exact (by decide : ∀ x1 x2 x3 x4 a b c d f g : ZMod 2, x1 + x3 = a + f → x1 + x4 = b + f →
    x2 + x3 = c + g → x2 + x4 = d + g → a + b + (c + d) = 0) _ _ _ _ _ _ _ _ _ _ c1 c2 c3 c4

end DetCofPos
