import DetCofPos.Alexander.Arrange

/-!
# The first vertex of a cell

The choice `c` of `Arrange.lean` is constructed: `c x` is the first vertex of the closed cell of
`x`, for a well-order of the space.

* `IsVx`: a vertex is a point whose closed cell is a point.
* `exists_vx`: each closed cell of `X` has a vertex.
* `first`, `isApex_first`: the first vertex.
* `IsPull.isVx`: the vertices of the triangulation are vertices of the arrangement.
* `IsVx.ker`: at a vertex, the linear parts of the functions that vanish have no common kernel.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : ι → E →L[ℝ] ℝ} {b : ι → ℝ} {X : Set E} {x : E}

/-- The closed cell of `x` is the point `x`. -/
def IsVx (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (x : E) : Prop := ∀ y, Fc L b y x → y = x

theorem exists_vx [Finite ι] (kX : IsCompact X) (hX : ∀ x ∈ X, ∀ y, Fc L b y x → y ∈ X) :
    ∀ (n : ℕ) (x : E), x ∈ X → {i | ff L b i x ≠ 0}.ncard = n → ∃ v, IsVx L b v ∧ Fc L b v x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    by_cases h : IsVx L b x
    · exact ⟨x, h, Fc.refl x⟩
    · unfold IsVx at h
      push Not at h
      obtain ⟨a, ha, hne⟩ := h
      have kK : IsCompact {y | Fc L b y x} :=
        kX.of_isClosed_subset (isClosed_cell' x) fun y hy => hX x hx y hy
      obtain ⟨y, r, -, -, -, hy, i, i1, i2⟩ := exists_exit kK ha hne.symm
      have lt : {i | ff L b i y ≠ 0}.ncard < n := by
        rw [← hn]
        refine ncard_lt_ncard ⟨fun j hj => ?_, fun k => k i2 i1⟩ (toFinite _)
        intro k
        have := (hy j).resolve_left hj
        rw [k, mul_zero] at this
        exact lt_irrefl _ this
      obtain ⟨v, h1, h2⟩ := ih _ lt y (hX x hx y hy) rfl
      exact ⟨v, h1, h2.trans hy⟩

open Classical in
/-- The first vertex of the closed cell of `x`. -/
noncomputable def first (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (x : E) : E :=
  if h : {v | IsVx L b v ∧ Fc L b v x}.Nonempty then
    (IsWellFounded.wf (r := (WellOrderingRel : E → E → Prop))).min _ h else x

theorem first_mem (h : ∃ v, IsVx L b v ∧ Fc L b v x) :
    IsVx L b (first L b x) ∧ Fc L b (first L b x) x := by
  have h' : {v | IsVx L b v ∧ Fc L b v x}.Nonempty := h
  rw [first, dif_pos h']
  exact WellFounded.min_mem _ _ h'

theorem isApex_first [Finite ι] (kX : IsCompact X) (hX : ∀ x ∈ X, ∀ y, Fc L b y x → y ∈ X) :
    IsApex L b X (first L b) := by
  refine ⟨fun x hx => (first_mem (exists_vx kX hX _ x hx rfl)).2, fun x hx y hy h => ?_⟩
  have hx' : {v | IsVx L b v ∧ Fc L b v x}.Nonempty := exists_vx kX hX _ x hx rfl
  have hy' : {v | IsVx L b v ∧ Fc L b v y}.Nonempty := exists_vx kX hX _ y (hX x hx y hy) rfl
  have m1 := first_mem hx'
  have m2 := first_mem hy'
  have a1 : ¬ WellOrderingRel (first L b y) (first L b x) := by
    nth_rewrite 2 [first]
    rw [dif_pos hx']
    exact WellFounded.not_lt_min _ _ (show _ ∈ {v | IsVx L b v ∧ Fc L b v x} from
      ⟨m2.1, m2.2.trans hy⟩)
  have a2 : ¬ WellOrderingRel (first L b x) (first L b y) := by
    nth_rewrite 2 [first]
    rw [dif_pos hy']
    exact WellFounded.not_lt_min _ _ (show _ ∈ {v | IsVx L b v ∧ Fc L b v y} from ⟨m1.1, h⟩)
  exact (trichotomous_of WellOrderingRel (first L b y) (first L b x)).elim (fun k => absurd k a1)
    fun k => k.resolve_right a2

/-- The vertices of the triangulation are vertices of the arrangement. -/
theorem IsPull.isVx [Finite ι] (kX : IsCompact X) (hX : ∀ x ∈ X, ∀ y, Fc L b y x → y ∈ X)
    {s : Finset E} (h : IsPull L b X (first L b) s) {v : E} (hv : v ∈ s) : IsVx L b v := by
  have h1 := h.apex {v} (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have h2 : bar ({v} : Finset E) = v := by simp [bar]
  rw [h2, Finset.mem_singleton] at h1
  rw [← h1]
  exact (first_mem (exists_vx kX hX _ v (h.sub hv) rfl)).1

/-- At a vertex, the linear parts of the functions that vanish have no common kernel. -/
theorem IsVx.ker [Finite ι] (h : IsVx L b x) {d : E} (hd : ∀ i, ff L b i x = 0 → L i d = 0) :
    d = 0 := by
  have op : IsOpen {t : ℝ | ∀ i, ff L b i x ≠ 0 → 0 < ff L b i (x + t • d) * ff L b i x} := by
    have : {t : ℝ | ∀ i, ff L b i x ≠ 0 → 0 < ff L b i (x + t • d) * ff L b i x} =
        ⋂ i, {t | ff L b i x ≠ 0 → 0 < ff L b i (x + t • d) * ff L b i x} := by ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases h : ff L b i x ≠ 0
    · simp only [h, true_imp_iff, ne_eq, not_false_eq_true]
      have c1 : Continuous fun t : ℝ => x + t • d := by fun_prop
      exact isOpen_lt continuous_const (((continuous_ff i).comp c1).mul continuous_const)
    · simp only [h, false_imp_iff]; exact isOpen_univ
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 op 0 fun i hi => by
    rw [zero_smul, add_zero]; exact mul_self_pos.2 hi
  have h1 := h (x + (ε / 2) • d) fun i => by
    by_cases k : ff L b i x = 0
    · refine Or.inl ?_
      have : ff L b i (x + (ε / 2) • d) = ff L b i x + ε / 2 * L i d := by
        unfold ff; rw [map_add, map_smul, smul_eq_mul]; ring
      rw [this, k, hd i k]; ring
    · refine Or.inr (hε ?_ i k)
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have h2 : (ε / 2) • d = 0 := by simpa using h1
  exact (smul_eq_zero.1 h2).resolve_left (by linarith)

end DetCofPos.Alexander
