import Mathlib

/-!
# Cocycles modulo two on a square and on a sphere

Let `A i` be finitely many closed (or finitely many open) sets of a space `X`, and let `g i j` be
functions with values in `ZMod 2`. A *solution* on `R` is a family of functions `s i`, locally
constant on `A i ∩ R`, with `s i + s j = g i j` on `A i ∩ A j ∩ R`.

* `Solvable.union`: solutions on two closed sets with a connected intersection can be glued.
* `solvable_square`: on an embedded closed square, local solutions give a global solution.
* `solvable_two_squares`: the same for the union of two embedded squares with a connected
  intersection, for example a topological sphere.

This is the vanishing of `H¹` with coefficients `ZMod 2`, in the form of Čech. It is the first step
of a proof of Theorem 2.1 of [v2] that does not use the approximation theorem of Bing.
-/

open Set Metric Filter Topology

namespace DetCofPos

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- The sets `A i` detect continuity: they are finitely many closed sets, or open sets. -/
def Detects (A : ι → Set X) : Prop :=
  (∀ x, ∃ i, x ∈ A i) ∧ ∀ (S : Set X) (d : X → ZMod 2),
    (∀ i, ContinuousOn d (A i ∩ S)) → ContinuousOn d S

theorem detects_of_isClosed [Finite ι] {A : ι → Set X} (hA : ∀ i, IsClosed (A i))
    (hc : ∀ x, ∃ i, x ∈ A i) : Detects A := by
  refine ⟨hc, fun S d hd x hx => ?_⟩
  have h1 : ∀ i, ContinuousWithinAt d (A i ∩ S) x := fun i => by
    by_cases hi : x ∈ A i
    · exact hd i x ⟨hi, hx⟩
    · refine continuousWithinAt_of_notMem_closure fun h => hi ?_
      exact (hA i).closure_subset_iff.2 inter_subset_left h
  have e : S = ⋃ i, A i ∩ S := by
    rw [← iUnion_inter, iUnion_eq_univ_iff.2 hc, univ_inter]
  rw [e, ContinuousWithinAt, nhdsWithin_iUnion]
  exact tendsto_iSup.2 h1

theorem detects_of_isOpen {A : ι → Set X} (hA : ∀ i, IsOpen (A i))
    (hc : ∀ x, ∃ i, x ∈ A i) : Detects A := by
  refine ⟨hc, fun S d hd x hx => ?_⟩
  obtain ⟨i, hi⟩ := hc x
  have := hd i x ⟨hi, hx⟩
  rwa [inter_comm, continuousWithinAt_inter ((hA i).mem_nhds hi)] at this

/-- There is a solution on `R`. -/
def Solvable (A : ι → Set X) (g : ι → ι → X → ZMod 2) (R : Set X) : Prop :=
  ∃ s : ι → X → ZMod 2, (∀ i, ContinuousOn (s i) (A i ∩ R)) ∧
    ∀ i j, ∀ x ∈ R, x ∈ A i → x ∈ A j → s i x + s j x = g i j x

variable {A : ι → Set X} {g : ι → ι → X → ZMod 2}

theorem Solvable.mono {R R' : Set X} (h : Solvable A g R) (hR : R' ⊆ R) : Solvable A g R' := by
  obtain ⟨s, h1, h2⟩ := h
  exact ⟨s, fun i => (h1 i).mono (inter_subset_inter_right _ hR), fun i j x hx => h2 i j x (hR hx)⟩

theorem zmod_two_add_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- **Gluing.** -/
theorem Solvable.union (hA : Detects A) {R Q : Set X} (hR : IsClosed R) (hQ : IsClosed Q)
    (hRQ : IsPreconnected (R ∩ Q)) (h : Solvable A g R) (h' : Solvable A g Q) :
    Solvable A g (R ∪ Q) := by
  classical
  obtain ⟨s, s1, s2⟩ := h
  obtain ⟨t, t1, t2⟩ := h'
  choose i hi using hA.1
  set d : X → ZMod 2 := fun x => s (i x) x + t (i x) x with hd
  have hdi : ∀ j, ∀ x ∈ R ∩ Q, x ∈ A j → d x = s j x + t j x := by
    intro j x hx hj
    have h1 := s2 (i x) j x hx.1 (hi x) hj
    have h2 := t2 (i x) j x hx.2 (hi x) hj
    have h3 : s (i x) x = g (i x) j x + s j x := by
      rw [← h1, add_assoc, zmod_two_add_self, add_zero]
    have h4 : t (i x) x = g (i x) j x + t j x := by
      rw [← h2, add_assoc, zmod_two_add_self, add_zero]
    rw [hd]
    simp only
    rw [h3, h4, add_add_add_comm, zmod_two_add_self, zero_add]
  have hdc : ContinuousOn d (R ∩ Q) := hA.2 _ _ fun j =>
    (((s1 j).mono fun x hx => ⟨hx.1, hx.2.1⟩).add ((t1 j).mono fun x hx => ⟨hx.1, hx.2.2⟩)).congr
      fun x hx => hdi j x hx.2 hx.1
  obtain ⟨c, hc⟩ : ∃ c, ∀ x ∈ R ∩ Q, d x = c := by
    rcases (R ∩ Q).eq_empty_or_nonempty with h0 | ⟨x₀, h0⟩
    · exact ⟨0, fun x hx => absurd hx (h0 ▸ notMem_empty x)⟩
    · exact ⟨d x₀, fun x hx => hRQ.constant hdc hx h0⟩
  refine ⟨fun j x => if x ∈ R then s j x else t j x + c, fun j => ?_, fun j k x hx hj hk => ?_⟩
  · rw [inter_union_distrib_left]
    have k1 : ContinuousOn (fun x => if x ∈ R then s j x else t j x + c) (A j ∩ R) :=
      (s1 j).congr fun x hx => if_pos hx.2
    have k2 : ContinuousOn (fun x => if x ∈ R then s j x else t j x + c) (A j ∩ Q) := by
      refine ((t1 j).add continuousOn_const (g := fun _ => c)).congr fun x hx => ?_
      by_cases hxR : x ∈ R
      · change (if x ∈ R then s j x else t j x + c) = t j x + c
        rw [if_pos hxR, ← hc x ⟨hxR, hx.2⟩, hdi j x ⟨hxR, hx.2⟩ hx.1, add_left_comm,
          zmod_two_add_self,
          add_zero]
      · exact if_neg hxR
    -- both pieces are closed in the union
    intro x hx
    have cl : ∀ {B : Set X}, IsClosed B →
        ContinuousOn (fun x => if x ∈ R then s j x else t j x + c) (A j ∩ B) →
        x ∈ A j →
        ContinuousWithinAt (fun x => if x ∈ R then s j x else t j x + c) (A j ∩ B) x := by
      intro B hB hf hxA
      by_cases hxB : x ∈ B
      · exact hf x ⟨hxA, hxB⟩
      · exact continuousWithinAt_of_notMem_closure fun h =>
          hxB (closure_minimal inter_subset_right hB h)
    have hxA : x ∈ A j := hx.elim And.left And.left
    exact (cl hR k1 hxA).union (cl hQ k2 hxA)
  · by_cases hxR : x ∈ R
    · simp only [if_pos hxR]; exact s2 j k x hxR hj hk
    · simp only [if_neg hxR]
      rw [add_add_add_comm, zmod_two_add_self, add_zero]
      exact t2 j k x (hx.resolve_left hxR) hj hk

/-- The rectangle `[a, b] × [c, d]`. -/
def rect (a b c d : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d

/-- **An embedded square.** Local solutions give a global solution. -/
theorem solvable_square [T2Space X] (hA : Detects A) {φ : ℝ × ℝ → X}
    (hφ : ContinuousOn φ (rect 0 1 0 1)) (hinj : InjOn φ (rect 0 1 0 1))
    (hloc : ∀ x ∈ φ '' rect 0 1 0 1, ∃ U ∈ 𝓝 x, Solvable A g (U ∩ φ '' rect 0 1 0 1)) :
    Solvable A g (φ '' rect 0 1 0 1) := by
  set B := rect 0 1 0 1 with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  -- a scale at which there are solutions
  have h1 : ∀ z ∈ B, ∃ δ > 0, Solvable A g (φ '' (ball z δ ∩ B)) := by
    intro z hz
    obtain ⟨U, hU, hs⟩ := hloc _ (mem_image_of_mem φ hz)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hφ z hz hU)
    exact ⟨δ, hδ, hs.mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hsub hy, mem_image_of_mem φ hy.2⟩)⟩
  choose! δ hδ hs using h1
  obtain ⟨r, hr, hleb⟩ := lebesgue_number_lemma_of_metric hBc (c := fun z : B => ball z.1 (δ z.1))
    (fun z => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hδ z hz)⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  set M : ℝ := (m : ℝ) + 1 with hM
  have hM0 : 0 < M := by positivity
  -- the rectangles in the square have closed images, and connected intersections
  have hcl : ∀ {a b c d : ℝ}, rect a b c d ⊆ B → IsClosed (φ '' rect a b c d) := fun h =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hφ.mono h)).isClosed
  have hint : ∀ {P Q : Set (ℝ × ℝ)}, P ⊆ B → Q ⊆ B → Convex ℝ (P ∩ Q) →
      IsPreconnected (φ '' P ∩ φ '' Q) := by
    intro P Q hP hQ hc
    rw [← hinj.image_inter hP hQ]
    exact hc.isPreconnected.image _ (hφ.mono (inter_subset_left.trans hP))
  have hcv : ∀ {a b c d a' b' c' d' : ℝ}, Convex ℝ (rect a b c d ∩ rect a' b' c' d') :=
    fun {_ _ _ _ _ _ _ _} =>
    ((convex_Icc _ _).prod (convex_Icc _ _)).inter ((convex_Icc _ _).prod (convex_Icc _ _))
  have hle : ∀ {i : ℕ}, i ≤ m + 1 → (i : ℝ) / M ≤ 1 := fun {i} hi => by
    rw [div_le_one hM0, hM]; exact_mod_cast hi
  have hstep : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) / M = i / M + 1 / M := fun i => by push_cast; ring
  have hpos : ∀ i : ℕ, (0 : ℝ) ≤ i / M := fun i => by positivity
  have h1M : (0 : ℝ) < 1 / M := by positivity
  -- one small square
  have cell : ∀ i j : ℕ, i < m + 1 → j < m + 1 → Solvable A g
      (φ '' rect (i / M) ((i + 1 : ℕ) / M) (j / M) ((j + 1 : ℕ) / M)) := by
    intro i j hi hj
    have hz : ((i : ℝ) / M, (j : ℝ) / M) ∈ B :=
      ⟨⟨hpos i, hle hi.le⟩, ⟨hpos j, hle hj.le⟩⟩
    obtain ⟨z, hzb⟩ := hleb _ hz
    refine (hs z.1 z.2).mono (image_mono ?_)
    rintro ⟨x, y⟩ ⟨⟨x1, x2⟩, y1, y2⟩
    refine ⟨hzb ?_, ⟨(hpos i).trans x1, x2.trans (hle hi)⟩,
      ⟨(hpos j).trans y1, y2.trans (hle hj)⟩⟩
    simp only at x1 x2 y1 y2
    rw [hstep] at x2 y2
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    constructor <;> linarith
  -- a column
  have col : ∀ i : ℕ, i < m + 1 → ∀ j : ℕ, j ≤ m → Solvable A g
      (φ '' rect (i / M) ((i + 1 : ℕ) / M) 0 ((j + 1 : ℕ) / M)) := by
    intro i hi j
    induction j with
    | zero => intro _; simpa using cell i 0 hi (by omega)
    | succ j ih =>
      intro hj
      have s1 : rect (i / M) ((i + 1 : ℕ) / M) 0 ((j + 1 : ℕ) / M) ⊆ B :=
        prod_mono (Icc_subset_Icc (hpos i) (hle hi)) (Icc_subset_Icc le_rfl (hle (by omega)))
      have s2 : rect (i / M) ((i + 1 : ℕ) / M) ((j + 1 : ℕ) / M) ((j + 1 + 1 : ℕ) / M) ⊆ B :=
        prod_mono (Icc_subset_Icc (hpos i) (hle hi)) (Icc_subset_Icc (hpos _) (hle (by omega)))
      have := (ih (by omega)).union hA (hcl s1) (hcl s2) (hint s1 s2 hcv)
        (cell i (j + 1) hi (by omega))
      rwa [← image_union, rect, rect, ← prod_union, Icc_union_Icc_eq_Icc (hpos _)
        (by rw [hstep (j + 1)]; linarith)] at this
  -- all the columns
  have all : ∀ i : ℕ, i ≤ m → Solvable A g (φ '' rect 0 ((i + 1 : ℕ) / M) 0 1) := by
    have e1 : ((m + 1 : ℕ) : ℝ) / M = 1 := by rw [hM]; push_cast; exact div_self (by positivity)
    intro i
    induction i with
    | zero =>
      intro _
      have := col 0 (by omega) m le_rfl
      rw [e1] at this
      simpa using this
    | succ i ih =>
      intro hi
      have s1 : rect 0 ((i + 1 : ℕ) / M) 0 1 ⊆ B :=
        prod_mono (Icc_subset_Icc le_rfl (hle (by omega))) subset_rfl
      have s2 : rect ((i + 1 : ℕ) / M) ((i + 1 + 1 : ℕ) / M) 0 1 ⊆ B :=
        prod_mono (Icc_subset_Icc (hpos _) (hle (by omega))) subset_rfl
      have k := col (i + 1) (by omega) m le_rfl
      rw [e1] at k
      have := (ih (by omega)).union hA (hcl s1) (hcl s2) (hint s1 s2 hcv) k
      rwa [← image_union, rect, rect, ← union_prod, Icc_union_Icc_eq_Icc (hpos _)
        (by rw [hstep (i + 1)]; linarith)] at this
  have := all m le_rfl
  rwa [show ((m + 1 : ℕ) : ℝ) / M = 1 by rw [hM]; push_cast; exact div_self (by positivity)] at this

/-- **Two embedded squares** with a connected intersection. -/
theorem solvable_two_squares [T2Space X] (hA : Detects A) {φ ψ : ℝ × ℝ → X}
    (hφ : ContinuousOn φ (rect 0 1 0 1)) (hφi : InjOn φ (rect 0 1 0 1))
    (hψ : ContinuousOn ψ (rect 0 1 0 1)) (hψi : InjOn ψ (rect 0 1 0 1))
    (hc : IsPreconnected (φ '' rect 0 1 0 1 ∩ ψ '' rect 0 1 0 1))
    (hloc : ∀ x ∈ φ '' rect 0 1 0 1 ∪ ψ '' rect 0 1 0 1, ∃ U ∈ 𝓝 x,
      Solvable A g (U ∩ (φ '' rect 0 1 0 1 ∪ ψ '' rect 0 1 0 1))) :
    Solvable A g (φ '' rect 0 1 0 1 ∪ ψ '' rect 0 1 0 1) := by
  have hBc : IsCompact (rect 0 1 0 1) := isCompact_Icc.prod isCompact_Icc
  refine Solvable.union hA (hBc.image_of_continuousOn hφ).isClosed
    (hBc.image_of_continuousOn hψ).isClosed hc ?_ ?_
  · refine solvable_square hA hφ hφi fun x hx => ?_
    obtain ⟨U, hU, h⟩ := hloc x (Or.inl hx)
    exact ⟨U, hU, h.mono (inter_subset_inter_right _ subset_union_left)⟩
  · refine solvable_square hA hψ hψi fun x hx => ?_
    obtain ⟨U, hU, h⟩ := hloc x (Or.inr hx)
    exact ⟨U, hU, h.mono (inter_subset_inter_right _ subset_union_right)⟩

end DetCofPos
