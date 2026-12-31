import DetCofPos.Alexander.Bary

/-!
# The triangulation of an arrangement of hyperplanes

First part of the principle of integrality in Section 4 of [Alex]. Let `f i x = L i x + b i`, for
`i` in a finite set, be affine functions, and let `X` be a compact convex set, union of closed cells
of the arrangement of the hyperplanes `f i = 0`. A triangulation of `X` without new vertices is
constructed. No induction on the dimension is used.

* `Fc y x`: the point `y` is in the closed cell of `x`.
* `IsApex c`: `c x` is a vertex of the closed cell of `x`, with the compatibility between a cell
  and its faces. In the note, `c x` is the first vertex of the cell, for a total order.
* `IsPull`: the simplices. A finite set `s` is a simplex if the apex of the smallest cell that
  contains `u` is in `u`, for each nonempty `u ⊆ s`.
* `pullCx`: the simplicial complex. `pullCx_space`: its space is `X`.
* `IsPull.weak_sign`: each `f i` has a constant weak sign on each simplex. So a union of closed
  cells is a subcomplex (`pullCx_union`).
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ)

/-- The affine functions. -/
def ff (i : ι) (x : E) : ℝ := L i x + b i

/-- The point `y` is in the closed cell of `x`. -/
def Fc (y x : E) : Prop := ∀ i, ff L b i y = 0 ∨ 0 < ff L b i y * ff L b i x

variable {L b} {x y z : E}

theorem ff_sum (i : ι) {u : Finset E} {w : E → ℝ} (h : ∑ v ∈ u, w v = 1) :
    ff L b i (∑ v ∈ u, w v • v) = ∑ v ∈ u, w v * ff L b i v := by
  unfold ff
  simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h,
    one_mul]

theorem ff_combo (i : ι) (x y : E) {s t : ℝ} (h : s + t = 1) :
    ff L b i (s • x + t • y) = s * ff L b i x + t * ff L b i y := by
  unfold ff
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linear_combination (-b i) * h

theorem continuous_ff (i : ι) : Continuous (ff L b i) := (L i).continuous.add continuous_const

theorem Fc.refl (x : E) : Fc L b x x := fun i => by
  rcases eq_or_ne (ff L b i x) 0 with h | h
  exacts [Or.inl h, Or.inr (mul_self_pos.2 h)]

theorem Fc.trans (h : Fc L b x y) (h' : Fc L b y z) : Fc L b x z := fun i => by
  refine (h i).imp_right fun h1 => ?_
  rcases h' i with h2 | h2
  · rw [h2, mul_zero] at h1; exact absurd h1 (lt_irrefl _)
  · have h3 : 0 < (ff L b i x * ff L b i z) * (ff L b i y * ff L b i y) := by nlinarith
    exact pos_of_mul_pos_left h3 (mul_self_nonneg _)

/-- Two points of the closed cell of `x` have compatible signs. -/
theorem Fc.compat (h : Fc L b y x) (h' : Fc L b z x) (i : ι) : 0 ≤ ff L b i y * ff L b i z := by
  rcases h i with h1 | h1
  · rw [h1, zero_mul]
  rcases h' i with h2 | h2
  · rw [h2, mul_zero]
  have h3 : 0 < (ff L b i y * ff L b i z) * (ff L b i x * ff L b i x) := by nlinarith
  exact (pos_of_mul_pos_left h3 (mul_self_nonneg _)).le

/-- The closed cells are convex. -/
theorem Fc.combo (h : Fc L b y x) (h' : Fc L b z x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) : Fc L b (s • y + t • z) x := fun i => by
  rw [ff_combo i y z hst]
  have a1 : 0 ≤ ff L b i y * ff L b i x := by
    rcases h i with k | k
    exacts [by rw [k, zero_mul], k.le]
  have a2 : 0 ≤ ff L b i z * ff L b i x := by
    rcases h' i with k | k
    exacts [by rw [k, zero_mul], k.le]
  by_cases k : s * ff L b i y + t * ff L b i z = 0
  · exact Or.inl k
  refine Or.inr (lt_of_le_of_ne (by nlinarith [mul_nonneg hs a1, mul_nonneg ht a2]) fun e => ?_)
  have e' : s * (ff L b i y * ff L b i x) + t * (ff L b i z * ff L b i x) = 0 := by
    rw [e]; ring
  have e1 := mul_nonneg hs a1
  have e2 := mul_nonneg ht a2
  have e3 : s * (ff L b i y * ff L b i x) = 0 := by linarith
  have e4 : t * (ff L b i z * ff L b i x) = 0 := by linarith
  have c1 : s * ff L b i y = 0 := by
    rcases mul_eq_zero.1 e3 with k1 | k1
    · rw [k1, zero_mul]
    · rcases h i with k2 | k2
      exacts [by rw [k2, mul_zero], absurd k1 k2.ne']
  have c2 : t * ff L b i z = 0 := by
    rcases mul_eq_zero.1 e4 with k1 | k1
    · rw [k1, zero_mul]
    · rcases h' i with k2 | k2
      exacts [by rw [k2, mul_zero], absurd k1 k2.ne']
  exact k (by rw [c1, c2, add_zero])

theorem isClosed_cell' (x : E) : IsClosed {y | Fc L b y x} := by
  have : {y | Fc L b y x} = ⋂ i, {y | (ff L b i x = 0 → ff L b i y = 0) ∧
      0 ≤ ff L b i y * ff L b i x} := by
    ext y
    simp only [mem_iInter, mem_ofPred_eq]
    refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · exact ⟨fun _ => h, by rw [h, zero_mul]⟩
      · exact ⟨fun k => by rw [k, mul_zero] at h; exact absurd h (lt_irrefl _), h.le⟩
    · by_cases k : ff L b i x = 0
      · exact Or.inl (h.1 k)
      · rcases h.2.eq_or_lt with k' | k'
        · exact Or.inl ((mul_eq_zero.1 k'.symm).resolve_right k)
        · exact Or.inr k'
  rw [this]
  refine isClosed_iInter fun i => IsClosed.inter ?_ ?_
  · by_cases k : ff L b i x = 0
    · simp only [k, true_imp_iff]; exact isClosed_eq (continuous_ff i) continuous_const
    · simp only [k, false_imp_iff]; exact isClosed_univ
  · exact isClosed_le continuous_const ((continuous_ff i).mul continuous_const)

/-! ### Relative interiors -/

/-- The points of `s` have compatible signs. -/
def Compat (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (s : Finset E) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, ∀ i, 0 ≤ ff L b i v * ff L b i w

/-- The smallest closed cell that contains `u` is that of any point of the open simplex. -/
theorem Compat.relint {u : Finset E} (h : Compat L b u) {w : E → ℝ} (hw : ∀ v ∈ u, 0 < w v)
    (h1 : ∑ v ∈ u, w v = 1) : (∀ v ∈ u, Fc L b v (∑ v ∈ u, w v • v)) ∧
      ∀ z, (∀ v ∈ u, Fc L b v z) → Fc L b (∑ v ∈ u, w v • v) z := by
  constructor
  · intro v hv i
    by_cases k : ff L b i v = 0
    · exact Or.inl k
    refine Or.inr ?_
    rw [ff_sum i h1, Finset.mul_sum]
    refine Finset.sum_pos' (fun v' hv' => ?_) ⟨v, hv, ?_⟩
    · have := mul_nonneg (hw v' hv').le (h v hv v' hv' i); linarith
    · have := mul_pos (hw v hv) (mul_self_pos.2 k); linarith
  · intro z hz i
    by_cases k : ∀ v ∈ u, ff L b i v = 0
    · refine Or.inl ?_
      rw [ff_sum i h1]
      exact Finset.sum_eq_zero fun v hv => by rw [k v hv, mul_zero]
    · push Not at k
      obtain ⟨v, hv, k⟩ := k
      refine Or.inr ?_
      rw [ff_sum i h1, Finset.sum_mul]
      refine Finset.sum_pos' (fun v' hv' => ?_) ⟨v, hv, ?_⟩
      · rw [mul_assoc]
        refine mul_nonneg (hw v' hv').le ?_
        rcases hz v' hv' i with k' | k'
        exacts [by rw [k', zero_mul], k'.le]
      · rw [mul_assoc]; exact mul_pos (hw v hv) ((hz v hv i).resolve_left k)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem bar_weights {u : Finset E} (hu : u.Nonempty) :
    (∀ v ∈ u, 0 < (u.card : ℝ)⁻¹) ∧ ∑ _v ∈ u, (u.card : ℝ)⁻¹ = 1 := by
  have : (0 : ℝ) < u.card := Nat.cast_pos.2 hu.card_pos
  refine ⟨fun _ _ => inv_pos.2 this, ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ this.ne']

theorem Compat.mono {s u : Finset E} (h : Compat L b s) (hu : u ⊆ s) : Compat L b u :=
  fun v hv w hw => h v (hu hv) w (hu hw)

/-- The barycentre and any point of the open simplex are in the same cell. -/
theorem Compat.bar_iff {u : Finset E} (h : Compat L b u) (hu : u.Nonempty) {w : E → ℝ}
    (hw : ∀ v ∈ u, 0 < w v) (h1 : ∑ v ∈ u, w v = 1) :
    Fc L b (bar u) (∑ v ∈ u, w v • v) ∧ Fc L b (∑ v ∈ u, w v • v) (bar u) := by
  obtain ⟨a1, a2⟩ := h.relint hw h1
  obtain ⟨c1, c2⟩ := h.relint (bar_weights hu).1 (bar_weights hu).2
  exact ⟨c2 _ a1, a2 _ c1⟩

/-! ### The simplices -/

/-- A choice of a point in each closed cell of `X`. If the point of a cell is in a face, it is also
the point of this face. -/
structure IsApex (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (X : Set E) (c : E → E) : Prop where
  mem : ∀ x ∈ X, Fc L b (c x) x
  face : ∀ x ∈ X, ∀ y, Fc L b y x → Fc L b (c x) y → c y = c x

/-- The simplices of the triangulation. -/
structure IsPull (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (X : Set E) (c : E → E) (s : Finset E) :
    Prop where
  nonempty : s.Nonempty
  sub : ↑s ⊆ X
  compat : Compat L b s
  apex : ∀ u ⊆ s, u.Nonempty → c (bar u) ∈ u

variable {X : Set E} {c : E → E} {s t : Finset E}

theorem IsPull.mono (h : IsPull L b X c s) (ht : t ⊆ s) (hne : t.Nonempty) : IsPull L b X c t :=
  ⟨hne, (Finset.coe_subset.2 ht).trans h.sub, h.compat.mono ht, fun u hu =>
    h.apex u (hu.trans ht)⟩

theorem IsPull.bar_mem (h : IsPull L b X c s) (vX : Convex ℝ X) : bar s ∈ X :=
  vX.sum_mem (fun _ hv => ((bar_weights h.nonempty).1 _ hv).le) (bar_weights h.nonempty).2
    fun _ hv => h.sub hv

/-- A function `f i` vanishes on the face opposite to the apex, and not at the apex. -/
theorem IsPull.exists_ne [DecidableEq E] (h : IsPull L b X c s) (vX : Convex ℝ X)
    (hc : IsApex L b X c) (hne : (s.erase (c (bar s))).Nonempty) :
    ∃ i, ff L b i (c (bar s)) ≠ 0 ∧ ∀ v ∈ s.erase (c (bar s)), ff L b i v = 0 := by
  set a := c (bar s) with ha
  have has : a ∈ s := h.apex s subset_rfl h.nonempty
  set u := s.erase a with hu
  have hus : u ⊆ s := Finset.erase_subset _ _
  obtain ⟨r1, r2⟩ := (h.compat.mono hus).relint (bar_weights hne).1 (bar_weights hne).2
  have hsb := (h.compat.relint (bar_weights h.nonempty).1 (bar_weights h.nonempty).2).1
  have h1 : Fc L b (bar u) (bar s) := r2 _ fun v hv => hsb v (hus hv)
  have h2 : ¬ Fc L b a (bar u) := fun k => by
    have := h.apex u hus hne
    rw [hc.face _ (h.bar_mem vX) _ h1 k] at this
    exact (Finset.mem_erase.1 this).1 rfl
  unfold Fc at h2
  push Not at h2
  obtain ⟨i, h3, h4⟩ := h2
  refine ⟨i, h3, fun v hv => ?_⟩
  by_contra k
  have k1 := (r1 v hv i).resolve_left k
  have k2 := h.compat a has v (hus hv) i
  have k3 : ff L b i a * ff L b i v ≠ 0 := mul_ne_zero h3 k
  have k4 : 0 < ff L b i a * ff L b i v := lt_of_le_of_ne k2 k3.symm
  have k5 : 0 < (ff L b i a * ff L b i (bar u)) * (ff L b i v * ff L b i v) := by
    have : 0 < (ff L b i a * ff L b i v) * (ff L b i v * ff L b i (bar u)) := mul_pos k4 k1
    linarith
  exact absurd (pos_of_mul_pos_left k5 (mul_self_nonneg _)) (not_lt.2 h4)

/-- **The vertices of a simplex are affinely independent**, in terms of weights. -/
theorem IsPull.zero (vX : Convex ℝ X) (hc : IsApex L b X c) :
    ∀ (n : ℕ) (s : Finset E), s.card = n → IsPull L b X c s → ∀ w : E → ℝ, ∑ v ∈ s, w v = 0 →
      ∑ v ∈ s, w v • v = 0 → ∀ v ∈ s, w v = 0 := by
  classical
  intro n
  induction n with
  | zero => intro s hs _ w _ _ v hv; rw [Finset.card_eq_zero.1 hs] at hv; exact absurd hv (by simp)
  | succ n ih =>
    intro s hs h w w0 w1
    set a := c (bar s) with ha
    have has : a ∈ s := h.apex s subset_rfl h.nonempty
    by_cases hne : (s.erase a).Nonempty
    · obtain ⟨i, h1, h2⟩ := h.exists_ne vX hc hne
      have e : ∑ v ∈ s, w v * ff L b i v = 0 := by
        have e1 : ∑ v ∈ s, w v * ff L b i v = L i (∑ v ∈ s, w v • v) + (∑ v ∈ s, w v) * b i := by
          unfold ff
          simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
            ← Finset.sum_mul]
        rw [e1, w0, w1, map_zero, zero_mul, add_zero]
      rw [← Finset.add_sum_erase _ _ has, Finset.sum_eq_zero fun v hv => by
        rw [h2 v hv, mul_zero], add_zero] at e
      have wa : w a = 0 := (mul_eq_zero.1 e).resolve_right h1
      rw [← Finset.add_sum_erase _ _ has, wa, zero_add] at w0
      rw [← Finset.add_sum_erase _ _ has, wa, zero_smul, zero_add] at w1
      have := ih _ (by rw [Finset.card_erase_of_mem has, hs]; rfl)
        (h.mono (Finset.erase_subset _ _) hne) w w0 w1
      intro v hv
      by_cases k : v = a
      exacts [k ▸ wa, this v (Finset.mem_erase.2 ⟨k, hv⟩)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      intro v hv
      have hsa : s = {a} := by rw [← Finset.insert_erase has, hne]; rfl
      rw [hsa] at hv w0
      rw [Finset.mem_singleton.1 hv]
      simpa using w0

theorem IsPull.indep (vX : Convex ℝ X) (hc : IsApex L b X c) (h : IsPull L b X c s) :
    AffineIndependent ℝ ((↑) : s → E) := by
  classical
  rw [affineIndependent_iff]
  intro u w w0 w1 v hv
  set W : E → ℝ := fun x => if hx : x ∈ s then (if (⟨x, hx⟩ : s) ∈ u then w ⟨x, hx⟩ else 0) else 0
    with hW
  have eW : ∀ x : s, W x = if x ∈ u then w x else 0 := fun x => by
    simp only [hW, x.2, dif_pos, Subtype.coe_eta]
  have e1 : ∑ x ∈ s, W x = 0 := by
    rw [← Finset.sum_coe_sort, ← w0]
    simp only [eW]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have e2 : ∑ x ∈ s, W x • x = 0 := by
    rw [← Finset.sum_coe_sort (f := fun x => W x • x), ← w1]
    simp only [eW, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have := IsPull.zero vX hc _ s rfl h W e1 e2 v v.2
  rwa [eW, if_pos hv] at this

/-- **The open simplices are disjoint.** -/
theorem IsPull.unique (vX : Convex ℝ X) (hc : IsApex L b X c) :
    ∀ (n : ℕ) (s t : Finset E), s.card = n → IsPull L b X c s → IsPull L b X c t →
      ∀ w w' : E → ℝ, (∀ v ∈ s, 0 < w v) → (∀ v ∈ t, 0 < w' v) → ∑ v ∈ s, w v = 1 →
        ∑ v ∈ t, w' v = 1 → ∑ v ∈ s, w v • v = ∑ v ∈ t, w' v • v → s = t := by
  classical
  intro n
  induction n with
  | zero => intro s t hs h; rw [Finset.card_eq_zero.1 hs] at h; exact absurd h.nonempty (by simp)
  | succ n ih =>
    intro s t hs h h' w w' hw hw' w1 w1' e
    -- the two simplices have the same apex
    have bX := h.bar_mem vX
    have same : c (bar t) = c (bar s) := by
      have a1 := h.compat.bar_iff h.nonempty hw w1
      have a2 := h'.compat.bar_iff h'.nonempty hw' w1'
      rw [← e] at a2
      have a3 : Fc L b (bar t) (bar s) := a2.1.trans a1.2
      exact hc.face _ bX _ a3 ((hc.mem _ bX).trans (a1.1.trans a2.2))
    set a := c (bar s) with ha
    have has : a ∈ s := h.apex s subset_rfl h.nonempty
    have hat : a ∈ t := same ▸ h'.apex t subset_rfl h'.nonempty
    -- a simplex reduced to its apex
    have one : ∀ {s t : Finset E} {w w' : E → ℝ}, IsPull L b X c t → a ∈ s → a ∈ t →
        (∀ v ∈ t, 0 < w' v) → ∑ v ∈ s, w v = 1 → ∑ v ∈ t, w' v = 1 →
        ∑ v ∈ s, w v • v = ∑ v ∈ t, w' v • v → s.erase a = ∅ → s = t := by
      intro s t w w' h' has hat hw' w1 w1' e hne
      have hsa : s = {a} := by rw [← Finset.insert_erase has, hne]; rfl
      rw [hsa, Finset.sum_singleton] at w1
      rw [hsa, Finset.sum_singleton, w1, one_smul] at e
      have z := IsPull.zero vX hc _ t rfl h' (fun v => w' v - if v = a then 1 else 0)
        (by rw [Finset.sum_sub_distrib, w1', Finset.sum_ite_eq' t a, if_pos hat, sub_self])
        (by simp only [sub_smul, Finset.sum_sub_distrib, ← e, ite_smul, one_smul, zero_smul,
              Finset.sum_ite_eq' t a, if_pos hat, sub_self])
      rw [hsa]
      ext v
      rw [Finset.mem_singleton]
      refine ⟨fun k => k ▸ hat, fun hv => ?_⟩
      by_contra k
      have := z v hv
      rw [if_neg k, sub_zero] at this
      exact absurd this (hw' v hv).ne'
    by_cases hne : (s.erase a).Nonempty
    swap
    · exact one h' has hat hw' w1 w1' e (Finset.not_nonempty_iff_eq_empty.1 hne)
    by_cases hne' : (t.erase a).Nonempty
    swap
    · exact (one h hat has hw w1' w1 e.symm (Finset.not_nonempty_iff_eq_empty.1 hne')).symm
    -- the points of the opposite faces
    have split : ∀ {s : Finset E} {w : E → ℝ}, a ∈ s → (s.erase a).Nonempty →
        (∀ v ∈ s, 0 < w v) → ∑ v ∈ s, w v = 1 → 0 < 1 - w a ∧
          (∀ v ∈ s.erase a, 0 < (1 - w a)⁻¹ * w v) ∧ ∑ v ∈ s.erase a, (1 - w a)⁻¹ * w v = 1 ∧
          ∑ v ∈ s, w v • v = w a • a +
            (1 - w a) • ∑ v ∈ s.erase a, ((1 - w a)⁻¹ * w v) • v := by
      intro s w has hne hw w1
      have e1 : ∑ v ∈ s.erase a, w v = 1 - w a := by
        rw [← w1, ← Finset.add_sum_erase _ _ has]; ring
      have p : 0 < 1 - w a := by
        rw [← e1]; exact Finset.sum_pos (fun v hv => hw v (Finset.mem_of_mem_erase hv)) hne
      refine ⟨p, fun v hv => mul_pos (inv_pos.2 p) (hw v (Finset.mem_of_mem_erase hv)), ?_, ?_⟩
      · rw [← Finset.mul_sum, e1, inv_mul_cancel₀ p.ne']
      · rw [← Finset.add_sum_erase _ _ has]
        simp only [mul_smul]
        rw [← Finset.smul_sum, smul_smul, mul_inv_cancel₀ p.ne', one_smul]
    obtain ⟨p, q1, q2, q3⟩ := split has hne hw w1
    obtain ⟨p', q1', q2', q3'⟩ := split hat hne' hw' w1'
    have k := h.mono (Finset.erase_subset a s) hne
    have k' := h'.mono (Finset.erase_subset a t) hne'
    set y := ∑ v ∈ s.erase a, ((1 - w a)⁻¹ * w v) • v with hy
    set y' := ∑ v ∈ t.erase a, ((1 - w' a)⁻¹ * w' v) • v with hy'
    rw [q3, q3'] at e
    -- a function that vanishes at `y` and not at `a`
    have van : ∀ {s : Finset E} {w : E → ℝ}, IsPull L b X c s → c (bar s) = a →
        (s.erase a).Nonempty → ∑ v ∈ s.erase a, w v = 1 →
        ∃ i, ff L b i a ≠ 0 ∧ ff L b i (∑ v ∈ s.erase a, w v • v) = 0 := by
      intro s w h e hne w1
      obtain ⟨i, i1, i2⟩ := h.exists_ne vX hc (by rw [e]; exact hne)
      rw [e] at i1 i2
      refine ⟨i, i1, ?_⟩
      rw [ff_sum i w1]
      exact Finset.sum_eq_zero fun v hv => by rw [i2 v hv, mul_zero]
    obtain ⟨i, i1, i2⟩ := van h rfl hne q2
    obtain ⟨j, j1, j2⟩ := van h' same hne' q2'
    -- the signs at `y` and `y'`
    have sg : ∀ {s : Finset E} {w : E → ℝ}, IsPull L b X c s → a ∈ s →
        (∀ v ∈ s.erase a, 0 < w v) → ∑ v ∈ s.erase a, w v = 1 → ∀ i,
        0 ≤ ff L b i a * ff L b i (∑ v ∈ s.erase a, w v • v) := by
      intro s w h has hw w1 i
      rw [ff_sum i w1, Finset.mul_sum]
      refine Finset.sum_nonneg fun v hv => ?_
      have := mul_nonneg (hw v hv).le (h.compat a has v (Finset.mem_of_mem_erase hv) i)
      linarith
    have sy := sg h has q1 q2
    have sy' := sg h' hat q1' q2'
    have wa := hw a has
    have wa' := hw' a hat
    have ei := congrArg (ff L b i) e
    have ej := congrArg (ff L b j) e
    rw [ff_combo i a y (by ring), ff_combo i a y' (by ring), i2, mul_zero, add_zero] at ei
    rw [ff_combo j a y (by ring), ff_combo j a y' (by ring), j2, mul_zero, add_zero] at ej
    have le1 : w' a ≤ w a := by
      have h1 : w a * (ff L b i a * ff L b i a) = w' a * (ff L b i a * ff L b i a) +
          (1 - w' a) * (ff L b i a * ff L b i y') := by linear_combination ff L b i a * ei
      have h2 := mul_nonneg p'.le (sy' i)
      exact le_of_mul_le_mul_right (by linarith) (mul_self_pos.2 i1)
    have le2 : w a ≤ w' a := by
      have h1 : w' a * (ff L b j a * ff L b j a) = w a * (ff L b j a * ff L b j a) +
          (1 - w a) * (ff L b j a * ff L b j y) := by linear_combination (-ff L b j a) * ej
      have h2 := mul_nonneg p.le (sy j)
      exact le_of_mul_le_mul_right (by linarith) (mul_self_pos.2 j1)
    have ew : w' a = w a := le_antisymm le1 le2
    rw [ew] at e
    have eyy : y = y' := smul_right_injective E p.ne' (add_left_cancel e)
    have := ih _ _ (by rw [Finset.card_erase_of_mem has, hs]; rfl) k k' _ _ q1 q1' q2 q2' eyy
    rw [← Finset.insert_erase has, this, Finset.insert_erase hat]

/-- **The triangulation.** -/
def pullCx (L : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (X : Set E) (c : E → E) (vX : Convex ℝ X)
    (hc : IsApex L b X c) : SimplicialComplex ℝ E where
  faces := {s | IsPull L b X c s}
  isRelLowerSet_faces := fun _ hs => ⟨hs.nonempty, fun _ hts ht => hs.mono hts ht⟩
  indep := fun hs => IsPull.indep vX hc hs
  inter_subset_convexHull := by
    classical
    intro s t hs ht x hx
    obtain ⟨w, w0, w1, w2⟩ := Finset.mem_convexHull'.1 hx.1
    obtain ⟨w', w0', w1', w2'⟩ := Finset.mem_convexHull'.1 hx.2
    -- the carriers
    have car : ∀ {s : Finset E} {w : E → ℝ}, IsPull L b X c s → (∀ v ∈ s, 0 ≤ w v) →
        ∑ v ∈ s, w v = 1 → ∑ v ∈ s, w v • v = x → IsPull L b X c (s.filter fun v => 0 < w v) ∧
          (∀ v ∈ s.filter fun v => 0 < w v, 0 < w v) ∧ ∑ v ∈ s.filter (fun v => 0 < w v), w v = 1 ∧
          ∑ v ∈ s.filter (fun v => 0 < w v), w v • v = x := by
      intro s w hs w0 w1 w2
      have z : ∀ v ∈ s, v ∉ s.filter (fun v => 0 < w v) → w v = 0 := fun v hv k =>
        le_antisymm (not_lt.1 fun k' => k (Finset.mem_filter.2 ⟨hv, k'⟩)) (w0 v hv)
      have e1 : ∑ v ∈ s.filter (fun v => 0 < w v), w v = 1 := by
        rw [← w1]; exact Finset.sum_subset (Finset.filter_subset _ _) z
      refine ⟨hs.mono (Finset.filter_subset _ _) ?_, fun v hv => (Finset.mem_filter.1 hv).2, e1, ?_⟩
      · by_contra k
        rw [Finset.not_nonempty_iff_eq_empty.1 k, Finset.sum_empty] at e1
        exact zero_ne_one e1
      · rw [← w2]
        exact Finset.sum_subset (Finset.filter_subset _ _) fun v hv k => by
          rw [z v hv k, zero_smul]
    obtain ⟨a1, a2, a3, a4⟩ := car hs w0 w1 w2
    obtain ⟨b1, b2, b3, b4⟩ := car ht w0' w1' w2'
    have e := IsPull.unique vX hc _ _ _ rfl a1 b1 w w' a2 b2 a3 b3 (a4.trans b4.symm)
    refine convexHull_mono (s := ((s.filter fun v => 0 < w v : Finset E) : Set E)) ?_ ?_
    · intro v hv
      exact ⟨Finset.filter_subset _ _ hv, Finset.filter_subset _ _ (e ▸ hv)⟩
    · exact Finset.mem_convexHull'.2 ⟨w, fun v hv => (a2 v hv).le, a3, a4⟩

theorem mem_pullCx (vX : Convex ℝ X) (hc : IsApex L b X c) :
    s ∈ (pullCx L b X c vX hc).faces ↔ IsPull L b X c s := Iff.rfl

/-- A ray from a point of a compact closed cell leaves the cell. -/
theorem exists_exit [Finite ι] {x a : E} (hK : IsCompact {y | Fc L b y x}) (ha : Fc L b a x)
    (hne : x ≠ a) : ∃ y : E, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x = r • a + (1 - r) • y ∧ Fc L b y x ∧
      ∃ i, ff L b i y = 0 ∧ ff L b i x ≠ 0 := by
  -- the parameters of the points of the cell
  set g : ℝ → E := fun t => a + t • (x - a) with hg
  have cg : Continuous g := by fun_prop
  set A : Set ℝ := {t | 0 ≤ t ∧ Fc L b (g t) x} with hA
  have cA : IsClosed A := isClosed_Ici.inter ((isClosed_cell' x).preimage cg)
  have xa : 0 < ‖x - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have bA : BddAbove A := by
    refine ⟨(M + ‖a‖) / ‖x - a‖, fun t ht => ?_⟩
    rw [le_div_iff₀ xa]
    have h1 := hM _ ht.2
    have h2 : ‖t • (x - a)‖ ≤ ‖g t‖ + ‖a‖ := by
      have : t • (x - a) = g t - a := by simp only [hg]; abel
      rw [this]; exact norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h2
    linarith
  have h1 : (1 : ℝ) ∈ A := ⟨zero_le_one, by
    simp only [hg, one_smul, add_sub_cancel]; exact Fc.refl x⟩
  have hm : sSup A ∈ A := cA.csSup_mem ⟨1, h1⟩ bA
  set m := sSup A with hmd
  have m1 : 1 ≤ m := le_csSup bA h1
  -- a function vanishes at the last point
  obtain ⟨i, i1, i2⟩ : ∃ i, ff L b i (g m) = 0 ∧ ff L b i x ≠ 0 := by
    by_contra! k
    have k1 : ∀ i, ff L b i x ≠ 0 → 0 < ff L b i (g m) * ff L b i x := fun i hi =>
      (hm.2 i).resolve_left fun h => hi (k i h)
    have op : IsOpen {t | ∀ i, ff L b i x ≠ 0 → 0 < ff L b i (g t) * ff L b i x} := by
      have : {t | ∀ i, ff L b i x ≠ 0 → 0 < ff L b i (g t) * ff L b i x} =
          ⋂ i, {t | ff L b i x ≠ 0 → 0 < ff L b i (g t) * ff L b i x} := by ext; simp
      rw [this]
      refine isOpen_iInter_of_finite fun i => ?_
      by_cases h : ff L b i x ≠ 0
      · simp only [h, true_imp_iff, ne_eq, not_false_eq_true]
        exact isOpen_lt continuous_const (((continuous_ff i).comp cg).mul continuous_const)
      · simp only [h, false_imp_iff]; exact isOpen_univ
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 op m k1
    have h2 : m + ε / 2 ∈ A := by
      refine ⟨by linarith, fun i => ?_⟩
      by_cases h : ff L b i x = 0
      · refine Or.inl ?_
        have ea : ff L b i a = 0 := (ha i).resolve_right (by rw [h, mul_zero]; exact lt_irrefl _)
        have e : g (m + ε / 2) = (1 - (m + ε / 2)) • a + (m + ε / 2) • x := by
          simp only [hg]; module
        rw [e, ff_combo i a x (by ring), ea, h]; ring
      · refine Or.inr (hε ?_ i h)
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
    linarith [le_csSup bA h2]
  have m1' : 1 < m := by
    refine lt_of_le_of_ne m1 fun e => i2 ?_
    rw [← e] at i1
    simpa only [hg, one_smul, add_sub_cancel] using i1
  have m0 : 0 < m := by linarith
  refine ⟨g m, 1 - m⁻¹, ?_, ?_, ?_, hm.2, i, i1, i2⟩
  · have := inv_lt_one_of_one_lt₀ m1'; linarith
  · have := inv_pos.2 m0; linarith
  · simp only [hg]
    rw [sub_sub_cancel, smul_add, smul_smul, inv_mul_cancel₀ m0.ne']; module

/-- **Each point is in an open simplex.** -/
theorem exists_pull [Finite ι] (kX : IsCompact X) (hX : ∀ x ∈ X, ∀ y, Fc L b y x → y ∈ X)
    (hc : IsApex L b X c) : ∀ (n : ℕ) (x : E), x ∈ X → {i | ff L b i x ≠ 0}.ncard = n →
      ∃ s : Finset E, IsPull L b X c s ∧ (∀ v ∈ s, Fc L b v x) ∧
        ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hn
    have ha := hc.mem x hx
    set a := c x with had
    by_cases hxa : x = a
    · refine ⟨{x}, ⟨Finset.singleton_nonempty x, by simpa using hx, fun v hv w hw i => ?_,
        fun u hu hne => ?_⟩, fun v hv => ?_, fun _ => 1, by simp, by simp, by simp⟩
      · rw [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 hw]; exact mul_self_nonneg _
      · obtain rfl : u = {x} := (Finset.subset_singleton_iff.1 hu).resolve_left hne.ne_empty
        have : bar ({x} : Finset E) = x := by simp [bar]
        rw [this, ← had, ← hxa]; exact Finset.mem_singleton_self x
      · rw [Finset.mem_singleton.1 hv]; exact Fc.refl x
    · have kK : IsCompact {y | Fc L b y x} :=
        kX.of_isClosed_subset (isClosed_cell' x) fun y hy => hX x hx y hy
      obtain ⟨y, r, r0, r1, e, hy, i, i1, i2⟩ := exists_exit kK ha hxa
      have lt : {i | ff L b i y ≠ 0}.ncard < n := by
        rw [← hn]
        refine ncard_lt_ncard ⟨fun j hj => ?_, fun k => k i2 i1⟩ (toFinite _)
        intro k
        have := (hy j).resolve_left hj
        rw [k, mul_zero] at this
        exact lt_irrefl _ this
      obtain ⟨s, h, hs, w, w0, w1, w2⟩ := ih _ lt y (hX x hx y hy) rfl
      -- the apex is not in the face of `y`
      have hay : ¬ Fc L b a y := fun k => by
        have h1 : ff L b i a = 0 := (k i).resolve_right (by rw [i1, mul_zero]; exact lt_irrefl _)
        apply i2
        rw [e, ff_combo i a y (by ring), h1, i1]; ring
      have has : a ∉ s := fun k => hay (hs a k)
      have hsx : ∀ v ∈ insert a s, Fc L b v x := fun v hv => by
        rcases Finset.mem_insert.1 hv with rfl | hv
        exacts [ha, (hs v hv).trans hy]
      have cs : Compat L b (insert a s) := fun v hv w hw => (hsx v hv).compat (hsx w hw)
      refine ⟨insert a s, ⟨Finset.insert_nonempty _ _, fun v hv => hX x hx v (hsx v hv), cs,
        fun u hu hne => ?_⟩, hsx, fun v => if v = a then r else (1 - r) * w v, ?_, ?_, ?_⟩
      · by_cases hau : a ∈ u
        · obtain ⟨r1, r2⟩ := (cs.mono hu).relint (bar_weights hne).1 (bar_weights hne).2
          have : c (bar u) = a := hc.face x hx _ (r2 x fun v hv => hsx v (hu hv)) (r1 a hau)
          rwa [this]
        · refine h.apex u (fun v hv => ?_) hne
          exact (Finset.mem_insert.1 (hu hv)).resolve_left fun k => hau (k ▸ hv)
      · intro v hv
        dsimp only
        split_ifs with k
        · exact r0
        · exact mul_pos (by linarith) (w0 v ((Finset.mem_insert.1 hv).resolve_left k))
      · have : ∀ v ∈ s, (if v = a then r else (1 - r) * w v) = (1 - r) * w v :=
          fun v hv => if_neg fun k : v = a => has (k ▸ hv)
        rw [Finset.sum_insert has, Finset.sum_congr rfl this, ← Finset.mul_sum, w1]
        simp
      · have : ∀ v ∈ s, (if v = a then r else (1 - r) * w v) • v = (1 - r) • w v • v :=
          fun v hv => by rw [if_neg fun k : v = a => has (k ▸ hv), mul_smul]
        rw [Finset.sum_insert has, Finset.sum_congr rfl this, ← Finset.smul_sum, w2]
        simp [← e]

/-- **The triangulation covers `X`.** -/
theorem pullCx_space [Finite ι] (kX : IsCompact X) (vX : Convex ℝ X)
    (hX : ∀ x ∈ X, ∀ y, Fc L b y x → y ∈ X) (hc : IsApex L b X c) :
    (pullCx L b X c vX hc).space = X := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact convexHull_min hs.sub vX hx
  · intro hx
    obtain ⟨s, hs, -, w, w0, w1, w2⟩ := exists_pull kX hX hc _ x hx rfl
    exact ⟨s, hs, Finset.mem_convexHull'.2 ⟨w, fun v hv => (w0 v hv).le, w1, w2⟩⟩

/-- **Each function has a constant weak sign on each simplex.** -/
theorem IsPull.weak_sign (h : IsPull L b X c s) (i : ι) :
    (∀ v ∈ s, ff L b i v ≤ 0) ∨ ∀ v ∈ s, 0 ≤ ff L b i v := by
  by_contra! k
  obtain ⟨⟨v, hv, k1⟩, w, hw, k2⟩ := k
  have := h.compat v hv w hw i
  nlinarith

/-- **A union of closed cells is a subcomplex.** Each point of `Y` is in a simplex contained
in `Y`. -/
theorem pullCx_union [Finite ι] (kX : IsCompact X) (vX : Convex ℝ X)
    (hX : ∀ x ∈ X, ∀ y, Fc L b y x → y ∈ X) (hc : IsApex L b X c) {Y : Set E} (hYX : Y ⊆ X)
    (hY : ∀ x ∈ Y, ∀ y, Fc L b y x → y ∈ Y) : ∃ K : SimplicialComplex ℝ E,
      (∀ s, s ∈ K.faces ↔ s ∈ (pullCx L b X c vX hc).faces ∧ convexHull ℝ (s : Set E) ⊆ Y) ∧
        K.space = Y := by
  let K : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ (pullCx L b X c vX hc).faces ∧ convexHull ℝ (s : Set E) ⊆ Y}
      isRelLowerSet_faces := fun s hs => ⟨hs.1.nonempty, fun t hts ht => ⟨hs.1.mono hts ht,
        (convexHull_mono (Finset.coe_subset.2 hts)).trans hs.2⟩⟩
      indep := fun hs => (pullCx L b X c vX hc).indep hs.1
      inter_subset_convexHull := fun hs ht =>
        (pullCx L b X c vX hc).inter_subset_convexHull hs.1 ht.1 }
  refine ⟨K, fun s => Iff.rfl, ?_⟩
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩; exact hs.2 hx
  · intro hx
    obtain ⟨s, hs, h1, w, w0, w1, w2⟩ := exists_pull kX hX hc _ x (hYX hx) rfl
    refine ⟨s, ⟨hs, fun y hy => hY x hx y ?_⟩, Finset.mem_convexHull'.2
      ⟨w, fun v hv => (w0 v hv).le, w1, w2⟩⟩
    refine convexHull_min (t := {y | Fc L b y x}) h1 ?_ hy
    exact fun y hy z hz s t hs ht hst => Fc.combo hy hz hs ht hst

end DetCofPos.Alexander
