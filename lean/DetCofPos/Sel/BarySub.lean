import DetCofPos.Alexander.Bary

/-!
# The barycentric subdivision of a simplicial complex

`sdCx K` is the simplicial complex whose simplices are the sets of barycentres of the nonempty
chains of simplices of `K`. It has the same space as `K`: `sdCx_space`.

The proof uses `chain_unique`: a function is in at most one way a combination with nonnegative
coefficients of the indicators of the members of a chain of finite sets.

This is a part of step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- A set of finite sets, two by two comparable for the inclusion. -/
def IsChainF {V : Type*} (c : Finset (Finset V)) : Prop := ∀ s ∈ c, ∀ t ∈ c, s ⊆ t ∨ t ⊆ s

theorem IsChainF.mono {V : Type*} {c c' : Finset (Finset V)} (h : IsChainF c') (hc : c ⊆ c') :
    IsChainF c := fun s hs t ht => h s (hc hs) t (hc ht)

/-- The largest member of a chain. -/
theorem IsChainF.exists_max {V : Type*} {c : Finset (Finset V)} (h : IsChainF c)
    (hne : c.Nonempty) : ∃ m ∈ c, ∀ s ∈ c, s ⊆ m := by
  obtain ⟨m, hm, hmax⟩ := c.exists_max_image Finset.card hne
  exact ⟨m, hm, fun s hs => (h s hs m hm).elim id fun h' =>
    (Finset.eq_of_subset_of_card_le h' (hmax s hs)).symm.subset⟩

/-- **Uniqueness of the combinations of a chain.** -/
theorem chain_unique {V : Type*} [DecidableEq V] (n : ℕ) : ∀ (c c' : Finset (Finset V))
    (a a' : Finset V → ℝ), c.card = n → IsChainF c → IsChainF c' → (∀ s ∈ c, s.Nonempty) →
    (∀ s ∈ c', s.Nonempty) → (∀ s ∈ c, 0 < a s) → (∀ s ∈ c', 0 < a' s) →
    (∀ v, ∑ s ∈ c with v ∈ s, a s = ∑ s ∈ c' with v ∈ s, a' s) → c = c' ∧ ∀ s ∈ c, a s = a' s := by
  induction n with
  | zero =>
    intro c c' a a' hn _ _ _ hne' _ hp' h
    obtain rfl := Finset.card_eq_zero.1 hn
    refine ⟨?_, by simp⟩
    by_contra hcon
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 (Ne.symm hcon)
    obtain ⟨v, hv⟩ := hne' s hs
    have h1 := h v
    rw [Finset.filter_empty, Finset.sum_empty] at h1
    have h2 := Finset.sum_pos (s := c'.filter (v ∈ ·)) (f := a')
      (fun s hs => hp' s (Finset.mem_filter.1 hs).1) ⟨s, Finset.mem_filter.2 ⟨hs, hv⟩⟩
    linarith
  | succ n ih =>
    intro c c' a a' hn hc hc' hne hne' hp hp' h
    have hcn : c.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m, hm, hmax⟩ := hc.exists_max hcn
    -- the sum is positive on the largest member only
    have pos : ∀ (c : Finset (Finset V)) (a : Finset V → ℝ), (∀ s ∈ c, 0 < a s) → ∀ v,
        (0 < ∑ s ∈ c with v ∈ s, a s ↔ ∃ s ∈ c, v ∈ s) := by
      intro c a hp v
      constructor
      · intro h
        by_contra hcon
        rw [Finset.filter_eq_empty_iff.2 fun s hs hv => hcon ⟨s, hs, hv⟩, Finset.sum_empty] at h
        exact lt_irrefl _ h
      · rintro ⟨s, hs, hv⟩
        exact Finset.sum_pos (fun s hs => hp s (Finset.mem_filter.1 hs).1)
          ⟨s, Finset.mem_filter.2 ⟨hs, hv⟩⟩
    have hcn' : c'.Nonempty := by
      obtain ⟨v, hv⟩ := hne m hm
      obtain ⟨s, hs, -⟩ := (pos c' a' hp' v).1 (h v ▸ (pos c a hp v).2 ⟨m, hm, hv⟩)
      exact ⟨s, hs⟩
    obtain ⟨m', hm', hmax'⟩ := hc'.exists_max hcn'
    have mem : ∀ v, v ∈ m ↔ v ∈ m' := fun v => by
      have e1 : (∃ s ∈ c, v ∈ s) ↔ v ∈ m := ⟨fun ⟨s, hs, hv⟩ => hmax s hs hv, fun hv => ⟨m, hm, hv⟩⟩
      have e2 : (∃ s ∈ c', v ∈ s) ↔ v ∈ m' :=
        ⟨fun ⟨s, hs, hv⟩ => hmax' s hs hv, fun hv => ⟨m', hm', hv⟩⟩
      rw [← e1, ← e2, ← pos c a hp, ← pos c' a' hp', h v]
    obtain rfl : m = m' := Finset.ext mem
    have hmn := hne m hm
    -- the coefficient of the largest member is the smallest value
    have low : ∀ (c : Finset (Finset V)) (a : Finset V → ℝ), IsChainF c → m ∈ c →
        (∀ s ∈ c, s ⊆ m) → (∀ s ∈ c, 0 < a s) → (∀ v ∈ m, a m ≤ ∑ s ∈ c with v ∈ s, a s) ∧
          ∃ v ∈ m, ∑ s ∈ c with v ∈ s, a s = a m := by
      intro c a hc hm hmax hp
      constructor
      · intro v hv
        exact Finset.single_le_sum (f := a) (fun s hs => (hp s (Finset.mem_filter.1 hs).1).le)
          (Finset.mem_filter.2 ⟨hm, hv⟩)
      · obtain ⟨v, hv, hv'⟩ : ∃ v ∈ m, ∀ s ∈ c, v ∈ s → s = m := by
          rcases (c.erase m).eq_empty_or_nonempty with h0 | h0
          · obtain ⟨v, hv⟩ := hmn
            refine ⟨v, hv, fun s hs _ => ?_⟩
            by_contra hsm
            have : s ∈ c.erase m := Finset.mem_erase.2 ⟨hsm, hs⟩
            rw [h0] at this; exact absurd this (Finset.notMem_empty _)
          · obtain ⟨m₁, h1, h2⟩ := (hc.mono (Finset.erase_subset m c)).exists_max h0
            obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h1
            obtain ⟨v, hv, hv1⟩ : ∃ v ∈ m, v ∉ m₁ := by
              by_contra! hcon
              exact h3 (Finset.Subset.antisymm (hmax m₁ h4) hcon)
            refine ⟨v, hv, fun s hs hvs => ?_⟩
            by_contra hsm
            exact hv1 (h2 s (Finset.mem_erase.2 ⟨hsm, hs⟩) hvs)
        refine ⟨v, hv, ?_⟩
        rw [show c.filter (v ∈ ·) = {m} from Finset.ext fun s => by
          rw [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h => hv' s h.1 h.2, fun h => h ▸ ⟨hm, hv⟩⟩, Finset.sum_singleton]
    obtain ⟨l1, v, hv, l2⟩ := low c a hc hm hmax hp
    obtain ⟨l1', v', hv', l2'⟩ := low c' a' hc' hm' hmax' hp'
    have eqm : a m = a' m := by
      refine le_antisymm ?_ ?_
      · rw [← l2', ← h v']; exact l1 v' hv'
      · rw [← l2, h v]; exact l1' v hv
    -- the other members
    have er : ∀ (c : Finset (Finset V)) (a : Finset V → ℝ), m ∈ c → ∀ v,
        ∑ s ∈ c.erase m with v ∈ s, a s = (∑ s ∈ c with v ∈ s, a s) - if v ∈ m then a m else 0 := by
      intro c a hm v
      rw [Finset.filter_erase]
      by_cases hv : v ∈ m
      · rw [if_pos hv, ← Finset.sum_erase_add _ _ (Finset.mem_filter.2 ⟨hm, hv⟩),
          add_sub_cancel_right]
      · have h1 : m ∉ c.filter fun s => v ∈ s := fun h => hv (Finset.mem_filter.1 h).2
        rw [if_neg hv, sub_zero, Finset.erase_eq_of_notMem h1]
    obtain ⟨e1, e2⟩ := ih (c.erase m) (c'.erase m) a a'
      (by rw [Finset.card_erase_of_mem hm, hn]; rfl)
      (hc.mono (Finset.erase_subset _ _)) (hc'.mono (Finset.erase_subset _ _))
      (fun s hs => hne s (Finset.mem_of_mem_erase hs))
      (fun s hs => hne' s (Finset.mem_of_mem_erase hs))
      (fun s hs => hp s (Finset.mem_of_mem_erase hs))
      (fun s hs => hp' s (Finset.mem_of_mem_erase hs)) fun v => by
        rw [er c a hm, er c' a' hm', h v, eqm]
    refine ⟨by rw [← Finset.insert_erase hm, e1, Finset.insert_erase hm'], fun s hs => ?_⟩
    by_cases hsm : s = m
    · rw [hsm, eqm]
    · exact e2 s (Finset.mem_erase.2 ⟨hsm, hs⟩)

/-! ### Points of the simplices of the subdivision -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- The coordinates in `K` of a combination of the barycentres of a chain. -/
theorem coord_chain [DecidableEq E] {c : Finset (Finset E)} (hc : IsChainF c)
    (hK : ∀ s ∈ c, s ∈ K.faces) {a : Finset E → ℝ} (h0 : ∀ s ∈ c, 0 ≤ a s)
    (h1 : ∑ s ∈ c, a s = 1) (v : E) :
    coord K (∑ s ∈ c, a s • bar s) v = ∑ s ∈ c with v ∈ s, a s * (s.card : ℝ)⁻¹ := by
  have hne : c.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by simp [h] at h1
  obtain ⟨m, hm, hmax⟩ := hc.exists_max hne
  have hw : IsWeight m (fun v => ∑ s ∈ c, a s * (if v ∈ s then (s.card : ℝ)⁻¹ else 0))
      (∑ s ∈ c, a s • bar s) := by
    have hb : ∀ s ∈ c, IsWeight m (fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0) (bar s) :=
      fun s hs => by
        convert (isWeight_bar (K.nonempty_of_mem_faces (hK s hs))).mono (hmax s hs)
    refine ⟨fun v => Finset.sum_nonneg fun s hs => mul_nonneg (h0 s hs) ((hb s hs).nonneg v),
      fun v hv => Finset.sum_eq_zero fun s hs => by rw [(hb s hs).zero v hv, mul_zero], ?_, ?_⟩
    · rw [Finset.sum_comm, ← h1]
      exact Finset.sum_congr rfl fun s hs => by rw [← Finset.mul_sum, (hb s hs).sum, mul_one]
    · simp only [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s hs => by rw [← Finset.smul_sum, (hb s hs).bary]
  rw [coord_eq (hK m hm) hw, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

theorem mem_of_coord_bar {s : Finset E} (hs : s ∈ K.faces) (v : E) :
    v ∈ s ↔ coord K (bar s) v ≠ 0 := by
  have hne := K.nonempty_of_mem_faces hs
  constructor
  · intro hv
    rw [coord_bar hs hv]
    exact inv_ne_zero (by exact_mod_cast hne.card_pos.ne')
  · intro h
    by_contra hv
    exact h (coord_eq_zero hs (bar_mem hne) hv)

/-- A simplex is given by its barycentre. -/
theorem bar_inj {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (h : bar s = bar t) :
    s = t := by
  ext v; rw [mem_of_coord_bar hs, mem_of_coord_bar ht, h]

/-- The points of the hull of the barycentres of a chain. -/
theorem mem_hull_bar [DecidableEq E] {c : Finset (Finset E)} (hK : ∀ s ∈ c, s ∈ K.faces) {x : E} :
    x ∈ convexHull ℝ ((c.image bar : Finset E) : Set E) ↔
      ∃ d ⊆ c, ∃ a : Finset E → ℝ, (∀ s ∈ d, 0 < a s) ∧ ∑ s ∈ d, a s = 1 ∧
        ∑ s ∈ d, a s • bar s = x := by
  have inj : ∀ s ∈ c, ∀ t ∈ c, bar s = bar t → s = t := fun s hs t ht => bar_inj (hK s hs) (hK t ht)
  constructor
  · intro hx
    obtain ⟨w, h0, h1, h2⟩ := Finset.mem_convexHull'.1 hx
    rw [Finset.sum_image inj] at h1 h2
    have hz : ∀ s ∈ c, s ∉ c.filter (fun s => 0 < w (bar s)) → w (bar s) = 0 := fun s hs h =>
      le_antisymm (not_lt.1 fun h' => h (Finset.mem_filter.2 ⟨hs, h'⟩))
        (h0 _ (Finset.mem_image_of_mem _ hs))
    refine ⟨c.filter fun s => 0 < w (bar s), Finset.filter_subset _ _, fun s => w (bar s),
      fun s hs => (Finset.mem_filter.1 hs).2, ?_, ?_⟩
    · rw [← h1]; exact Finset.sum_subset (Finset.filter_subset _ _) hz
    · rw [← h2]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun s hs h => by
        beta_reduce
        rw [hz s hs h, zero_smul]
  · rintro ⟨d, hd, a, h0, h1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun s hs => (h0 s hs).le) h1 fun s hs =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hd hs)))

/-- A finite set is affinely independent if every affine relation between its points is trivial. -/
theorem affineIndependent_of_combo {t : Finset E}
    (h : ∀ w : E → ℝ, ∑ v ∈ t, w v = 0 → ∑ v ∈ t, w v • v = 0 → ∀ v ∈ t, w v = 0) :
    AffineIndependent ℝ ((↑) : t → E) := by
  classical
  rw [affineIndependent_iff]
  intro u w h0 h1 i hi
  let w' : E → ℝ := fun v => if hv : v ∈ t then (if ⟨v, hv⟩ ∈ u then w ⟨v, hv⟩ else 0) else 0
  have hw' : ∀ v : t, w' v = if v ∈ u then w v else 0 := fun v => by simp [w']
  have := h w' (by
    rw [← Finset.sum_coe_sort, Finset.sum_congr rfl fun v _ => hw' v, Finset.sum_ite_mem,
      Finset.univ_inter, h0]) (by
    rw [← Finset.sum_coe_sort t fun v => w' v • v, Finset.sum_congr rfl fun v _ => by rw [hw' v]]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, h1]) i i.2
  rwa [hw', if_pos hi] at this

/-- An affine relation between the barycentres of a chain is trivial. -/
theorem bar_indep {c : Finset (Finset E)} (hK : ∀ s ∈ c, s ∈ K.faces)
    (hc : IsChainF c) {a : Finset E → ℝ} (h0 : ∑ s ∈ c, a s = 0)
    (h1 : ∑ s ∈ c, a s • bar s = 0) : ∀ s ∈ c, a s = 0 := by
  classical
  rcases c.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨m, hm, hmax⟩ := hc.exists_max hne
  have card0 : ∀ s ∈ c, (0 : ℝ) < (s.card : ℝ)⁻¹ := fun s hs => inv_pos.2 (by
    exact_mod_cast (K.nonempty_of_mem_faces (hK s hs)).card_pos)
  have hb : ∀ s ∈ c, IsWeight m (fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0) (bar s) :=
    fun s hs => by
      convert (isWeight_bar (K.nonempty_of_mem_faces (hK s hs))).mono (hmax s hs)
  -- the relation, vertex by vertex
  have key : ∀ v, ∑ s ∈ c, a s * (if v ∈ s then (s.card : ℝ)⁻¹ else 0) = 0 := by
    intro v
    by_cases hv : v ∈ m
    · refine weights_unique (s := m) (w := fun v => ∑ s ∈ c, a s *
        (if v ∈ s then (s.card : ℝ)⁻¹ else 0)) (w' := fun _ => 0) (K.indep (hK m hm)) ?_ ?_ v hv
      · rw [Finset.sum_comm, Finset.sum_const_zero]
        refine Eq.trans ?_ h0
        exact Finset.sum_congr rfl fun s hs => by rw [← Finset.mul_sum, (hb s hs).sum, mul_one]
      · simp only [Finset.sum_smul, mul_smul, zero_smul, Finset.sum_const_zero]
        rw [Finset.sum_comm, ← h1]
        exact Finset.sum_congr rfl fun s hs => by rw [← Finset.smul_sum, (hb s hs).bary]
    · exact Finset.sum_eq_zero fun s hs => by rw [if_neg fun h => hv (hmax s hs h), mul_zero]
  -- the positive part and the negative part are the same combination
  obtain ⟨e, -⟩ := chain_unique _ (c.filter fun s => 0 < a s) (c.filter fun s => a s < 0)
    (fun s => a s * (s.card : ℝ)⁻¹) (fun s => -a s * (s.card : ℝ)⁻¹) rfl
    (hc.mono (Finset.filter_subset _ _)) (hc.mono (Finset.filter_subset _ _))
    (fun s hs => K.nonempty_of_mem_faces (hK s (Finset.mem_filter.1 hs).1))
    (fun s hs => K.nonempty_of_mem_faces (hK s (Finset.mem_filter.1 hs).1))
    (fun s hs => mul_pos (Finset.mem_filter.1 hs).2 (card0 s (Finset.mem_filter.1 hs).1))
    (fun s hs => mul_pos (neg_pos.2 (Finset.mem_filter.1 hs).2)
      (card0 s (Finset.mem_filter.1 hs).1)) fun v => by
      rw [← sub_eq_zero]
      refine Eq.trans ?_ (key v)
      simp only [Finset.sum_filter]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rcases lt_trichotomy (a s) 0 with h | h | h
      · rw [if_neg h.not_gt, if_pos h]; split_ifs <;> ring
      · simp [h]
      · rw [if_pos h, if_neg h.not_gt]; split_ifs <;> ring
  intro s hs
  rcases lt_trichotomy (a s) 0 with h | h | h
  · have : s ∈ c.filter fun s => a s < 0 := Finset.mem_filter.2 ⟨hs, h⟩
    rw [← e] at this
    exact absurd (Finset.mem_filter.1 this).2 h.not_gt
  · exact h
  · have : s ∈ c.filter fun s => 0 < a s := Finset.mem_filter.2 ⟨hs, h⟩
    rw [e] at this
    exact absurd (Finset.mem_filter.1 this).2 h.not_gt

/-- **The barycentric subdivision.** -/
noncomputable def sdCx (K : SimplicialComplex ℝ E) : SimplicialComplex ℝ E := by
  classical
  exact
  { faces := {t | ∃ c : Finset (Finset E), c.Nonempty ∧ (∀ s ∈ c, s ∈ K.faces) ∧ IsChainF c ∧
      t = c.image bar}
    isRelLowerSet_faces := by
      rintro t ⟨c, h1, h2, h3, rfl⟩
      refine ⟨h1.image _, fun u hu hne => ?_⟩
      refine ⟨c.filter fun s => bar s ∈ u, ?_, fun s hs => h2 s (Finset.mem_filter.1 hs).1,
        h3.mono (Finset.filter_subset _ _), ?_⟩
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hu hx)
        exact ⟨s, Finset.mem_filter.2 ⟨hs, hx⟩⟩
      · ext x
        constructor
        · intro hx
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hu hx)
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hs, hx⟩)
        · intro hx
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
          exact (Finset.mem_filter.1 hs).2
    indep := by
      rintro t ⟨c, h1, h2, h3, rfl⟩
      have inj : ∀ s ∈ c, ∀ t ∈ c, bar s = bar t → s = t := fun s hs t ht =>
        bar_inj (h2 s hs) (h2 t ht)
      refine affineIndependent_of_combo fun w e0 e1 v hv => ?_
      rw [Finset.sum_image inj] at e0 e1
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
      exact bar_indep h2 h3 (a := fun s => w (bar s)) e0 e1 s hs
    inter_subset_convexHull := by
      rintro t t' ⟨c, h1, h2, h3, rfl⟩ ⟨c', h1', h2', h3', rfl⟩ x ⟨hx, hx'⟩
      obtain ⟨d, hd, a, a0, a1, a2⟩ := (mem_hull_bar h2).1 hx
      obtain ⟨d', hd', a', a0', a1', a2'⟩ := (mem_hull_bar h2').1 hx'
      have hp : ∀ (c d : Finset (Finset E)) (a : Finset E → ℝ), (∀ s ∈ c, s ∈ K.faces) → d ⊆ c →
          (∀ s ∈ d, 0 < a s) → ∀ s ∈ d, 0 < a s * (s.card : ℝ)⁻¹ := fun c d a h2 hd a0 s hs =>
        mul_pos (a0 s hs) (inv_pos.2 (by
          exact_mod_cast (K.nonempty_of_mem_faces (h2 s (hd hs))).card_pos))
      obtain ⟨e, -⟩ := chain_unique d.card d d' (fun s => a s * (s.card : ℝ)⁻¹)
        (fun s => a' s * (s.card : ℝ)⁻¹) rfl (h3.mono hd) (h3'.mono hd')
        (fun s hs => K.nonempty_of_mem_faces (h2 s (hd hs)))
        (fun s hs => K.nonempty_of_mem_faces (h2' s (hd' hs))) (hp c d a h2 hd a0)
        (hp c' d' a' h2' hd' a0') fun v => by
          rw [← coord_chain (h3.mono hd) (fun s hs => h2 s (hd hs)) (fun s hs => (a0 s hs).le) a1,
            ← coord_chain (h3'.mono hd') (fun s hs => h2' s (hd' hs))
              (fun s hs => (a0' s hs).le) a1', a2, a2']
      rw [← a2]
      refine (convex_convexHull ℝ _).sum_mem (fun s hs => (a0 s hs).le) a1 fun s hs =>
        subset_convexHull ℝ _ ⟨?_, ?_⟩
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hd hs))
      · exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (hd' (e ▸ hs))) }

theorem mem_sdCx [DecidableEq E] {t : Finset E} : t ∈ (sdCx K).faces ↔
    ∃ c : Finset (Finset E), c.Nonempty ∧ (∀ s ∈ c, s ∈ K.faces) ∧ IsChainF c ∧
      t = c.image bar := by
  unfold sdCx
  constructor <;> rintro ⟨c, h1, h2, h3, h4⟩ <;> exact ⟨c, h1, h2, h3, by rw [h4]; congr!⟩

/-- A point of a simplex of `K` lies in a simplex of the subdivision, given by a chain of faces of
this simplex. -/
theorem exists_chain [DecidableEq E] (n : ℕ) : ∀ s ∈ K.faces, s.card = n → ∀ x ∈ convexHull ℝ
    (s : Set E), ∃ c : Finset (Finset E), c.Nonempty ∧ (∀ t ∈ c, t ∈ K.faces ∧ t ⊆ s) ∧
      IsChainF c ∧ x ∈ convexHull ℝ ((c.image bar : Finset E) : Set E) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs hn x hx
    have hne := K.nonempty_of_mem_faces hs
    have single : IsChainF ({s} : Finset (Finset E)) := fun a ha b hb => by
      rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact Or.inl subset_rfl
    rcases split_at_bar hs hne subset_rfl hx with ⟨-, e⟩ | ⟨h1, t, ht, hts, hst, k, hk, e⟩
    · refine ⟨{s}, Finset.singleton_nonempty _, fun t ht => ?_, single, ?_⟩
      · rw [Finset.mem_singleton.1 ht]; exact ⟨hs, subset_rfl⟩
      · rw [e]; exact subset_convexHull ℝ _ (by simp)
    · obtain ⟨c, hc, h2, h3, h4⟩ := ih t.card
        (hn ▸ Finset.card_lt_card ⟨hts, hst⟩) t ht rfl k hk
      refine ⟨insert s c, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact ⟨hs, subset_rfl⟩
        · exact ⟨(h2 u hu).1, (h2 u hu).2.trans hts⟩
      · intro u hu w hw
        rcases Finset.mem_insert.1 hu with e1 | h5 <;> rcases Finset.mem_insert.1 hw with e2 | h6
        · rw [e1, e2]; exact Or.inl subset_rfl
        · rw [e1]; exact Or.inr ((h2 w h6).2.trans hts)
        · rw [e2]; exact Or.inl ((h2 u h5).2.trans hts)
        · exact h3 u h5 w h6
      · rw [e]
        exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (Finset.mem_coe.2
          (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))))
          (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image
            (Finset.subset_insert _ _))) h4) (beta_nonneg K s x) (by linarith) (by ring)

/-- The hull of a simplex of the subdivision lies in the largest member of the chain. -/
theorem hull_bar_subset [DecidableEq E] {c : Finset (Finset E)} {m : Finset E}
    (hK : ∀ s ∈ c, s ∈ K.faces) (hm : ∀ s ∈ c, s ⊆ m) :
    convexHull ℝ ((c.image bar : Finset E) : Set E) ⊆ convexHull ℝ (m : Set E) := by
  refine convexHull_min (fun x hx => ?_) (convex_convexHull ℝ _)
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  exact convexHull_mono (Finset.coe_subset.2 (hm s hs))
    (bar_mem (K.nonempty_of_mem_faces (hK s hs)))

/-- The subdivision has the same space. -/
theorem sdCx_space (K : SimplicialComplex ℝ E) : (sdCx K).space = K.space := by
  classical
  ext x
  rw [SimplicialComplex.mem_space_iff, SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨c, h1, h2, h3, rfl⟩ := mem_sdCx.1 ht
    obtain ⟨m, hm, hmax⟩ := h3.exists_max h1
    exact ⟨m, h2 m hm, hull_bar_subset h2 hmax hx⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨c, h1, h2, h3, h4⟩ := exists_chain s.card s hs rfl x hx
    exact ⟨_, mem_sdCx.2 ⟨c, h1, fun t ht => (h2 t ht).1, h3, rfl⟩, h4⟩

/-- The subdivision of a finite complex is finite. -/
theorem sdCx_finite (hK : K.faces.Finite) : (sdCx K).faces.Finite := by
  classical
  refine ((hK.toFinset.powerset.image fun c => c.image bar).finite_toSet).subset fun t ht => ?_
  obtain ⟨c, -, h2, -, rfl⟩ := mem_sdCx.1 ht
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_powerset.2 fun s hs =>
    hK.mem_toFinset.2 (h2 s hs)))

end

end DetCofPos.Alexander
