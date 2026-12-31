import DetCofPos.Brick.Cell

/-!
# The barycentric subdivision of the paving

Every point of the space is in a unique way a combination with positive weights of the centres of
the cells of a chain of cliques: `exists_rep` and `IsRep.unique`.
-/

open Set

namespace DetCofPos.Brick

open Alexander (IsChainF)

/-- `p` is the combination of the centres of the cells of the chain `c` with the weights `a`. -/
structure IsRep (c : Finset (Finset Lat)) (a : Finset Lat → ℝ) (p : Sp 3) : Prop where
  chain : IsChainF c
  clq : ∀ s ∈ c, Clq s ∧ s.Nonempty
  pos : ∀ s ∈ c, 0 < a s
  sum : ∑ s ∈ c, a s = 1
  bary : ∑ s ∈ c, a s • qpt s = p

variable {c c' : Finset (Finset Lat)} {a a' : Finset Lat → ℝ} {p : Sp 3} {m : Finset Lat}

theorem IsRep.nonempty (h : IsRep c a p) : c.Nonempty :=
  Finset.nonempty_iff_ne_empty.2 fun e => by have := h.sum; simp [e] at this

theorem _root_.DetCofPos.Alexander.IsChainF.exists_min {V : Type*} {c : Finset (Finset V)}
    (h : IsChainF c) (hne : c.Nonempty) : ∃ m ∈ c, ∀ s ∈ c, m ⊆ s := by
  obtain ⟨l, hl, hmin⟩ := c.exists_min_image Finset.card hne
  exact ⟨l, hl, fun s hs => (h l hl s hs).elim id fun h' =>
    (Finset.eq_of_subset_of_card_le h' (hmin s hs)).symm.subset⟩

/-- A brick that is in all the cliques contains the point. -/
theorem IsRep.mem_brk (h : IsRep c a p) {x : Lat} (hx : ∀ s ∈ c, x ∈ s) : p ∈ brk x := by
  rw [← h.bary]
  exact (convex_brk x).sum_mem (fun s hs => (h.pos s hs).le) h.sum
    fun s hs => qpt_mem (h.clq s hs).1 (hx s hs)

theorem IsRep.erase [DecidableEq (Finset Lat)] (h : IsRep c a p) (hm : m ∈ c) (hc : c ≠ {m}) :
    0 < 1 - a m ∧ ∃ p', IsRep (c.erase m) (fun s => a s / (1 - a m)) p' ∧
      p = a m • qpt m + (1 - a m) • p' := by
  have e1 : ∑ s ∈ c.erase m, a s = 1 - a m := by
    rw [← h.sum, ← Finset.add_sum_erase _ _ hm]; ring
  have hne : (c.erase m).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro e
    exact hc (by rw [← Finset.insert_erase hm, e]; rfl)
  have hr : 0 < 1 - a m := by
    rw [← e1]; exact Finset.sum_pos (fun s hs => h.pos s (Finset.mem_of_mem_erase hs)) hne
  refine ⟨hr, ∑ s ∈ c.erase m, (a s / (1 - a m)) • qpt s,
    ⟨h.chain.mono (Finset.erase_subset _ _), fun s hs => h.clq s (Finset.mem_of_mem_erase hs),
      fun s hs => div_pos (h.pos s (Finset.mem_of_mem_erase hs)) hr, ?_, rfl⟩, ?_⟩
  · rw [← Finset.sum_div, e1, div_self hr.ne']
  · rw [← h.bary, ← Finset.add_sum_erase _ _ hm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul, mul_div_cancel₀ _ hr.ne']

/-- **The smallest clique and its weight are given by the point.** -/
theorem IsRep.min_eq (h : IsRep c a p) (hm : m ∈ c) (hmin : ∀ s ∈ c, m ⊆ s) :
    idx p = m ∧ gau m p = 1 - a m := by
  classical
  obtain ⟨hcl, hne⟩ := h.clq m hm
  have hp : ∀ x ∈ m, p ∈ brk x := fun x hx => h.mem_brk fun s hs => hmin s hs hx
  have key : gau m p = 1 - a m := by
    by_cases hc : c = {m}
    · subst hc
      have h1 := h.sum; have h2 := h.bary
      rw [Finset.sum_singleton] at h1 h2
      rw [h1, one_smul] at h2
      rw [← h2, gau_qpt, h1, sub_self]
    · obtain ⟨hr, p', h', e⟩ := h.erase hm hc
      obtain ⟨m', hm', hmin'⟩ := h'.chain.exists_min h'.nonempty
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hm'
      obtain ⟨k, hk, hkm⟩ : ∃ k ∈ m', k ∉ m := by
        by_contra! hcon
        exact h1 (Finset.Subset.antisymm hcon (hmin m' h2))
      have h3 : gau m p' = 1 := gau_eq_one hcl hne
        (fun x hx => h'.mem_brk fun s hs => hmin s (Finset.mem_of_mem_erase hs) hx) hkm
        (h'.mem_brk fun s hs => hmin' s hs hk)
      have e' : p = qpt m + (1 - a m) • (p' - qpt m) := by rw [e]; module
      rw [e', gau_ray _ _ hr.le, h3, mul_one]
  exact ⟨idx_eq hcl hne hp (by rw [key]; linarith [h.pos m hm]), key⟩

theorem IsRep.idx_mem (h : IsRep c a p) : idx p ∈ c ∧ ∀ s ∈ c, idx p ⊆ s := by
  obtain ⟨m, hm, hmin⟩ := h.chain.exists_min h.nonempty
  rw [(h.min_eq hm hmin).1]; exact ⟨hm, hmin⟩

theorem rep_unique (n : ℕ) : ∀ (c c' : Finset (Finset Lat)) (a a' : Finset Lat → ℝ) (p : Sp 3),
    c.card = n → IsRep c a p → IsRep c' a' p → c = c' ∧ ∀ s ∈ c, a s = a' s := by
  classical
  induction n with
  | zero =>
    intro c c' a a' p hn h _
    exact absurd h.nonempty (by rw [Finset.card_eq_zero.1 hn]; exact Finset.not_nonempty_empty)
  | succ n ih =>
    intro c c' a a' p hn h h'
    obtain ⟨m1, m2⟩ := h.idx_mem
    obtain ⟨m1', m2'⟩ := h'.idx_mem
    set m := idx p
    have ea : a m = a' m := by
      have h1 := (h.min_eq m1 m2).2; have h2 := (h'.min_eq m1' m2').2; linarith
    by_cases hc : c = {m}
    · have h1 := h.sum
      rw [hc, Finset.sum_singleton] at h1
      have hc' : c' = {m} := by
        by_contra hc'
        have := (h'.erase m1' hc').1
        rw [← ea, h1, sub_self] at this; exact lt_irrefl _ this
      refine ⟨hc.trans hc'.symm, fun s hs => ?_⟩
      rw [hc, Finset.mem_singleton] at hs
      rw [hs, ea]
    · obtain ⟨hr, q, k1, k2⟩ := h.erase m1 hc
      have hc' : c' ≠ {m} := fun hc' => by
        have h1 := h'.sum
        rw [hc', Finset.sum_singleton, ← ea] at h1
        rw [h1, sub_self] at hr; exact lt_irrefl _ hr
      obtain ⟨hr', q', k1', k2'⟩ := h'.erase m1' hc'
      rw [← ea] at k1' k2'
      have eq : q = q' := by
        have := k2.symm.trans k2'
        exact smul_right_injective _ hr.ne' (add_left_cancel this)
      rw [← eq] at k1'
      obtain ⟨e1, e2⟩ := ih _ _ _ _ q (by rw [Finset.card_erase_of_mem m1, hn]; rfl) k1 k1'
      refine ⟨by rw [← Finset.insert_erase m1, e1, Finset.insert_erase m1'], fun s hs => ?_⟩
      by_cases hsm : s = m
      · rw [hsm, ea]
      · have := e2 s (Finset.mem_erase.2 ⟨hsm, hs⟩)
        rwa [div_left_inj' hr.ne'] at this

/-- **Uniqueness.** -/
theorem IsRep.unique (h : IsRep c a p) (h' : IsRep c' a' p) : c = c' ∧ ∀ s ∈ c, a s = a' s :=
  rep_unique _ _ _ _ _ _ rfl h h'

theorem exists_rep_aux (n : ℕ) : ∀ p : Sp 3, 4 ≤ (idx p).card + n →
    ∃ c a, IsRep c a p := by
  classical
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro p hn
    have hcl := idx_clq p
    have hne := idx_nonempty p
    have hp : ∀ x ∈ idx p, p ∈ brk x := fun x hx => mem_idx.1 hx
    set s := idx p with hs
    have h1 : gau s p < 1 := by
      refine lt_of_le_of_ne (gau_le_one hcl hne hp) fun h => ?_
      obtain ⟨k, hk, hk'⟩ := exists_other hcl hne hp h
      exact hk (mem_idx.2 hk')
    have h0 : 0 ≤ gau s p := norm_nonneg _
    by_cases hg : gau s p = 0
    · refine ⟨{s}, fun _ => 1, ⟨?_, ?_, fun _ _ => one_pos, by simp, ?_⟩⟩
      · intro u hu v hv
        rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv]; exact Or.inl subset_rfl
      · intro u hu; rw [Finset.mem_singleton.1 hu]; exact ⟨hcl, hne⟩
      · rw [Finset.sum_singleton, one_smul]
        funext i
        have h2 := (mem_cell hne).1 hp i
        have h3 := congrFun (norm_eq_zero.1 hg) i
        rcases div_eq_zero_iff.1 h3 with h3 | h3
        · linarith
        · rw [h3] at h2; linarith [abs_nonpos_iff.1 h2]
    have hg' : 0 < gau s p := lt_of_le_of_ne h0 (Ne.symm hg)
    set q : Sp 3 := qpt s + (gau s p)⁻¹ • (p - qpt s) with hq
    have hq1 : gau s q = 1 := by rw [hq, gau_ray _ _ (inv_pos.2 hg').le, inv_mul_cancel₀ hg]
    have hqs : ∀ x ∈ s, q ∈ brk x := by
      refine (mem_cell hne).2 fun i => ?_
      have h2 := norm_le_pi_norm (fun i => (q i - qpt s i) / hw s i) i
      have h3 : ‖fun i => (q i - qpt s i) / hw s i‖ = 1 := hq1
      rw [h3, Real.norm_eq_abs, abs_div, abs_of_nonneg (hw_nonneg hcl hne i)] at h2
      rcases (hw_nonneg hcl hne i).eq_or_lt with h4 | h4
      · have h5 := (mem_cell hne).1 hp i
        rw [← h4] at h5 ⊢
        simp only [hq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, abs_nonpos_iff.1 h5]
        simp
      · exact (div_le_one h4).1 h2
    obtain ⟨k, hk, hkq⟩ := exists_other hcl hne hqs hq1
    have sub : insert k s ⊆ idx q := fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact mem_idx.2 hkq
      · exact mem_idx.2 (hqs x hx)
    have hcard : s.card + 1 ≤ (idx q).card := by
      rw [← Finset.card_insert_of_notMem hk]; exact Finset.card_le_card sub
  · have := clq_card (idx_clq q)
    omega
  · obtain ⟨c, a, h⟩ := ih q (by omega)
    have hsc : ∀ t ∈ c, s ⊆ t := fun t ht =>
      ((Finset.subset_insert k s).trans sub).trans (h.idx_mem.2 t ht)
    have hns : s ∉ c := fun h2 => hk ((h.idx_mem.2 s h2) (sub (Finset.mem_insert_self _ _)))
    have ne : ∀ t ∈ c, t ≠ s := fun t ht e => hns (e ▸ ht)
    refine ⟨insert s c, fun t => if t = s then 1 - gau s p else gau s p * a t, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv
      rcases Finset.mem_insert.1 hu with rfl | hu <;> rcases Finset.mem_insert.1 hv with rfl | hv
      · exact Or.inl subset_rfl
      · exact Or.inl (hsc v hv)
      · exact Or.inr (hsc u hu)
      · exact h.chain u hu v hv
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ⟨hcl, hne⟩
      · exact h.clq u hu
    · intro u hu
      split_ifs with e
      · linarith
      · exact mul_pos hg' (h.pos u ((Finset.mem_insert.1 hu).resolve_left e))
    · rw [Finset.sum_insert hns, if_pos rfl, Finset.sum_congr rfl fun t ht => if_neg (ne t ht),
        ← Finset.mul_sum, h.sum]; ring
    · rw [Finset.sum_insert hns, if_pos rfl,
        Finset.sum_congr rfl fun t ht => by rw [if_neg (ne t ht), mul_smul],
        ← Finset.smul_sum, h.bary, hq, smul_add, smul_smul, mul_inv_cancel₀ hg]
      module

/-- **Existence.** -/
theorem exists_rep (p : Sp 3) : ∃ c a, IsRep c a p := exists_rep_aux 4 p (by omega)

end DetCofPos.Brick
