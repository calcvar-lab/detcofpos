import DetCofPos.Brick.Arith

/-!
# The cells of the paving by bricks

`brk x` is the brick of `x` at the scale `6`. The cell of a clique `s` is the intersection of its
bricks; it is the box of centre `qpt s` and half sides `hw s i`. `idx p` is the set of the bricks
that contain `p`. The function `gau s` is the gauge of the cell of `s`, for its centre.
-/

open Set

namespace DetCofPos.Brick

/-- The brick of `x`, at the scale `6`. -/
def brk (x : Lat) : Set (Sp 3) := {p | ∀ i, |p i - ctr x i| ≤ 3}

/-- The largest value of the coordinate `i` of the centres. -/
noncomputable def hiC (s : Finset Lat) (i : Fin 3) : ℤ :=
  if h : s.Nonempty then s.sup' h fun x => ctr x i else 0

/-- The smallest value of the coordinate `i` of the centres. -/
noncomputable def loC (s : Finset Lat) (i : Fin 3) : ℤ :=
  if h : s.Nonempty then s.inf' h fun x => ctr x i else 0

/-- The centre of the cell of `s`. -/
noncomputable def qpt (s : Finset Lat) : Sp 3 := fun i => ((hiC s i : ℝ) + loC s i) / 2

/-- The half sides of the cell of `s`. -/
noncomputable def hw (s : Finset Lat) (i : Fin 3) : ℝ := 3 - ((hiC s i : ℝ) - loC s i) / 2

/-- The gauge of the cell of `s`. -/
noncomputable def gau (s : Finset Lat) (p : Sp 3) : ℝ := ‖fun i => (p i - qpt s i) / hw s i‖

variable {s t : Finset Lat} {p : Sp 3} {x y : Lat}

theorem exists_hi (h : s.Nonempty) (i : Fin 3) :
    (∃ a ∈ s, hiC s i = ctr a i) ∧ ∀ a ∈ s, ctr a i ≤ hiC s i := by
  simp only [hiC, dif_pos h]
  exact ⟨s.exists_mem_eq_sup' h _, fun a ha => Finset.le_sup' (fun x => ctr x i) ha⟩

theorem exists_lo (h : s.Nonempty) (i : Fin 3) :
    (∃ a ∈ s, loC s i = ctr a i) ∧ ∀ a ∈ s, loC s i ≤ ctr a i := by
  simp only [loC, dif_pos h]
  exact ⟨s.exists_mem_eq_inf' h _, fun a ha => Finset.inf'_le (fun x => ctr x i) ha⟩

theorem hi_sub_lo (hs : Clq s) (h : s.Nonempty) (i : Fin 3) : hiC s i - loC s i ≤ 6 := by
  obtain ⟨⟨a, ha, ea⟩, -⟩ := exists_hi h i
  obtain ⟨⟨b, hb, eb⟩, -⟩ := exists_lo h i
  rw [ea, eb]
  exact (abs_le.1 (adj_iff.1 (hs a ha b hb) i)).2

theorem hw_nonneg (hs : Clq s) (h : s.Nonempty) (i : Fin 3) : 0 ≤ hw s i := by
  have : ((hiC s i - loC s i : ℤ) : ℝ) ≤ 6 := by exact_mod_cast hi_sub_lo hs h i
  push_cast at this
  unfold hw; linarith

/-- The cell of `s` is a box. -/
theorem mem_cell (h : s.Nonempty) : (∀ x ∈ s, p ∈ brk x) ↔ ∀ i, |p i - qpt s i| ≤ hw s i := by
  constructor
  · intro H i
    obtain ⟨⟨a, ha, ea⟩, -⟩ := exists_hi h i
    obtain ⟨⟨b, hb, eb⟩, -⟩ := exists_lo h i
    have h1 := abs_le.1 (H a ha i)
    have h2 := abs_le.1 (H b hb i)
    rw [← ea] at h1; rw [← eb] at h2
    rw [abs_le]; simp only [qpt, hw]
    constructor <;> linarith [h1.1, h2.2]
  · intro H x hx i
    have h1 : (ctr x i : ℝ) ≤ hiC s i := by exact_mod_cast (exists_hi h i).2 x hx
    have h2 : (loC s i : ℝ) ≤ ctr x i := by exact_mod_cast (exists_lo h i).2 x hx
    have h3 := abs_le.1 (H i)
    simp only [qpt, hw] at h3
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]

theorem qpt_mem (hs : Clq s) (hx : x ∈ s) : qpt s ∈ brk x :=
  (mem_cell ⟨x, hx⟩).2 (fun i => by rw [sub_self, abs_zero]; exact hw_nonneg hs ⟨x, hx⟩ i) x hx

theorem hiC_singleton (x : Lat) (i : Fin 3) : hiC {x} i = ctr x i := by simp [hiC]
theorem loC_singleton (x : Lat) (i : Fin 3) : loC {x} i = ctr x i := by simp [loC]

theorem qpt_singleton (x : Lat) (i : Fin 3) : qpt {x} i = ctr x i := by
  simp only [qpt, hiC_singleton, loC_singleton]; ring

/-! ### The bricks that contain a point -/

theorem isClosed_brk (x : Lat) : IsClosed (brk x) := by
  simp only [brk, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem convex_brk (x : Lat) : Convex ℝ (brk x) := by
  have : brk x = Icc (fun i => (ctr x i : ℝ) - 3) fun i => (ctr x i : ℝ) + 3 := by
    ext p
    simp only [brk, mem_ofPred_eq, abs_le, mem_Icc, Pi.le_def, ← forall_and]
    exact forall_congr' fun i => by constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [this]; exact convex_Icc _ _

theorem adj_of_mem (hx : p ∈ brk x) (hy : p ∈ brk y) : Adj x y := by
  refine adj_iff.2 fun i => ?_
  have h1 := abs_le.1 (hx i)
  have h2 := abs_le.1 (hy i)
  have : |((ctr x i - ctr y i : ℤ) : ℝ)| ≤ 6 := by
    push_cast; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact_mod_cast this

theorem exists_brk (p : Sp 3) : ∃ x, p ∈ brk x := by
  have key : ∀ t : ℝ, ∃ n : ℤ, |t - 6 * n| ≤ 3 := fun t => ⟨round (t / 6), by
    have := abs_le.1 (abs_sub_round (t / 6))
    rw [abs_le]; constructor <;> linarith [this.1, this.2]⟩
  obtain ⟨c, hc⟩ := key (p 2)
  obtain ⟨b, hb⟩ := key (p 1 + 3 * c)
  obtain ⟨a, ha⟩ := key (p 0 + 2 * b + 2 * c)
  refine ⟨![a, b, c], fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, ctr_zero, Matrix.cons_val]; push_cast
    convert ha using 2; ring
  · simp only [Fin.mk_one, ctr_one, Matrix.cons_val]; push_cast
    convert hb using 2; ring
  · simp only [Fin.reduceFinMk, ctr_two, Matrix.cons_val]; push_cast
    exact hc

theorem finite_idx (p : Sp 3) : {x | p ∈ brk x}.Finite := by
  obtain ⟨x, hx⟩ := exists_brk p
  refine (Set.finite_Icc (fun i => x i - 1) fun i => x i + 1).subset fun y hy => ?_
  have h := adj_of_mem hx hy
  constructor <;> intro i <;> rcases h with h | h <;> rcases h i with h | h <;> simp only <;> omega

/-- The bricks that contain `p`. -/
noncomputable def idx (p : Sp 3) : Finset Lat := (finite_idx p).toFinset

@[simp] theorem mem_idx : x ∈ idx p ↔ p ∈ brk x := by simp [idx]

theorem idx_nonempty (p : Sp 3) : (idx p).Nonempty := (exists_brk p).imp fun _ => mem_idx.2

theorem idx_clq (p : Sp 3) : Clq (idx p) :=
  fun _ hx _ hy => adj_of_mem (mem_idx.1 hx) (mem_idx.1 hy)

theorem clq_card (hs : Clq s) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  · obtain ⟨z, c, -, rfl, h3⟩ := hs.exists_corS h
    rw [card_corS]; exact clq_card_aux c h3

/-! ### The gauge -/

theorem ctr_cor (x : Lat) (a b : Fin 8) (i : Fin 3) :
    ctr (x + cor a) i - ctr (x + cor b) i = ctr (cor a) i - ctr (cor b) i := by
  rw [ctr_add, ctr_add]; ring

/-- In the cell of `s`, a point of another brick is at an end of a nondegenerate coordinate. -/
theorem exists_end (h : s.Nonempty) (hp : ∀ x ∈ s, p ∈ brk x) {k : Lat} (hk : k ∉ s)
    (hpk : p ∈ brk k) : ∃ i, 0 < hw s i ∧ |p i - qpt s i| = hw s i := by
  classical
  have hcl : Clq (insert k s) := by
    have : insert k s ⊆ idx p := fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact mem_idx.2 hpk
      · exact mem_idx.2 (hp y hy)
    exact (idx_clq p).mono this
  obtain ⟨z, c, -, e, h3⟩ := hcl.exists_corS ⟨k, Finset.mem_insert_self _ _⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j ∈ c, z + cor j = k := by
    have := Finset.mem_insert_self k s; rw [e] at this; simpa [corS] using this
  have mem : ∀ y ∈ s, ∃ a ∈ c.erase j, z + cor a = y := fun y hy => by
    have : y ∈ insert (z + cor j) s := Finset.mem_insert_of_mem hy
    rw [e] at this
    obtain ⟨a, ha, rfl⟩ : ∃ a ∈ c, z + cor a = y := by simpa [corS] using this
    exact ⟨a, Finset.mem_erase.2 ⟨fun h => hk (h ▸ hy), ha⟩, rfl⟩
  have mem' : ∀ a ∈ c.erase j, z + cor a ∈ s := fun a ha => by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 ha
    have : z + cor a ∈ insert (z + cor j) s := by rw [e]; exact mem_corS.2 h2
    exact (Finset.mem_insert.1 this).resolve_left fun h => h1 (cor_inj _ _ (add_left_cancel h))
  obtain ⟨i, h4, a, ha, h5⟩ := new_aux (c.erase j) j (by
    obtain ⟨y, hy⟩ := h; obtain ⟨a, ha, -⟩ := mem y hy; exact ⟨a, ha⟩)
    (Finset.notMem_erase _ _) (by rw [Finset.insert_erase hj]; exact h3)
  obtain ⟨⟨u, hu, eu⟩, hu'⟩ := exists_hi h i
  obtain ⟨⟨v, hv, ev⟩, hv'⟩ := exists_lo h i
  have h6 : hiC s i - loC s i < 6 := by
    obtain ⟨a, ha, rfl⟩ := mem u hu
    obtain ⟨b, hb, rfl⟩ := mem v hv
    rw [eu, ev, ctr_cor]; exact h4 a ha b hb
  have h6' : (hiC s i : ℝ) - loC s i < 6 := by exact_mod_cast h6
  have k1 := (mem_cell h).1 hp i
  refine ⟨i, by unfold hw; linarith, le_antisymm k1 ?_⟩
  rw [← ctr_cor z, ← ctr_cor z] at h5
  have k2 := abs_le.1 (hpk i)
  have k3 : (ctr (z + cor a) i : ℝ) ≤ hiC s i := by exact_mod_cast hu' _ (mem' a ha)
  have k4 : (loC s i : ℝ) ≤ ctr (z + cor a) i := by exact_mod_cast hv' _ (mem' a ha)
  rw [abs_le] at k1
  simp only [hw, qpt] at k1 ⊢
  rcases h5 with h5 | h5
  · have : (ctr (z + cor j) i : ℝ) - ctr (z + cor a) i = 6 := by exact_mod_cast h5
    refine le_trans ?_ (le_abs_self _); linarith [k2.1]
  · have : (ctr (z + cor a) i : ℝ) - ctr (z + cor j) i = 6 := by exact_mod_cast h5
    refine le_trans ?_ (neg_le_abs _); linarith [k2.2]

theorem gau_le_one (hs : Clq s) (h : s.Nonempty) (hp : ∀ x ∈ s, p ∈ brk x) : gau s p ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hw_nonneg hs h i)]
  exact div_le_one_of_le₀ ((mem_cell h).1 hp i) (hw_nonneg hs h i)

theorem gau_eq_one (hs : Clq s) (h : s.Nonempty) (hp : ∀ x ∈ s, p ∈ brk x) {k : Lat} (hk : k ∉ s)
    (hpk : p ∈ brk k) : gau s p = 1 := by
  refine le_antisymm (gau_le_one hs h hp) ?_
  obtain ⟨i, h1, h2⟩ := exists_end h hp hk hpk
  refine le_trans ?_ (norm_le_pi_norm _ i)
  rw [Real.norm_eq_abs, abs_div, h2, abs_of_pos h1, div_self h1.ne']

/-- The gauge is less than `1` in the relative interior only. -/
theorem idx_eq (hs : Clq s) (h : s.Nonempty) (hp : ∀ x ∈ s, p ∈ brk x) (h1 : gau s p < 1) :
    idx p = s := by
  refine Finset.Subset.antisymm (fun k hk => ?_) fun x hx => mem_idx.2 (hp x hx)
  by_contra hks
  exact h1.ne (gau_eq_one hs h hp hks (mem_idx.1 hk))

theorem gau_ray (s : Finset Lat) (p : Sp 3) {r : ℝ} (hr : 0 ≤ r) :
    gau s (qpt s + r • (p - qpt s)) = r * gau s p := by
  unfold gau
  rw [← abs_of_nonneg hr, ← Real.norm_eq_abs, ← norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  congr 1; funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

theorem gau_qpt (s : Finset Lat) : gau s (qpt s) = 0 := by
  have := gau_ray s (qpt s) le_rfl
  simpa using this

theorem idx_qpt (hs : Clq s) (h : s.Nonempty) : idx (qpt s) = s :=
  idx_eq hs h (fun _ hx => qpt_mem hs hx) (by rw [gau_qpt]; exact zero_lt_one)

/-! ### The bricks near a point -/

theorem ctr_inj : Function.Injective ctr := fun x y h => by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [ctr_zero, ctr_one, ctr_two] at h0 h1 h2
  funext i; fin_cases i
  · change x 0 = y 0; omega
  · change x 1 = y 1; omega
  · change x 2 = y 2; omega

theorem locallyFinite_brk : LocallyFinite brk := by
  intro p
  refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p one_pos, ?_⟩
  refine ((Set.finite_Icc (fun i => ⌊p i⌋ - 5) fun i => ⌊p i⌋ + 5).preimage
    ctr_inj.injOn).subset ?_
  rintro x ⟨u, hu, hup⟩
  have key : ∀ i, ⌊p i⌋ - 5 ≤ ctr x i ∧ ctr x i ≤ ⌊p i⌋ + 5 := fun i => by
    have h1 := abs_le.1 (hu i)
    have h2 := abs_lt.1 (((dist_pi_lt_iff one_pos).1 hup i))
    have h3 := Int.floor_le (p i)
    have h4 := Int.lt_floor_add_one (p i)
    constructor
    · have : ((⌊p i⌋ - 5 : ℤ) : ℝ) < (ctr x i : ℝ) + 1 := by push_cast; linarith [h1.2, h2.1]
      have : ⌊p i⌋ - 5 < ctr x i + 1 := by exact_mod_cast this
      omega
    · have : (ctr x i : ℝ) < ((⌊p i⌋ + 5 + 1 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
      have : ctr x i < ⌊p i⌋ + 5 + 1 := by exact_mod_cast this
      omega
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

theorem idx_near (p : Sp 3) : ∀ᶠ u in nhds p, idx u ⊆ idx p := by
  filter_upwards [locallyFinite_brk.eventually_subset isClosed_brk p] with u hu x hx
  exact mem_idx.2 (hu (mem_idx.1 hx))

/-- The points whose bricks are all in `S` form an open set. -/
theorem isOpen_idx (S : Set Lat) : IsOpen {p | (idx p : Set Lat) ⊆ S} :=
  isOpen_iff_mem_nhds.2 fun p hp => (idx_near p).mono fun _ hu =>
    (Finset.coe_subset.2 hu).trans hp

/-- **A boundary point of a cell is in another brick.** -/
theorem exists_other (hs : Clq s) (h : s.Nonempty) (hp : ∀ x ∈ s, p ∈ brk x) (h1 : gau s p = 1) :
    ∃ k ∉ s, p ∈ brk k := by
  classical
  obtain ⟨i, hi, hpi⟩ : ∃ i, 0 < hw s i ∧ |p i - qpt s i| = hw s i := by
    by_contra! hcon
    refine h1.not_lt ((pi_norm_lt_iff zero_lt_one).2 fun i => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hw_nonneg hs h i)]
    rcases (hw_nonneg hs h i).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; exact zero_lt_one
    · exact (div_lt_one h0).2 (lt_of_le_of_ne ((mem_cell h).1 hp i) (hcon i h0))
  obtain ⟨z, c, h0c, rfl, h3⟩ := hs.exists_corS h
  have mem : ∀ y ∈ corS z c, ∃ a ∈ c, z + cor a = y := fun y hy => by simpa [corS] using hy
  obtain ⟨⟨u, hu, eu⟩, hu'⟩ := exists_hi h i
  obtain ⟨⟨v, hv, ev⟩, hv'⟩ := exists_lo h i
  have nd : ∀ a ∈ c, ∀ b ∈ c, ctr (cor a) i - ctr (cor b) i < 6 := fun a ha b hb => by
    have k1 := hu' _ (mem_corS (x := z).2 ha)
    have k2 := hv' _ (mem_corS (x := z).2 hb)
    have k3 : (hiC (corS z c) i : ℝ) - loC (corS z c) i < 6 := by unfold hw at hi; linarith
    have k3 : hiC (corS z c) i - loC (corS z c) i < 6 := by exact_mod_cast k3
    rw [← ctr_cor z]; omega
  -- the direction
  set e : Bool := decide (0 ≤ p i - qpt (corS z c) i) with he
  obtain ⟨d, hd⟩ := exit_aux c ⟨0, h0c⟩ h3 i e nd
  let w : Sp 3 := fun j => if j = i then (if e then 1 else -1) else
    if d j = 1 then 1 else if d j = 2 then -1 else 0
  have out : ∀ ε : ℝ, 0 < ε → ∀ y ∈ corS z c, p + ε • w ∉ brk y := by
    intro ε hε y hy hcon
    obtain ⟨b, hb, rfl⟩ := mem y hy
    rcases hd b hb with h4 | ⟨j, hj, h4⟩
    · have k1 := abs_le.1 (hcon i)
      by_cases h5 : 0 ≤ p i - qpt (corS z c) i
      · have e1 : e = true := decide_eq_true h5
        rw [if_pos e1] at h4
        obtain ⟨a, ha, rfl⟩ := mem v hv
        have k2 := h4 a ha
        rw [← sub_nonpos, ← ctr_cor z, sub_nonpos, ← ev] at k2
        have k3 : (ctr (z + cor b) i : ℝ) ≤ loC (corS z c) i := by exact_mod_cast k2
        rw [abs_of_nonneg h5] at hpi
        simp only [Pi.add_apply, Pi.smul_apply, w, if_true, e1, smul_eq_mul, mul_one] at k1
        simp only [qpt, hw] at hpi
        linarith [k1.2]
      · have e1 : e = false := decide_eq_false h5
        rw [if_neg (by rw [e1]; exact Bool.false_ne_true)] at h4
        obtain ⟨a, ha, rfl⟩ := mem u hu
        have k2 := h4 a ha
        rw [← sub_nonpos, ← ctr_cor z, sub_nonpos, ← eu] at k2
        have k3 : (hiC (corS z c) i : ℝ) ≤ ctr (z + cor b) i := by exact_mod_cast k2
        rw [abs_of_neg (not_le.1 h5)] at hpi
        simp only [Pi.add_apply, Pi.smul_apply, w, if_true, e1, Bool.false_eq_true, if_false,
          smul_eq_mul] at k1
        simp only [qpt, hw] at hpi
        linarith [k1.1]
    · have k1 := abs_le.1 (hcon j)
      rcases h4 with ⟨h4, a, ha, h5⟩ | ⟨h4, a, ha, h5⟩
      · rw [← ctr_cor z] at h5
        have h5 : (ctr (z + cor a) j : ℝ) - ctr (z + cor b) j = 6 := by exact_mod_cast h5
        have k2 := abs_le.1 (hp _ (mem_corS.2 ha) j)
        simp only [Pi.add_apply, Pi.smul_apply, w, if_neg hj, h4, if_true, smul_eq_mul] at k1
        linarith [k1.2, k2.1]
      · rw [← ctr_cor z] at h5
        have h5 : (ctr (z + cor b) j : ℝ) - ctr (z + cor a) j = 6 := by exact_mod_cast h5
        have k2 := abs_le.1 (hp _ (mem_corS.2 ha) j)
        have : ¬ (2 : Fin 3) = 1 := by decide
        simp only [Pi.add_apply, Pi.smul_apply, w, if_neg hj, h4, if_neg this, if_true,
          smul_eq_mul] at k1
        linarith [k1.1, k2.2]
  -- a near point of another brick
  have hlim : Filter.Tendsto (fun ε : ℝ => p + ε • w) (nhdsWithin 0 (Ioi 0)) (nhds p) := by
    have : Continuous fun ε : ℝ => p + ε • w := by fun_prop
    have := this.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h4, h5⟩ := ((hlim.eventually (idx_near p)).and self_mem_nhdsWithin).exists
  obtain ⟨k, hk⟩ := idx_nonempty (p + ε • w)
  exact ⟨k, fun h => out ε h5 k h (mem_idx.1 hk), mem_idx.1 (h4 hk)⟩

end DetCofPos.Brick
