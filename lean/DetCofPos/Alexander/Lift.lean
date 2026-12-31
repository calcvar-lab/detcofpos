import DetCofPos.Alexander.BandMap

/-!
# A vertical displacement

This is used in Step 5 of Section 4 of [Alex]. Let `e ≥ 0` be a piecewise affine function on a
region `C` of the plane, and let `a ≤ c`. The map `lft e a c` preserves the vertical lines, and it
is the identity outside the heights `[a, c]`. It moves the point `(p, z)` to `(p, z + e p)` if
`e p ≤ z - a` and `2 * e p ≤ c - z`.

* `lft_isDist`: the distortion of this map is at most `5 * n * R`, if `e` has at most `n` pieces and
  the Lipschitz constant `R` on each piece.
* `mem_lft_iff`: the image of a set, on a vertical line.
-/

open Set Metric

namespace DetCofPos.Alexander

/-- The new height. -/
noncomputable def lh (a c E z : ℝ) : ℝ := z + max 0 (min E (min (z - a) ((c - z) / 2)))

section lh

variable {a c E z z' : ℝ}

theorem lh_strictMono (a c E : ℝ) : StrictMono (lh a c E) := by
  intro z z' h
  have h1 : lh a c E z' ≥ z' := le_add_of_nonneg_right (le_max_left _ _)
  unfold lh at *
  rcases le_total (min E (min (z - a) ((c - z) / 2))) 0 with k | k
  · rw [max_eq_left k]; linarith
  rw [max_eq_right k]
  have k1 := min_le_left E (min (z - a) ((c - z) / 2))
  have k2 := (min_le_right E (min (z - a) ((c - z) / 2))).trans (min_le_left _ _)
  have k3 := (min_le_right E (min (z - a) ((c - z) / 2))).trans (min_le_right _ _)
  have h2 := le_max_right 0 (min E (min (z' - a) ((c - z') / 2)))
  rcases min_choice E (min (z' - a) ((c - z') / 2)) with e | e
  · rw [e] at h2 h1 ⊢; linarith
  · rcases min_choice (z' - a) ((c - z') / 2) with e' | e' <;> rw [e, e'] at h2 ⊢ <;> linarith

theorem continuous_lh (a c E : ℝ) : Continuous (lh a c E) := by unfold lh; fun_prop

theorem lh_low (h : z ≤ a) : lh a c E z = z := by
  unfold lh
  rw [max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))), add_zero]

theorem lh_high (h : c ≤ z) : lh a c E z = z := by
  unfold lh
  rw [max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))), add_zero]

theorem lh_mid (h0 : 0 ≤ E) (h1 : E ≤ z - a) (h2 : E ≤ (c - z) / 2) : lh a c E z = z + E := by
  unfold lh; rw [min_eq_left (le_min h1 h2), max_eq_right h0]

theorem lh_left (h0 : a ≤ z) (h1 : z - a ≤ E) (h2 : z - a ≤ (c - z) / 2) :
    lh a c E z = 2 * z - a := by
  unfold lh; rw [min_eq_left h2, min_eq_right h1, max_eq_right (by linarith)]; ring

theorem lh_right (h0 : z ≤ c) (h1 : (c - z) / 2 ≤ E) (h2 : (c - z) / 2 ≤ z - a) :
    lh a c E z = (z + c) / 2 := by
  unfold lh; rw [min_eq_right h2, min_eq_right h1, max_eq_right (by linarith)]; ring

theorem exists_lh (E : ℝ) {lo hi : ℝ} (h1 : lo ≤ a) (h2 : c ≤ hi) (h : lo ≤ z) (h' : z ≤ hi) :
    ∃ y, lo ≤ y ∧ y ≤ hi ∧ lh a c E y = z := by
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc (h.trans h') (continuous_lh a c E).continuousOn
    (by rw [lh_low h1, lh_high h2]; exact ⟨h, h'⟩ : z ∈ _)
  exact ⟨y, hy.1, hy.2, e⟩

theorem lh_mem {lo hi : ℝ} (h1 : lo ≤ a) (h2 : c ≤ hi) (h : lo ≤ z) (h' : z ≤ hi) :
    lo ≤ lh a c E z ∧ lh a c E z ≤ hi := by
  have k1 := (lh_strictMono a c E).monotone h
  have k2 := (lh_strictMono a c E).monotone h'
  rw [lh_low h1] at k1; rw [lh_high h2] at k2
  exact ⟨k1, k2⟩

end lh

/-- The vertical displacement. -/
noncomputable def lft (e : Sp 2 → ℝ) (a c : ℝ) (x : Sp 3) : Sp 3 :=
  emb (pt (hor x) (lh a c (e (hor x)) (x 2)))

variable {C : Set (Sp 2)} {e : Sp 2 → ℝ} {a c n R lo hi : ℝ}

theorem hor_lft (x : Sp 3) : hor (lft e a c x) = hor x := hor_emb _

theorem lft_two (x : Sp 3) : lft e a c x 2 = lh a c (e (hor x)) (x 2) := rfl

theorem lft_low {x : Sp 3} (h : x 2 ≤ a) : lft e a c x = x :=
  sp3_ext (hor_lft x) (lh_low h)

theorem lft_high {x : Sp 3} (h : c ≤ x 2) : lft e a c x = x :=
  sp3_ext (hor_lft x) (lh_high h)

theorem lft_inj (e : Sp 2 → ℝ) (a c : ℝ) : Function.Injective (lft e a c) := fun x y h => by
  have h1 : hor x = hor y := by rw [← hor_lft (e := e) (a := a) (c := c) x, h, hor_lft]
  have h2 : lh a c (e (hor x)) (x 2) = lh a c (e (hor y)) (y 2) := congrFun h 2
  rw [h1] at h2
  exact sp3_ext h1 ((lh_strictMono _ _ _).injective h2)

theorem lft_image (h1 : lo ≤ a) (h2 : c ≤ hi) :
    lft e a c '' wall C lo hi = wall C lo hi := by
  ext y
  constructor
  · rintro ⟨x, ⟨k1, k2, k3⟩, rfl⟩
    exact ⟨by rw [hor_lft]; exact k1, lh_mem h1 h2 k2 k3⟩
  · rintro ⟨k1, k2, k3⟩
    obtain ⟨z, z1, z2, z3⟩ := exists_lh (e (hor y)) h1 h2 k2 k3
    refine ⟨emb (pt (hor y) z), ⟨by rw [hor_emb]; exact k1, z1, z2⟩, sp3_ext ?_ ?_⟩
    · rw [hor_lft, hor_emb]; rfl
    · rw [lft_two, hor_emb]; exact z3

/-! ### The pieces -/

/-- The functions `α z + β + γ e(p)`. -/
def hf (e : Sp 2 → ℝ) (t : ℝ × ℝ × ℝ) (x : Sp 3) : ℝ := t.1 * x 2 + t.2.1 + t.2.2 * e (hor x)

/-- The inequalities of the five regions. -/
noncomputable def lreg (a c : ℝ) : Fin 5 → List (ℝ × ℝ × ℝ) := ![[(-1, a, 0)], [(1, -c, 0)],
  [(1, -a, -1), (-1 / 2, c / 2, -1)],
  [(1, -a, 0), (-1, a, 1), (-3 / 2, c / 2 + a, 0)],
  [(-1, c, 0), (1 / 2, -c / 2, 1), (3 / 2, -c / 2 - a, 0)]]

/-- The new height on the five regions. -/
noncomputable def lout (a c : ℝ) : Fin 5 → ℝ × ℝ × ℝ :=
  ![(1, 0, 0), (1, 0, 0), (1, 0, 1), (2, -a, 0), (1 / 2, c / 2, 0)]

theorem lreg_cover (a c : ℝ) (e : Sp 2 → ℝ) (x : Sp 3) :
    ∃ k, ∀ t ∈ lreg a c k, 0 ≤ hf e t x := by
  by_cases h1 : x 2 ≤ a
  · exact ⟨0, by
      simp only [lreg, hf]
      suffices H : 0 ≤ a - x 2 by simpa using H
      linarith⟩
  by_cases h2 : c ≤ x 2
  · exact ⟨1, by
      simp only [lreg, hf]
      suffices H : 0 ≤ x 2 - c by simpa using H
      linarith⟩
  push Not at h1 h2
  rcases le_total (e (hor x)) (min (x 2 - a) ((c - x 2) / 2)) with h | h
  · have k1 := h.trans (min_le_left _ _)
    have k2 := h.trans (min_le_right _ _)
    refine ⟨2, fun t ht => ?_⟩
    have ht' : t = (1, -a, -1) ∨ t = (-1 / 2, c / 2, -1) := by simpa [lreg] using ht
    rcases ht' with rfl | rfl <;> simp only [hf] <;> linarith
  · rcases le_total (x 2 - a) ((c - x 2) / 2) with k | k
    · rw [min_eq_left k] at h
      refine ⟨3, fun t ht => ?_⟩
      have ht' : t = (1, -a, 0) ∨ t = (-1, a, 1) ∨ t = (-3 / 2, c / 2 + a, 0) := by
        simpa [lreg] using ht
      rcases ht' with rfl | rfl | rfl <;> simp only [hf] <;> linarith
    · rw [min_eq_right k] at h
      refine ⟨4, fun t ht => ?_⟩
      have ht' : t = (-1, c, 0) ∨ t = (1 / 2, -c / 2, 1) ∨ t = (3 / 2, -c / 2 - a, 0) := by
        simpa [lreg] using ht
      rcases ht' with rfl | rfl | rfl <;> simp only [hf] <;> linarith

theorem lout_eq {x : Sp 3} (h0 : 0 ≤ e (hor x)) {k : Fin 5}
    (h : ∀ t ∈ lreg a c k, 0 ≤ hf e t x) : lft e a c x 2 = hf e (lout a c k) x := by
  rw [lft_two]
  fin_cases k
  · have k0 : 0 ≤ hf e (-1, a, 0) x := h _ (by simp [lreg])
    simp only [hf] at k0
    change _ = 1 * x 2 + 0 + 0 * e (hor x)
    rw [lh_low (by linarith)]; ring
  · have k0 : 0 ≤ hf e (1, -c, 0) x := h _ (by simp [lreg])
    simp only [hf] at k0
    change _ = 1 * x 2 + 0 + 0 * e (hor x)
    rw [lh_high (by linarith)]; ring
  · have k0 : 0 ≤ hf e (1, -a, -1) x := h _ (by simp [lreg])
    have k1 : 0 ≤ hf e (-1 / 2, c / 2, -1) x := h _ (by simp [lreg])
    simp only [hf] at k0 k1
    change _ = 1 * x 2 + 0 + 1 * e (hor x)
    rw [lh_mid h0 (by linarith) (by linarith)]; ring
  · have k0 : 0 ≤ hf e (1, -a, 0) x := h _ (by simp [lreg])
    have k1 : 0 ≤ hf e (-1, a, 1) x := h _ (by simp [lreg])
    have k2 : 0 ≤ hf e (-3 / 2, c / 2 + a, 0) x := h _ (by simp [lreg])
    simp only [hf] at k0 k1 k2
    change _ = 2 * x 2 + -a + 0 * e (hor x)
    rw [lh_left (by linarith) (by linarith) (by linarith)]; ring
  · have k0 : 0 ≤ hf e (-1, c, 0) x := h _ (by simp [lreg])
    have k1 : 0 ≤ hf e (1 / 2, -c / 2, 1) x := h _ (by simp [lreg])
    have k2 : 0 ≤ hf e (3 / 2, -c / 2 - a, 0) x := h _ (by simp [lreg])
    simp only [hf] at k0 k1 k2
    change _ = 1 / 2 * x 2 + c / 2 + 0 * e (hor x)
    rw [lh_right (by linarith) (by linarith) (by linarith)]; ring

/-- **The distortion of the vertical displacement.** -/
theorem lft_isDist (he : IsPW n R e C) (h0 : ∀ p ∈ C, 0 ≤ e p) (hn : 1 ≤ n) (hR : 1 ≤ R)
    (h1 : lo ≤ a) (h2 : c ≤ hi) :
    IsDist (5 * n * R) (lft e a c) (wall C lo hi) (wall C lo hi) := by
  obtain ⟨ι, _, Q, hι, hQ, q⟩ := he
  have hnR : 1 ≤ n * R := by nlinarith
  have hRn : R ≤ n * R := le_mul_of_one_le_left (by linarith) hn
  have sub : ∀ i, Q i ⊆ C := fun i => hQ ▸ subset_iUnion Q i
  refine ⟨by linarith, (lft_inj e a c).injOn, lft_image h1 h2, ι × Fin 5, inferInstance,
    fun i => {x ∈ wall (Q i.1) lo hi | ∀ t ∈ lreg a c i.2, 0 ≤ hf e t x}, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, h, -⟩; exact ⟨sub _ h.1, h.2⟩
    · rintro ⟨h, h'⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ.symm ▸ h : hor x ∈ ⋃ i, Q i)
      obtain ⟨k, hk⟩ := lreg_cover a c e x
      exact ⟨(i, k), ⟨hi, h'⟩, hk⟩
  · rintro ⟨i, k⟩
    obtain ⟨q1, q2, q3, q4⟩ := q i
    dsimp only
    -- the functions `hf` are affine and continuous
    have aff : ∀ t, ∀ x ∈ wall (Q i) lo hi, ∀ y ∈ wall (Q i) lo hi, ∀ s r : ℝ, 0 ≤ s → 0 ≤ r →
        s + r = 1 → hf e t (s • x + r • y) = s * hf e t x + r * hf e t y := by
      intro t x hx y hy s r hs hr hsr
      have k1 : e (hor (s • x + r • y)) = s * e (hor x) + r * e (hor y) := by
        rw [map_add, map_smul, map_smul, q3 _ hx.1 _ hy.1 s r hs hr hsr]; rfl
      have k2 : (s • x + r • y) 2 = s * x 2 + r * y 2 := rfl
      unfold hf
      rw [k1, k2]
      linear_combination (-t.2.1) * hsr
    have cont : ∀ t, ContinuousOn (hf e t) (wall (Q i) lo hi) := fun t => by
      have k1 : ContinuousOn (fun x : Sp 3 => e (hor x)) (wall (Q i) lo hi) :=
        (continuousOn_of_le q4).comp hor.continuous.continuousOn fun x hx => hx.1
      exact ((continuousOn_const.mul (continuous_apply 2).continuousOn).add
        continuousOn_const).add (continuousOn_const.mul k1)
    have cW := isCompact_wall q1 lo hi
    have vW := convex_wall q2 lo hi
    have conv : Convex ℝ {x ∈ wall (Q i) lo hi | ∀ t ∈ lreg a c k, 0 ≤ hf e t x} := by
      rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s r hs hr hsr
      refine ⟨vW hx hy hs hr hsr, fun t ht => ?_⟩
      rw [aff t x hx y hy s r hs hr hsr]
      exact add_nonneg (mul_nonneg hs (hx' t ht)) (mul_nonneg hr (hy' t ht))
    have out : ∀ x ∈ wall (Q i) lo hi, (∀ t ∈ lreg a c k, 0 ≤ hf e t x) →
        lft e a c x 2 = hf e (lout a c k) x := fun x hx h => lout_eq (h0 _ (sub i hx.1)) h
    refine ⟨?_, conv, ?_, ?_, ?_⟩
    · have : {x ∈ wall (Q i) lo hi | ∀ t ∈ lreg a c k, 0 ≤ hf e t x} =
          wall (Q i) lo hi ∩ ⋂ t ∈ lreg a c k, {x ∈ wall (Q i) lo hi | 0 ≤ hf e t x} := by
        ext x
        simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
        exact ⟨fun h => ⟨h.1, fun t ht => ⟨h.1, h.2 t ht⟩⟩,
          fun h => ⟨h.1, fun t ht => (h.2 t ht).2⟩⟩
      rw [this]
      refine cW.inter_right (isClosed_iInter fun t => isClosed_iInter fun _ => ?_)
      exact (cont t).preimage_isClosed_of_isClosed cW.isClosed isClosed_Ici
    · intro x hx y hy s r hs hr hsr
      refine sp3_ext ?_ ?_
      · rw [hor_lft, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hor_lft, hor_lft]
      · have hxy := conv hx hy hs hr hsr
        rw [out _ hxy.1 hxy.2, aff _ x hx.1 y hy.1 s r hs hr hsr]
        change _ = s * lft e a c x 2 + r * lft e a c y 2
        rw [out x hx.1 hx.2, out y hy.1 hy.2]
    all_goals
      intro x hx y hy
      have o1 := out x hx.1 hx.2
      have o2 := out y hy.1 hy.2
      have b := q4 _ hx.1.1 _ hy.1.1
      have b1 := abs_le.1 b
    · have b2 := norm_hor x y
      have b3 := abs_le.1 (norm_le_pi_norm (x - y) 2)
      have b3' : -‖x - y‖ ≤ x 2 - y 2 ∧ x 2 - y 2 ≤ ‖x - y‖ := b3
      have w := norm_nonneg (x - y)
      have w1 : ‖x - y‖ ≤ R * ‖x - y‖ := le_mul_of_one_le_left w hR
      have w2 : R * ‖hor x - hor y‖ ≤ R * ‖x - y‖ := mul_le_mul_of_nonneg_left b2 (by linarith)
      have w3 : R * ‖x - y‖ ≤ n * R * ‖x - y‖ := mul_le_mul_of_nonneg_right hRn w
      refine norm_le_hor (by rw [hor_lft, hor_lft]; linarith) ?_
      rw [o1, o2]
      refine abs_le.2 ?_
      fin_cases k <;> simp [lout, hf] <;> constructor <;> linarith
    · set w := ‖lft e a c x - lft e a c y‖ with hw
      have w0 : 0 ≤ w := norm_nonneg _
      have b2 : ‖hor x - hor y‖ ≤ w := by
        have := norm_hor (lft e a c x) (lft e a c y)
        rwa [hor_lft, hor_lft] at this
      have b3 := abs_le.1 (norm_le_pi_norm (lft e a c x - lft e a c y) 2)
      have b3' : -w ≤ lft e a c x 2 - lft e a c y 2 ∧ lft e a c x 2 - lft e a c y 2 ≤ w := b3
      rw [o1, o2] at b3'
      have w1 : w ≤ R * w := le_mul_of_one_le_left w0 hR
      have w2 : R * ‖hor x - hor y‖ ≤ R * w := mul_le_mul_of_nonneg_left b2 (by linarith)
      have w3 : R * w ≤ n * R * w := mul_le_mul_of_nonneg_right hRn w0
      refine norm_le_hor (by linarith) (abs_le.2 ?_)
      fin_cases k <;> simp [lout, hf] at b3' <;> constructor <;> linarith

/-- The image of a set, on a vertical line. -/
theorem mem_lft_iff {X : Set (Sp 3)} {y : Sp 3} :
    y ∈ lft e a c '' X ↔ ∃ z, lh a c (e (hor y)) z = y 2 ∧ emb (pt (hor y) z) ∈ X := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x 2, by rw [hor_lft]; rfl, by rw [hor_lft, emb_hor]; exact hx⟩
  · rintro ⟨z, hz, hX⟩
    refine ⟨_, hX, sp3_ext ?_ ?_⟩
    · rw [hor_lft, hor_emb]; rfl
    · rw [lft_two, hor_emb]; exact hz

end DetCofPos.Alexander
