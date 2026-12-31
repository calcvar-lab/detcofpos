import DetCofPos.Annulus.Gauge
import DetCofPos.PL

/-!
# The gauge of the regular tetrahedron, and gauges of convex bodies

* `tetN`: the gauge of `tetD` with respect to its centre `tetC`. It is the maximum of four linear
  forms, and `|x| ≤ tetN x ≤ 4 |x|`.
* `mem_tetD_iff`: `tetD = {x | tetN (x - tetC) ≤ 1}`.
* `IsGauge.interior_le`, `IsGauge.frontier_le`: the interior and the boundary of a sublevel set.
* `exists_gauge`: the gauge of a closed convex body with respect to an interior point.

No cited result is used.
-/

open Set Filter Topology
open scoped Pointwise

namespace DetCofPos

/-! ## Comparison with the maximum norm -/

theorem norm_le_eN (x : Sp 3) : ‖x‖ ≤ eN x := by
  refine (pi_norm_le_iff_of_nonneg (eN_nonneg x)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (eN_nonneg x)
  rw [eN_sq]
  fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem abs_le_eN (x : Sp 3) (i : Fin 3) : |x i| ≤ eN x := (norm_le_pi_norm x i).trans
  (norm_le_eN x)

theorem eN_le_two_of_abs {x : Sp 3} {c : ℝ} (hx : ∀ i, |x i| ≤ c) : eN x ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hx 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [eN_sq]
  have h : ∀ i, x i ^ 2 ≤ c ^ 2 := fun i => sq_le_sq' (abs_le.1 (hx i)).1 (abs_le.1 (hx i)).2
  nlinarith [h 0, h 1, h 2, sq_nonneg c]

/-- A neighbourhood of `x` contains a Euclidean ball around `x`. -/
theorem exists_eN_ball {V : Set (Sp 3)} {x : Sp 3} (hV : V ∈ 𝓝 x) :
    ∃ δ > 0, ∀ y, eN (y - x) < δ → y ∈ V := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨δ, hδ, fun y hy => h ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (norm_le_eN _).trans_lt hy

theorem mem_nhds_of_eN_ball {V : Set (Sp 3)} {x : Sp 3} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y, eN (y - x) < δ → y ∈ V) : V ∈ 𝓝 x := by
  have h1 : IsOpen {y : Sp 3 | eN (y - x) < δ} :=
    isOpen_lt (continuous_eN.comp (continuous_id.sub continuous_const)) continuous_const
  exact mem_of_superset (h1.mem_nhds (by
    change eN (x - x) < δ; rw [sub_self, eN_eq_zero.2 rfl]; exact hδ)) h

/-! ## Sublevel sets -/

namespace IsGauge

variable {N : Sp 3 → ℝ} {m A r : ℝ}

theorem zero (h : IsGauge N m A) : N 0 = 0 := by
  have := h.smul 0 le_rfl 0; rwa [zero_smul, zero_mul] at this

theorem convex_le (h : IsGauge N m A) (r : ℝ) : Convex ℝ {x | N x ≤ r} := by
  intro x hx y hy a b ha hb hab
  calc N (a • x + b • y) ≤ N (a • x) + N (b • y) := h.add _ _
    _ = a * N x + b * N y := by rw [h.smul a ha, h.smul b hb]
    _ ≤ a * r + b * r := by gcongr <;> assumption
    _ = r := by rw [← add_mul, hab, one_mul]

theorem isClosed_le (h : IsGauge N m A) (r : ℝ) : IsClosed {x | N x ≤ r} :=
  _root_.isClosed_le h.continuous continuous_const

theorem interior_le (h : IsGauge N m A) (hr : 0 < r) : interior {x | N x ≤ r} = {x | N x < r} := by
  refine Subset.antisymm (fun x hx => ?_)
    (interior_maximal (fun x (hx : N x < r) => hx.le) (isOpen_lt h.continuous continuous_const))
  obtain ⟨δ, hδ, h1⟩ := exists_eN_ball (mem_interior_iff_mem_nhds.1 hx)
  -- the point `(1 + ε) x` is still in the set
  obtain ⟨ε, hε, h2⟩ : ∃ ε > 0, ε * eN x < δ := by
    refine ⟨δ / (2 * (eN x + 1)), by have := eN_nonneg x; positivity, ?_⟩
    have h3 := eN_nonneg x
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h3 : (1 + ε) * N x ≤ r := by
    rw [← h.smul _ (by positivity)]
    refine h1 _ ?_
    rwa [add_smul, one_smul, add_sub_cancel_left, eN_smul, abs_of_pos hε]
  change N x < r
  by_contra h4
  rw [not_lt] at h4
  nlinarith

theorem frontier_le (h : IsGauge N m A) (hr : 0 < r) : frontier {x | N x ≤ r} = {x | N x = r} := by
  rw [(h.isClosed_le r).frontier_eq, h.interior_le hr]
  ext x
  exact ⟨fun hx => le_antisymm hx.1 (not_lt.1 hx.2),
    fun hx => ⟨le_of_eq hx, not_lt.2 (ge_of_eq hx)⟩⟩

end IsGauge

/-! ## The regular tetrahedron -/

/-- The centre of `tetD`. -/
noncomputable def tetC : Sp 3 := fun _ => 1 / 2

/-- The gauge of `tetD` with respect to its centre. -/
noncomputable def tetN (v : Sp 3) : ℝ :=
  2 * max (max (v 0 + v 1 + v 2) (v 0 - v 1 - v 2)) (max (-v 0 + v 1 - v 2) (-v 0 - v 1 + v 2))

theorem tetN_le_iff {v : Sp 3} {r : ℝ} : tetN v ≤ r ↔
    (2 * (v 0 + v 1 + v 2) ≤ r ∧ 2 * (v 0 - v 1 - v 2) ≤ r) ∧
      2 * (-v 0 + v 1 - v 2) ≤ r ∧ 2 * (-v 0 - v 1 + v 2) ≤ r := by
  rw [tetN, ← le_div_iff₀' (two_pos : (0 : ℝ) < 2), max_le_iff, max_le_iff, max_le_iff]
  simp only [le_div_iff₀' (two_pos : (0 : ℝ) < 2)]

theorem isGauge_tetN : IsGauge tetN 1 4 where
  smul t ht x := by
    have h : ∀ a b, max (t * a) (t * b) = t * max a b := fun a b => (mul_max_of_nonneg a b ht).symm
    simp only [tetN, Pi.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub, ← mul_neg, h]
    ring
  add x y := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tetN_le_iff.1 (le_refl (tetN x))
    obtain ⟨⟨h5, h6⟩, h7, h8⟩ := tetN_le_iff.1 (le_refl (tetN y))
    refine tetN_le_iff.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Pi.add_apply] <;> linarith
  lower x := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tetN_le_iff.1 (le_refl (tetN x))
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [eN_sq]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1)
      (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
      mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h3)
      (sub_nonneg.2 h4), sq_nonneg (tetN x)]
  upper x := by
    have key : ∀ l : ℝ, l ^ 2 ≤ 3 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) → 2 * l ≤ 4 * eN x := by
      intro l hl
      have h1 : (2 * l) ^ 2 ≤ (4 * eN x) ^ 2 := by
        rw [mul_pow, mul_pow, eN_sq]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      exact le_of_abs_le (abs_le_of_sq_le_sq h1 (by have := eN_nonneg x; positivity))
    have s1 := sq_nonneg (x 0 - x 1)
    have s2 := sq_nonneg (x 0 - x 2)
    have s3 := sq_nonneg (x 1 - x 2)
    have s4 := sq_nonneg (x 0 + x 1)
    have s5 := sq_nonneg (x 0 + x 2)
    have s6 := sq_nonneg (x 1 + x 2)
    exact tetN_le_iff.2 ⟨⟨key _ (by nlinarith), key _ (by nlinarith)⟩, key _ (by nlinarith),
      key _ (by nlinarith)⟩

theorem mem_tetD_iff {x : Sp 3} : x ∈ tetD ↔ tetN (x - tetC) ≤ 1 := by
  constructor
  · intro hx
    have h1 : Convex ℝ {x : Sp 3 | tetN (x - tetC) ≤ 1} := by
      intro x hx y hy a b ha hb hab
      have h2 := isGauge_tetN.convex_le 1 hx hy ha hb hab
      have h3 : a • (x - tetC) + b • (y - tetC) = a • x + b • y - tetC := by
        calc _ = a • x + b • y - (a + b) • tetC := by module
          _ = _ := by rw [hab, one_smul]
      rwa [h3] at h2
    refine convexHull_min ?_ h1 hx
    rintro y (rfl | rfl | rfl | rfl) <;> refine tetN_le_iff.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [Pi.sub_apply, tetC, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  · intro hx
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tetN_le_iff.1 hx
    simp only [Pi.sub_apply, tetC] at h1 h2 h3 h4
    have hc : Convex ℝ tetD := convex_convexHull ℝ _
    have m0 : (0 : Sp 3) ∈ tetD := subset_convexHull ℝ _ (by simp)
    have m1 : (![1, 1, 0] : Sp 3) ∈ tetD := subset_convexHull ℝ _ (by simp)
    have m2 : (![1, 0, 1] : Sp 3) ∈ tetD := subset_convexHull ℝ _ (by simp)
    have m3 : (![0, 1, 1] : Sp 3) ∈ tetD := subset_convexHull ℝ _ (by simp)
    have key := hc.sum_mem (t := Finset.univ) (ι := Fin 4)
      (w := ![1 - (x 0 + x 1 + x 2) / 2, (x 0 + x 1 - x 2) / 2, (x 0 + x 2 - x 1) / 2,
        (x 1 + x 2 - x 0) / 2])
      (z := ![0, ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; ring)
      (by intro i _; fin_cases i <;> simp [m0, m1, m2, m3])
    convert key using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

theorem eN_sub_le_of_mem_tetD {x y : Sp 3} (hx : x ∈ tetD) (hy : y ∈ tetD) : eN (x - y) ≤ 2 := by
  have h1 := (isGauge_tetN.lower _).trans (mem_tetD_iff.1 hx)
  have h2 := (isGauge_tetN.lower _).trans (mem_tetD_iff.1 hy)
  have h3 := eN_sub_le (x - tetC) 0 (y - tetC)
  rw [sub_zero, zero_sub, eN_neg, sub_sub_sub_cancel_right] at h3
  linarith

/-! ## The gauge of a convex body -/

/-- The gauge of a closed convex body `L` with respect to a point `q`, if the ball of centre `q` and
radius `r` is contained in `L` and `L` in the ball of radius `R`. -/
theorem exists_gauge {L : Set (Sp 3)} (hL : Convex ℝ L) (hc : IsClosed L) {q : Sp 3} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (h1 : ∀ y, eN (y - q) ≤ r → y ∈ L) (h2 : ∀ y ∈ L, eN (y - q) ≤ R) :
    ∃ b : Sp 3 → ℝ, IsGauge b (1 / R) (1 / r) ∧ (∀ y, b (y - q) ≤ 1 ↔ y ∈ L) ∧
      ∀ y, b (y - q) = 1 ↔ y ∈ frontier L := by
  set e : Sp 3 ≃ₜ Sp 3 := Homeomorph.addRight q with he
  have hev : ∀ v, e v = v + q := fun _ => rfl
  set s : Set (Sp 3) := e ⁻¹' L with hs
  have hsc : Convex ℝ s := by
    intro x hx y hy a b ha hb hab
    have h3 := hL hx hy ha hb hab
    have h4 : a • e x + b • e y = e (a • x + b • y) := by
      calc _ = a • x + b • y + (a + b) • q := by rw [hev, hev]; module
        _ = _ := by rw [hab, one_smul, hev]
    rwa [h4] at h3
  have hs0 : s ∈ 𝓝 0 := mem_nhds_of_eN_ball hr fun y hy => h1 _ (by
    rw [hev, add_sub_cancel_right]; rw [sub_zero] at hy; exact hy.le)
  have habs : Absorbent ℝ s := absorbent_nhds_zero hs0
  have hscl : IsClosed s := hc.preimage e.continuous
  have hsub : ∀ y, e (y - q) = y := fun y => by rw [hev, sub_add_cancel]
  refine ⟨gauge s, ⟨fun t ht x => ?_, gauge_add_le hsc habs, fun x => ?_, fun x => ?_⟩, fun y => ?_,
    fun y => ?_⟩
  · rw [gauge_smul_of_nonneg ht, smul_eq_mul]
  · by_contra h
    rw [not_le] at h
    obtain ⟨b, hb, hb', w, hw, rfl⟩ := exists_lt_of_gauge_lt habs h
    have h3 := h2 _ hw
    rw [hev, add_sub_cancel_right] at h3
    simp only [eN_smul, abs_of_pos hb] at hb'
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hR] at hb'
    nlinarith
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [gauge_zero, eN_eq_zero.2 rfl, mul_zero]
    · have hx0 := eN_pos hx
      refine gauge_le_of_mem (by positivity) ?_
      rw [mem_smul_set_iff_inv_smul_mem₀ (by positivity)]
      refine h1 _ ?_
      rw [hev, add_sub_cancel_right, eN_smul, abs_of_pos (by positivity)]
      apply le_of_eq
      field_simp
  · rw [gauge_le_one_iff_mem_closure hsc hs0, hscl.closure_eq, hs, mem_preimage, hsub]
  · rw [gauge_eq_one_iff_mem_frontier hsc hs0, hs, ← e.preimage_frontier, mem_preimage, hsub]

end DetCofPos
