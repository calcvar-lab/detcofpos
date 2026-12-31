import DetCofPos.RT.Frames

/-!
# Small discs of the torus `ℝ² / ℤ²`, and periodic extension

* `disc c a`: the set of the `y` with `cos 2π (yᵢ - cᵢ) ≥ a` for `i = 0, 1`. For `a < 1` close to
  `1` it is a union of small squares, one around each point of `c + ℤ²`.
* `bump c a b`: a smooth periodic function equal to `0` off `disc c a` and to `1` on `disc c b`.
* `rep c y`: the representative of `y` modulo `ℤ²` in the unit square of center `c`.
* `perExt`: if two maps agree outside the small square of center `c`, the values of the first one in
  that square can be copied around every point of `c + ℤ²`.
-/

open Set Function Filter Topology Metric
open scoped ContDiff

namespace DetCofPos

/-- The integer vector nearest to `y - c`. -/
noncomputable def rd (c y : Sp 2) : Fin 2 → ℤ := fun i => round (y i - c i)

/-- The representative of `y` in the unit square of center `c`. -/
noncomputable def rep (c y : Sp 2) : Sp 2 := y - iv (rd c y)

theorem rep_apply (c y : Sp 2) (i : Fin 2) : rep c y i - c i = y i - c i - round (y i - c i) := by
  simp only [rep, iv, rd, Pi.sub_apply]; ring

theorem abs_rep_le (c y : Sp 2) (i : Fin 2) : |rep c y i - c i| ≤ 1 / 2 := by
  rw [rep_apply]; exact abs_sub_round _

theorem rep_add (c y : Sp 2) (v : Fin 2 → ℤ) : rep c (y + iv v) = rep c y := by
  funext i
  simp only [rep, iv, rd, Pi.sub_apply, Pi.add_apply]
  rw [show y i + (v i : ℝ) - c i = y i - c i + (v i : ℤ) by ring, round_add_intCast]
  push_cast; ring

theorem rd_add (c y : Sp 2) (v : Fin 2 → ℤ) : iv (rd c (y + iv v)) = iv (rd c y) + iv v := by
  have h := rep_add c y v
  simp only [rep] at h
  have h2 : iv (rd c (y + iv v)) = y + iv v - (y - iv (rd c y)) := by rw [← h]; abel
  rw [h2]; abel

/-- If `y` is strictly inside its unit square, then `rd` is constant near `y`. -/
theorem eventually_rd {c y : Sp 2} (h : ∀ i, |rep c y i - c i| < 1 / 2) :
    ∀ᶠ z in 𝓝 y, rd c z = rd c y := by
  have h1 : ∀ i, ∀ᶠ z in 𝓝 y, |z i - c i - round (y i - c i)| < 1 / 2 := by
    intro i
    have h2 : Continuous fun z : Sp 2 => |z i - c i - round (y i - c i)| := by fun_prop
    exact h2.continuousAt.eventually_lt continuousAt_const (by rw [← rep_apply]; exact h i)
  filter_upwards [eventually_all.2 h1] with z hz
  funext i
  obtain ⟨a, b⟩ := abs_lt.1 (hz i)
  rw [rd, rd, round_eq_iff]
  constructor <;> linarith

/-- The set of the `y` with `cos 2π (yᵢ - cᵢ) ≥ a` for `i = 0, 1`. -/
def disc (c : Sp 2) (a : ℝ) : Set (Sp 2) := {y | ∀ i, a ≤ Real.cos (2 * Real.pi * (y i - c i))}

theorem isClosed_disc (c : Sp 2) (a : ℝ) : IsClosed (disc c a) := by
  have h : disc c a = ⋂ i, {y : Sp 2 | a ≤ Real.cos (2 * Real.pi * (y i - c i))} := by
    ext y; simp [disc]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)

theorem cos_periodic (c y : Sp 2) (v : Fin 2 → ℤ) (i : Fin 2) :
    Real.cos (2 * Real.pi * ((y + iv v) i - c i)) = Real.cos (2 * Real.pi * (y i - c i)) := by
  have h : 2 * Real.pi * ((y + iv v) i - c i)
      = 2 * Real.pi * (y i - c i) + (v i : ℤ) * (2 * Real.pi) := by
    simp only [Pi.add_apply, iv]; ring
  rw [h, Real.cos_add_int_mul_two_pi]

theorem disc_add {c : Sp 2} {a : ℝ} {y : Sp 2} (v : Fin 2 → ℤ) :
    y + iv v ∈ disc c a ↔ y ∈ disc c a := by
  simp only [disc, mem_ofPred_eq, cos_periodic]

theorem disc_mono (c : Sp 2) {a b : ℝ} (h : a ≤ b) : disc c b ⊆ disc c a :=
  fun _ hy i => h.trans (hy i)

/-- A point of `disc c (cos 2πr)` is at distance at most `r` from `c + ℤ²`. -/
theorem abs_rep_le_of_mem_disc {c y : Sp 2} {r : ℝ} (hr0 : 0 ≤ r)
    (hy : y ∈ disc c (Real.cos (2 * Real.pi * r))) (i : Fin 2) : |rep c y i - c i| ≤ r := by
  have hp := Real.pi_pos
  by_contra hcon
  push Not at hcon
  have h1 : Real.cos (2 * Real.pi * (y i - c i)) = Real.cos (2 * Real.pi * |rep c y i - c i|) := by
    have h3 := cos_periodic c (rep c y) (rd c y) i
    rw [show rep c y + iv (rd c y) = y by rw [rep]; abel] at h3
    rw [h3]
    rcases abs_cases (rep c y i - c i) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, ← Real.cos_neg]; congr 1; ring
  have h2 : Real.cos (2 * Real.pi * |rep c y i - c i|) < Real.cos (2 * Real.pi * r) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    · nlinarith [abs_rep_le c y i]
    · exact mul_lt_mul_of_pos_left hcon (by positivity)
  exact absurd (hy i) (not_le.2 (h1 ▸ h2))

/-- A point at distance at most `r ≤ 1/2` from `c + v`, with `v ∈ ℤ²`, is in `disc c (cos 2πr)`. -/
theorem mem_disc_of_abs {c y : Sp 2} {r : ℝ} (hr : r ≤ 1 / 2) (v : Fin 2 → ℤ)
    (h : ∀ i, |y i - v i - c i| ≤ r) : y ∈ disc c (Real.cos (2 * Real.pi * r)) := by
  have hp := Real.pi_pos
  intro i
  have h1 : Real.cos (2 * Real.pi * (y i - c i))
      = Real.cos (2 * Real.pi * |y i - v i - c i|) := by
    have h3 := cos_periodic c (y - iv v) v i
    rw [sub_add_cancel] at h3
    rw [h3]
    simp only [Pi.sub_apply, iv]
    rcases abs_cases (y i - v i - c i) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, ← Real.cos_neg]; congr 1; ring
  rw [h1]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · nlinarith
  · exact mul_le_mul_of_nonneg_left (h i) (by positivity)

/-- A smooth periodic function equal to `0` off `disc c a` and to `1` on `disc c b`. -/
noncomputable def bump (c : Sp 2) (a b : ℝ) (y : Sp 2) : ℝ :=
  ∏ i, Real.smoothTransition ((Real.cos (2 * Real.pi * (y i - c i)) - a) / (b - a))

theorem contDiff_bump (c : Sp 2) (a b : ℝ) : ContDiff ℝ ∞ (bump c a b) := by
  refine contDiff_prod fun i _ => Real.smoothTransition.contDiff.comp ?_
  exact (((contDiff_const.mul ((contDiff_apply ℝ ℝ i).sub contDiff_const)).cos).sub
    contDiff_const).div_const _

theorem bump_mem (c : Sp 2) (a b : ℝ) (y : Sp 2) : bump c a b y ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _,
    Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _)
      fun _ _ => Real.smoothTransition.le_one _⟩

theorem bump_add (c : Sp 2) (a b : ℝ) (v : Fin 2 → ℤ) (y : Sp 2) :
    bump c a b (y + iv v) = bump c a b y := by
  simp only [bump, cos_periodic]

theorem bump_eq_one {c : Sp 2} {a b : ℝ} (hab : a < b) {y : Sp 2} (hy : y ∈ disc c b) :
    bump c a b y = 1 := by
  refine Finset.prod_eq_one fun i _ => Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by linarith)]
  linarith [hy i]

theorem bump_eq_zero {c : Sp 2} {a b : ℝ} (hab : a < b) {y : Sp 2} (hy : y ∉ disc c a) :
    bump c a b y = 0 := by
  simp only [disc, mem_ofPred_eq, not_forall, not_le] at hy
  obtain ⟨i, hi⟩ := hy
  refine Finset.prod_eq_zero (Finset.mem_univ i) (Real.smoothTransition.zero_of_nonpos ?_)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Near a point of `disc c b'`, with `b < b'`, the point stays in `disc c b`. -/
theorem eventually_mem_disc {c : Sp 2} {b b' : ℝ} (h : b < b') {y : Sp 2} (hy : y ∈ disc c b') :
    ∀ᶠ z in 𝓝 y, z ∈ disc c b := by
  have h1 : ∀ i, ∀ᶠ z in 𝓝 y, b < Real.cos (2 * Real.pi * (z i - c i)) := by
    intro i
    have h2 : Continuous fun z : Sp 2 => Real.cos (2 * Real.pi * (z i - c i)) := by fun_prop
    exact continuousAt_const.eventually_lt h2.continuousAt (h.trans_le (hy i))
  filter_upwards [eventually_all.2 h1] with z hz
  exact fun i => (hz i).le

end DetCofPos
