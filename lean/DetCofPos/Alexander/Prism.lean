import DetCofPos.Alexander.Theta

/-!
# The chart of a cylinder

Lemma 2.8 of [Alex], without triangulation. The unit ball of `Dbl (Dbl ℝ)` is a double pyramid.

* `toPyr`: an explicit homeomorphism of the prism `‖w‖ ≤ 1`, `|t| ≤ 1` onto the double pyramid. It
  is linear on eight pieces, and the norm of `toPyr q` is `max ‖w‖ |t|` (`norm_toPyr`).
* `Filled.of_chart`: a chart of `A` onto the ball gives a chart of the boundary.
* `cyl_filled`: if the disc `D` has a chart of distortion `P`, then `D × [α, β]` is `Filled`.
-/

open Set Metric

namespace DetCofPos.Alexander

/-! ### From the prism to the double pyramid -/

/-- The projection of `a` onto `[-|b|, |b|]`. -/
noncomputable def cl (a b : ℝ) : ℝ := max (-|b|) (min a |b|)

theorem cl_of_le {a b : ℝ} (h : |a| ≤ |b|) : cl a b = a := by
  have := abs_le.1 h
  unfold cl
  rw [min_eq_left this.2, max_eq_right this.1]

theorem cl_of_ge {a b : ℝ} (h : |b| ≤ |a|) :
    (0 ≤ a → cl a b = |b|) ∧ (a ≤ 0 → cl a b = -|b|) := by
  have hb := abs_nonneg b
  unfold cl
  constructor <;> intro h0
  · rw [abs_of_nonneg h0] at h
    rw [min_eq_right h, max_eq_right (by linarith)]
  · rw [abs_of_nonpos h0] at h
    rw [min_eq_left (by linarith), max_eq_left (by linarith)]

/-- The homeomorphism of the prism onto the double pyramid. -/
noncomputable def toPyr (q : Dbl (Dbl ℝ)) : Dbl (Dbl ℝ) :=
  pt (pt (q.fst.snd - cl q.fst.snd (q.fst.fst - q.snd) / 2) ((q.fst.fst - q.snd) / 2))
    ((q.fst.fst + q.snd + cl (q.fst.fst - q.snd) q.fst.snd) / 2)

theorem norm3 (q : Dbl (Dbl ℝ)) : ‖q‖ = |q.fst.fst| + |q.fst.snd| + |q.snd| := by
  rw [norm_dbl, norm_dbl, Real.norm_eq_abs]

/-- The norm of the image is the gauge of the prism. -/
theorem norm_toPyr (q : Dbl (Dbl ℝ)) : ‖toPyr q‖ = max ‖q.fst‖ |q.snd| := by
  rw [norm3, norm_dbl, Real.norm_eq_abs]
  simp only [toPyr, pt_fst, pt_snd]
  generalize q.fst.fst = x
  generalize q.fst.snd = y
  generalize q.snd = t
  rcases le_total |x - t| |y| with h | h
  · have e1 : cl (x - t) y = x - t := cl_of_le h
    obtain ⟨c1, c2⟩ := cl_of_ge h
    rw [e1, max_eq_left (by
      have := abs_sub_abs_le_abs_sub t x
      rw [abs_sub_comm t x] at this
      linarith)]
    have e : (x + t + (x - t)) / 2 = x := by ring
    rw [e]
    rcases le_total 0 y with hy | hy
    · rw [c1 hy]
      rw [abs_of_nonneg hy] at h ⊢
      rw [abs_of_nonneg (by linarith [abs_nonneg (x - t)] : 0 ≤ y - |x - t| / 2), abs_div,
        abs_two]
      ring
    · rw [c2 hy]
      rw [abs_of_nonpos hy] at h ⊢
      rw [abs_of_nonpos (by linarith [abs_nonneg (x - t)] : y - -|x - t| / 2 ≤ 0), abs_div,
        abs_two]
      ring
  · have e1 : cl y (x - t) = y := cl_of_le h
    obtain ⟨c1, c2⟩ := cl_of_ge h
    rw [e1]
    have hz := abs_nonneg y
    have e2 : |y - y / 2| = |y| / 2 := by rw [show y - y / 2 = y / 2 by ring, abs_div, abs_two]
    rw [e2, abs_div, abs_two]
    generalize |y| = z at *
    rcases le_total 0 (x - t) with hp | hp
    · rw [c1 hp]
      rw [abs_of_nonneg hp] at h ⊢
      rcases le_total 0 (x + t + z) with h0 | h0
      · have hx : 0 ≤ x := by linarith
        rw [abs_of_nonneg (by linarith : 0 ≤ (x + t + z) / 2), abs_of_nonneg hx,
          max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)]
        ring
      · have ht : t ≤ 0 := by linarith
        rw [abs_of_nonpos (by linarith : (x + t + z) / 2 ≤ 0), abs_of_nonpos ht,
          max_eq_right (by
            linarith [abs_le.2 (⟨by linarith, by linarith⟩ : -(-t - z) ≤ x ∧ x ≤ -t - z)])]
        ring
    · rw [c2 hp]
      rw [abs_of_nonpos hp] at h ⊢
      rcases le_total (x + t + -z) 0 with h0 | h0
      · have hx : x ≤ 0 := by linarith
        rw [abs_of_nonpos (by linarith : (x + t + -z) / 2 ≤ 0), abs_of_nonpos hx,
          max_eq_left (abs_le.2 ⟨by linarith, by linarith⟩)]
        ring
      · have ht : 0 ≤ t := by linarith
        rw [abs_of_nonneg (by linarith : 0 ≤ (x + t + -z) / 2), abs_of_nonneg ht,
          max_eq_right (by
            linarith [abs_le.2 (⟨by linarith, by linarith⟩ : -(t - z) ≤ x ∧ x ≤ t - z)])]
        ring

/-- The inverse map. -/
noncomputable def ofPyr (q : Dbl (Dbl ℝ)) : Dbl (Dbl ℝ) :=
  let y := q.fst.fst + cl q.fst.fst q.fst.snd
  let m := 2 * q.snd - cl (2 * q.fst.snd) y
  pt (pt ((m + 2 * q.fst.snd) / 2) y) ((m - 2 * q.fst.snd) / 2)

theorem ofPyr_toPyr (q : Dbl (Dbl ℝ)) : ofPyr (toPyr q) = q := by
  have key : q.fst.snd - cl q.fst.snd (q.fst.fst - q.snd) / 2 +
      cl (q.fst.snd - cl q.fst.snd (q.fst.fst - q.snd) / 2) ((q.fst.fst - q.snd) / 2) =
      q.fst.snd := by
    generalize q.fst.fst - q.snd = p
    generalize q.fst.snd = y
    have h2 : |p / 2| = |p| / 2 := by rw [abs_div, abs_two]
    rcases le_total |p| |y| with h | h
    · obtain ⟨c1, c2⟩ := cl_of_ge h
      have hp := abs_nonneg p
      rcases le_total 0 y with hy | hy
      · rw [c1 hy]
        rw [abs_of_nonneg hy] at h
        have h3 : 0 ≤ y - |p| / 2 := by linarith
        rw [(cl_of_ge (by rw [h2, abs_of_nonneg h3]; linarith)).1 h3, h2]; ring
      · rw [c2 hy]
        rw [abs_of_nonpos hy] at h
        have h3 : y - -|p| / 2 ≤ 0 := by linarith
        rw [(cl_of_ge (by rw [h2, abs_of_nonpos h3]; linarith)).2 h3, h2]; ring
    · rw [cl_of_le h, cl_of_le (by
        rw [h2, show y - y / 2 = y / 2 by ring, abs_div, abs_two]; linarith)]
      ring
  have e2 : 2 * ((q.fst.fst - q.snd) / 2) = q.fst.fst - q.snd := by ring
  simp only [ofPyr, toPyr, pt_fst, pt_snd]
  rw [key, e2]
  exact dbl_ext (dbl_ext (by simp only [pt_fst]; ring) rfl) (by simp only [pt_snd]; ring)

theorem toPyr_ofPyr (q : Dbl (Dbl ℝ)) : toPyr (ofPyr q) = q := by
  have key : ∀ a b : ℝ, a + cl a b - cl (a + cl a b) (2 * b) / 2 = a := by
    intro a b
    have h2 : |2 * b| = 2 * |b| := by rw [abs_mul, abs_two]
    rcases le_total |a| |b| with h | h
    · rw [cl_of_le h, cl_of_le (by rw [h2, ← two_mul, abs_mul, abs_two]; linarith)]
      ring
    · obtain ⟨c1, c2⟩ := cl_of_ge h
      have hb := abs_nonneg b
      rcases le_total 0 a with ha | ha
      · rw [c1 ha]
        rw [abs_of_nonneg ha] at h
        have h3 : 0 ≤ a + |b| := by linarith
        rw [(cl_of_ge (by rw [h2, abs_of_nonneg h3]; linarith)).1 h3, h2]; ring
      · rw [c2 ha]
        rw [abs_of_nonpos ha] at h
        have h3 : a + -|b| ≤ 0 := by linarith
        rw [(cl_of_ge (by rw [h2, abs_of_nonpos h3]; linarith)).2 h3, h2]; ring
  simp only [ofPyr, toPyr, pt_fst, pt_snd]
  have e : ∀ m b : ℝ, (m + 2 * b) / 2 - (m - 2 * b) / 2 = 2 * b := fun m b => by ring
  rw [e, key]
  exact dbl_ext (dbl_ext rfl (by change 2 * _ / 2 = _; ring)) (by change _ / 2 = _; ring)

/-- The prism. -/
def prism : Set (Dbl (Dbl ℝ)) := {q | ‖q.fst‖ ≤ 1 ∧ |q.snd| ≤ 1}

/-- The sign of a boolean. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

theorem exists_sg (a : ℝ) : ∃ b, 0 ≤ sg b * a := by
  rcases le_total 0 a with h | h
  · exact ⟨true, by simpa [sg] using h⟩
  · exact ⟨false, by simpa [sg] using h⟩

theorem abs_sg {b : Bool} {a : ℝ} (h : 0 ≤ sg b * a) : |a| = sg b * a := by
  rcases sg_cases b with e | e <;> rw [e] at h ⊢
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith)]; ring

/-- The part of `prism` where the signs of `y` and `x - t` and the order of `|y|` and `|x - t|` are
given. -/
def cell (i : Bool × Bool × Bool) : Set (Dbl (Dbl ℝ)) :=
  {q | 0 ≤ sg i.1 * q.fst.snd ∧ 0 ≤ sg i.2.1 * (q.fst.fst - q.snd) ∧
    0 ≤ sg i.2.2 * (sg i.1 * q.fst.snd - sg i.2.1 * (q.fst.fst - q.snd))}

theorem convex_prism : Convex ℝ prism := by
  rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · have := convex_closedBall (0 : Dbl ℝ) 1 (mem_closedBall_zero_iff.2 h1)
      (mem_closedBall_zero_iff.2 h3) ha hb hab
    exact mem_closedBall_zero_iff.1 this
  · have := convex_closedBall (0 : ℝ) 1 (mem_closedBall_zero_iff.2 h2)
      (mem_closedBall_zero_iff.2 h4) ha hb hab
    exact mem_closedBall_zero_iff.1 this

theorem isCompact_prism : IsCompact prism := by
  obtain ⟨-, ι, i, K, -, hK, hp⟩ := isPolyNorm_dbl
  have hb : IsCompact (closedBall (0 : Dbl ℝ) 1) := hK ▸ isCompact_iUnion fun i => (hp i).1
  have : prism = (fun p : Dbl ℝ × ℝ => pt p.1 p.2) '' (closedBall 0 1 ×ˢ closedBall 0 1) := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(q.fst, q.snd), ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩, rfl⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_closedBall_zero_iff.1 h1, mem_closedBall_zero_iff.1 h2⟩
  rw [this]
  exact (hb.prod (isCompact_closedBall _ _)).image continuous_pt

theorem convex_cell (i : Bool × Bool × Bool) : Convex ℝ (cell i) := by
  rintro x ⟨h1, h2, h3⟩ y ⟨h4, h5, h6⟩ a b ha hb -
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ sg i.1 * (a * x.fst.snd + b * y.fst.snd)
    linarith [mul_nonneg ha h1, mul_nonneg hb h4]
  · change 0 ≤ sg i.2.1 * (a * x.fst.fst + b * y.fst.fst - (a * x.snd + b * y.snd))
    linarith [mul_nonneg ha h2, mul_nonneg hb h5]
  · change 0 ≤ sg i.2.2 * (sg i.1 * (a * x.fst.snd + b * y.fst.snd) -
      sg i.2.1 * (a * x.fst.fst + b * y.fst.fst - (a * x.snd + b * y.snd)))
    linarith [mul_nonneg ha h3, mul_nonneg hb h6]

theorem isClosed_cell (i : Bool × Bool × Bool) : IsClosed (cell i) := by
  have a1 : IsClosed {q : Dbl (Dbl ℝ) | 0 ≤ sg i.1 * q.fst.snd} :=
    isClosed_le continuous_const (by fun_prop)
  have a2 : IsClosed {q : Dbl (Dbl ℝ) | 0 ≤ sg i.2.1 * (q.fst.fst - q.snd)} :=
    isClosed_le continuous_const (by fun_prop)
  have a3 : IsClosed {q : Dbl (Dbl ℝ) |
      0 ≤ sg i.2.2 * (sg i.1 * q.fst.snd - sg i.2.1 * (q.fst.fst - q.snd))} :=
    isClosed_le continuous_const (by fun_prop)
  exact a1.inter (a2.inter a3)

/-- The values of the two projections on a cell. -/
theorem cell_val {i : Bool × Bool × Bool} {q : Dbl (Dbl ℝ)} (h : q ∈ cell i) :
    (i.2.2 = true → cl q.fst.snd (q.fst.fst - q.snd) = sg i.1 * (sg i.2.1 * (q.fst.fst - q.snd)) ∧
      cl (q.fst.fst - q.snd) q.fst.snd = q.fst.fst - q.snd) ∧
    (i.2.2 = false → cl q.fst.snd (q.fst.fst - q.snd) = q.fst.snd ∧
      cl (q.fst.fst - q.snd) q.fst.snd = sg i.2.1 * (sg i.1 * q.fst.snd)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ (b : Bool) (u v : ℝ), 0 ≤ sg b * u → |v| ≤ |u| → cl u v = sg b * |v| := by
    intro b u v hb hv
    rcases sg_cases b with e | e <;> rw [e] at hb ⊢
    · rw [(cl_of_ge hv).1 (by linarith), one_mul]
    · rw [(cl_of_ge hv).2 (by linarith)]; ring
  have a1 := abs_sg h1
  have a2 := abs_sg h2
  constructor <;> intro h4 <;> rw [h4] at h3 <;> simp only [sg, if_true, Bool.false_eq_true,
    if_false] at h3
  · have h5 : |q.fst.fst - q.snd| ≤ |q.fst.snd| := by
      rw [a1, a2]; simp only [sg]; linarith
    exact ⟨by rw [key _ _ _ h1 h5, a2], cl_of_le h5⟩
  · have h5 : |q.fst.snd| ≤ |q.fst.fst - q.snd| := by
      rw [a1, a2]; simp only [sg]; linarith
    exact ⟨cl_of_le h5, by rw [key _ _ _ h2 h5, a1]⟩

theorem isPiece_toPyr (i : Bool × Bool × Bool) : IsPiece 8 toPyr (prism ∩ cell i) := by
  refine ⟨isCompact_prism.inter_right (isClosed_cell i), convex_prism.inter (convex_cell i), ?_,
    ?_, ?_⟩
  · rintro x ⟨-, hx⟩ y ⟨-, hy⟩ a b ha hb hab
    have hz := cell_val (convex_cell i hx hy ha hb hab)
    have hx := cell_val hx
    have hy := cell_val hy
    have f1 : (a • x + b • y).fst.fst = a * x.fst.fst + b * y.fst.fst := rfl
    have f2 : (a • x + b • y).fst.snd = a * x.fst.snd + b * y.fst.snd := rfl
    have f3 : (a • x + b • y).snd = a * x.snd + b * y.snd := rfl
    rw [f1, f2, f3] at hz
    rcases h : i.2.2 with _ | _
    · obtain ⟨z1, z2⟩ := hz.2 h
      obtain ⟨x1, x2⟩ := hx.2 h
      obtain ⟨y1, y2⟩ := hy.2 h
      refine dbl_ext (dbl_ext ?_ ?_) ?_
      · change _ - cl _ _ / 2 = a * (_ - cl _ _ / 2) + b * (_ - cl _ _ / 2)
        rw [f1, f2, f3, z1, x1, y1]; ring
      · change (_ - _) / 2 = a * ((_ - _) / 2) + b * ((_ - _) / 2)
        rw [f1, f3]; ring
      · change (_ + cl _ _) / 2 = a * ((_ + cl _ _) / 2) + b * ((_ + cl _ _) / 2)
        rw [f1, f2, f3, z2, x2, y2]; ring
    · obtain ⟨z1, z2⟩ := hz.1 h
      obtain ⟨x1, x2⟩ := hx.1 h
      obtain ⟨y1, y2⟩ := hy.1 h
      refine dbl_ext (dbl_ext ?_ ?_) ?_
      · change _ - cl _ _ / 2 = a * (_ - cl _ _ / 2) + b * (_ - cl _ _ / 2)
        rw [f1, f2, f3, z1, x1, y1]; ring
      · change (_ - _) / 2 = a * ((_ - _) / 2) + b * ((_ - _) / 2)
        rw [f1, f3]; ring
      · change (_ + cl _ _) / 2 = a * ((_ + cl _ _) / 2) + b * ((_ + cl _ _) / 2)
        rw [f1, f2, f3, z2, x2, y2]; ring
  all_goals
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩
    have hx := cell_val hx
    have hy := cell_val hy
    rw [norm3, norm3]
    simp only [toPyr, WithLp.sub_fst, WithLp.sub_snd, pt_fst, pt_snd]
    -- the two signs enter through their product `s`
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ u, sg i.1 * (sg i.2.1 * u) = s * u ∧
        sg i.2.1 * (sg i.1 * u) = s * u := by
      refine ⟨sg i.1 * sg i.2.1, ?_, fun u => ⟨by ring, by ring⟩⟩
      rcases sg_cases i.1 with e | e <;> rcases sg_cases i.2.1 with e' | e' <;> rw [e, e'] <;>
        norm_num
    generalize x.fst.fst = x1 at *
    generalize x.fst.snd = x2 at *
    generalize x.snd = x3 at *
    generalize y.fst.fst = y1 at *
    generalize y.fst.snd = y2 at *
    generalize y.snd = y3 at *
    rcases h : i.2.2 with _ | _
    · obtain ⟨a1, a2⟩ := hx.2 h
      obtain ⟨b1, b2⟩ := hy.2 h
      rw [a1, a2, b1, b2, (hs' _).2, (hs' _).2]
      have u1 := le_abs_self (x1 - y1); have u2 := neg_abs_le (x1 - y1)
      have u3 := le_abs_self (x2 - y2); have u4 := neg_abs_le (x2 - y2)
      have u5 := le_abs_self (x3 - y3); have u6 := neg_abs_le (x3 - y3)
      have v1 := le_abs_self (x2 - x2 / 2 - (y2 - y2 / 2))
      have v2 := neg_abs_le (x2 - x2 / 2 - (y2 - y2 / 2))
      have v3 := le_abs_self ((x1 - x3) / 2 - (y1 - y3) / 2)
      have v4 := neg_abs_le ((x1 - x3) / 2 - (y1 - y3) / 2)
      have v5 := le_abs_self ((x1 + x3 + s * x2) / 2 - (y1 + y3 + s * y2) / 2)
      have v6 := neg_abs_le ((x1 + x3 + s * x2) / 2 - (y1 + y3 + s * y2) / 2)
      first
      | have w1 : |x2 - x2 / 2 - (y2 - y2 / 2)| ≤ |x2 - y2| := abs_le.2 ⟨by linarith, by linarith⟩
        have w2 : |(x1 - x3) / 2 - (y1 - y3) / 2| ≤ |x1 - y1| + |x3 - y3| :=
          abs_le.2 ⟨by linarith, by linarith⟩
        have w3 : |(x1 + x3 + s * x2) / 2 - (y1 + y3 + s * y2) / 2| ≤
            |x1 - y1| + |x2 - y2| + |x3 - y3| := by
          rcases hs with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      | set A := |x2 - x2 / 2 - (y2 - y2 / 2)|
        set B := |(x1 - x3) / 2 - (y1 - y3) / 2|
        set C := |(x1 + x3 + s * x2) / 2 - (y1 + y3 + s * y2) / 2|
        have w1 : |x2 - y2| ≤ 2 * A := abs_le.2 ⟨by linarith, by linarith⟩
        have w2 : |x1 - y1| ≤ A + B + C := by
          rcases hs with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
        have w3 : |x3 - y3| ≤ A + B + C := by
          rcases hs with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
        linarith
    · obtain ⟨a1, a2⟩ := hx.1 h
      obtain ⟨b1, b2⟩ := hy.1 h
      rw [a1, a2, b1, b2, (hs' _).1, (hs' _).1]
      have u1 := le_abs_self (x1 - y1); have u2 := neg_abs_le (x1 - y1)
      have u3 := le_abs_self (x2 - y2); have u4 := neg_abs_le (x2 - y2)
      have u5 := le_abs_self (x3 - y3); have u6 := neg_abs_le (x3 - y3)
      have v1 := le_abs_self (x2 - s * (x1 - x3) / 2 - (y2 - s * (y1 - y3) / 2))
      have v2 := neg_abs_le (x2 - s * (x1 - x3) / 2 - (y2 - s * (y1 - y3) / 2))
      have v3 := le_abs_self ((x1 - x3) / 2 - (y1 - y3) / 2)
      have v4 := neg_abs_le ((x1 - x3) / 2 - (y1 - y3) / 2)
      have v5 := le_abs_self ((x1 + x3 + (x1 - x3)) / 2 - (y1 + y3 + (y1 - y3)) / 2)
      have v6 := neg_abs_le ((x1 + x3 + (x1 - x3)) / 2 - (y1 + y3 + (y1 - y3)) / 2)
      first
      | have w1 : |x2 - s * (x1 - x3) / 2 - (y2 - s * (y1 - y3) / 2)| ≤
            |x1 - y1| + |x2 - y2| + |x3 - y3| := by
          rcases hs with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
        have w2 : |(x1 - x3) / 2 - (y1 - y3) / 2| ≤ |x1 - y1| + |x3 - y3| :=
          abs_le.2 ⟨by linarith, by linarith⟩
        have w3 : |(x1 + x3 + (x1 - x3)) / 2 - (y1 + y3 + (y1 - y3)) / 2| ≤ |x1 - y1| :=
          abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      | set A := |x2 - s * (x1 - x3) / 2 - (y2 - s * (y1 - y3) / 2)|
        set B := |(x1 - x3) / 2 - (y1 - y3) / 2|
        set C := |(x1 + x3 + (x1 - x3)) / 2 - (y1 + y3 + (y1 - y3)) / 2|
        have w1 : |x1 - y1| ≤ C := abs_le.2 ⟨by linarith, by linarith⟩
        have w2 : |x2 - y2| ≤ A + B := by
          rcases hs with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
        have w3 : |x3 - y3| ≤ 2 * B + C := abs_le.2 ⟨by linarith, by linarith⟩
        linarith

/-- **The prism is a ball**, with an absolute constant. -/
theorem toPyr_isDist : IsDist 8 toPyr prism (closedBall 0 1) := by
  refine ⟨by norm_num, fun x _ y _ h => ?_, ?_, Bool × Bool × Bool, inferInstance,
    fun i => prism ∩ cell i, by simp only [Fintype.card_prod, Fintype.card_bool]; norm_num, ?_,
    isPiece_toPyr⟩
  · rw [← ofPyr_toPyr x, h, ofPyr_toPyr]
  · ext q
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_toPyr]; exact max_le h1 h2
    · intro hq
      refine ⟨ofPyr q, ?_, toPyr_ofPyr q⟩
      rw [mem_closedBall_zero_iff, ← toPyr_ofPyr q, norm_toPyr] at hq
      exact max_le_iff.1 hq
  · rw [← inter_iUnion, inter_eq_left]
    intro q _
    obtain ⟨a, ha⟩ := exists_sg q.fst.snd
    obtain ⟨b, hb⟩ := exists_sg (q.fst.fst - q.snd)
    obtain ⟨c, hc⟩ := exists_sg (sg a * q.fst.snd - sg b * (q.fst.fst - q.snd))
    exact mem_iUnion.2 ⟨(a, b, c), ha, hb, hc⟩

/-! ### Charts of the boundary -/

theorem isCells_sphere : IsCells 8 (sphere (0 : Dbl (Dbl ℝ)) 1) := by
  have h : ∀ {σ : ℝ}, |σ| ≤ 1 → IsCells 4 (graph (Dbl ℝ) σ) := fun hσ => by
    obtain ⟨g, hg, -⟩ := (lift_isDist isPolyNorm_dbl hσ).symm
    exact hg.isCells
  have := (h (σ := 1) (by norm_num)).union (h (σ := -1) (by norm_num))
  rw [graph_union] at this
  norm_num at this
  exact this

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A chart onto the ball sends the boundary onto the sphere with a similar distortion. -/
theorem Filled.of_chart {L : ℝ} {A S : Set E} {f : E → Dbl (Dbl ℝ)}
    (h : IsDist L f A (closedBall 0 1)) (hS : S = {x ∈ A | ‖f x‖ = 1}) :
    Filled (Dbl ℝ) (L * 8) L A S := by
  have h1 := h.preimage sphere_subset_closedBall isCells_sphere (by norm_num)
  have h2 : {x ∈ A | f x ∈ sphere 0 1} = S := by
    rw [hS]; ext x; simp only [mem_ofPred_eq, mem_sphere_zero_iff_norm]
  rw [h2] at h1
  exact ⟨hS ▸ fun x hx => hx.1, f, h, h1⟩

/-- The image of a `Filled` set. -/
theorem Filled.image {Pb L R : ℝ} {A S : Set E} {A' : Set G} {g : E → G}
    (h : Filled (Dbl ℝ) Pb L A S) (hg : IsDist R g A A') :
    Filled (Dbl ℝ) (L * R * 8) (L * R) A' (g '' S) := by
  obtain ⟨hS, f, hf, hfS⟩ := h
  obtain ⟨k, hk, kl, kr⟩ := hg.symm
  refine Filled.of_chart (hf.comp hk) ?_
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hg.mapsTo (hS hx), ?_⟩
    change ‖f (k (g x))‖ = 1
    rw [kl (hS hx)]
    exact mem_sphere_zero_iff_norm.1 (hfS.mapsTo hx)
  · rintro ⟨hy, h1⟩
    refine ⟨k y, ?_, kr hy⟩
    have h2 : f (k y) ∈ f '' S := by rw [hfS.image]; exact mem_sphere_zero_iff_norm.2 h1
    obtain ⟨x, hx, e⟩ := h2
    rwa [← hf.inj (hS hx) (hk.mapsTo hy) e]

/-- The bound on the boundary can be replaced by that of any chart of the boundary. -/
theorem Filled.rebound {Pb L P : ℝ} {A S : Set E} (h : Filled (Dbl ℝ) Pb L A S)
    {θ : E → Dbl (Dbl ℝ)} (hθ : IsDist P θ S (sphere 0 1)) :
    Filled (Dbl ℝ) P (3 * (P * Pb) * L) A S := by
  obtain ⟨f, hf, e⟩ := h.refill hθ
  exact ⟨h.1, f, hf, hθ.congr e.symm⟩

/-! ### Cylinders -/

/-- The cylinder `D × [α, β]`. -/
def cyl (D : Set E) (α β : ℝ) : Set (Dbl E) := {q | q.fst ∈ D ∧ α ≤ q.snd ∧ q.snd ≤ β}

/-- The boundary of the cylinder: the two bases and the lateral part. -/
def bdCyl (D c : Set E) (α β : ℝ) : Set (Dbl E) :=
  {q ∈ cyl D α β | q.snd = α ∨ q.snd = β ∨ q.fst ∈ c}

theorem IsDiscChart.mem_iff {P : ℝ} {c D : Set E} {δ : E → Dbl ℝ} (h : IsDiscChart P c D δ) {x : E}
    (hx : x ∈ D) : x ∈ c ↔ ‖δ x‖ = 1 := by
  refine ⟨h.norm_eq, fun h1 => ?_⟩
  have h2 : δ x ∈ δ '' c := by rw [h.bdry]; exact mem_sphere_zero_iff_norm.2 h1
  obtain ⟨y, hy, e⟩ := h2
  rwa [← h.dist.inj (h.sub hy) hx e]

/-- The cylinder over a disc is sent to the prism. -/
theorem cyl_isDist {P M α β : ℝ} {c D : Set E} {δ : E → Dbl ℝ} (h : IsDiscChart P c D δ)
    (hαβ : α < β) (hM : 1 ≤ M) (h1 : β - α ≤ 2 * M) (h2 : 2 ≤ M * (β - α)) :
    IsDist (P * M) (fun q : Dbl E => pt (δ q.fst) (2 / (β - α) * (q.snd - α) - 1)) (cyl D α β)
      prism := by
  obtain ⟨ι, i, Q, c1, u1, p1⟩ := h.dist.pieces
  have hP := h.dist.one_le
  have hd : 0 < β - α := by linarith
  have hr : 0 < 2 / (β - α) := by positivity
  have hrM : 2 / (β - α) ≤ M := by rwa [div_le_iff₀ hd]
  have hrM' : 1 ≤ M * (2 / (β - α)) := by
    rw [mul_div_assoc', le_div_iff₀ hd]; linarith
  have hPM : P ≤ P * M := le_mul_of_one_le_right (by linarith) hM
  have hMP : M ≤ P * M := le_mul_of_one_le_left (by linarith) hP
  have habs : ∀ t, |2 / (β - α) * (t - α) - 1| ≤ 1 ↔ α ≤ t ∧ t ≤ β := by
    intro t
    have e : 2 / (β - α) * (β - α) = 2 := div_mul_cancel₀ _ hd.ne'
    rw [abs_le]
    constructor
    · rintro ⟨a, b⟩
      constructor
      · by_contra hc
        nlinarith [mul_pos hr (sub_pos.2 (not_le.1 hc))]
      · by_contra hc
        nlinarith [mul_pos hr (sub_pos.2 (not_le.1 hc))]
    · rintro ⟨a, b⟩
      constructor
      · linarith [mul_nonneg hr.le (sub_nonneg.2 a)]
      · linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right b α) hr.le]
  refine ⟨hP.trans hPM, ?_, ?_, ι, i, fun i => cyl (Q i) α β, c1.trans hPM, ?_, fun i =>
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx y hy e
    have e1 := congrArg (fun q : Dbl (Dbl ℝ) => q.fst) e
    have e2 := congrArg (fun q : Dbl (Dbl ℝ) => q.snd) e
    simp only [pt_fst, pt_snd] at e1 e2
    exact dbl_ext (h.dist.inj hx.1 hy.1 e1) (by
      have := mul_left_cancel₀ hr.ne' (sub_left_inj.1 e2)
      linarith)
  · ext q
    constructor
    · rintro ⟨x, ⟨a1, a2⟩, rfl⟩
      exact ⟨mem_closedBall_zero_iff.1 (h.dist.mapsTo a1), (habs _).2 a2⟩
    · rintro ⟨a1, a2⟩
      obtain ⟨x, hx, e⟩ : q.fst ∈ δ '' D := by
        rw [h.dist.image]; exact mem_closedBall_zero_iff.2 a1
      have e2 : 2 / (β - α) * (α + (β - α) / 2 * (q.snd + 1) - α) - 1 = q.snd := by
        field_simp; ring
      refine ⟨pt x (α + (β - α) / 2 * (q.snd + 1)), ⟨hx, (habs _).1 ?_⟩, dbl_ext e e2⟩
      rw [pt_snd, e2]; exact a2
  · ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, a, b⟩; exact ⟨u1 ▸ mem_iUnion_of_mem _ a, b⟩
    · rintro ⟨a, b⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (u1.symm ▸ a : q.fst ∈ ⋃ i, Q i)
      exact ⟨i, hi, b⟩
  · have : cyl (Q i) α β = (fun p : E × ℝ => pt p.1 p.2) '' (Q i ×ˢ Icc α β) := by
      ext q
      constructor
      · rintro ⟨a, b⟩; exact ⟨(q.fst, q.snd), ⟨a, b⟩, rfl⟩
      · rintro ⟨p, ⟨a, b⟩, rfl⟩; exact ⟨a, b⟩
    change IsCompact (cyl (Q i) α β)
    rw [this]
    exact ((p1 i).compact.prod isCompact_Icc).image continuous_pt
  · rintro x ⟨a1, a2⟩ y ⟨a3, a4⟩ s t hs ht hst
    exact ⟨(p1 i).convex a1 a3 hs ht hst, convex_Icc α β a2 a4 hs ht hst⟩
  · rintro x ⟨a1, -⟩ y ⟨a3, -⟩ s t hs ht hst
    refine dbl_ext ((p1 i).aff _ a1 _ a3 s t hs ht hst) ?_
    change 2 / (β - α) * (s * x.snd + t * y.snd - α) - 1 =
      s * (2 / (β - α) * (x.snd - α) - 1) + t * (2 / (β - α) * (y.snd - α) - 1)
    linear_combination (2 / (β - α) * α + 1) * hst
  all_goals
    rintro x ⟨a1, -⟩ y ⟨a3, -⟩
    rw [norm_dbl_sub x y, norm_dbl_sub (pt (δ x.fst) _) (pt (δ y.fst) _)]
    simp only [pt_fst, pt_snd]
    have e : 2 / (β - α) * (x.snd - α) - 1 - (2 / (β - α) * (y.snd - α) - 1) =
      2 / (β - α) * (x.snd - y.snd) := by ring
    rw [e, abs_mul, abs_of_pos hr, mul_add (P * M)]
    have hT := abs_nonneg (x.snd - y.snd)
  · exact add_le_add (((p1 i).le _ a1 _ a3).trans
      (mul_le_mul_of_nonneg_right hPM (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right (hrM.trans hMP) hT)
  · refine add_le_add (((p1 i).ge _ a1 _ a3).trans
      (mul_le_mul_of_nonneg_right hPM (norm_nonneg _))) ?_
    calc |x.snd - y.snd| = 1 * |x.snd - y.snd| := (one_mul _).symm
      _ ≤ M * (2 / (β - α)) * |x.snd - y.snd| := mul_le_mul_of_nonneg_right hrM' hT
      _ ≤ P * M * (2 / (β - α)) * |x.snd - y.snd| := by gcongr
      _ = _ := by ring

/-- **Lemma 2.8 of [Alex], without triangulation.** The distortion of the chart of the cylinder is
that of the chart of its base, up to the factor `8 M` where `M` controls the height. -/
theorem cyl_filled {P M α β : ℝ} {c D : Set E} {δ : E → Dbl ℝ} (h : IsDiscChart P c D δ)
    (hαβ : α < β) (hM : 1 ≤ M) (h1 : β - α ≤ 2 * M) (h2 : 2 ≤ M * (β - α)) :
    Filled (Dbl ℝ) (8 * (P * M) * 8) (8 * (P * M)) (cyl D α β) (bdCyl D c α β) := by
  refine Filled.of_chart (toPyr_isDist.comp (cyl_isDist h hαβ hM h1 h2)) ?_
  have hd : 0 < β - α := by linarith
  ext q
  refine and_congr_right fun hq => ?_
  change _ ↔ ‖toPyr _‖ = 1
  rw [norm_toPyr, pt_fst, pt_snd, h.mem_iff hq.1]
  have a1 : ‖δ q.fst‖ ≤ 1 := mem_closedBall_zero_iff.1 (h.dist.mapsTo hq.1)
  have a2 : |2 / (β - α) * (q.snd - α) - 1| ≤ 1 :=
    ((cyl_isDist h hαβ hM h1 h2).mapsTo hq).2
  have a3 : |2 / (β - α) * (q.snd - α) - 1| = 1 ↔ q.snd = α ∨ q.snd = β := by
    have hr : 0 < 2 / (β - α) := by positivity
    have e : 2 / (β - α) * (β - α) = 2 := div_mul_cancel₀ _ hd.ne'
    constructor
    · intro h3
      rcases (abs_eq zero_le_one).1 h3 with h3 | h3
      · refine Or.inr ?_
        have := mul_left_cancel₀ hr.ne' (show 2 / (β - α) * (q.snd - α) = 2 / (β - α) * (β - α) by
          linarith)
        linarith
      · refine Or.inl ?_
        have := (mul_eq_zero.1 (show 2 / (β - α) * (q.snd - α) = 0 by linarith)).resolve_left hr.ne'
        linarith
    · rintro (h3 | h3) <;> rw [h3]
      · simp
      · rw [e]; norm_num
  rw [← or_assoc, ← a3]
  constructor
  · rintro (h3 | h3)
    · rw [h3]; exact max_eq_right a1
    · rw [h3]; exact max_eq_left a2
  · intro h3
    rcases max_choice ‖δ q.fst‖ |2 / (β - α) * (q.snd - α) - 1| with h4 | h4
    · exact Or.inr (h4 ▸ h3)
    · exact Or.inl (h4 ▸ h3)

end DetCofPos.Alexander
