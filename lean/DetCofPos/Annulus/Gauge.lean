import DetCofPos.Compat

/-!
# Convex gauges and the model charts of Proposition 5.1 of [v2]

A gauge `N` is positively homogeneous, subadditive and comparable to the Euclidean norm. The set
`{N ≤ 1}` is then a convex body around the origin.

* `ringMap a b`: if `a ≥ 2 b`, the region between the convex bodies `{a ≤ 1}` and `{b ≤ 1}` is sent
  onto the annulus `{1 ≤ |z| ≤ 2}`. The map preserves the half-lines from the origin. The Lipschitz
  constants of the map and of its inverse are explicit (`ringMap_biLip`).
* `shrink N q ρ`: the region `{1 ≤ N ≤ 2}` is sent onto `{N ≤ 2} \ (q + {N < ρ})`, and the points
  with `N = 2` are fixed (`shrink_biLip`, `shrink_image`). The hole becomes small and is centred
  at `q`.

The note interpolates radial functions. The two maps here have closed formulas, so their inverses
are bounded by hand. No cited result is used.
-/

open Set

namespace DetCofPos

/-- A gauge between `m |x|` and `A |x|`. -/
structure IsGauge (N : Sp 3 → ℝ) (m A : ℝ) : Prop where
  smul : ∀ t : ℝ, 0 ≤ t → ∀ x, N (t • x) = t * N x
  add : ∀ x y, N (x + y) ≤ N x + N y
  lower : ∀ x, m * eN x ≤ N x
  upper : ∀ x, N x ≤ A * eN x

namespace IsGauge

variable {N : Sp 3 → ℝ} {m A : ℝ}

theorem nonneg (h : IsGauge N m A) (hm : 0 ≤ m) (x : Sp 3) : 0 ≤ N x :=
  (mul_nonneg hm (eN_nonneg x)).trans (h.lower x)

theorem le_add_sub (h : IsGauge N m A) (x y : Sp 3) : N x ≤ N y + N (x - y) := by
  have := h.add y (x - y); rwa [add_sub_cancel] at this

theorem abs_sub_le (h : IsGauge N m A) (x y : Sp 3) : |N x - N y| ≤ A * eN (x - y) := by
  rw [abs_le]
  have h1 := h.le_add_sub x y
  have h2 := h.le_add_sub y x
  have h3 := h.upper (x - y)
  have h4 := h.upper (y - x)
  rw [eN_sub_comm y x] at h4
  constructor <;> linarith

theorem mono (h : IsGauge N m A) {m' A' : ℝ} (hm : m' ≤ m) (hA : A ≤ A') : IsGauge N m' A' where
  smul := h.smul
  add := h.add
  lower x := (mul_le_mul_of_nonneg_right hm (eN_nonneg x)).trans (h.lower x)
  upper x := (h.upper x).trans (mul_le_mul_of_nonneg_right hA (eN_nonneg x))

theorem continuous (h : IsGauge N m A) : Continuous N := by
  rw [continuous_iff_continuousAt]
  intro x
  have h1 : Filter.Tendsto (fun y => A * eN (y - x)) (nhds x) (nhds 0) := by
    have h2 : Continuous fun y : Sp 3 => A * eN (y - x) :=
      continuous_const.mul (continuous_eN.comp (continuous_id.sub continuous_const))
    have h3 := h2.tendsto x
    rwa [sub_self, eN_eq_zero.2 rfl, mul_zero] at h3
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun y => by rw [Real.dist_eq]; exact h.abs_sub_le y x) h1)

/-- The gauge of the image of a body by a linear map. -/
theorem comp_linear (h : IsGauge N m A) (hm : 0 ≤ m) (hA : 0 ≤ A) {M : Sp 3 →ₗ[ℝ] Sp 3} {l c : ℝ}
    (hl : ∀ x, l * eN x ≤ eN (M x)) (hc : ∀ x, eN (M x) ≤ c * eN x) {ρ : ℝ} (hρ : 0 < ρ) :
    IsGauge (fun x => N (M x) / ρ) (m * l / ρ) (A * c / ρ) where
  smul t ht x := by rw [map_smul, h.smul t ht, mul_div_assoc]
  add x y := by rw [map_add, ← add_div]; gcongr; exact h.add _ _
  lower x := by
    rw [div_mul_eq_mul_div]
    gcongr
    calc m * l * eN x = m * (l * eN x) := by ring
      _ ≤ m * eN (M x) := by gcongr; exact hl x
      _ ≤ _ := h.lower _
  upper x := by
    rw [div_mul_eq_mul_div]
    gcongr
    calc N (M x) ≤ A * eN (M x) := h.upper _
      _ ≤ A * (c * eN x) := by gcongr; exact hc x
      _ = _ := by ring

end IsGauge

/-! ## From the region between two bodies to the annulus -/

/-- The map `x ↦ (1 + s) x / |x|` with `s = (a - 1) / (a - b)`. -/
noncomputable def ringMap (a b : Sp 3 → ℝ) (x : Sp 3) : Sp 3 :=
  ((1 + (a x - 1) / (a x - b x)) / eN x) • x

section Ring

variable {a b : Sp 3 → ℝ} {m A : ℝ}

/-- The facts used for a point of the region: `x = t u` with `|u| = 1`, the image is `(1 + s) u`,
and `t ((1 - s) a(u) + s b(u)) = 1`. -/
theorem ring_facts (hm : 0 < m) (ha : IsGauge a m A) (hb : IsGauge b m A)
    (hab : ∀ x, 2 * b x ≤ a x) {x : Sp 3} (h1 : 1 ≤ a x) (h2 : b x ≤ 1) :
    ∃ (t s : ℝ) (u : Sp 3), 0 < t ∧ 1 ≤ A * t ∧ m * t ≤ 1 ∧ eN u = 1 ∧ x = t • u ∧ 0 ≤ s ∧ s ≤ 1 ∧
      ringMap a b x = (1 + s) • u ∧ t * ((1 - s) * a u + s * b u) = 1 ∧
      s = (a x - 1) / (a x - b x) := by
  have hb0 := hb.nonneg hm.le x
  have hx0 : 0 < eN x := by
    by_contra h
    have h3 : eN x = 0 := le_antisymm (not_lt.1 h) (eN_nonneg x)
    have h4 := ha.upper x
    rw [h3, mul_zero] at h4
    linarith
  have hd : 0 < a x - b x := by linarith [hab x]
  have hx : x = eN x • ((eN x)⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  refine ⟨eN x, (a x - 1) / (a x - b x), (eN x)⁻¹ • x, hx0, h1.trans (ha.upper x),
    (hb.lower x).trans h2, ?_, hx, by apply div_nonneg <;> linarith, ?_, ?_, ?_, rfl⟩
  · rw [eN_smul, abs_of_pos (inv_pos.2 hx0), inv_mul_cancel₀ hx0.ne']
  · rw [div_le_one hd]; linarith
  · rw [ringMap, smul_smul, div_eq_mul_inv]
  · rw [ha.smul _ (inv_pos.2 hx0).le, hb.smul _ (inv_pos.2 hx0).le]
    field_simp
    ring

theorem ring_s_lip (hm : 0 < m) (ha : IsGauge a m A) (hb : IsGauge b m A)
    (hab : ∀ x, 2 * b x ≤ a x) {x y : Sp 3} (h1 : 1 ≤ a x) (h2 : b x ≤ 1) (h1' : 1 ≤ a y) :
    |(a x - 1) / (a x - b x) - (a y - 1) / (a y - b y)| ≤ 6 * A * eN (x - y) := by
  have hb0 := hb.nonneg hm.le x
  have hb0' := hb.nonneg hm.le y
  have d1 : 1 / 2 ≤ a x - b x := by linarith [hab x]
  have d2 : 1 / 2 ≤ a y - b y := by linarith [hab y]
  have e1 := ha.abs_sub_le x y
  have e2 := hb.abs_sub_le x y
  have hE : 0 ≤ A * eN (x - y) := (abs_nonneg _).trans e1
  have hs0 : 0 ≤ (a x - 1) / (a x - b x) := div_nonneg (by linarith) (by linarith)
  have hs1 : (a x - 1) / (a x - b x) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have key : (a x - 1) / (a x - b x) - (a y - 1) / (a y - b y) =
      ((a x - a y) - (a x - 1) / (a x - b x) * ((a x - a y) - (b x - b y))) / (a y - b y) := by
    have h3 : a x - b x ≠ 0 := by linarith
    have h4 : a y - b y ≠ 0 := by linarith
    field_simp
    ring
  rw [key, abs_div, abs_of_pos (by linarith : 0 < a y - b y), div_le_iff₀ (by linarith)]
  have h5 : |(a x - a y) - (b x - b y)| ≤ 2 * (A * eN (x - y)) := by
    have := abs_sub (a x - a y) (b x - b y); linarith
  calc |(a x - a y) - (a x - 1) / (a x - b x) * ((a x - a y) - (b x - b y))|
      ≤ |a x - a y| + |(a x - 1) / (a x - b x) * ((a x - a y) - (b x - b y))| := abs_sub _ _
    _ ≤ A * eN (x - y) + 1 * (2 * (A * eN (x - y))) := by
        rw [abs_mul, abs_of_nonneg hs0]; gcongr
    _ ≤ 6 * A * eN (x - y) * (a y - b y) := by nlinarith

/-- The estimate for the inverse of `ringMap`. -/
theorem ring_lower (hm : 0 < m) (hA : 1 ≤ A) (ha : IsGauge a m A) (hb : IsGauge b m A)
    (hab : ∀ x, 2 * b x ≤ a x) {t s t' s' : ℝ} {u v : Sp 3} (ht : 0 < t) (hmt : m * t ≤ 1)
    (hu : eN u = 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (he : t * ((1 - s) * a u + s * b u) = 1)
    (ht' : 0 < t') (hmt' : m * t' ≤ 1) (hv : eN v = 1) (hs0' : 0 ≤ s')
    (he' : t' * ((1 - s') * a v + s' * b v) = 1) :
    eN (t • u - t' • v) ≤ (2 * A / m ^ 2 + 1 / m) * eN ((1 + s) • u - (1 + s') • v) := by
  have hA0 : 0 < A := by linarith
  have q1 := eN_smul_sub_smul_sq hu hv t t'
  have q2 := eN_smul_sub_smul_sq hu hv (1 + s) (1 + s')
  have hD0 : 0 ≤ eN ((1 + s) • u - (1 + s') • v) := eN_nonneg _
  have huv0 : 0 ≤ eN (u - v) := eN_nonneg _
  generalize eN ((1 + s) • u - (1 + s') • v) = D at *
  have r0 : 0 ≤ (1 + s) * (1 + s') * eN (u - v) ^ 2 := by positivity
  have r1 : |s - s'| ≤ D :=
    abs_le_of_sq_le_sq (by linarith [add_sub_add_left_eq_sub s s' 1 ▸ q2]) hD0
  have r2 : eN (u - v) ≤ D := by
    refine le_of_sq_le_sq ?_ hD0
    have h1 : 1 * eN (u - v) ^ 2 ≤ (1 + s) * (1 + s') * eN (u - v) ^ 2 := by
      gcongr; nlinarith
    linarith [sq_nonneg (1 + s - (1 + s'))]
  have ha1 := ha.abs_sub_le u v
  have hb1 := hb.abs_sub_le u v
  have hav := ha.upper v
  have hbv := hb.nonneg hm.le v
  have habv := hab v
  rw [hv, mul_one] at hav
  have r3 : |((1 - s') * a v + s' * b v) - ((1 - s) * a u + s * b u)| ≤ 2 * A * D := by
    have e1 : ((1 - s') * a v + s' * b v) - ((1 - s) * a u + s * b u) =
        -((1 - s) * (a u - a v)) - s * (b u - b v) + (s - s') * (a v - b v) := by ring
    rw [e1]
    have e2 : |(1 - s) * (a u - a v)| ≤ (1 - s) * (A * eN (u - v)) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]; gcongr
    have e3 : |s * (b u - b v)| ≤ s * (A * eN (u - v)) := by
      rw [abs_mul, abs_of_nonneg hs0]; gcongr
    have e4 : |(s - s') * (a v - b v)| ≤ D * A := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a v - b v)]
      exact mul_le_mul r1 (by linarith) (by linarith) hD0
    have e5 : A * eN (u - v) ≤ A * D := by gcongr
    have e6 := abs_add_le (-((1 - s) * (a u - a v)) - s * (b u - b v)) ((s - s') * (a v - b v))
    have e7 := abs_sub (-((1 - s) * (a u - a v))) (s * (b u - b v))
    rw [abs_neg] at e7
    linarith
  have ht1 : t ≤ 1 / m := by rw [le_div_iff₀ hm]; linarith
  have ht1' : t' ≤ 1 / m := by rw [le_div_iff₀ hm]; linarith
  have r4 : |t - t'| ≤ 2 * A / m ^ 2 * D := by
    have e1 : t - t' = t * t' *
        (((1 - s') * a v + s' * b v) - ((1 - s) * a u + s * b u)) := by
      linear_combination t' * he - t * he'
    rw [e1, abs_mul, abs_of_pos (mul_pos ht ht')]
    calc t * t' * _ ≤ (1 / m) * (1 / m) * (2 * A * D) := by gcongr
      _ = _ := by field_simp
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [q1]
  have e1 : (t - t') ^ 2 ≤ (2 * A / m ^ 2 * D) ^ 2 := by
    rw [← sq_abs (t - t')]; gcongr
  have e2 : t * t' * eN (u - v) ^ 2 ≤ (1 / m * D) ^ 2 := by
    calc t * t' * eN (u - v) ^ 2 ≤ (1 / m) * (1 / m) * D ^ 2 := by gcongr
      _ = _ := by ring
  have e3 : 0 ≤ (2 * A / m ^ 2 * D) * (1 / m * D) := by positivity
  calc _ ≤ (2 * A / m ^ 2 * D) ^ 2 + (1 / m * D) ^ 2 := add_le_add e1 e2
    _ ≤ (2 * A / m ^ 2 * D) ^ 2 + (1 / m * D) ^ 2 +
        2 * ((2 * A / m ^ 2 * D) * (1 / m * D)) := by linarith
    _ = _ := by ring

/-- The estimate for `ringMap`. -/
theorem ring_upper (hA : 1 ≤ A) {t s t' s' : ℝ} {u v : Sp 3} (ht : 0 < t) (hAt : 1 ≤ A * t)
    (hu : eN u = 1) (hs1 : s ≤ 1) (hAt' : 1 ≤ A * t') (hv : eN v = 1) (hs0' : 0 ≤ s')
    (hs1' : s' ≤ 1)
    (hs : |s - s'| ≤ 6 * A * eN (t • u - t' • v)) :
    eN ((1 + s) • u - (1 + s') • v) ≤ 7 * A * eN (t • u - t' • v) := by
  have hA0 : 0 < A := by linarith
  have q1 := eN_smul_sub_smul_sq hu hv t t'
  have q2 := eN_smul_sub_smul_sq hu hv (1 + s) (1 + s')
  have hX0 : 0 ≤ eN (t • u - t' • v) := eN_nonneg _
  have huv0 : 0 ≤ eN (u - v) := eN_nonneg _
  generalize eN (t • u - t' • v) = X at *
  have r1 : eN (u - v) ≤ A * X := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e1 : 1 ≤ A ^ 2 * (t * t') := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (A * t) * (A * t') := by gcongr
        _ = _ := by ring
    have e2 : t * t' * eN (u - v) ^ 2 ≤ X ^ 2 := by rw [q1]; linarith [sq_nonneg (t - t')]
    calc eN (u - v) ^ 2 = 1 * eN (u - v) ^ 2 := (one_mul _).symm
      _ ≤ A ^ 2 * (t * t') * eN (u - v) ^ 2 := by gcongr
      _ = A ^ 2 * (t * t' * eN (u - v) ^ 2) := by ring
      _ ≤ A ^ 2 * X ^ 2 := by gcongr
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [q2]
  have e1 : (1 + s - (1 + s')) ^ 2 ≤ (6 * A * X) ^ 2 := by
    rw [add_sub_add_left_eq_sub, ← sq_abs (s - s')]; gcongr
  have e2 : (1 + s) * (1 + s') * eN (u - v) ^ 2 ≤ 2 * 2 * (A * X) ^ 2 := by
    gcongr <;> linarith
  have e3 : 0 ≤ (A * X) ^ 2 := sq_nonneg _
  calc _ ≤ (6 * A * X) ^ 2 + 2 * 2 * (A * X) ^ 2 := add_le_add e1 e2
    _ = 40 * (A * X) ^ 2 := by ring
    _ ≤ 49 * (A * X) ^ 2 := by linarith
    _ = _ := by ring

/-- **The region between two bodies is bi-Lipschitz equivalent to the annulus.** -/
theorem ringMap_biLip (hm : 0 < m) (hA : 1 ≤ A) (ha : IsGauge a m A) (hb : IsGauge b m A)
    (hab : ∀ x, 2 * b x ≤ a x) :
    BiLip (7 * A + 2 * A / m ^ 2 + 1 / m) (ringMap a b) {x | 1 ≤ a x ∧ b x ≤ 1} := by
  rintro x ⟨h1, h2⟩ y ⟨h1', h2'⟩
  have hs := ring_s_lip hm ha hb hab h1 h2 h1'
  obtain ⟨t, s, u, ht, hAt, hmt, hu, hx, hs0, hs1, hR, he, hsd⟩ := ring_facts hm ha hb hab h1 h2
  obtain ⟨t', s', v, ht', hAt', hmt', hv, hy, hs0', hs1', hR', he', hsd'⟩ :=
    ring_facts hm ha hb hab h1' h2'
  rw [← hsd, ← hsd'] at hs
  have hA0 : 0 < A := by linarith
  have p1 : 0 < 2 * A / m ^ 2 := by positivity
  have p2 : 0 < 1 / m := by positivity
  rw [hR, hR']
  rw [hx, hy] at hs ⊢
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    refine (ring_lower hm hA ha hb hab ht hmt hu hs0 hs1 he ht' hmt' hv hs0' he').trans ?_
    have := eN_nonneg ((1 + s) • u - (1 + s') • v)
    gcongr
    linarith
  · refine (ring_upper hA ht hAt hu hs1 hAt' hv hs0' hs1' hs).trans ?_
    have := eN_nonneg (t • u - t' • v)
    gcongr
    linarith

/-- The point of the region sent to `(1 + s) u`. -/
theorem ringMap_surj (hm : 0 < m) (ha : IsGauge a m A) (hb : IsGauge b m A)
    (hab : ∀ x, 2 * b x ≤ a x) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {u : Sp 3} (hu : eN u = 1) :
    ∃ x, 1 ≤ a x ∧ b x ≤ 1 ∧ ringMap a b x = (1 + s) • u ∧ (s = 0 → a x = 1) ∧
      (s = 1 → b x = 1) := by
  have hbu : 0 < b u := by
    have := hb.lower u; rw [hu, mul_one] at this; linarith
  have habu := hab u
  set e := (1 - s) * a u + s * b u with he
  have he1 : b u ≤ e := by nlinarith
  have he2 : e ≤ a u := by nlinarith
  have he0 : 0 < e := by linarith
  have h1 : a (e⁻¹ • u) = e⁻¹ * a u := ha.smul _ (inv_pos.2 he0).le u
  have h2 : b (e⁻¹ • u) = e⁻¹ * b u := hb.smul _ (inv_pos.2 he0).le u
  have h3 : eN (e⁻¹ • u) = e⁻¹ := by rw [eN_smul, hu, mul_one, abs_of_pos (inv_pos.2 he0)]
  refine ⟨e⁻¹ • u, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, inv_mul_eq_div, le_div_iff₀ he0]; linarith
  · rw [h2, inv_mul_eq_div, div_le_one he0]; exact he1
  · rw [ringMap, h1, h2, h3, smul_smul]
    congr 1
    have h4 : a u - b u ≠ 0 := by linarith
    have h5 : e⁻¹ * a u - 1 = e⁻¹ * (s * (a u - b u)) := by
      have : e⁻¹ * e = 1 := inv_mul_cancel₀ he0.ne'
      rw [he] at this ⊢
      linear_combination this
    have h6 : (e⁻¹ * a u - 1) / (e⁻¹ * a u - e⁻¹ * b u) = s := by
      rw [h5, ← mul_sub, mul_div_mul_left _ _ (inv_pos.2 he0).ne', mul_div_assoc, div_self h4,
        mul_one]
    rw [h6, div_inv_eq_mul, mul_assoc, mul_inv_cancel₀ he0.ne', mul_one]
  · rintro rfl
    rw [h1, show e = a u by rw [he]; ring]
    exact inv_mul_cancel₀ (by linarith)
  · rintro rfl
    rw [h2, show e = b u by rw [he]; ring]
    exact inv_mul_cancel₀ hbu.ne'

theorem exists_unit {z : Sp 3} (hz : 0 < eN z) : ∃ u, eN u = 1 ∧ z = eN z • u :=
  ⟨(eN z)⁻¹ • z, by rw [eN_smul, abs_of_pos (inv_pos.2 hz), inv_mul_cancel₀ hz.ne'],
    by rw [smul_smul, mul_inv_cancel₀ hz.ne', one_smul]⟩

theorem ringMap_image (hm : 0 < m) (ha : IsGauge a m A) (hb : IsGauge b m A)
    (hab : ∀ x, 2 * b x ≤ a x) : ringMap a b '' {x | 1 ≤ a x ∧ b x ≤ 1} = annulus 1 2 := by
  ext z
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    obtain ⟨t, s, u, -, -, -, hu, -, hs0, hs1, hR, -, -⟩ := ring_facts hm ha hb hab h1 h2
    rw [hR]
    change 1 ≤ eN _ ∧ eN _ ≤ 2
    rw [eN_smul, hu, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, hz⟩ := exists_unit (by linarith : 0 < eN z)
    obtain ⟨x, h3, h4, h5, -, -⟩ := ringMap_surj hm ha hb hab (s := eN z - 1) (by linarith)
      (by linarith) hu
    exact ⟨x, ⟨h3, h4⟩, by rw [h5, add_sub_cancel]; exact hz.symm⟩

theorem ringMap_image_inner (hm : 0 < m) (ha : IsGauge a m A) (hb : IsGauge b m A)
    (hab : ∀ x, 2 * b x ≤ a x) : ringMap a b '' {x | a x = 1} = sph 1 := by
  ext z
  constructor
  · rintro ⟨x, h1, rfl⟩
    have h1' : a x = 1 := h1
    obtain ⟨t, s, u, -, -, -, hu, -, -, -, hR, -, hs⟩ := ring_facts hm ha hb hab h1'.ge
      (by linarith [hab x])
    rw [hR, hs, h1', sub_self, zero_div, add_zero, one_smul]
    exact hu
  · intro h1
    have h1' : eN z = 1 := h1
    obtain ⟨x, -, -, h5, h6, -⟩ := ringMap_surj hm ha hb hab (s := 0) le_rfl zero_le_one h1'
    exact ⟨x, h6 rfl, by rw [h5, add_zero, one_smul]⟩

theorem ringMap_image_outer (hm : 0 < m) (ha : IsGauge a m A) (hb : IsGauge b m A)
    (hab : ∀ x, 2 * b x ≤ a x) : ringMap a b '' {x | b x = 1} = sph 2 := by
  ext z
  constructor
  · rintro ⟨x, h1, rfl⟩
    have h1' : b x = 1 := h1
    have h2 := hab x
    obtain ⟨t, s, u, -, -, -, hu, -, -, -, hR, -, hs⟩ := ring_facts hm ha hb hab
      (by linarith) h1'.le
    have h3 : s = 1 := by rw [hs, h1', div_self]; linarith
    rw [hR, h3]
    change eN _ = 2
    rw [eN_smul, hu]; norm_num
  · intro h1
    have h1' : eN z = 2 := h1
    obtain ⟨u, hu, hz⟩ := exists_unit (by linarith : 0 < eN z)
    obtain ⟨x, -, -, h5, -, h6⟩ := ringMap_surj hm ha hb hab (s := 1) zero_le_one le_rfl hu
    exact ⟨x, h6 rfl, by rw [h5]; rw [hz, h1']; norm_num⟩

end Ring

/-! ## Making the hole small -/

/-- The map `y ↦ (2 - N y) q + r(N y) y / N y` with `r(t) = ρ + (2 - ρ) (t - 1)`. -/
noncomputable def shrink (N : Sp 3 → ℝ) (q : Sp 3) (ρ : ℝ) (y : Sp 3) : Sp 3 :=
  (2 - N y) • q + ((ρ + (2 - ρ) * (N y - 1)) / N y) • y

section Shrink

variable {N : Sp 3 → ℝ} {m A ρ : ℝ} {q : Sp 3}

theorem shrink_of_eq_two (y : Sp 3) (hy : N y = 2) : shrink N q ρ y = y := by
  rw [shrink, hy, sub_self, zero_smul, zero_add]
  have : (ρ + (2 - ρ) * (2 - 1)) / 2 = 1 := by ring
  rw [this, one_smul]

theorem N_shrink_sub (hN : IsGauge N m A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) {y : Sp 3}
    (h1 : 1 ≤ N y) : N (shrink N q ρ y - (2 - N y) • q) = ρ + (2 - ρ) * (N y - 1) := by
  have h2 : 0 ≤ (ρ + (2 - ρ) * (N y - 1)) / N y := div_nonneg (by nlinarith) (by linarith)
  rw [shrink, add_sub_cancel_left, hN.smul _ h2, div_mul_cancel₀ _ (by linarith)]

theorem shrink_mem (hN : IsGauge N m A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hq : N q ≤ 1 / 2)
    {y : Sp 3} (h1 : 1 ≤ N y) (h2 : N y ≤ 2) :
    N (shrink N q ρ y) ≤ 2 ∧ ρ + (N y - 1) ≤ N (shrink N q ρ y - q) := by
  have h3 := N_shrink_sub (q := q) hN hρ hρ1 h1
  constructor
  · have h4 := hN.le_add_sub (shrink N q ρ y) ((2 - N y) • q)
    rw [h3, hN.smul _ (by linarith)] at h4
    nlinarith
  · have h4 := hN.add (shrink N q ρ y - q) ((N y - 1) • q)
    have h5 : shrink N q ρ y - q + (N y - 1) • q = shrink N q ρ y - (2 - N y) • q := by
      module
    rw [h5, h3, hN.smul _ (by linarith)] at h4
    nlinarith

theorem shrink_biLip (hm : 0 < m) (hA : 1 ≤ A) (hN : IsGauge N m A) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 2) (hq : N q ≤ 1 / 2) :
    BiLip ((1 + 5 * A / m) / ρ) (shrink N q ρ) {y | 1 ≤ N y ∧ N y ≤ 2} := by
  have hA0 : 0 < A := by linarith
  have hq0 : eN q ≤ 1 / m := by
    rw [le_div_iff₀ hm]; linarith [hN.lower q]
  -- the coefficient of `y`
  set κ : ℝ → ℝ := fun t => (ρ + (2 - ρ) * (t - 1)) / t with hκ
  have κ1 : ∀ t, 1 ≤ t → t ≤ 2 → ρ ≤ κ t ∧ κ t ≤ 1 := by
    intro t h1 h2
    simp only [hκ]
    rw [le_div_iff₀ (by linarith), div_le_one (by linarith)]
    constructor <;> nlinarith
  have κ2 : ∀ t t', 1 ≤ t → 1 ≤ t' → |κ t - κ t'| ≤ 2 * |t - t'| := by
    intro t t' h1 h1'
    have e1 : κ t - κ t' = (2 - 2 * ρ) * ((t - t') / (t * t')) := by
      simp only [hκ]
      have h3 : t ≠ 0 := by linarith
      have h4 : t' ≠ 0 := by linarith
      field_simp
      ring
    rw [e1, abs_mul, abs_div, abs_of_nonneg (by linarith : 0 ≤ 2 - 2 * ρ),
      abs_of_pos (by nlinarith : 0 < t * t')]
    have e2 : |t - t'| / (t * t') ≤ |t - t'| :=
      div_le_self (abs_nonneg _) (by nlinarith)
    calc (2 - 2 * ρ) * (|t - t'| / (t * t')) ≤ 2 * |t - t'| := by gcongr; linarith
      _ = _ := rfl
  rintro y ⟨h1, h2⟩ y' ⟨h1', h2'⟩
  set X := eN (y - y') with hX
  set z := shrink N q ρ y with hz
  set z' := shrink N q ρ y' with hz'
  set D := eN (z - z') with hD
  have hX0 : 0 ≤ X := eN_nonneg _
  have hD0 : 0 ≤ D := eN_nonneg _
  have hy' : eN y' ≤ 2 / m := by rw [le_div_iff₀ hm]; linarith [hN.lower y']
  have hdiff : z - z' = (N y' - N y) • q + κ (N y) • (y - y') + (κ (N y) - κ (N y')) • y' := by
    simp only [hz, hz', shrink, hκ]; module
  obtain ⟨k1, k2⟩ := κ1 _ h1 h2
  have k3 := κ2 _ _ h1 h1'
  have hc : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; linarith
  have hB : 0 < 1 + 5 * A / m := by positivity
  -- both estimates follow from a bound of the difference of the gauges
  have aux : ∀ {T : ℝ}, 0 ≤ T → |N y - N y'| ≤ A * T →
      eN ((N y' - N y) • q) + eN ((κ (N y) - κ (N y')) • y') ≤ 5 * A / m * T := by
    intro T hT h3
    rw [eN_smul, eN_smul, abs_sub_comm (N y') (N y)]
    calc |N y - N y'| * eN q + |κ (N y) - κ (N y')| * eN y'
        ≤ A * T * (1 / m) + 2 * (A * T) * (2 / m) := by
          have := k3.trans (by linarith : 2 * |N y - N y'| ≤ 2 * (A * T))
          have hq1 := eN_nonneg q
          have hq2 := eN_nonneg y'
          gcongr
      _ = _ := by ring
  constructor
  · -- the inverse
    have hgap : |N y - N y'| ≤ A * D := by
      have g : ∀ {y y' : Sp 3}, 1 ≤ N y → 1 ≤ N y' → N y ≤ N y' →
          N y' - N y ≤ A * eN (shrink N q ρ y - shrink N q ρ y') := by
        intro y y' h1 h1' h
        have e1 := N_shrink_sub (q := q) hN hρ hρ1 h1
        have e2 := N_shrink_sub (q := q) hN hρ hρ1 h1'
        have e3 := hN.add (shrink N q ρ y' - shrink N q ρ y) (shrink N q ρ y - (2 - N y) • q)
        have e4 := hN.add (shrink N q ρ y' - shrink N q ρ y + (shrink N q ρ y - (2 - N y) • q))
          ((N y' - N y) • q)
        have e5 : shrink N q ρ y' - shrink N q ρ y + (shrink N q ρ y - (2 - N y) • q) +
            (N y' - N y) • q = shrink N q ρ y' - (2 - N y') • q := by module
        rw [e5, e2, hN.smul _ (by linarith)] at e4
        rw [e1] at e3
        have e6 := hN.upper (shrink N q ρ y' - shrink N q ρ y)
        rw [eN_sub_comm] at e6
        nlinarith
      rw [abs_le]
      rcases le_total (N y) (N y') with h | h
      · have := g h1 h1' h
        constructor <;> nlinarith
      · have h3 := g h1' h1 h
        rw [eN_sub_comm] at h3
        constructor <;> nlinarith
    have h3 := aux hD0 hgap
    have h4 : κ (N y) * X ≤ D + 5 * A / m * D := by
      have e1 : κ (N y) • (y - y') =
          (z - z') + (-((N y' - N y) • q) + -((κ (N y) - κ (N y')) • y')) := by
        rw [hdiff]; module
      have e2 : eN (κ (N y) • (y - y')) = κ (N y) * X := by
        rw [eN_smul, abs_of_pos (by linarith)]
      rw [← e2, e1]
      refine (eN_add_le _ _).trans ?_
      gcongr
      refine (eN_add_le _ _).trans ?_
      rw [eN_neg, eN_neg]; exact h3
    rw [inv_mul_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hρ]
    calc X * ρ ≤ κ (N y) * X := by rw [mul_comm]; gcongr
      _ ≤ _ := h4
      _ = _ := by ring
  · have h3 := aux hX0 (hN.abs_sub_le y y')
    have h4 : D ≤ (1 + 5 * A / m) * X := by
      rw [hD, hdiff]
      have e1 : (N y' - N y) • q + κ (N y) • (y - y') + (κ (N y) - κ (N y')) • y' =
          κ (N y) • (y - y') + ((N y' - N y) • q + (κ (N y) - κ (N y')) • y') := by module
      rw [e1]
      refine (eN_add_le _ _).trans ?_
      have e2 : eN (κ (N y) • (y - y')) ≤ X := by
        rw [eN_smul, abs_of_pos (by linarith)]
        calc κ (N y) * X ≤ 1 * X := by gcongr
          _ = X := one_mul _
      have e3 := (eN_add_le ((N y' - N y) • q) ((κ (N y) - κ (N y')) • y')).trans h3
      linarith
    refine h4.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    nlinarith [mul_nonneg hB.le hX0]

theorem shrink_image (hN : IsGauge N m A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hq : N q ≤ 1 / 2) :
    shrink N q ρ '' {y | 1 ≤ N y ∧ N y ≤ 2} = {z | N z ≤ 2 ∧ ρ ≤ N (z - q)} := by
  ext z
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    have h3 := shrink_mem hN hρ hρ1 hq h1 h2
    exact ⟨h3.1, by linarith [h3.2]⟩
  · rintro ⟨h1, h2⟩
    -- the parameter of the body whose boundary contains `z`
    have hcont : ContinuousOn (fun t : ℝ => N (z - (2 - t) • q) - (ρ + (2 - ρ) * (t - 1)))
        (Icc 1 2) := by
      have := hN.continuous
      fun_prop
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hcont
      (show (0 : ℝ) ∈ Icc _ _ by
        constructor
        · have : z - (2 - 2 : ℝ) • q = z := by rw [sub_self, zero_smul, sub_zero]
          rw [this]; linarith
        · have : z - (2 - 1 : ℝ) • q = z - q := by norm_num
          rw [this]; linarith)
    have ht' : N (z - (2 - t) • q) = ρ + (2 - ρ) * (t - 1) := by
      have : N (z - (2 - t) • q) - (ρ + (2 - ρ) * (t - 1)) = 0 := ht
      linarith
    have hr : 0 < ρ + (2 - ρ) * (t - 1) := by nlinarith
    set y := (t / (ρ + (2 - ρ) * (t - 1))) • (z - (2 - t) • q) with hy
    have hNy : N y = t := by
      rw [hy, hN.smul _ (by positivity), ht', div_mul_cancel₀ _ hr.ne']
    refine ⟨y, ⟨by rw [hNy]; exact ht1, by rw [hNy]; exact ht2⟩, ?_⟩
    rw [shrink, hNy, hy, smul_smul]
    have : (ρ + (2 - ρ) * (t - 1)) / t * (t / (ρ + (2 - ρ) * (t - 1))) = 1 := by
      have : t ≠ 0 := by linarith
      field_simp
    rw [this, one_smul, add_sub_cancel]

theorem shrink_image_inner (hN : IsGauge N m A) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (hq : N q ≤ 1 / 2) : shrink N q ρ '' {y | N y = 1} = {z | N (z - q) = ρ} := by
  ext z
  constructor
  · rintro ⟨y, h1, rfl⟩
    have h1' : N y = 1 := h1
    have h2 := N_shrink_sub (q := q) hN hρ hρ1 h1'.ge
    rw [h1', sub_self, mul_zero, add_zero] at h2
    have h3 : (2 - 1 : ℝ) • q = q := by norm_num
    rw [h3] at h2
    exact h2
  · intro h1
    have h1' : N (z - q) = ρ := h1
    have h2 : N z ≤ 2 := by
      have := hN.le_add_sub z q; linarith
    obtain ⟨y, ⟨h3, h4⟩, rfl⟩ := (shrink_image hN hρ hρ1 hq).symm.subset
      (show z ∈ {z | N z ≤ 2 ∧ ρ ≤ N (z - q)} from ⟨h2, h1'.ge⟩)
    have h5 := (shrink_mem hN hρ hρ1 hq h3 h4).2
    exact ⟨y, le_antisymm (by linarith) h3, rfl⟩

end Shrink

end DetCofPos
