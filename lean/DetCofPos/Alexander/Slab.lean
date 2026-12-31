import DetCofPos.Alexander.RatWt

/-!
# Regular slabs

Lemma 4.1 of [Alex], for a simplicial complex `T` without a vertex whose height is in `[a, b]`.

* `Regular`: the assumptions. The vertices are at distance at least `δ` from the slab, and the
  barycentric coordinates are controlled by `R₀`.
* `src a b s`, `tgt a b s`: the product of the section of the simplex `s` at the height `a` with
  `[a, b]`, and the part of `s` in the slab.
* `slab_lemma`: a homeomorphism that preserves the height, is the identity at the height `a`, and
  sends `src a b s` onto `tgt a b s` for each simplex `s`. The distortion is at most
  `N * (80 * R₀ ^ 3 / δ) ^ 4`.

Differences with the note. The cells are simplices, not general polytopes. The map is a cone on each
cell, by induction on the dimension. Its vertex is in the upper face of the slab. The triangulations
of prisms, the signs of the jacobians and the degree are not used. The bound depends on `N`, `R₀`
and `δ`, not on the denominators of the vertices: the principle of integrality
(`ArrangeBound`) is not applied here.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T : SimplicialComplex ℝ (Sp 3)} {R₀ δ a b κ Λ Δ : ℝ} {s t : Finset (Sp 3)}

/-- The points of the slab whose image by `m` is in the simplex `s`. -/
def slabSet (m : Sp 3 → Sp 3) (a b : ℝ) (s : Finset (Sp 3)) : Set (Sp 3) :=
  {x | m x ∈ convexHull ℝ (s : Set (Sp 3)) ∧ a ≤ x 2 ∧ x 2 ≤ b}

/-- The product of the section of `s` at the height `a` with `[a, b]`. -/
abbrev src (a b : ℝ) (s : Finset (Sp 3)) : Set (Sp 3) := slabSet (lev a) a b s

/-- The part of `s` in the slab. -/
abbrev tgt (a b : ℝ) (s : Finset (Sp 3)) : Set (Sp 3) := slabSet id a b s

/-- The affine functions that define the faces of `slabSet m a b s`, except the upper one. -/
noncomputable def fam (T : SimplicialComplex ℝ (Sp 3)) (m : Sp 3 → Sp 3) (a b : ℝ) (c : Sp 3)
    (s : Finset (Sp 3)) : Option {v // v ∈ s} → Sp 3 → ℝ
  | none, x => (b - x 2) / (b - a)
  | some v, x => 1 - coord T (m x) v / coord T c v

theorem diam_le (hs : s ∈ T.faces) (hc : Ctrl T R₀ s) (hR : 0 ≤ R₀) {x y : Sp 3}
    (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) (hy : y ∈ convexHull ℝ (s : Set (Sp 3))) :
    ‖x - y‖ ≤ 2 * R₀ := by
  have h1 := coord_weight hs hx
  have h2 := coord_weight hs hy
  calc ‖x - y‖ ≤ R₀ * ∑ v ∈ s, |coord T x v - coord T y v| := (hc x hx y hy).1
    _ ≤ R₀ * ∑ v ∈ s, (coord T x v + coord T y v) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) hR
        rw [abs_le]; constructor <;> linarith [h1.nonneg v, h2.nonneg v]
    _ = 2 * R₀ := by rw [Finset.sum_add_distrib, h1.sum, h2.sum]; ring

theorem coord_lip (hc : Ctrl T R₀ s) {x y : Sp 3} (hx : x ∈ convexHull ℝ (s : Set (Sp 3)))
    (hy : y ∈ convexHull ℝ (s : Set (Sp 3))) {v : Sp 3} (hv : v ∈ s) :
    |coord T x v - coord T y v| ≤ R₀ * ‖x - y‖ :=
  (Finset.single_le_sum (f := fun v => |coord T x v - coord T y v|) (fun _ _ => abs_nonneg _)
    hv).trans (hc x hx y hy).2

/-- **The cone structure of a cell of the slab.** -/
theorem coneBody_slab {m : Sp 3 → Sp 3}
    (hm : ∀ x y : Sp 3, ∀ α β : ℝ, α + β = 1 → m (α • x + β • y) = α • m x + β • m y)
    (hm1 : ∀ x y, ‖m x - m y‖ ≤ ‖x - y‖) (hm2 : ∀ x y, m x = m y → x 2 = y 2 → x = y)
    (cpt : IsCompact (slabSet m a b s)) (hs : s ∈ T.faces) (hc : Ctrl T R₀ s) (hR : 0 ≤ R₀)
    {p c : Sp 3} (hp : m p = c) (hp2 : p 2 = b) (hcs : c ∈ convexHull ℝ (s : Set (Sp 3)))
    (hκ : 0 < κ) (hcκ : ∀ v ∈ s, κ ≤ coord T c v) (hab : a < b) (hΛ : R₀ / κ ≤ Λ)
    (hΛ' : 1 / (b - a) ≤ Λ) (hΔ : ∀ x ∈ slabSet m a b s, ‖x - p‖ ≤ Δ) :
    ConeBody (slabSet m a b s) p (fam T m a b c s) Λ Δ := by
  have hba : 0 < b - a := sub_pos.2 hab
  have pos : ∀ v ∈ s, 0 < coord T c v := fun v hv => hκ.trans_le (hcκ v hv)
  have wc := coord_weight hs hcs
  refine ⟨cpt, ?_, ⟨by rw [hp]; exact hcs, by rw [hp2]; exact hab.le, hp2.le⟩, hΔ, ?_, ?_, ?_, ?_,
    ?_⟩
  · rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ α β hα hβ hαβ
    exact ⟨by rw [hm x y α β hαβ]; exact convex_convexHull ℝ _ h1 h3 hα hβ hαβ,
      convex_Icc a b h2 h4 hα hβ hαβ⟩
  · rintro (_ | v)
    · change (b - p 2) / (b - a) = 0
      rw [hp2, sub_self, zero_div]
    · change 1 - coord T (m p) v / coord T c v = 0
      rw [hp, div_self (pos v v.2).ne', sub_self]
  · rintro (_ | v) x ⟨h1, h2, h3⟩
    · change (b - x 2) / (b - a) ≤ 1
      rw [div_le_one hba]; linarith
    · change 1 - coord T (m x) v / coord T c v ≤ 1
      linarith [div_nonneg (coord_nonneg T (m x) v) (pos v v.2).le]
  · rintro (_ | v) x ⟨h1, h2⟩ y ⟨h3, h4⟩ α β hα hβ hαβ
    · change (b - (α * x 2 + β * y 2)) / (b - a) = α * ((b - x 2) / (b - a)) +
        β * ((b - y 2) / (b - a))
      obtain rfl : β = 1 - α := by linarith
      ring
    · change 1 - coord T (m (α • x + β • y)) v / coord T c v =
        α * (1 - coord T (m x) v / coord T c v) + β * (1 - coord T (m y) v / coord T c v)
      rw [hm x y α β hαβ, coord_combo hs h1 h3 hα hβ hαβ]
      obtain rfl : β = 1 - α := by linarith
      ring
  · rintro (_ | v) x ⟨h1, h2⟩ y ⟨h3, h4⟩
    · change |(b - x 2) / (b - a) - (b - y 2) / (b - a)| ≤ _
      have e : (b - x 2) / (b - a) - (b - y 2) / (b - a) = 1 / (b - a) * -(x 2 - y 2) := by ring
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
      exact mul_le_mul hΛ' (norm_le_pi_norm (x - y) 2) (abs_nonneg _) ((by positivity : (0 : ℝ) ≤
        1 / (b - a)).trans hΛ')
    · change |1 - coord T (m x) v / coord T c v - (1 - coord T (m y) v / coord T c v)| ≤ _
      have e : 1 - coord T (m x) v / coord T c v - (1 - coord T (m y) v / coord T c v) =
        -(coord T (m x) v - coord T (m y) v) / coord T c v := by ring
      rw [e, abs_div, abs_neg, abs_of_pos (pos v v.2), div_le_iff₀ (pos v v.2)]
      calc |coord T (m x) v - coord T (m y) v| ≤ R₀ * ‖m x - m y‖ := coord_lip hc h1 h3 v.2
        _ ≤ R₀ * ‖x - y‖ := mul_le_mul_of_nonneg_left (hm1 x y) hR
        _ = R₀ / κ * ‖x - y‖ * κ := by field_simp
        _ ≤ Λ * ‖x - y‖ * coord T c v := by
          have := hcκ v v.2
          have : 0 ≤ Λ := (div_nonneg hR hκ.le).trans hΛ
          gcongr
  · rintro x ⟨h1, h2, h3⟩ hxp
    have wx := coord_weight hs h1
    obtain ⟨i, -, hi⟩ := (Finset.univ : Finset (Option {v // v ∈ s})).exists_max_image
      (fun i => fam T m a b c s i x) Finset.univ_nonempty
    have hi : ∀ j, fam T m a b c s j x ≤ fam T m a b c s i x := fun j => hi j (Finset.mem_univ j)
    set r := fam T m a b c s i x with hr
    have hv : ∀ v ∈ s, coord T c v - coord T (m x) v ≤ r * coord T c v := by
      intro v hv
      have : 1 - coord T (m x) v / coord T c v ≤ r := hi (some ⟨v, hv⟩)
      have e : coord T (m x) v / coord T c v * coord T c v = coord T (m x) v :=
        div_mul_cancel₀ _ (pos v hv).ne'
      nlinarith [pos v hv]
    have hz : b - x 2 ≤ r * (b - a) := by
      have : (b - x 2) / (b - a) ≤ r := hi none
      rwa [div_le_iff₀ hba] at this
    have r0 : 0 < r := by
      by_contra! k
      refine hxp (hm2 x p ?_ ?_)
      · have h4 : ∀ v ∈ s, coord T c v ≤ coord T (m x) v := fun v hv' => by
          nlinarith [hv v hv', pos v hv']
        have h5 := (Finset.sum_eq_sum_iff_of_le h4).1 (by rw [wc.sum, wx.sum])
        rw [hp, ← wx.bary, ← wc.bary]
        exact Finset.sum_congr rfl fun v hv => by rw [h5 v hv]
      · rw [hp2]; nlinarith
    have r1 : r ≤ 1 := by
      rcases i with _ | v
      · change (b - x 2) / (b - a) ≤ 1
        rw [div_le_one hba]; linarith
      · change 1 - coord T (m x) v / coord T c v ≤ 1
        linarith [div_nonneg (coord_nonneg T (m x) v) (pos v v.2).le]
    set y := p + r⁻¹ • (x - p) with hy
    have ey : y = (1 - r⁻¹) • p + r⁻¹ • x := by rw [hy]; module
    have exy : x = p + r • (y - p) := by
      rw [hy, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ r0.ne', one_smul, add_sub_cancel]
    have hmy : m y = (1 - r⁻¹) • c + r⁻¹ • m x := by rw [ey, hm _ _ _ _ (by ring), hp]
    set w : Sp 3 → ℝ := fun v => (1 - r⁻¹) * coord T c v + r⁻¹ * coord T (m x) v with hw
    have hri : r⁻¹ * r = 1 := inv_mul_cancel₀ r0.ne'
    have hri0 : 0 < r⁻¹ := inv_pos.2 r0
    have wy : IsWeight s w (m y) := by
      refine ⟨fun v => ?_, fun v hv => ?_, ?_, ?_⟩
      · by_cases hvs : v ∈ s
        · have h4 := mul_le_mul_of_nonneg_left (hv v hvs) hri0.le
          have h5 : r⁻¹ * (r * coord T c v) = coord T c v := by rw [← mul_assoc, hri, one_mul]
          change 0 ≤ (1 - r⁻¹) * coord T c v + r⁻¹ * coord T (m x) v
          nlinarith
        · change 0 ≤ (1 - r⁻¹) * coord T c v + r⁻¹ * coord T (m x) v
          rw [wc.zero v hvs, wx.zero v hvs, mul_zero, mul_zero, add_zero]
      · change (1 - r⁻¹) * coord T c v + r⁻¹ * coord T (m x) v = 0
        rw [wc.zero v hv, wx.zero v hv, mul_zero, mul_zero, add_zero]
      · rw [hw, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, wc.sum, wx.sum]; ring
      · simp only [hw, add_smul, mul_smul]
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, wc.bary, wx.bary, hmy]
    have y2 : b - y 2 = r⁻¹ * (b - x 2) := by
      have : y 2 = p 2 + r⁻¹ * (x 2 - p 2) := rfl
      rw [this, hp2]; ring
    refine ⟨r, r0, r1, y, ⟨wy.mem, ?_, ?_⟩, ⟨i, ?_⟩, exy⟩
    · have h4 := mul_le_mul_of_nonneg_left hz hri0.le
      rw [← mul_assoc, hri, one_mul, ← y2] at h4
      linarith
    · have : 0 ≤ r⁻¹ * (b - x 2) := mul_nonneg hri0.le (by linarith)
      linarith
    · rcases i with _ | v
      · change (b - y 2) / (b - a) = 1
        have hr : r = (b - x 2) / (b - a) := hr
        rw [y2, mul_div_assoc, ← hr, hri]
      · change 1 - coord T (m y) v / coord T c v = 1
        have hr : r = 1 - coord T (m x) v / coord T c v := hr
        have e : coord T (m x) v = (1 - r) * coord T c v := by
          rw [hr, sub_sub_cancel, div_mul_cancel₀ _ (pos v v.2).ne']
        have : coord T (m y) v = 0 := by
          rw [coord_eq hs wy]
          change (1 - r⁻¹) * coord T c v + r⁻¹ * coord T (m x) v = 0
          rw [e]; linear_combination coord T c v * (-hri)
        rw [this, zero_div, sub_zero]

/-- The assumptions on the slab `a ≤ z ≤ b`. -/
structure Regular (T : SimplicialComplex ℝ (Sp 3)) (R₀ δ a b : ℝ) : Prop where
  ctrl : ∀ s ∈ T.faces, Ctrl T R₀ s
  one_le : 1 ≤ R₀
  pos : 0 < δ
  le_one : δ ≤ 1
  gap : δ ≤ b - a
  vert : ∀ s ∈ T.faces, ∀ v ∈ s, v 2 ≤ a - δ ∨ b + δ ≤ v 2

theorem convex_height (S : Set ℝ) (hS : Convex ℝ S) : Convex ℝ {x : Sp 3 | x 2 ∈ S} :=
  fun _ hx _ hy _ _ ha hb hab => hS hx hy ha hb hab

theorem hull_height {S : Set ℝ} (hS : Convex ℝ S) (h : ∀ v ∈ s, v 2 ∈ S) {x : Sp 3}
    (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) : x 2 ∈ S :=
  convexHull_min (t := {x : Sp 3 | x 2 ∈ S}) h (convex_height S hS) hx

namespace Regular

variable (h : Regular T R₀ δ a b)
include h

theorem lt : a < b := by linarith [h.pos, h.gap]

/-- A simplex that meets the slab has a point at each height, with controlled coordinates. -/
theorem center (hs : s ∈ T.faces) (hne : (tgt a b s).Nonempty) {z : ℝ} (hz : z ∈ Icc a b) :
    ∃ c ∈ convexHull ℝ (s : Set (Sp 3)), c 2 = z ∧ (∀ v ∈ s, δ / (8 * R₀) ≤ coord T c v) ∧
      ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → (∀ v ∈ s, ∀ l, Wt Q k (v l)) → Wt Q k z →
        ∀ l, Wt Q (34 * k + 169) (c l) := by
  classical
  obtain ⟨y, hy, hya, hyb⟩ := hne
  have hy : y ∈ convexHull ℝ (s : Set (Sp 3)) := hy
  have hδ := h.pos
  have hR := h.one_le
  have hvert := h.vert s hs
  set A := s.filter fun v => v 2 ≤ a - δ with hA
  set B := s.filter fun v => b + δ ≤ v 2 with hB
  have nA : A.Nonempty := by
    by_contra k
    have k' : ∀ v ∈ s, v 2 ∈ Ici (b + δ) := fun v hv => (hvert v hv).resolve_left fun k' =>
      k ⟨v, Finset.mem_filter.2 ⟨hv, k'⟩⟩
    have := mem_Ici.1 (hull_height (convex_Ici _) k' hy)
    linarith
  have nB : B.Nonempty := by
    by_contra k
    have k' : ∀ v ∈ s, v 2 ∈ Iic (a - δ) := fun v hv => (hvert v hv).resolve_right fun k' =>
      k ⟨v, Finset.mem_filter.2 ⟨hv, k'⟩⟩
    have := mem_Iic.1 (hull_height (convex_Iic _) k' hy)
    linarith
  have fA : A ∈ T.faces := T.down_closed hs (Finset.filter_subset _ _) nA
  have fB : B ∈ T.faces := T.down_closed hs (Finset.filter_subset _ _) nB
  have uA : bar A 2 ≤ a - δ := mem_Iic.1 (hull_height (convex_Iic (a - δ))
    (fun v hv => (Finset.mem_filter.1 hv).2) (bar_mem nA))
  have uB : b + δ ≤ bar B 2 := mem_Ici.1 (hull_height (convex_Ici (b + δ))
    (fun v hv => (Finset.mem_filter.1 hv).2) (bar_mem nB))
  have mA := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 (Finset.filter_subset _ s)) (bar_mem nA)
  have mB := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 (Finset.filter_subset _ s)) (bar_mem nB)
  have hH : bar B 2 - bar A 2 ≤ 2 * R₀ := (le_abs_self _).trans
    ((norm_le_pi_norm (bar B - bar A) 2).trans (diam_le hs (h.ctrl s hs) (by linarith) mB mA))
  set H := bar B 2 - bar A 2 with hHd
  have H0 : 0 < H := by linarith [hz.1.trans hz.2]
  set θ := (bar B 2 - z) / H with hθ
  have θH : θ * H = bar B 2 - z := div_mul_cancel₀ _ H0.ne'
  have low : ∀ x : ℝ, δ ≤ x → δ / (2 * R₀) ≤ x / H := fun x hx =>
    div_le_div₀ (hδ.le.trans hx) hx H0 hH
  have hθ1 : δ / (2 * R₀) ≤ θ := low _ (by linarith [hz.2])
  have hθ2 : δ / (2 * R₀) ≤ 1 - θ := by
    have e : 1 - θ = (z - bar A 2) / H := by
      rw [eq_div_iff H0.ne', sub_mul, one_mul, θH, hHd]; ring
    rw [e]; exact low _ (by linarith [hz.1])
  have hp : 0 < δ / (2 * R₀) := by positivity
  have eκ : δ / (8 * R₀) = δ / (2 * R₀) * (4 : ℝ)⁻¹ := by field_simp; norm_num
  have quarter : ∀ {σ : Finset (Sp 3)}, σ ∈ T.faces → (4 : ℝ)⁻¹ ≤ (σ.card : ℝ)⁻¹ := fun hσ =>
    inv_anti₀ (by exact_mod_cast (T.nonempty_of_mem_faces hσ).card_pos)
      (by exact_mod_cast card_le_four hσ)
  refine ⟨θ • bar A + (1 - θ) • bar B, convex_convexHull ℝ _ mA mB (by linarith) (by linarith)
    (by ring), ?_, fun v hv => ?_, fun Q k hQ hv wz l => ?_⟩
  · change θ * bar A 2 + (1 - θ) * bar B 2 = z
    rw [hHd] at θH; linarith
  · rw [coord_combo hs mA mB (by linarith) (by linarith) (by ring), eκ]
    rcases hvert v hv with k | k
    · rw [coord_bar fA (Finset.mem_filter.2 ⟨hv, k⟩)]
      have h1 := mul_le_mul hθ1 (quarter fA) (by norm_num) (by linarith)
      have h2 := mul_nonneg (by linarith : 0 ≤ 1 - θ) (coord_nonneg T (bar B) v)
      linarith
    · rw [coord_bar fB (Finset.mem_filter.2 ⟨hv, k⟩)]
      have h1 := mul_le_mul hθ2 (quarter fB) (by norm_num) (by linarith)
      have h2 := mul_nonneg (by linarith : 0 ≤ θ) (coord_nonneg T (bar A) v)
      linarith
  · have cA : A.card ≤ 4 := (Finset.card_filter_le _ _).trans (card_le_four hs)
    have cB : B.card ≤ 4 := (Finset.card_filter_le _ _).trans (card_le_four hs)
    have wA := Wt.bar hQ cA fun v hv' => hv v (Finset.mem_of_mem_filter v hv')
    have wB := Wt.bar hQ cB fun v hv' => hv v (Finset.mem_of_mem_filter v hv')
    have wθ : Wt Q (13 * k + 63) θ :=
      (((wB 2).sub wz).div ((wB 2).sub (wA 2))).mono hQ (by omega)
    change Wt Q _ (θ * bar A l + (1 - θ) * bar B l)
    exact ((wθ.mul (wA l)).add (((Wt.one hQ).sub wθ).mul (wB l))).mono hQ (by omega)

omit h in
theorem lev_self {x : Sp 3} (hx : x 2 = a) : lev a x = x := sp3_ext (hor_lev _ _) hx.symm

theorem src_nonempty (hs : s ∈ T.faces) (hne : (tgt a b s).Nonempty) : (src a b s).Nonempty := by
  obtain ⟨c, hc, h2, -⟩ := h.center hs hne ⟨le_rfl, h.lt.le⟩
  exact ⟨c, by rw [lev_self h2]; exact hc, h2.ge, h2.le.trans h.lt.le⟩

theorem tgt_nonempty (hne : (src a b s).Nonempty) : (tgt a b s).Nonempty := by
  obtain ⟨x, hx, -⟩ := hne
  exact ⟨lev a x, hx, le_rfl, h.lt.le⟩

end Regular

theorem isCompact_src : IsCompact (src a b s) := by
  have hk : IsCompact (convexHull ℝ (s : Set (Sp 3))) := s.finite_toSet.isCompact_convexHull ℝ
  have e : src a b s =
      wall (hor '' (convexHull ℝ (s : Set (Sp 3)) ∩ {x | x 2 = a})) a b := by
    ext x
    refine and_congr_left fun _ => ⟨fun h => ⟨lev a x, ⟨h, rfl⟩, hor_lev _ _⟩, ?_⟩
    rintro ⟨y, ⟨hy, h2⟩, e⟩
    have : lev a x = y := sp3_ext ((hor_lev _ _).trans e.symm) h2.symm
    change lev a x ∈ _
    rw [this]; exact hy
  rw [e]
  exact isCompact_wall ((hk.inter_right (isClosed_eq (continuous_apply 2)
    continuous_const)).image hor.continuous) a b

theorem isCompact_tgt : IsCompact (tgt a b s) := by
  have h2 : Continuous fun x : Sp 3 => x 2 := continuous_apply 2
  exact (s.finite_toSet.isCompact_convexHull ℝ).inter_right
    ((isClosed_le continuous_const h2).inter (isClosed_le h2 continuous_const))

/-- The faces of a cell of the slab. -/
theorem face_some {m : Sp 3 → Sp 3} {c : Sp 3} (hs : s ∈ T.faces) (hpos : ∀ v ∈ s, 0 < coord T c v)
    [DecidableEq (Sp 3)] (v : {v // v ∈ s}) (hv : (s.erase v.1).Nonempty) :
    faceOf (slabSet m a b s) (fam T m a b c s) (some v) = slabSet m a b (s.erase v.1) := by
  have hf : s.erase v.1 ∈ T.faces := T.down_closed hs (Finset.erase_subset _ _) hv
  ext x
  have e : fam T m a b c s (some v) x = 1 ↔ coord T (m x) v = 0 := by
    change 1 - coord T (m x) v / coord T c v = 1 ↔ _
    rw [sub_eq_self, div_eq_zero_iff, or_iff_left (hpos v v.2).ne']
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨mem_hull_of_coord hs h1 (Finset.erase_subset _ _) fun u hu hu' => ?_, h2⟩
    have : u = v := by by_contra k; exact hu' (Finset.mem_erase.2 ⟨k, hu⟩)
    rw [this]; exact e.1 h3
  · rintro ⟨h1, h2⟩
    exact ⟨⟨convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) h1, h2⟩,
      e.2 (coord_eq_zero hf h1 (Finset.notMem_erase _ _))⟩

theorem face_none {m : Sp 3 → Sp 3} {c : Sp 3} (hab : a < b) :
    faceOf (slabSet m a b s) (fam T m a b c s) none =
      {x | m x ∈ convexHull ℝ (s : Set (Sp 3)) ∧ x 2 = a} := by
  ext x
  have e : fam T m a b c s none x = 1 ↔ x 2 = a := by
    change (b - x 2) / (b - a) = 1 ↔ _
    rw [div_eq_one_iff_eq (sub_pos.2 hab).ne']
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, e.1 h3⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.ge, h2.le.trans hab.le⟩, e.2 h2⟩

/-- A map that is a bijection of each cell is injective on their union. -/
theorem inj_cells {D : ℝ} {P : Sp 3 → Sp 3} (Φ : Finset (Sp 3) → Prop)
    (hΦ : ∀ t t', Φ t → t' ⊆ t → Φ t')
    (hP : ∀ t ∈ T.faces, Φ t → IsDist D P (src a b t) (tgt a b t)) {t t' : Finset (Sp 3)}
    (ht : t ∈ T.faces) (ht' : t' ∈ T.faces) (h : Φ t) (h' : Φ t') {x y : Sp 3}
    (hx : x ∈ src a b t) (hy : y ∈ src a b t') (e : P x = P y) : x = y := by
  classical
  have h1 := (hP t ht h).mapsTo hx
  have h2 := (hP t' ht' h').mapsTo hy
  have h3 : P x ∈ convexHull ℝ ((t ∩ t' : Finset (Sp 3)) : Set (Sp 3)) := by
    rw [Finset.coe_inter]
    exact T.inter_subset_convexHull ht ht' ⟨h1.1, by rw [e]; exact h2.1⟩
  have hne : (t ∩ t').Nonempty :=
    Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, h3⟩)
  have hf := T.down_closed ht Finset.inter_subset_left hne
  obtain ⟨z, hz, ez⟩ := (hP _ hf (hΦ t _ h Finset.inter_subset_left)).image.symm.subset
    (⟨h3, h1.2⟩ : P x ∈ tgt a b (t ∩ t'))
  have m1 := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 (Finset.inter_subset_left (s₁ := t)
    (s₂ := t')))
  have m2 := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 (Finset.inter_subset_right (s₁ := t)
    (s₂ := t')))
  rw [← (hP t ht h).inj ⟨m1 hz.1, hz.2⟩ hx ez,
    ← (hP t' ht' h').inj ⟨m2 hz.1, hz.2⟩ hy (ez.trans e)]

/-- **The extension to one cell.** -/
theorem Regular.step (h : Regular T R₀ δ a b) (hs : s ∈ T.faces) {D : ℝ} (hD : 1 ≤ D)
    {P : Sp 3 → Sp 3} (hPa : ∀ x : Sp 3, x 2 = a → P x = x)
    (hP2 : ∀ t ∈ T.faces, t ⊂ s → ∀ x ∈ src a b t, P x 2 = x 2)
    (hP : ∀ t ∈ T.faces, t ⊂ s → IsDist D P (src a b t) (tgt a b t)) :
    ∃ G : Sp 3 → Sp 3, IsDist (80 * R₀ ^ 3 / δ * D) G (src a b s) (tgt a b s) ∧
      (∀ x ∈ src a b s, G x 2 = x 2) ∧
      (∀ x ∈ src a b s, (x 2 = a ∨ ∃ t ∈ T.faces, t ⊂ s ∧ x ∈ src a b t) → G x = P x) ∧
      ∀ (Q : ℝ) (k kP : ℕ) (n : ℝ), 1 ≤ Q → RatCx Q k T → Wt Q k a → Wt Q k b → 1 ≤ n →
        (∀ t ∈ T.faces, t ⊂ s → IsRatPW Q kP n P (src a b t) ∧
          ∀ E : Sp 3 → Sp 3, LeftInvOn E P (src a b t) → IsRatPW Q kP n E (tgt a b t)) →
        IsRatPW Q (5 * kP + 250 * k + 1200) (5 * n) G (src a b s) ∧
        ∀ E : Sp 3 → Sp 3, LeftInvOn E G (src a b s) →
          IsRatPW Q (5 * kP + 250 * k + 1200) (5 * n) E (tgt a b s) := by
  classical
  have hδ := h.pos
  have hR := h.one_le
  have hab := h.lt
  set M := 16 * R₀ ^ 3 / δ with hM
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ hδ, one_mul]
    nlinarith [h.le_one, one_le_pow₀ hR (n := 3)]
  have eK : 80 * R₀ ^ 3 / δ * D = 5 * M * D := by rw [hM]; ring
  rw [eK]
  rcases (src a b s).eq_empty_or_nonempty with he | hne
  · have he' : tgt a b s = ∅ := by
      by_contra k
      exact (h.src_nonempty hs (nonempty_iff_ne_empty.2 k)).ne_empty he
    refine ⟨P, ?_, ?_, ?_, fun Q k kP n hQ _ _ _ hn _ => ⟨?_, fun E _ => ?_⟩⟩
    · rw [he, he']; exact isDist_empty (by nlinarith) P
    · rw [he]; exact fun x hx => absurd hx (notMem_empty x)
    · rw [he]; exact fun x hx => absurd hx (notMem_empty x)
    · rw [he]; exact isRatPW_empty (by linarith)
    · rw [he']; exact isRatPW_empty (by linarith)
  have hne' := h.tgt_nonempty hne
  obtain ⟨c, hc, c2, cκ, cR⟩ := h.center hs hne' ⟨le_rfl, hab.le⟩
  obtain ⟨q, hq, q2, qκ, qR⟩ := h.center hs hne' ⟨hab.le, le_rfl⟩
  set κ := δ / (8 * R₀) with hκd
  have hκ : 0 < κ := by positivity
  have dm : ∀ {x y : Sp 3}, x ∈ convexHull ℝ (s : Set (Sp 3)) →
      y ∈ convexHull ℝ (s : Set (Sp 3)) → ‖x - y‖ ≤ 2 * R₀ := fun hx hy =>
    diam_le hs (h.ctrl s hs) (by linarith) hx hy
  have hba : b - a ≤ 2 * R₀ := by
    have h1 := (norm_le_pi_norm (q - c) 2).trans (dm hq hc)
    have h2 : (q - c) 2 = b - a := by rw [Pi.sub_apply, q2, c2]
    rw [h2] at h1
    exact (le_abs_self _).trans h1
  set Λ := 8 * R₀ ^ 2 / δ with hΛd
  have hΛ : R₀ / κ ≤ Λ := by
    refine le_of_eq ?_
    rw [hκd, hΛd]; field_simp
  have hΛ' : 1 / (b - a) ≤ Λ := by
    refine (one_div_le_one_div_of_le hδ h.gap).trans ?_
    rw [hΛd]; gcongr; nlinarith
  have hΛ0 : 0 ≤ Λ := by positivity
  have eM : Λ * (2 * R₀) = M := by rw [hΛd, hM]; ring
  -- the vertices of the two cones
  set p := lev b c with hp
  have hpc : lev a p = c := by
    refine sp3_ext ?_ c2.symm
    rw [hor_lev, hp, hor_lev]
  have B1 : ConeBody (src a b s) p (fam T (lev a) a b c s) Λ (2 * R₀) := by
    refine coneBody_slab (fun x y α β e => lev_combo a x y e) (norm_lev a)
      (fun x y e e2 => sp3_ext (by rw [← hor_lev a x, e, hor_lev]) e2) isCompact_src hs
      (h.ctrl s hs) (by linarith) hpc rfl hc hκ cκ hab hΛ hΛ' ?_
    rintro x ⟨h1, h2, h3⟩
    have k := dm h1 hc
    rw [← hpc] at k
    rw [pi_norm_le_iff_of_nonneg (by linarith)] at k ⊢
    intro i
    fin_cases i
    · exact k 0
    · exact k 1
    · change |x 2 - b| ≤ _
      rw [abs_le]; constructor <;> linarith
  have B2 : ConeBody (tgt a b s) q (fam T id a b q s) Λ (2 * R₀) :=
    coneBody_slab (fun _ _ _ _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ e _ => e) isCompact_tgt hs
      (h.ctrl s hs) (by linarith) rfl q2 hq hκ qκ hab hΛ hΛ' fun x hx => dm hx.1 hq
  -- the faces
  have er : ∀ v : {v // v ∈ s}, (s.erase v.1).Nonempty := by
    intro v
    by_contra k
    have k1 : s = {v.1} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨v.2, fun u hu => ?_⟩
      by_contra k2
      exact k ⟨u, Finset.mem_erase.2 ⟨k2, hu⟩⟩
    obtain ⟨y, hy, h1, h2⟩ := hne'
    have hy : y ∈ convexHull ℝ (s : Set (Sp 3)) := hy
    rw [k1, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hy
    rcases h.vert s hs v v.2 with k3 | k3 <;> rw [hy] at h1 h2 <;> linarith
  have ef : ∀ v : {v // v ∈ s}, s.erase v.1 ∈ T.faces := fun v =>
    T.down_closed hs (Finset.erase_subset _ _) (er v)
  have es : ∀ v : {v // v ∈ s}, s.erase v.1 ⊂ s := fun v => Finset.erase_ssubset v.2
  have F1 := fun v => face_some (a := a) (b := b) (m := lev a) hs
    (fun v hv => hκ.trans_le (cκ v hv)) v (er v)
  have F2 := fun v => face_some (a := a) (b := b) (m := id) hs
    (fun v hv => hκ.trans_le (qκ v hv)) v (er v)
  have hg : ∀ i, IsDist D P (faceOf (src a b s) (fam T (lev a) a b c s) i)
      (faceOf (tgt a b s) (fam T id a b q s) i) := by
    rintro (_ | v)
    · rw [face_none hab, face_none hab]
      have e : {x : Sp 3 | lev a x ∈ convexHull ℝ (s : Set (Sp 3)) ∧ x 2 = a} =
          {x | id x ∈ convexHull ℝ (s : Set (Sp 3)) ∧ x 2 = a} := by
        ext x
        exact and_congr_left fun h2 => by rw [Regular.lev_self h2]; rfl
      rw [e]
      have cells : IsCells 1 {x : Sp 3 | id x ∈ convexHull ℝ (s : Set (Sp 3)) ∧ x 2 = a} := by
        refine ⟨Unit, inferInstance, fun _ => _, by simp, iUnion_const _, fun _ => ⟨?_, ?_⟩⟩
        · exact (s.finite_toSet.isCompact_convexHull ℝ).inter_right
            (isClosed_eq (continuous_apply 2) continuous_const)
        · exact (convex_convexHull ℝ _).inter (convex_height {a} (convex_singleton a))
      exact ((cells.id le_rfl).congr fun x hx => (hPa x hx.2).symm).mono hD
    · rw [F1 v, F2 v]; exact hP _ (ef v) (es v)
  have shell : ∀ {y}, y ∈ shellOf (src a b s) (fam T (lev a) a b c s) →
      y 2 = a ∨ ∃ t ∈ T.faces, t ⊂ s ∧ y ∈ src a b t := by
    rintro y ⟨hy, _ | v, hi⟩
    · exact Or.inl ((face_none hab).subset (⟨hy, hi⟩ : y ∈ faceOf _ _ none)).2
    · exact Or.inr ⟨_, ef v, es v, (F1 v).subset ⟨hy, hi⟩⟩
  have height : ∀ y ∈ shellOf (src a b s) (fam T (lev a) a b c s), P y 2 = y 2 := by
    intro y hy
    rcases shell hy with h2 | ⟨t, ht, hts, hyt⟩
    · rw [hPa y h2]
    · exact hP2 t ht hts y hyt
  have inj : InjOn P (shellOf (src a b s) (fam T (lev a) a b c s)) := by
    intro y hy y' hy' e
    have e2 : y 2 = y' 2 := by rw [← height y hy, e, height y' hy']
    rcases shell hy with h2 | ⟨t, ht, hts, hyt⟩
    · rwa [hPa y h2, hPa y' (e2 ▸ h2)] at e
    rcases shell hy' with h2 | ⟨t', ht', hts', hyt'⟩
    · rwa [hPa y (e2 ▸ h2), hPa y' h2] at e
    exact inj_cells (fun t => t ⊂ s) (fun _ _ k k' => lt_of_le_of_lt k' k) hP ht ht' hts hts' hyt
      hyt' e
  have ne : (shellOf (src a b s) (fam T (lev a) a b c s)).Nonempty :=
    ⟨c, face_sub_shell none ((face_none hab).symm.subset
      ⟨by rw [Regular.lev_self c2]; exact hc, c2⟩)⟩
  refine ⟨_, cone_ext B1 B2 hΛ0 (by linarith) hD hg inj ne (K := 5 * M * D) ?_ ?_, fun x hx => ?_,
    fun x hx hx' => ?_, ?_⟩
  · rw [eM]; nlinarith
  · have h1 : (Fintype.card (Option {v // v ∈ s}) : ℝ) ≤ 5 := by
      rw [Fintype.card_option, Fintype.card_coe]
      have := card_le_four hs
      exact_mod_cast Nat.succ_le_succ this
    calc (Fintype.card (Option {v // v ∈ s}) : ℝ) * D ≤ 5 * D := by gcongr
      _ ≤ 5 * M * D := by nlinarith
  · exact B1.ext_height ne (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) q2 height hx
  · refine B1.ext_shell P ?_
    rcases hx' with h2 | ⟨t, ht, hts, hxt⟩
    · exact face_sub_shell none ((face_none hab).symm.subset ⟨hx.1, h2⟩)
    · obtain ⟨v, hv, hvt⟩ := Finset.exists_of_ssubset hts
      refine face_sub_shell (some ⟨v, hv⟩) ((F1 ⟨v, hv⟩).symm.subset ⟨?_, hxt.2⟩)
      refine convexHull_mono (Finset.coe_subset.2 fun u hu => ?_) hxt.1
      exact Finset.mem_erase.2 ⟨fun k => hvt (by rw [k] at hu; exact hu), hts.1 hu⟩
  · intro Q k kP n hQ rc wa wb hn hrec
    have hvx := rc.vx s hs
    have wc := cR Q k hQ hvx wa
    have wq := qR Q k hQ hvx wb
    have wp : ∀ l, Wt Q (34 * k + 169) (p l) := by
      intro l
      fin_cases l
      · exact wc 0
      · exact wc 1
      · exact wb.mono hQ (by omega)
    have z0 := (Wt.zero hQ).mono hQ (by omega : 1 ≤ 109 * k + 510)
    have wba := (wb.sub wa).inv
    have famN : ∃ cf : Fin 4 → ℝ, (∀ l, Wt Q (109 * k + 510) (cf l)) ∧
        ∀ x : Sp 3, (b - x 2) / (b - a) = affFn cf x := by
      refine ⟨![0, 0, -(b - a)⁻¹, b * (b - a)⁻¹], fun l => ?_, fun x => ?_⟩
      · fin_cases l
        exacts [z0, z0, wba.neg.mono hQ (by omega), (wb.mul wba).mono hQ (by omega)]
      · change _ = 0 * x 0 + 0 * x 1 + -(b - a)⁻¹ * x 2 + b * (b - a)⁻¹
        ring
    have fam1 : ∀ i, ∃ cf : Fin 4 → ℝ, (∀ l, Wt Q (109 * k + 510) (cf l)) ∧
        ∀ x ∈ src a b s, fam T (lev a) a b c s i x = affFn cf x := by
      rintro (_ | v)
      · obtain ⟨cf, h1, h2⟩ := famN
        exact ⟨cf, h1, fun x _ => h2 x⟩
      · obtain ⟨cv, hcv, ecv⟩ := rc.co s hs v.1 v.2
        have wγ := (Wt.affFn hcv wc).inv
        refine ⟨![-cv 0 * (affFn cv c)⁻¹, -cv 1 * (affFn cv c)⁻¹, 0,
          1 - (cv 2 * a + cv 3) * (affFn cv c)⁻¹], fun l => ?_, fun x hx => ?_⟩
        · fin_cases l
          exacts [((hcv 0).neg.mul wγ).mono hQ (by omega),
            ((hcv 1).neg.mul wγ).mono hQ (by omega), z0,
            ((Wt.one hQ).sub ((((hcv 2).mul wa).add (hcv 3)).mul wγ)).mono hQ (by omega)]
        · change 1 - coord T (lev a x) v / coord T c v = _
          rw [ecv _ hx.1, ecv c hc]
          change 1 - (cv 0 * x 0 + cv 1 * x 1 + cv 2 * a + cv 3) / affFn cv c =
            -cv 0 * (affFn cv c)⁻¹ * x 0 + -cv 1 * (affFn cv c)⁻¹ * x 1 + 0 * x 2 +
              (1 - (cv 2 * a + cv 3) * (affFn cv c)⁻¹)
          ring
    have fam2 : ∀ i, ∃ cf : Fin 4 → ℝ, (∀ l, Wt Q (109 * k + 510) (cf l)) ∧
        ∀ x ∈ tgt a b s, fam T id a b q s i x = affFn cf x := by
      rintro (_ | v)
      · obtain ⟨cf, h1, h2⟩ := famN
        exact ⟨cf, h1, fun x _ => h2 x⟩
      · obtain ⟨cv, hcv, ecv⟩ := rc.co s hs v.1 v.2
        have wγ := (Wt.affFn hcv wq).inv
        refine ⟨![-cv 0 * (affFn cv q)⁻¹, -cv 1 * (affFn cv q)⁻¹, -cv 2 * (affFn cv q)⁻¹,
          1 - cv 3 * (affFn cv q)⁻¹], fun l => ?_, fun x hx => ?_⟩
        · fin_cases l
          exacts [((hcv 0).neg.mul wγ).mono hQ (by omega),
            ((hcv 1).neg.mul wγ).mono hQ (by omega), ((hcv 2).neg.mul wγ).mono hQ (by omega),
            ((Wt.one hQ).sub ((hcv 3).mul wγ)).mono hQ (by omega)]
        · change 1 - coord T (id x) v / coord T q v = _
          rw [ecv _ hx.1, ecv q hq]
          change 1 - (cv 0 * x 0 + cv 1 * x 1 + cv 2 * x 2 + cv 3) / affFn cv q =
            -cv 0 * (affFn cv q)⁻¹ * x 0 + -cv 1 * (affFn cv q)⁻¹ * x 1 +
              -cv 2 * (affFn cv q)⁻¹ * x 2 + (1 - cv 3 * (affFn cv q)⁻¹)
          ring
    have c5 : (Fintype.card (Option {v // v ∈ s}) : ℝ) ≤ 5 := by
      rw [Fintype.card_option, Fintype.card_coe]
      have := card_le_four hs
      exact_mod_cast Nat.succ_le_succ this
    have n0 : (0 : ℝ) ≤ n := by linarith
    have bot : ∀ x : Sp 3, x ∈ convexHull ℝ (s : Set (Sp 3)) → x 2 = a →
        x ∈ shellOf (src a b s) (fam T (lev a) a b c s) := fun x hx h2 =>
      face_sub_shell none ((face_none hab).symm.subset
        ⟨by rw [Regular.lev_self h2]; exact hx, h2⟩)
    have hgP : ∀ i, IsRatPW Q (kP + 1) n P (faceOf (src a b s) (fam T (lev a) a b c s) i) := by
      rintro (_ | v)
      · rw [face_none hab]
        exact ((isRatPW_id hQ _).congr fun x hx => hPa x hx.2).mono hQ (by omega) hn subset_rfl
      · rw [F1 v]
        exact (hrec _ (ef v) (es v)).1.mono hQ (by omega) le_rfl subset_rfl
    have r1 := B1.ratPW ne (fun y hy t t0 t1 => B1.ext_apply (q := q) P hy t0 t1) hQ fam1 wp wq
      hgP
    refine ⟨r1.mono hQ (by omega) (mul_le_mul_of_nonneg_right c5 n0) subset_rfl, fun E hE => ?_⟩
    have EG : ∀ x' ∈ shellOf (src a b s) (fam T (lev a) a b c s), E (P x') = x' :=
      fun x' hx' => by
        have := hE hx'.1
        rwa [B1.ext_shell (q := q) P hx'] at this
    have surj : ∀ y' ∈ shellOf (tgt a b s) (fam T id a b q s),
        ∃ x' ∈ shellOf (src a b s) (fam T (lev a) a b c s), P x' = y' := by
      rintro y' ⟨hy', i, hi⟩
      obtain ⟨x', hx', e⟩ := (hg i).image.symm.subset (⟨hy', hi⟩ : y' ∈ faceOf _ _ i)
      exact ⟨x', face_sub_shell i hx', e⟩
    have hFE : ∀ y' ∈ shellOf (tgt a b s) (fam T id a b q s), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        E (q + t • (y' - q)) = p + t • (E y' - p) := by
      intro y' hy' t t0 t1
      obtain ⟨x', hx', rfl⟩ := surj y' hy'
      rw [← B1.ext_apply (q := q) P hx' t0 t1, hE (B1.ray_mem hx'.1 t0 t1), EG x' hx']
    have ne2 : (shellOf (tgt a b s) (fam T id a b q s)).Nonempty := by
      obtain ⟨y, hy, i, hi⟩ := ne
      exact ⟨P y, face_sub_shell i ((hg i).mapsTo ⟨hy, hi⟩)⟩
    have hgE : ∀ i, IsRatPW Q (kP + 1) n E (faceOf (tgt a b s) (fam T id a b q s) i) := by
      rintro (_ | v)
      · rw [face_none hab]
        refine ((isRatPW_id hQ _).congr fun x hx => ?_).mono hQ (by omega) hn subset_rfl
        have := EG x (bot x hx.1 hx.2)
        rwa [hPa x hx.2] at this
      · rw [F2 v]
        refine ((hrec _ (ef v) (es v)).2 E fun x hx => ?_).mono hQ (by omega) le_rfl subset_rfl
        exact EG x (face_sub_shell (some v) ((F1 v).symm.subset hx))
    have r2 := B2.ratPW ne2 hFE hQ fam2 wq wp hgE
    exact r2.mono hQ (by omega) (mul_le_mul_of_nonneg_right c5 n0) subset_rfl

/-- The weight of the coefficients of the map of a slab, on the cells with at most `n` vertices. -/
def slabW (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 5 * slabW k n + 250 * k + 1200

theorem slabW_succ (k n : ℕ) : slabW k (n + 1) = 5 * slabW k n + 250 * k + 1200 := rfl

/-- The map on the cells with at most `n` vertices. If the data are rational, the map and its
inverse have controlled rational coefficients. -/
theorem Regular.exists_map (h : Regular T R₀ δ a b) (n : ℕ) : ∃ P : Sp 3 → Sp 3,
    (∀ x : Sp 3, x 2 = a → P x = x) ∧ ∀ s ∈ T.faces, s.card ≤ n →
      IsDist ((80 * R₀ ^ 3 / δ) ^ n) P (src a b s) (tgt a b s) ∧
      (∀ x ∈ src a b s, P x 2 = x 2) ∧
      ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → RatCx Q k T → Wt Q k a → Wt Q k b →
        IsRatPW Q (slabW k n) (5 ^ n) P (src a b s) ∧
        ∀ E : Sp 3 → Sp 3, LeftInvOn E P (src a b s) →
          IsRatPW Q (slabW k n) (5 ^ n) E (tgt a b s) := by
  classical
  have hK : 1 ≤ 80 * R₀ ^ 3 / δ := by
    rw [le_div_iff₀ h.pos, one_mul]
    nlinarith [h.le_one, one_le_pow₀ h.one_le (n := 3)]
  induction n with
  | zero =>
    exact ⟨id, fun _ _ => rfl, fun s hs hs' => absurd hs'
      (not_le.2 (T.nonempty_of_mem_faces hs).card_pos)⟩
  | succ n ih =>
    obtain ⟨P, hPa, hP⟩ := ih
    have small : ∀ {s t : Finset (Sp 3)}, s.card = n + 1 → t ⊂ s → t.card ≤ n := fun hs ht => by
      have := Finset.card_lt_card ht
      omega
    have stepG : ∀ s, s ∈ T.faces ∧ s.card = n + 1 → ∃ G : Sp 3 → Sp 3,
        IsDist (80 * R₀ ^ 3 / δ * (80 * R₀ ^ 3 / δ) ^ n) G (src a b s) (tgt a b s) ∧
        (∀ x ∈ src a b s, G x 2 = x 2) ∧
        (∀ x ∈ src a b s, (x 2 = a ∨ ∃ t ∈ T.faces, t ⊂ s ∧ x ∈ src a b t) → G x = P x) ∧
        ∀ (Q : ℝ) (k kP : ℕ) (m : ℝ), 1 ≤ Q → RatCx Q k T → Wt Q k a → Wt Q k b → 1 ≤ m →
          (∀ t ∈ T.faces, t ⊂ s → IsRatPW Q kP m P (src a b t) ∧
            ∀ E : Sp 3 → Sp 3, LeftInvOn E P (src a b t) → IsRatPW Q kP m E (tgt a b t)) →
          IsRatPW Q (5 * kP + 250 * k + 1200) (5 * m) G (src a b s) ∧
          ∀ E : Sp 3 → Sp 3, LeftInvOn E G (src a b s) →
            IsRatPW Q (5 * kP + 250 * k + 1200) (5 * m) E (tgt a b s) :=
      fun s hs => h.step hs.1 (one_le_pow₀ hK) hPa
        (fun t ht hts => (hP t ht (small hs.2 hts)).2.1)
        fun t ht hts => (hP t ht (small hs.2 hts)).1
    choose! G hG1 hG2 hG3 hG4 using stepG
    -- two cells meet along a cell
    have meet : ∀ {s t : Finset (Sp 3)} {x : Sp 3}, s ∈ T.faces → t ∈ T.faces → x ∈ src a b s →
        x ∈ src a b t → s ∩ t ∈ T.faces ∧ x ∈ src a b (s ∩ t) := by
      intro s t x hs ht hx hx'
      have h3 : lev a x ∈ convexHull ℝ ((s ∩ t : Finset (Sp 3)) : Set (Sp 3)) := by
        rw [Finset.coe_inter]
        exact T.inter_subset_convexHull hs ht ⟨hx.1, hx'.1⟩
      exact ⟨T.down_closed hs Finset.inter_subset_left
        (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, h3⟩)), h3, hx.2⟩
    let P' : Sp 3 → Sp 3 := fun x =>
      if ∃ s ∈ T.faces, s.card ≤ n ∧ x ∈ src a b s then P x
      else if h : ∃ s, (s ∈ T.faces ∧ s.card = n + 1) ∧ x ∈ src a b s then G h.choose x else x
    have old : ∀ s ∈ T.faces, s.card ≤ n → EqOn P P' (src a b s) := fun s hs hn x hx =>
      (if_pos ⟨s, hs, hn, hx⟩).symm
    have new : ∀ s ∈ T.faces, s.card = n + 1 → EqOn (G s) P' (src a b s) := by
      intro s hs hn x hx
      change G s x = if _ then _ else _
      split_ifs with h1 h2
      · obtain ⟨t, ht, htn, hxt⟩ := h1
        obtain ⟨h3, h4⟩ := meet hs ht hx hxt
        refine hG3 s ⟨hs, hn⟩ x hx (Or.inr ⟨_, h3, ?_, h4⟩)
        refine lt_of_le_of_ne Finset.inter_subset_left fun k => ?_
        have := Finset.card_le_card (Finset.inter_eq_left.1 k)
        omega
      · obtain ⟨⟨h3, h4⟩, h5⟩ := h2.choose_spec
        by_cases k : h2.choose = s
        · rw [k]
        · obtain ⟨h6, h7⟩ := meet hs h3 hx h5
          refine absurd ⟨_, h6, small hn (lt_of_le_of_ne Finset.inter_subset_left fun k' => ?_),
            h7⟩ h1
          exact k (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 k') (by omega)).symm
      · exact absurd ⟨s, ⟨hs, hn⟩, hx⟩ h2
    refine ⟨P', fun x hx => ?_, fun s hs hn => ?_⟩
    · change (if _ then _ else _) = x
      split_ifs with h1 h2
      · exact hPa x hx
      · exact (hG3 _ h2.choose_spec.1 x h2.choose_spec.2 (Or.inl hx)).trans (hPa x hx)
      · rfl
    · rcases Nat.le_succ_iff.1 hn with hn | hn
      · refine ⟨((hP s hs hn).1.congr (old s hs hn)).mono (pow_le_pow_right₀ hK n.le_succ),
          fun x hx => by rw [← old s hs hn hx]; exact (hP s hs hn).2.1 x hx,
          fun Q k hQ rc wa wb => ?_⟩
        obtain ⟨r1, r2⟩ := (hP s hs hn).2.2 Q k hQ rc wa wb
        have hw : slabW k n ≤ slabW k (n + 1) := by rw [slabW_succ]; omega
        have h5 : (5 : ℝ) ^ n ≤ 5 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) n.le_succ
        exact ⟨(r1.congr fun x hx => (old s hs hn hx).symm).mono hQ hw h5 subset_rfl,
          fun E hE => (r2 E fun x hx => by rw [old s hs hn hx]; exact hE hx).mono hQ hw h5
            subset_rfl⟩
      · refine ⟨?_, fun x hx => by rw [← new s hs hn hx]; exact hG2 s ⟨hs, hn⟩ x hx,
          fun Q k hQ rc wa wb => ?_⟩
        · rw [pow_succ']
          exact (hG1 s ⟨hs, hn⟩).congr (new s hs hn)
        · obtain ⟨r1, r2⟩ := hG4 s ⟨hs, hn⟩ Q k (slabW k n) (5 ^ n) hQ rc wa wb
            (one_le_pow₀ (by norm_num)) fun t ht hts => (hP t ht (small hn hts)).2.2 Q k hQ rc wa wb
          have hw : 5 * slabW k n + 250 * k + 1200 ≤ slabW k (n + 1) := (slabW_succ k n).ge
          have h5 : (5 : ℝ) * 5 ^ n ≤ 5 ^ (n + 1) := (pow_succ' 5 n).ge
          exact ⟨(r1.congr fun x hx => (new s hs hn hx).symm).mono hQ hw h5 subset_rfl,
            fun E hE => (r2 E fun x hx => by rw [new s hs hn hx]; exact hE hx).mono hQ hw h5
              subset_rfl⟩

/-- **Lemma 4.1 of [Alex], for a simplicial complex.** -/
theorem slab_lemma (h : Regular T R₀ δ a b) (hT : T.faces.Finite) {N : ℝ} (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) : ∃ P : Sp 3 → Sp 3,
      IsDist (N * (80 * R₀ ^ 3 / δ) ^ 4) P {x | lev a x ∈ T.space ∧ a ≤ x 2 ∧ x 2 ≤ b}
        {x | x ∈ T.space ∧ a ≤ x 2 ∧ x 2 ≤ b} ∧
      (∀ x : Sp 3, lev a x ∈ T.space → a ≤ x 2 → x 2 ≤ b → P x 2 = x 2) ∧
      (∀ x : Sp 3, x 2 = a → P x = x) ∧
      (∀ s ∈ T.faces, P '' src a b s = tgt a b s) ∧
      ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → RatCx Q k T → Wt Q k a → Wt Q k b →
        IsRatPW Q (slabW k 4) (N * 625) P {x | lev a x ∈ T.space ∧ a ≤ x 2 ∧ x 2 ≤ b} ∧
        ∀ E : Sp 3 → Sp 3, LeftInvOn E P {x | lev a x ∈ T.space ∧ a ≤ x 2 ∧ x 2 ≤ b} →
          IsRatPW Q (slabW k 4) (N * 625) E {x | x ∈ T.space ∧ a ≤ x 2 ∧ x 2 ≤ b} := by
  classical
  obtain ⟨P, hPa, hP⟩ := h.exists_map 4
  have hP : ∀ s ∈ T.faces, _ := fun s hs => hP s hs (card_le_four hs)
  set K := (80 * R₀ ^ 3 / δ) ^ 4 with hKd
  have hK : 1 ≤ K := by
    refine one_le_pow₀ ?_
    rw [le_div_iff₀ h.pos, one_mul]
    nlinarith [h.le_one, one_le_pow₀ h.one_le (n := 3)]
  have := hT.fintype
  have memS : ∀ x, x ∈ T.space ↔ ∃ s ∈ T.faces, x ∈ convexHull ℝ (s : Set (Sp 3)) := fun x =>
    SimplicialComplex.mem_space_iff
  choose κ inst Q hn hQ hp using fun s : T.faces => (hP s.1 s.2).1.pieces
  refine ⟨P, ⟨by nlinarith, ?_, ?_, (s : T.faces) × κ s, inferInstance, fun c => Q c.1 c.2, ?_,
    ?_, fun c => (hp c.1 c.2).mono (le_mul_of_one_le_left (by linarith) hN1)⟩, ?_, hPa,
    fun s hs => (hP s hs).1.image, fun Q₀ k hQ₀ rc wa wb => ?_⟩
  · rintro x ⟨hx, h2⟩ y ⟨hy, h2'⟩ e
    obtain ⟨s, hs, hxs⟩ := (memS _).1 hx
    obtain ⟨t, ht, hyt⟩ := (memS _).1 hy
    exact inj_cells (fun _ => True) (fun _ _ _ _ => trivial) (fun t ht _ => (hP t ht).1) hs ht
      trivial trivial ⟨hxs, h2⟩ ⟨hyt, h2'⟩ e
  · ext y
    constructor
    · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
      obtain ⟨s, hs, hxs⟩ := (memS _).1 hx
      have := (hP s hs).1.mapsTo ⟨hxs, h2⟩
      exact ⟨(memS _).2 ⟨s, hs, this.1⟩, this.2⟩
    · rintro ⟨hy, h2⟩
      obtain ⟨s, hs, hys⟩ := (memS _).1 hy
      obtain ⟨x, hx, e⟩ := (hP s hs).1.image.symm.subset (⟨hys, h2⟩ : y ∈ tgt a b s)
      exact ⟨x, ⟨(memS _).2 ⟨s, hs, hx.1⟩, hx.2⟩, e⟩
  · rw [Fintype.card_sigma]
    push_cast
    calc ∑ s : T.faces, (Fintype.card (κ s) : ℝ) ≤ ∑ _s : T.faces, K :=
          Finset.sum_le_sum fun s _ => hn s
      _ = T.faces.ncard * K := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ncard_eq_toFinset_card',
            toFinset_card]
      _ ≤ N * K := by gcongr
  · ext x
    constructor
    · intro hx
      obtain ⟨⟨s, k⟩, hx⟩ := mem_iUnion.1 hx
      have := (hQ s).subset (mem_iUnion.2 ⟨k, hx⟩)
      exact ⟨(memS _).2 ⟨s.1, s.2, this.1⟩, this.2⟩
    · rintro ⟨hx, h2⟩
      obtain ⟨s, hs, hxs⟩ := (memS _).1 hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((hQ ⟨s, hs⟩).symm.subset ⟨hxs, h2⟩)
      exact mem_iUnion.2 ⟨⟨⟨s, hs⟩, k⟩, hk⟩
  · intro x hx h1 h2
    obtain ⟨s, hs, hxs⟩ := (memS _).1 hx
    exact (hP s hs).2.1 x ⟨hxs, h1, h2⟩
  · have key := fun s : T.faces => (hP s.1 s.2).2.2 Q₀ k hQ₀ rc wa wb
    have cN : (Fintype.card T.faces : ℝ) * 5 ^ 4 ≤ N * 625 := by
      have : (Fintype.card T.faces : ℝ) ≤ N := by
        rw [← toFinset_card, ← ncard_eq_toFinset_card']; exact hN
      nlinarith
    refine ⟨(IsRatPW.iUnion (fun s : T.faces => (key s).1) fun s => isCompact_src.isClosed).mono
      hQ₀ le_rfl cN fun x hx => ?_, fun E hE =>
      (IsRatPW.iUnion (fun s : T.faces => (key s).2 E fun x hx => hE
        ⟨(memS _).2 ⟨s.1, s.2, hx.1⟩, hx.2⟩) fun s => isCompact_tgt.isClosed).mono
      hQ₀ le_rfl cN fun x hx => ?_⟩
    · obtain ⟨s, hs, hxs⟩ := (memS _).1 hx.1
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs, hx.2⟩
    · obtain ⟨s, hs, hxs⟩ := (memS _).1 hx.1
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hxs, hx.2⟩

/-- The map of `slab_lemma` sends the vertical set over the section of a subcomplex onto the part of
this subcomplex in the slab. -/
theorem image_subcomplex {P : Sp 3 → Sp 3} (hP : ∀ s ∈ T.faces, P '' src a b s = tgt a b s)
    {K : SimplicialComplex ℝ (Sp 3)} (hK : K.faces ⊆ T.faces) :
    P '' {x | lev a x ∈ K.space ∧ a ≤ x 2 ∧ x 2 ≤ b} = {x | x ∈ K.space ∧ a ≤ x 2 ∧ x 2 ≤ b} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    have : P x ∈ tgt a b s := hP s (hK hs) ▸ mem_image_of_mem P ⟨hxs, h2⟩
    exact ⟨SimplicialComplex.mem_space_iff.2 ⟨s, hs, this.1⟩, this.2⟩
  · rintro ⟨hy, h2⟩
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨x, hx, e⟩ := (hP s (hK hs)).symm.subset (⟨hys, h2⟩ : y ∈ tgt a b s)
    exact ⟨x, ⟨SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx.1⟩, hx.2⟩, e⟩

end DetCofPos.Alexander
