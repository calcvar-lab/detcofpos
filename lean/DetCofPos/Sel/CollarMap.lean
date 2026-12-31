import DetCofPos.Sel.OuterCol

/-!
# A bi-Lipschitz collar in a triangulated convex body

Let `K` be a finite complex whose space is convex, `V` a finite set that contains its vertices,
and `A` a set of vertices. Let `m_A (x)` and `m_B (x)` be the largest barycentric coordinates of `x`
with respect to the vertices in `A` and outside `A`. The map `colJ` multiplies the coordinates of
the vertices of `A` by `3 - t`, the others by `3 + t`, and divides by the sum.

* `colJ_lip`: it is Lipschitz in `(x, t)`.
* `colJ_inv`: `colJ (colJ (x, t), -t) = x`.
* `colJ_biLip`: it is bi-Lipschitz on `{m_A = m_B} × [-1, 1]`, with a constant polynomial in the
  metric constant of `K`.

It is not piecewise linear. This is a part of step (B6) of the proof without the theorem of Bing.
-/

open Set Geometry
open scoped NNReal

namespace DetCofPos

open Classical in
/-- The factor of a vertex. -/
noncomputable def cfac (A : Set (Sp 3)) (t : ℝ) (v : Sp 3) : ℝ := if v ∈ A then 3 - t else 3 + t

section

variable (K : SimplicialComplex ℝ (Sp 3)) (V : Finset (Sp 3)) (A : Set (Sp 3))

/-- The sum of the new coordinates. -/
noncomputable def cden (x : Sp 3) (t : ℝ) : ℝ := ∑ v ∈ V, coord K x v * cfac A t v

/-- The new coordinates. -/
noncomputable def cnew (x : Sp 3) (t : ℝ) (v : Sp 3) : ℝ :=
  coord K x v * cfac A t v / cden K V A x t

/-- **The collar.** -/
noncomputable def colJ (p : Sp 3 × ℝ) : Sp 3 := ∑ v ∈ V, cnew K V A p.1 p.2 v • v

/-- The largest coordinate with respect to the vertices of `U`. -/
noncomputable def mxc (U : Finset (Sp 3)) (x : Sp 3) : ℝ :=
  (U.sup fun v => (coord K x v).toNNReal : ℝ≥0)

end

variable {K : SimplicialComplex ℝ (Sp 3)} {V : Finset (Sp 3)} {A : Set (Sp 3)} {Λ : ℝ}

theorem cfac_mem {t : ℝ} (ht : |t| ≤ 1) (v : Sp 3) : 2 ≤ cfac A t v ∧ cfac A t v ≤ 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  unfold cfac; split_ifs <;> constructor <;> linarith

theorem cfac_sub (t t' : ℝ) (v : Sp 3) : |cfac A t v - cfac A t' v| = |t - t'| := by
  unfold cfac; split_ifs
  · rw [show 3 - t - (3 - t') = -(t - t') by ring, abs_neg]
  · congr 1; ring

theorem coord_sum_vert (hV : ∀ s ∈ K.faces, s ⊆ V) {s : Finset (Sp 3)} (hs : s ∈ K.faces)
    {x : Sp 3} (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) (g : Sp 3 → ℝ) :
    ∑ v ∈ V, coord K x v * g v = ∑ v ∈ s, coord K x v * g v :=
  (Finset.sum_subset (hV s hs) fun v _ hv => by rw [(coord_weight hs hx).zero v hv, zero_mul]).symm

theorem cden_mem (hV : ∀ s ∈ K.faces, s ⊆ V) {x : Sp 3} (hx : x ∈ K.space) {t : ℝ} (ht : |t| ≤ 1) :
    2 ≤ cden K V A x t ∧ cden K V A x t ≤ 4 := by
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  have w := coord_weight hs hx
  rw [cden, coord_sum_vert hV hs hx]
  constructor
  · calc (2 : ℝ) = ∑ v ∈ s, coord K x v * 2 := by rw [← Finset.sum_mul, w.sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (cfac_mem ht v).1 (w.nonneg v)
  · calc _ ≤ ∑ v ∈ s, coord K x v * 4 := Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (cfac_mem ht v).2 (w.nonneg v)
      _ = 4 := by rw [← Finset.sum_mul, w.sum, one_mul]

/-- The new coordinates are the coordinates of the image. -/
theorem colJ_weight (hV : ∀ s ∈ K.faces, s ⊆ V) {s : Finset (Sp 3)} (hs : s ∈ K.faces)
    {x : Sp 3} (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) {t : ℝ} (ht : |t| ≤ 1) :
    IsWeight s (cnew K V A x t) (colJ K V A (x, t)) := by
  have w := coord_weight hs hx
  have hD := (cden_mem (A := A) hV (K.convexHull_subset_space hs hx) ht).1
  refine ⟨fun v => ?_, fun v hv => ?_, ?_, ?_⟩
  · have := (cfac_mem (A := A) ht v).1
    exact div_nonneg (mul_nonneg (w.nonneg v) (by linarith)) (by linarith)
  · rw [cnew, w.zero v hv, zero_mul, zero_div]
  · simp only [cnew]
    rw [← Finset.sum_div, ← coord_sum_vert hV hs hx]
    exact div_self (by rw [cden] at hD; linarith)
  · rw [colJ]
    exact Finset.sum_subset (hV s hs) fun v _ hv => by
      rw [cnew, w.zero v hv, zero_mul, zero_div, zero_smul]

theorem coord_colJ (hV : ∀ s ∈ K.faces, s ⊆ V) {x : Sp 3} (hx : x ∈ K.space) {t : ℝ}
    (ht : |t| ≤ 1) : coord K (colJ K V A (x, t)) = cnew K V A x t := by
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact coord_eq hs (colJ_weight hV hs hx ht)

theorem colJ_mem (hV : ∀ s ∈ K.faces, s ⊆ V) {s : Finset (Sp 3)} (hs : s ∈ K.faces)
    {x : Sp 3} (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) {t : ℝ} (ht : |t| ≤ 1) :
    colJ K V A (x, t) ∈ convexHull ℝ (s : Set (Sp 3)) :=
  (colJ_weight hV hs hx ht).isBary.mem

theorem colJ_zero (hV : ∀ s ∈ K.faces, s ⊆ V) {x : Sp 3} (hx : x ∈ K.space) :
    colJ K V A (x, 0) = x := by
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  have w := coord_weight hs hx
  have h1 := colJ_weight (A := A) hV hs hx (t := 0) (by simp)
  have e : ∀ v, cfac A 0 v = 3 := fun v => by unfold cfac; split_ifs <;> norm_num
  have e2 : cden K V A x 0 = 3 := by
    rw [cden, coord_sum_vert hV hs hx]; simp only [e]; rw [← Finset.sum_mul, w.sum, one_mul]
  have e3 : cnew K V A x 0 = coord K x := funext fun v => by
    rw [cnew, e, e2, mul_div_cancel_right₀ _ (by norm_num)]
  rw [e3] at h1
  exact h1.bary.symm.trans w.bary

/-- **The inverse of the collar map is given by the same formula.** -/
theorem colJ_inv (hV : ∀ s ∈ K.faces, s ⊆ V) {x : Sp 3} (hx : x ∈ K.space) {t : ℝ} (ht : |t| ≤ 1) :
    colJ K V A (colJ K V A (x, t), -t) = x := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  have w := coord_weight hs hxs
  have ht' : |-t| ≤ 1 := by rwa [abs_neg]
  have h1 := colJ_weight (A := A) hV hs (colJ_mem (A := A) hV hs hxs ht) ht'
  have hD := (cden_mem (A := A) hV hx ht).1
  have t9 : (9 : ℝ) - t ^ 2 ≠ 0 := by
    have := (sq_le_one_iff_abs_le_one t).2 ht; linarith
  have e : ∀ v, cfac A t v * cfac A (-t) v = 9 - t ^ 2 := fun v => by
    unfold cfac; split_ifs <;> ring
  have e1 : ∀ v, cnew K V A x t v * cfac A (-t) v = coord K x v * ((9 - t ^ 2) / cden K V A x t) :=
    fun v => by rw [cnew, ← e v]; ring
  have e2 : cden K V A (colJ K V A (x, t)) (-t) = (9 - t ^ 2) / cden K V A x t := by
    rw [cden, coord_colJ hV hx ht]
    simp only [e1]
    rw [coord_sum_vert hV hs hxs, ← Finset.sum_mul, w.sum, one_mul]
  have e3 : cnew K V A (colJ K V A (x, t)) (-t) = coord K x := funext fun v => by
    rw [cnew, e2, coord_colJ hV hx ht, e1, mul_div_cancel_right₀]
    exact div_ne_zero t9 (by linarith)
  rw [e3] at h1
  exact h1.bary.symm.trans w.bary

/-- The Lipschitz bound for the new coordinates. -/
theorem quot_lip {c d g g' D D' : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hg : 2 ≤ g ∧ g ≤ 4)
    (hg' : 2 ≤ g' ∧ g' ≤ 4) (hD : 2 ≤ D) (hD' : 2 ≤ D') :
    |c * g / D - d * g' / D'| ≤ 2 * |c - d| + d * |g - g'| + |D - D'| := by
  have e : c * g / D - d * g' / D' =
      (c - d) * (g / D) + d * (g - g') / D + (d * g' / (D * D')) * (D' - D) := by
    field_simp; ring
  have hD0 : 0 < D := by linarith
  have hD0' : 0 < D' := by linarith
  have a1 : |(c - d) * (g / D)| ≤ 2 * |c - d| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) hD0.le), mul_comm]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hD0).2 (by linarith)) (abs_nonneg _)
  have a2 : |d * (g - g') / D| ≤ d * |g - g'| := by
    rw [abs_div, abs_mul, abs_of_nonneg hd, abs_of_pos hD0]
    exact div_le_self (by positivity) (by linarith)
  have a3 : |(d * g' / (D * D')) * (D' - D)| ≤ |D - D'| := by
    rw [abs_mul, abs_sub_comm D', abs_of_nonneg (by
      have : 0 ≤ g' := by linarith
      positivity)]
    refine mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).2 ?_)
    nlinarith
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)

/-- **The collar map is Lipschitz.** -/
theorem colJ_lip (hfin : K.faces.Finite) (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ)
    (hU : ∀ s ∈ K.faces, UnitComparable s Λ) (hV : ∀ s ∈ K.faces, s ⊆ V) {x y : Sp 3}
    (hx : x ∈ K.space) (hy : y ∈ K.space) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    eN (colJ K V A (x, t) - colJ K V A (y, t')) ≤ 200 * Λ ^ 2 * (eN (x - y) + |t - t'|) := by
  have hL : 0 ≤ 200 * Λ ^ 2 := by positivity
  -- in one simplex, for two times
  have one : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set (Sp 3)),
      ∀ y ∈ convexHull ℝ (s : Set (Sp 3)), ∀ t t' : ℝ, |t| ≤ 1 → |t'| ≤ 1 →
      eN (colJ K V A (x, t) - colJ K V A (y, t')) ≤ 200 * Λ ^ 2 * (eN (x - y) + |t - t'|) := by
    intro s hs x hx y hy t t' ht ht'
    have hxK := K.convexHull_subset_space hs hx
    have hyK := K.convexHull_subset_space hs hy
    have wx := coord_weight hs hx
    have wy := coord_weight hs hy
    have h4 : (s.card : ℝ) ≤ 4 := by exact_mod_cast card_le_four hs
    have hE := eN_nonneg (x - y)
    have hT := abs_nonneg (t - t')
    have cl : ∀ v, |coord K x v - coord K y v| ≤ 2 * Λ * eN (x - y) :=
      fun v => coord_lip hfin hconv hΛ hU hxK hyK v
    -- the denominators
    have hD : |cden K V A x t - cden K V A y t'| ≤ 32 * Λ * eN (x - y) + |t - t'| := by
      rw [cden, cden, coord_sum_vert hV hs hx, coord_sum_vert hV hs hy, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ v ∈ s, |coord K x v * cfac A t v - coord K y v * cfac A t' v| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ s, (8 * Λ * eN (x - y) + coord K y v * |t - t'|) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have e : coord K x v * cfac A t v - coord K y v * cfac A t' v =
              (coord K x v - coord K y v) * cfac A t v +
                coord K y v * (cfac A t v - cfac A t' v) := by ring
            obtain ⟨g1, g2⟩ := cfac_mem (A := A) ht v
            rw [e]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ cfac A t v)]
              calc _ ≤ 2 * Λ * eN (x - y) * 4 :=
                    mul_le_mul (cl v) g2 (by linarith) (by positivity)
                _ = _ := by ring
            · rw [abs_mul, abs_of_nonneg (wy.nonneg v), cfac_sub]
        _ = s.card * (8 * Λ * eN (x - y)) + |t - t'| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul (f := coord K y), wy.sum, one_mul,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (8 * Λ * eN (x - y)) + |t - t'| := by gcongr
        _ = _ := by ring
    have b1 := colJ_weight (A := A) hV hs hx ht
    have b2 := colJ_weight (A := A) hV hs hy ht'
    have h1 := (hU s hs _ _ _ _ b1.isBary b2.isBary).2
    have h2 : simplexDist s (cnew K V A x t) (cnew K V A y t') ≤
        144 * Λ * eN (x - y) + 5 * |t - t'| := by
      refine (simplexDist_le_sum _ _ _).trans ?_
      calc _ ≤ ∑ v ∈ s, (36 * Λ * eN (x - y) + |t - t'| + coord K y v * |t - t'|) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have q := quot_lip (c := coord K x v) (d := coord K y v) (wy.nonneg v)
              (by rw [← wy.sum]; exact Finset.single_le_sum (fun v _ => wy.nonneg v) hv)
              (cfac_mem (A := A) ht v) (cfac_mem (A := A) ht' v)
              (cden_mem (A := A) hV hxK ht).1 (cden_mem (A := A) hV hyK ht').1
            rw [cfac_sub] at q
            have := cl v
            simp only [cnew]
            linarith
        _ = s.card * (36 * Λ * eN (x - y) + |t - t'|) + |t - t'| := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul (f := coord K y), wy.sum, one_mul,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (36 * Λ * eN (x - y) + |t - t'|) + |t - t'| := by gcongr
        _ = _ := by ring
    calc _ ≤ _ := h1
      _ ≤ Λ * (144 * Λ * eN (x - y) + 5 * |t - t'|) := by gcongr
      _ = 144 * Λ ^ 2 * eN (x - y) + 5 * Λ * |t - t'| := by ring
      _ ≤ 144 * Λ ^ 2 * eN (x - y) + 5 * Λ ^ 2 * |t - t'| := by
          gcongr; exact le_self_pow₀ hΛ (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg Λ) hE, mul_nonneg (sq_nonneg Λ) hT]
  -- the space variable
  have sp : eN (colJ K V A (x, t) - colJ K V A (y, t)) ≤ 200 * Λ ^ 2 * eN (x - y) := by
    have h := lip_of_cover (X := EuclideanSpace ℝ (Fin 3)) hfin
      (C := fun s => convexHull ℝ (s : Set (Sp 3)))
      (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed) hconv (subset_refl K.space)
      (F := fun x => toE (colJ K V A (x, t))) hL (fun s hs x hx y hy => by
        have h1 := one s hs x hx.1 y hy.1 t t ht ht
        rw [sub_self, abs_zero, add_zero] at h1
        rw [dist_eq_norm]; exact h1) hx hy
    rw [dist_eq_norm] at h
    exact h
  obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
  have tm := one s hs y hys y hys t t' ht ht'
  rw [sub_self, eN_zero, zero_add] at tm
  calc _ ≤ _ := eN_sub_le _ (colJ K V A (y, t)) _
    _ ≤ 200 * Λ ^ 2 * eN (x - y) + 200 * Λ ^ 2 * |t - t'| := add_le_add sp tm
    _ = _ := by ring

/-! ### The largest coordinates -/

theorem coord_le_mxc {U : Finset (Sp 3)} {v : Sp 3} (hv : v ∈ U) (x : Sp 3) :
    coord K x v ≤ mxc K U x := by
  have h : (coord K x v).toNNReal ≤ U.sup fun v => (coord K x v).toNNReal :=
    Finset.le_sup (f := fun v => (coord K x v).toNNReal) hv
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 h)

theorem mxc_nonneg (K : SimplicialComplex ℝ (Sp 3)) (U : Finset (Sp 3)) (x : Sp 3) :
    0 ≤ mxc K U x := NNReal.coe_nonneg _

theorem mxc_le {U : Finset (Sp 3)} {x : Sp 3} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v ∈ U, coord K x v ≤ r) : mxc K U x ≤ r := by
  have : (U.sup fun v => (coord K x v).toNNReal) ≤ ⟨r, hr⟩ := Finset.sup_le fun v hv =>
    Real.toNNReal_le_iff_le_coe.2 (h v hv)
  exact NNReal.coe_le_coe.2 this

theorem exists_mxc {U : Finset (Sp 3)} {x : Sp 3} (h : 0 < mxc K U x) :
    ∃ v ∈ U, coord K x v = mxc K U x := by
  by_contra! hne
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp [mxc] at h
  obtain ⟨v, hv, hmax⟩ := U.exists_max_image (coord K x) hU
  exact hne v hv (le_antisymm (coord_le_mxc hv x) (mxc_le (coord_nonneg K x v) hmax))

theorem mxc_lip (hfin : K.faces.Finite) (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ)
    (hU : ∀ s ∈ K.faces, UnitComparable s Λ) (U : Finset (Sp 3)) {x y : Sp 3}
    (hx : x ∈ K.space) (hy : y ∈ K.space) :
    |mxc K U x - mxc K U y| ≤ 2 * Λ * eN (x - y) := by
  have key : ∀ {x y : Sp 3}, x ∈ K.space → y ∈ K.space →
      mxc K U x ≤ mxc K U y + 2 * Λ * eN (x - y) := fun {x y} hx hy => by
    have := eN_nonneg (x - y)
    refine mxc_le (add_nonneg (mxc_nonneg K U y) (by positivity)) fun v hv => ?_
    have h1 := (abs_le.1 (coord_lip hfin hconv hΛ hU hx hy v)).2
    have h2 := coord_le_mxc (K := K) hv y
    linarith
  have h1 := key hx hy
  have h2 := key hy hx
  rw [eN_sub_comm] at h2
  rw [abs_le]; constructor <;> linarith

theorem mxc_smul {U : Finset (Sp 3)} {x y : Sp 3} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ v ∈ U, coord K y v = coord K x v * k) : mxc K U y = mxc K U x * k := by
  refine le_antisymm (mxc_le (mul_nonneg (mxc_nonneg K U x) hk) fun v hv => ?_) ?_
  · rw [h v hv]; exact mul_le_mul_of_nonneg_right (coord_le_mxc hv x) hk
  · rcases (mxc_nonneg K U x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact mxc_nonneg K U y
    · obtain ⟨v, hv, e⟩ := exists_mxc h0
      rw [← e, ← h v hv]; exact coord_le_mxc hv y

section Sides

open Classical in
/-- The largest coordinate with respect to the vertices in `A`. -/
noncomputable def mxA (K : SimplicialComplex ℝ (Sp 3)) (V : Finset (Sp 3)) (A : Set (Sp 3))
    (x : Sp 3) : ℝ := mxc K (V.filter (· ∈ A)) x

open Classical in
/-- The largest coordinate with respect to the vertices outside `A`. -/
noncomputable def mxB (K : SimplicialComplex ℝ (Sp 3)) (V : Finset (Sp 3)) (A : Set (Sp 3))
    (x : Sp 3) : ℝ := mxc K (V.filter (· ∉ A)) x

/-- One of the coordinates is at least `1/4`. -/
theorem quarter_le (hV : ∀ s ∈ K.faces, s ⊆ V) {x : Sp 3} (hx : x ∈ K.space) :
    1 / 4 ≤ mxA K V A x + mxB K V A x := by
  classical
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  have w := coord_weight hs hx
  have h4 : (s.card : ℝ) ≤ 4 := by exact_mod_cast card_le_four hs
  obtain ⟨v, hv, h⟩ : ∃ v ∈ s, 1 / 4 ≤ coord K x v := by
    by_contra! h
    have h1 : ∑ v ∈ s, coord K x v < ∑ _v ∈ s, (1 / 4 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (K.nonempty_of_mem_faces hs) h
    rw [w.sum, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have a0 : 0 ≤ mxA K V A x := mxc_nonneg _ _ _
  have b0 : 0 ≤ mxB K V A x := mxc_nonneg _ _ _
  by_cases hA : v ∈ A
  · have : coord K x v ≤ mxA K V A x := coord_le_mxc (Finset.mem_filter.2 ⟨hV s hs hv, hA⟩) x
    linarith
  · have : coord K x v ≤ mxB K V A x := coord_le_mxc (Finset.mem_filter.2 ⟨hV s hs hv, hA⟩) x
    linarith

theorem mxA_colJ (hV : ∀ s ∈ K.faces, s ⊆ V) {x : Sp 3} (hx : x ∈ K.space) {t : ℝ}
    (ht : |t| ≤ 1) : mxA K V A (colJ K V A (x, t)) = mxA K V A x * ((3 - t) / cden K V A x t) := by
  classical
  have hD := (cden_mem (A := A) hV hx ht).1
  refine mxc_smul (div_nonneg (by linarith [(abs_le.1 ht).2]) (by linarith)) fun v hv => ?_
  rw [coord_colJ hV hx ht, cnew, cfac, if_pos (Finset.mem_filter.1 hv).2, mul_div_assoc]

theorem mxB_colJ (hV : ∀ s ∈ K.faces, s ⊆ V) {x : Sp 3} (hx : x ∈ K.space) {t : ℝ}
    (ht : |t| ≤ 1) : mxB K V A (colJ K V A (x, t)) = mxB K V A x * ((3 + t) / cden K V A x t) := by
  classical
  have hD := (cden_mem (A := A) hV hx ht).1
  refine mxc_smul (div_nonneg (by linarith [(abs_le.1 ht).1]) (by linarith)) fun v hv => ?_
  rw [coord_colJ hV hx ht, cnew, cfac, if_neg (Finset.mem_filter.1 hv).2, mul_div_assoc]

/-- The time of a point of the collar. -/
noncomputable def colT (K : SimplicialComplex ℝ (Sp 3)) (V : Finset (Sp 3)) (A : Set (Sp 3))
    (y : Sp 3) : ℝ := 3 * (mxB K V A y - mxA K V A y) / (mxA K V A y + mxB K V A y)

theorem colT_colJ (hV : ∀ s ∈ K.faces, s ⊆ V) {x : Sp 3} (hx : x ∈ K.space)
    (hS : mxA K V A x = mxB K V A x) {t : ℝ} (ht : |t| ≤ 1) :
    colT K V A (colJ K V A (x, t)) = t := by
  have hD := (cden_mem (A := A) hV hx ht).1
  have h4 := quarter_le (A := A) hV hx
  rw [colT, mxA_colJ hV hx ht, mxB_colJ hV hx ht, hS]
  rw [hS] at h4
  have hm : mxB K V A x ≠ 0 := by intro h; rw [h] at h4; norm_num at h4
  have hD0 : cden K V A x t ≠ 0 := by linarith
  field_simp
  ring

theorem colT_lip (hfin : K.faces.Finite) (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ)
    (hU : ∀ s ∈ K.faces, UnitComparable s Λ) (hV : ∀ s ∈ K.faces, s ⊆ V) {x y : Sp 3}
    (hx : x ∈ K.space) (hy : y ∈ K.space) :
    |colT K V A x - colT K V A y| ≤ 96 * Λ * eN (x - y) := by
  classical
  have a := abs_le.1 (mxc_lip hfin hconv hΛ hU (V.filter (· ∈ A)) hx hy)
  have b := abs_le.1 (mxc_lip hfin hconv hΛ hU (V.filter (· ∉ A)) hx hy)
  have qx := quarter_le (A := A) hV hx
  have qy := quarter_le (A := A) hV hy
  have a0 : 0 ≤ mxA K V A y := mxc_nonneg _ _ _
  have b0 : 0 ≤ mxB K V A y := mxc_nonneg _ _ _
  have hE := eN_nonneg (x - y)
  have ex : colT K V A x - colT K V A y = 6 * (mxA K V A y * (mxB K V A x - mxB K V A y) -
      mxB K V A y * (mxA K V A x - mxA K V A y)) /
        ((mxA K V A x + mxB K V A x) * (mxA K V A y + mxB K V A y)) := by
    have h1 : mxA K V A x + mxB K V A x ≠ 0 := by linarith
    have h2 : mxA K V A y + mxB K V A y ≠ 0 := by linarith
    rw [colT, colT]; field_simp; ring
  change (-(2 * Λ * eN (x - y)) ≤ mxA K V A x - mxA K V A y ∧
    mxA K V A x - mxA K V A y ≤ 2 * Λ * eN (x - y)) at a
  change (-(2 * Λ * eN (x - y)) ≤ mxB K V A x - mxB K V A y ∧
    mxB K V A x - mxB K V A y ≤ 2 * Λ * eN (x - y)) at b
  have hd : 0 ≤ 2 * Λ * eN (x - y) := by positivity
  have eq96 : 96 * Λ * eN (x - y) = 48 * (2 * Λ * eN (x - y)) := by ring
  rw [eq96, ex, abs_div, abs_of_pos (by
    have : 0 < mxA K V A x + mxB K V A x := by linarith
    have : 0 < mxA K V A y + mxB K V A y := by linarith
    positivity : 0 < (mxA K V A x + mxB K V A x) * (mxA K V A y + mxB K V A y)),
    div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  generalize 2 * Λ * eN (x - y) = d at a b hd ⊢
  have k1 : |mxA K V A y * (mxB K V A x - mxB K V A y) -
      mxB K V A y * (mxA K V A x - mxA K V A y)| ≤ (mxA K V A y + mxB K V A y) * d := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_le.2 b) a0)
      (mul_le_mul_of_nonneg_left (abs_le.2 a) b0)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  generalize mxA K V A x + mxB K V A x = P at qx ⊢
  generalize mxA K V A y + mxB K V A y = Q at qy k1 ⊢
  have k2 : 1 / 4 * (Q * d) ≤ P * (Q * d) := mul_le_mul_of_nonneg_right qx (by
    have : 0 ≤ Q := by linarith
    positivity)
  calc _ ≤ 6 * (Q * d) := by gcongr
    _ ≤ 48 * (P * (Q * d)) := by
        have : 0 ≤ Q * d := by
          have : 0 ≤ Q := by linarith
          positivity
        linarith
    _ = _ := by ring

/-- **The collar is bi-Lipschitz.** -/
theorem colJ_biLip (hfin : K.faces.Finite) (hconv : Convex ℝ K.space) (hΛ : 1 ≤ Λ)
    (hU : ∀ s ∈ K.faces, UnitComparable s Λ) (hV : ∀ s ∈ K.faces, s ⊆ V) {x y : Sp 3}
    (hx : x ∈ K.space) (hy : y ∈ K.space) (hSx : mxA K V A x = mxB K V A x)
    (hSy : mxA K V A y = mxB K V A y) {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) :
    (20000 * Λ ^ 3)⁻¹ * (eN (x - y) + |t - t'|) ≤ eN (colJ K V A (x, t) - colJ K V A (y, t')) ∧
      eN (colJ K V A (x, t) - colJ K V A (y, t')) ≤ 20000 * Λ ^ 3 * (eN (x - y) + |t - t'|) := by
  have mem : ∀ {x : Sp 3} {t : ℝ}, x ∈ K.space → |t| ≤ 1 → colJ K V A (x, t) ∈ K.space :=
    fun hx ht => by
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact K.convexHull_subset_space hs (colJ_mem hV hs hx ht)
  have h23 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ (by norm_num)
  have h13 : Λ ≤ Λ ^ 3 := le_self_pow₀ hΛ (by norm_num)
  have hΛ0 : 0 < Λ := by linarith
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    set e := eN (colJ K V A (x, t) - colJ K V A (y, t')) with he
    have he0 : 0 ≤ e := eN_nonneg _
    have h1 : |t - t'| ≤ 96 * Λ * e := by
      have := colT_lip (A := A) hfin hconv hΛ hU hV (mem hx ht) (mem hy ht')
      rwa [colT_colJ hV hx hSx ht, colT_colJ hV hy hSy ht'] at this
    have h2 := colJ_lip (A := A) hfin hconv hΛ hU hV (mem hx ht) (mem hy ht')
      (t := -t) (t' := -t') (by rwa [abs_neg]) (by rwa [abs_neg])
    rw [colJ_inv hV hx ht, colJ_inv hV hy ht', show -t - -t' = -(t - t') by ring, abs_neg] at h2
    calc _ ≤ 200 * Λ ^ 2 * (e + 96 * Λ * e) + 96 * Λ * e := by
          refine add_le_add (h2.trans ?_) h1
          gcongr
      _ = 200 * (Λ ^ 2 * e) + 19200 * (Λ ^ 3 * e) + 96 * (Λ * e) := by ring
      _ ≤ 200 * (Λ ^ 3 * e) + 19200 * (Λ ^ 3 * e) + 96 * (Λ ^ 3 * e) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (pow_pos hΛ0 3).le he0]
  · refine (colJ_lip hfin hconv hΛ hU hV hx hy ht ht').trans ?_
    have := eN_nonneg (x - y)
    gcongr
    norm_num

end Sides

end DetCofPos
