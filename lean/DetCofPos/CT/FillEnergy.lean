import DetCofPos.CT.Fill

/-!
# Energy and orientation of the filling

* `Setup.ae_good`: for almost every `x` in the domain, `x` is in the interior of its layer, `h x` is
  in the interior of its piece, and the three Jacobians are positive.
* `Setup.pointwise`: at such a point, `det DA · H (DV (A x)) ≤ C H (Dh)`.
* `Setup.energy_le`: `∫ H (DV) ≤ C T` on the punctured ball.
* `Setup.filling`: `V` is an oriented map of `W^{1,p}` of the unit ball.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

theorem PieceMap.ae_interior {Ω U : Set (Sp 3)} {f : Sp 3 → Sp 3} {F : ℕ → Set (Sp 3)}
    {ℓ L : ℕ → ℝ} (h : PieceMap Ω U f F ℓ L) :
    ∀ᵐ x : Sp 3, ∀ j, x ∈ F j → x ∈ interior (F j) := by
  rw [ae_all_iff]
  intro j
  have := h.null j
  rw [ae_iff]
  convert this using 2
  ext x; simp

/-- The conditions on a point used in the pointwise estimate. -/
def GoodPt (f : Sp 3 → Sp 3) (F : ℕ → Set (Sp 3)) (x : Sp 3) : Prop :=
  DifferentiableAt ℝ f x ∧ 0 < (fderiv ℝ f x).det ∧ ∀ j, x ∈ F j → x ∈ interior (F j)

theorem ae_goodPt {r : ℝ≥0∞} {Ω U D : Set (Sp 3)} {f : Sp 3 → Sp 3} {F : ℕ → Set (Sp 3)}
    {ℓ L : ℕ → ℝ} {B : Sp 3 → Sp 3} (h : PieceMap Ω U f F ℓ L)
    (hD : InvData r Ω U f (fderiv ℝ f) D B) : ∀ᵐ x : Sp 3, x ∈ Ω → GoodPt f F x := by
  filter_upwards [h.ae_interior, hD.ae_mem_dom] with x h1 h2 hx
  exact ⟨(hD.der x (h2 hx)).differentiableAt, hD.pos x (h2 hx), h1⟩

namespace SphereSystem

variable {h : Sp 3 → Sp 3} {b M : ℝ} (Z : SphereSystem h b M)

theorem t_pos (k : ℕ) : 0 < Z.r k - Z.r (k + 1) := sub_pos.2 (Z.r_anti (Nat.lt_succ_self k))

theorem t_le_one (k : ℕ) : Z.r k - Z.r (k + 1) ≤ 1 := by linarith [Z.r_le k, Z.lt_r (k + 1)]

theorem D_le (k : ℕ) : Z.D k ≤ Real.exp (M * b ^ k) := by
  have h1 := Z.log_D k
  have h2 : 0 ≤ Real.log (1 / (Z.r k - Z.r (k + 1))) :=
    Real.log_nonneg (by rw [le_div_iff₀ (Z.t_pos k)]; linarith [Z.t_le_one k])
  have h3 : 0 < Z.D k := by linarith [Z.D_one k]
  rw [← Real.exp_log h3]
  exact Real.exp_le_exp.2 (by linarith)

theorem inv_t_le (k : ℕ) : 1 / (Z.r k - Z.r (k + 1)) ≤ Real.exp (M * b ^ k) := by
  have h1 := Z.log_D k
  have h2 : 0 ≤ Real.log (Z.D k) := Real.log_nonneg (Z.D_one k)
  have h3 : 0 < 1 / (Z.r k - Z.r (k + 1)) := one_div_pos.2 (Z.t_pos k)
  rw [← Real.exp_log h3]
  exact Real.exp_le_exp.2 (by linarith)

theorem Ds_le : Z.Ds ≤ Real.exp M := by
  have h3 : 0 < Z.Ds := by linarith [Z.Ds_one]
  rw [← Real.exp_log h3]
  exact Real.exp_le_exp.2 Z.log_Ds

end SphereSystem

theorem Rk_anti {c b : ℝ} (hb : 1 < b) (hc : 0 < c) (h2 : Real.log 2 ≤ c * (b - 1)) {i j : ℕ}
    (hij : i ≤ j) : Rk c b j ≤ Rk c b i := (halving_Rk hb hc h2).anti.antitone hij

/-- The factor on the first two layers. -/
noncomputable def gam0 (p : ℝ) (sc : CofExp) (q b M c : ℝ) : ℝ :=
  gam p sc q (2 * Real.exp M) (2 * (Real.exp M / Rk c b 1)) 14 4

/-- The constant of the filling. -/
noncomputable def constC (p : ℝ) (sc : CofExp) (q b M c : ℝ) : ℝ :=
  max 1 (max (gam0 p sc q b M c) (48 * Real.exp (3 * c) * (216 ^ p + (216 ^ 2) ^ (sc : ℝ) + 18432 ^ q)))

namespace Setup

variable {p : ℝ} {sc : CofExp} {q b M c : ℝ} {T : ℝ≥0∞} {h : W1p 3 3 (ENNReal.ofReal p) shellC}
  {Z : SphereSystem h.toFun b M}

/-! ### Bounds of the constants of the target map -/

theorem exp_mono (H : Setup p sc q b M T h Z c) {i j : ℕ} (hij : i ≤ j) :
    Real.exp (M * b ^ i) ≤ Real.exp (M * b ^ j) := by
  have hM := H.hM
  have := pow_le_pow_right₀ H.hb.le hij
  exact Real.exp_le_exp.2 (by gcongr)

theorem exp_M_le (H : Setup p sc q b M T h Z c) (j : ℕ) : Real.exp M ≤ Real.exp (M * b ^ j) := by
  have := H.exp_mono (Nat.zero_le j)
  rwa [pow_zero, mul_one] at this

theorem Rp_pos (k : ℕ) : 0 < Rp c b k := by
  rcases k with - | k
  · exact one_pos
  · exact Rk_pos c b k

theorem tgtL_le (H : Setup p sc q b M T h Z c) {k i : ℕ} (h1 : k ≤ i) (h2 : i ≤ k + 2) :
    Z.tgtL (Rk c b) i ≤ Rp c b k * Real.exp (M * b ^ (k + 2)) := by
  rcases i with - | m
  · obtain rfl : k = 0 := by omega
    change Z.Ds ≤ 1 * _
    rw [one_mul]; exact Z.Ds_le.trans (H.exp_M_le _)
  · change Rk c b m * Z.D m ≤ _
    have a1 : Rk c b m ≤ Rp c b k := by
      rcases k with - | k
      · change _ ≤ (1 : ℝ); linarith [H.halving.le_half m]
      · exact Rk_anti H.hb H.hc H.hc2 (by omega)
    exact mul_le_mul a1 ((Z.D_le m).trans (H.exp_mono (by omega))) (by linarith [Z.D_one m])
      (Rp_pos k).le

theorem tgtℓ_le (H : Setup p sc q b M T h Z c) {k i : ℕ} (h2 : i ≤ k + 2) :
    2 / Z.tgtℓ (Rk c b) i ≤ 2 * (Real.exp (M * b ^ (k + 2)) / Rk c b (k + 2)) := by
  have R0 := Rk_pos c b (k + 2)
  have R1 : Rk c b (k + 2) ≤ 1 := by linarith [H.halving.le_half (k + 2)]
  have e0 := Real.exp_pos (M * b ^ (k + 2))
  rcases i with - | m
  · change 2 / Z.Ds⁻¹ ≤ _
    rw [div_inv_eq_mul]
    have a1 := Z.Ds_le.trans (H.exp_M_le (k + 2))
    have a2 : Real.exp (M * b ^ (k + 2)) ≤ Real.exp (M * b ^ (k + 2)) / Rk c b (k + 2) := by
      rw [le_div_iff₀ R0]; nlinarith
    linarith
  · change 2 / (Rk c b (m + 1) * (Z.D m)⁻¹) ≤ _
    have hD : 0 < Z.D m := by linarith [Z.D_one m]
    have R2 := Rk_pos c b (m + 1)
    have e : 2 / (Rk c b (m + 1) * (Z.D m)⁻¹) = 2 * (Z.D m / Rk c b (m + 1)) := by field_simp
    rw [e]
    have a1 := (Z.D_le m).trans (H.exp_mono (show m ≤ k + 2 by omega))
    have a2 : Rk c b (k + 2) ≤ Rk c b (m + 1) := Rk_anti H.hb H.hc H.hc2 h2
    gcongr

theorem tgtL_le_zero {i : ℕ} (H : Setup p sc q b M T h Z c) (hi : i ≤ 1) :
    Z.tgtL (Rk c b) i ≤ Real.exp M := by
  rcases i with - | m
  · exact Z.Ds_le
  · obtain rfl : m = 0 := by omega
    change Rk c b 0 * Z.D 0 ≤ _
    have a1 := Z.D_le 0
    rw [pow_zero, mul_one] at a1
    have a2 := H.halving.le_half 0
    have a3 := Z.D_one 0
    have a4 := Rk_pos c b 0
    nlinarith

theorem tgtℓ_le_zero {i : ℕ} (H : Setup p sc q b M T h Z c) (hi : i ≤ 1) :
    2 / Z.tgtℓ (Rk c b) i ≤ 2 * (Real.exp M / Rk c b 1) := by
  have R0 := Rk_pos c b 1
  have R1 : Rk c b 1 ≤ 1 := by linarith [H.halving.le_half 1]
  have e0 := Real.exp_pos M
  rcases i with - | m
  · change 2 / Z.Ds⁻¹ ≤ _
    rw [div_inv_eq_mul]
    have a1 := Z.Ds_le
    have a2 : Real.exp M ≤ Real.exp M / Rk c b 1 := by rw [le_div_iff₀ R0]; nlinarith
    linarith
  · obtain rfl : m = 0 := by omega
    change 2 / (Rk c b 1 * (Z.D 0)⁻¹) ≤ _
    have hD : 0 < Z.D 0 := by linarith [Z.D_one 0]
    have e : 2 / (Rk c b 1 * (Z.D 0)⁻¹) = 2 * (Z.D 0 / Rk c b 1) := by field_simp
    rw [e]
    have a1 := Z.D_le 0
    rw [pow_zero, mul_one] at a1
    gcongr

/-! ### Good points -/

theorem goodT_far (H : Setup p sc q b M T h Z c) {y : Sp 3} (hy : 93 / 100 < eN y) :
    GoodPt (Z.mapT (Rk c b)) Z.piece y := by
  have h1 : Z.mapT (Rk c b) =ᶠ[𝓝 y] fun y => y := by
    filter_upwards [(isOpen_lt continuous_const continuous_eN).mem_nhds hy] with z hz
      using H.mapT_far hz
  refine ⟨differentiableAt_id.congr_of_eventuallyEq h1, ?_, fun j hj => ?_⟩
  · rw [fderiv_eq_id_of_far (fun y hy => H.mapT_far hy) hy]
    have : (ContinuousLinearMap.id ℝ (Sp 3)).det = 1 := LinearMap.det_id
    rw [this]; exact one_pos
  · rcases j with - | j
    · exact mem_interior.2 ⟨{z | 93 / 100 < eN z}, fun z hz => (H.layersT.far z hz).1,
        isOpen_lt continuous_const continuous_eN, hy⟩
    · have h2 := H.layersT.upper hj
      change eN (Z.mapT (Rk c b) y) ≤ _ at h2
      rw [H.mapT_far hy] at h2
      linarith [H.halving.le_half j]

/-- **Almost every point is good.** -/
theorem ae_good (H : Setup p sc q b M T h Z c) : ∀ᵐ x : Sp 3, x ∈ dom Z c →
    GoodPt (Z.mapA (Rk c b)) (srcF Z.r) x ∧ GoodPt (Z.mapT (Rk c b)) Z.piece (h.toFun x) ∧
      0 < (h.grad x).det := by
  obtain ⟨DA, hA⟩ := H.exists_dataA
  obtain ⟨DT, hT⟩ := H.exists_dataT
  obtain ⟨D, v, hD⟩ := VClass.exists_invData H.hpq H.hh
  have g1 := ae_goodPt H.layersA.pieceMap hA
  have g2 := hD.ae_comp (VClass.isOpen_shellO H.hh) (ae_goodPt H.layersT.pieceMap hT)
  rw [ae_restrict_iff' (VClass.isOpen_shellO H.hh).measurableSet] at g2
  have g3 := (ae_restrict_iff' isOpen_shellC.measurableSet).1 (VClass.det_pos H.hh)
  filter_upwards [g1, g2, g3] with x h1 h2 h3 hx
  have h4 := H.mem_dom hx
  have hxC := H.dom_subset hx
  refine ⟨h1 hx.1, ?_, h3 hxC⟩
  by_cases h5 : 935 / 1000 < eN x
  · exact H.goodT_far (by linarith [(H.near hxC).1])
  · exact h2 (mem_shellO H.hnear (by linarith [h4.1]) (by linarith)) (H.image_mem_domT hx.1 h4.2)

theorem gradV_mapA (H : Setup p sc q b M T h Z c) {x : Sp 3} (hx : x ∈ Z.domA) :
    Z.gradV (Rk c b) h.grad (Z.mapA (Rk c b) x)
      = ((fderiv ℝ (Z.mapT (Rk c b)) (h.toFun x)).comp (h.grad x)).comp
        (fderiv ℝ (Z.mapA (Rk c b)) x).inverse := by
  rw [SphereSystem.gradV, InvData.grad, H.invA_mapA hx]; rfl

theorem det_gradV (H : Setup p sc q b M T h Z c) {x : Sp 3} (hx : x ∈ Z.domA)
    (g1 : GoodPt (Z.mapA (Rk c b)) (srcF Z.r) x)
    (g2 : GoodPt (Z.mapT (Rk c b)) Z.piece (h.toFun x)) (g3 : 0 < (h.grad x).det) :
    0 < (Z.gradV (Rk c b) h.grad (Z.mapA (Rk c b) x)).det := by
  have h1 := g1.2.1
  have h2 := g2.2.1
  rw [H.gradV_mapA hx, det_comp_comp h1.ne']
  positivity

/-- **The pointwise estimate at a good point.** -/
theorem pointwise (H : Setup p sc q b M T h Z c) {x : Sp 3} (hx : x ∈ dom Z c)
    (g1 : GoodPt (Z.mapA (Rk c b)) (srcF Z.r) x)
    (g2 : GoodPt (Z.mapT (Rk c b)) Z.piece (h.toFun x)) (g3 : 0 < (h.grad x).det) :
    ENNReal.ofReal (fderiv ℝ (Z.mapA (Rk c b)) x).det
        * DetCofPos.H p sc q (mt (Z.gradV (Rk c b) h.grad (Z.mapA (Rk c b) x)))
      ≤ ENNReal.ofReal (constC p sc q b M c) * DetCofPos.H p sc q (mt (h.grad x)) := by
  have hp : 0 < p := H.hpq.p_pos
  have hq : 0 < q := H.hpq.2.1
  rw [H.gradV_mapA hx.1]
  have hx1 := (H.mem_dom hx).2
  have bT : ∀ i, h.toFun x ∈ Z.piece i → ‖fderiv ℝ (Z.mapT (Rk c b)) (h.toFun x)‖
      ≤ 2 * Z.tgtL (Rk c b) i ∧ ‖(fderiv ℝ (Z.mapT (Rk c b)) (h.toFun x)).inverse‖
      ≤ 2 / Z.tgtℓ (Rk c b) i := fun i hi =>
    (H.layersT.pieceMap.fderiv_bounds (g2.2.2 i hi) g2.1).2
  have bA : ∀ j, x ∈ srcF Z.r j → ‖fderiv ℝ (Z.mapA (Rk c b)) x‖ ≤ 2 * srcL Z.r (Rk c b) j ∧
      ‖(fderiv ℝ (Z.mapA (Rk c b)) x).inverse‖ ≤ 2 / srcℓ (Rk c b) j := fun j hj =>
    (H.layersA.pieceMap.fderiv_bounds (g1.2.2 j hj) g1.1).2
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx.1
  obtain ⟨a1, a2⟩ := bA j hj
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · -- the first two layers
    have hi : ∃ i ≤ 1, h.toFun x ∈ Z.piece i := by
      rcases H.image_layer_zero (by omega) hj hx1 with h2 | h2
      · exact ⟨0, by omega, h2⟩
      · exact ⟨1, le_rfl, h2⟩
    obtain ⟨i, hi1, hi⟩ := hi
    obtain ⟨t1, t2⟩ := bT i hi
    have a3 : 2 * srcL Z.r (Rk c b) j ≤ 14 ∧ 2 / srcℓ (Rk c b) j ≤ 4 := by
      rcases j with - | j
      · change 2 * (1 : ℝ) ≤ 14 ∧ 2 / (1 : ℝ) ≤ 4; norm_num
      · obtain rfl : j = 0 := by omega
        change 2 * (7 : ℝ) ≤ 14 ∧ 2 / (1 / 2 : ℝ) ≤ 4; norm_num
    refine (energy_pointwise hp hq g2.2.1 g3 g1.2.1 (α := 2 * Real.exp M)
      (β := 2 * (Real.exp M / Rk c b 1)) (a := 14) (a' := 4)
      (t1.trans (by have := H.tgtL_le_zero hi1; linarith)) (t2.trans (H.tgtℓ_le_zero hi1))
      (a1.trans a3.1) (a2.trans a3.2)).trans ?_
    gcongr
    exact (le_max_left _ _).trans (le_max_right _ _)
  · -- the other layers
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hi : ∃ i, k ≤ i ∧ i ≤ k + 2 ∧ h.toFun x ∈ Z.piece i := by
      rcases H.image_layer hj with (h2 | h2) | h2
      · exact ⟨k, le_rfl, by omega, h2⟩
      · exact ⟨k + 1, by omega, by omega, h2⟩
      · exact ⟨k + 2, by omega, le_rfl, h2⟩
    obtain ⟨i, hi1, hi2, hi⟩ := hi
    obtain ⟨t1, t2⟩ := bT i hi
    refine (energy_pointwise hp hq g2.2.1 g3 g1.2.1
      (α := 2 * (Rp c b k * Real.exp (M * b ^ (k + 2))))
      (β := 2 * (Real.exp (M * b ^ (k + 2)) / Rk c b (k + 2)))
      (a := 2 * (2 * Rk c b k / (Z.r k - Z.r (k + 1)))) (a' := 2 / Rk c b (k + 1))
      (t1.trans (by have := H.tgtL_le hi1 hi2; linarith)) (t2.trans (H.tgtℓ_le hi2))
      a1 a2).trans ?_
    gcongr
    exact (gam_layer_le hp hq H.hb H.hM H.hc H.hcη (Z.t_pos k) (Z.inv_t_le k)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-! ### Integration -/

/-- The data for `A`, from the domain onto the punctured ball. -/
theorem exists_data (H : Setup p sc q b M T h Z c) :
    ∃ D, InvData (ENNReal.ofReal p) (dom Z c) puncB (Z.mapA (Rk c b))
      (fderiv ℝ (Z.mapA (Rk c b))) D (Z.invA (Rk c b)) := by
  obtain ⟨D, hD⟩ := H.exists_dataA
  exact ⟨_, hD.restrict isOpen_puncB fun z hz => hz.1⟩

/-- **The energy of the filling.** -/
theorem energy_le (H : Setup p sc q b M T h Z c) :
    ∫⁻ z in puncB, DetCofPos.H p sc q (mt (Z.gradV (Rk c b) h.grad z))
      ≤ ENNReal.ofReal (constC p sc q b M c) * T := by
  obtain ⟨D, hD⟩ := H.exists_data
  rw [← lintegral_indicator isOpen_puncB.measurableSet, hD.lintegral_eq fun y hy =>
    indicator_of_notMem hy _]
  calc ∫⁻ x in D, ENNReal.ofReal (fderiv ℝ (Z.mapA (Rk c b)) x).det *
        puncB.indicator (fun z => DetCofPos.H p sc q (mt (Z.gradV (Rk c b) h.grad z)))
          (Z.mapA (Rk c b) x)
      ≤ ∫⁻ x in D, ENNReal.ofReal (constC p sc q b M c) * DetCofPos.H p sc q (mt (h.grad x)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hD.meas, ae_restrict_of_ae H.ae_good] with x hx hg
        have hxd := hD.sub hx
        obtain ⟨g1, g2, g3⟩ := hg hxd
        have hxB : Z.mapA (Rk c b) x ∈ puncB := hxd.2
        rw [indicator_of_mem hxB]
        exact H.pointwise hxd g1 g2 g3
    _ = ENNReal.ofReal (constC p sc q b M c) * ∫⁻ x in D, DetCofPos.H p sc q (mt (h.grad x)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (constC p sc q b M c) * ∫⁻ x in shellC, DetCofPos.H p sc q (gradM h x) :=
        mul_le_mul' le_rfl (lintegral_mono_set (hD.sub.trans H.dom_subset))
    _ ≤ _ := mul_le_mul' le_rfl H.hh.2.2

/-- **The filling is oriented.** -/
theorem ae_det_pos (H : Setup p sc q b M T h Z c) :
    ∀ᵐ z : Sp 3, z ∈ puncB → 0 < (Z.gradV (Rk c b) h.grad z).det := by
  obtain ⟨D, hD⟩ := H.exists_data
  have h1 := H.layersA.pieceMap.locLip.volume_image_null
    (Z := {x | ¬ (x ∈ dom Z c → GoodPt (Z.mapA (Rk c b)) (srcF Z.r) x ∧
      GoodPt (Z.mapT (Rk c b)) Z.piece (h.toFun x) ∧ 0 < (h.grad x).det)})
    (fun x hx => by
      simp only [mem_ofPred_eq, Classical.not_imp] at hx
      exact hx.1.1) (ae_iff.1 H.ae_good)
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) h1
  simp only [mem_ofPred_eq, Classical.not_imp] at hz
  have h2 := H.invA_mem_dom hz.1
  have h3 := (H.invA_spec hz.1.1).2
  refine ⟨Z.invA (Rk c b) z, fun hcon => hz.2 ?_, h3⟩
  obtain ⟨g1, g2, g3⟩ := hcon h2
  have := H.det_gradV h2.1 g1 g2 g3
  rwa [h3] at this

end Setup

end DetCofPos
