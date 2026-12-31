import DetCofPos.Weak.SectionFill

/-!
# Energy and orientation of the filling `V = A ∘ h ∘ Θ⁻¹`
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling.ReverseSetup

variable {p : ℝ} {sc : CofExp} {q b M c C : ℝ} {T : ℝ≥0} {h : W1p 3 3 (ENNReal.ofReal p) shellC} {u : Sp 3 → Sp 3}
  {Z : SphereSystem u b M}

theorem goodA_far (H : ReverseSetup p sc q b M c C T h Z) {y : Sp 3} (hy : 94 / 100 < eN y) :
    GoodPt (Z.mapA (Rk c b)) (srcF Z.r) y := by
  have h1 : Z.mapA (Rk c b) =ᶠ[𝓝 y] fun y => y := by
    filter_upwards [(isOpen_lt continuous_const continuous_eN).mem_nhds hy] with z hz
      using H.mapA_far hz
  refine ⟨differentiableAt_id.congr_of_eventuallyEq h1, ?_, fun j hj => ?_⟩
  · rw [fderiv_eq_id_of_far (fun y hy => H.mapA_far hy) hy]
    have : (ContinuousLinearMap.id ℝ (Sp 3)).det = 1 := LinearMap.det_id
    rw [this]; exact one_pos
  · rcases j with - | j
    · exact mem_interior.2 ⟨{z | 94 / 100 < eN z}, fun z hz => (H.layersA.far z hz).1,
        isOpen_lt continuous_const continuous_eN, hy⟩
    · have h2 := H.layersA.upper hj
      change eN (Z.mapA (Rk c b) y) ≤ _ at h2
      rw [H.mapA_far hy] at h2
      rcases j with - | j
      · change eN y ≤ 94 / 100 at h2
        linarith
      · change eN y ≤ Rk c b j at h2
        linarith [H.halving.le_half j]

/-- **Almost every point is good.** -/
theorem ae_good (H : ReverseSetup p sc q b M c C T h Z) : ∀ᵐ x : Sp 3, x ∈ revDom Z c →
    GoodPt (Z.mapT (Rk c b)) Z.piece x ∧ GoodPt (Z.mapA (Rk c b)) (srcF Z.r) (h.toFun x) ∧
      0 < (h.grad x).det := by
  obtain ⟨DA, hA⟩ := H.exists_dataA
  obtain ⟨DT, hT⟩ := H.exists_dataT
  obtain ⟨D, v, hD⟩ := H.exists_dataH
  have g1 := ae_goodPt H.layersT.pieceMap hT
  have g2 := hD.ae_comp (VClass.isOpen_shellO H.hh) (ae_goodPt H.layersA.pieceMap hA)
  rw [ae_restrict_iff' (VClass.isOpen_shellO H.hh).measurableSet] at g2
  have g3 := (ae_restrict_iff' isOpen_shellC.measurableSet).1 (VClass.det_pos H.hh)
  filter_upwards [g1, g2, g3] with x h1 h2 h3 hx
  have h4 := H.mem_dom hx
  have hxC := H.dom_subset hx
  refine ⟨h1 hx.1, ?_, h3 hxC⟩
  by_cases h5 : 945 / 1000 < eN x
  · exact H.goodA_far (by linarith [(H.near hxC).1])
  · exact h2 (mem_shellO H.hh.2.1 (by linarith [h4.1]) (by linarith))
      (H.image_mem_domA hx.1 h4.2)

theorem gradV_mapT (H : ReverseSetup p sc q b M c C T h Z) {x : Sp 3} (hx : x ∈ Z.domT) :
    revGradV h Z (Rk c b) (Z.mapT (Rk c b) x)
      = ((fderiv ℝ (Z.mapA (Rk c b)) (h.toFun x)).comp (h.grad x)).comp
        (fderiv ℝ (Z.mapT (Rk c b)) x).inverse := by
  rw [revGradV, InvData.grad, H.inv_mapT hx]; rfl

theorem det_gradV (H : ReverseSetup p sc q b M c C T h Z) {x : Sp 3} (hx : x ∈ Z.domT)
    (g1 : GoodPt (Z.mapT (Rk c b)) Z.piece x)
    (g2 : GoodPt (Z.mapA (Rk c b)) (srcF Z.r) (h.toFun x)) (g3 : 0 < (h.grad x).det) :
    0 < (revGradV h Z (Rk c b) (Z.mapT (Rk c b) x)).det := by
  have h1 := g1.2.1
  have h2 := g2.2.1
  rw [H.gradV_mapT hx, det_comp_comp h1.ne']
  positivity

/-- **The pointwise inequality at a good point.** -/
theorem pointwise (H : ReverseSetup p sc q b M c C T h Z) {x : Sp 3} (hx : x ∈ revDom Z c)
    (g1 : GoodPt (Z.mapT (Rk c b)) Z.piece x)
    (g2 : GoodPt (Z.mapA (Rk c b)) (srcF Z.r) (h.toFun x)) (g3 : 0 < (h.grad x).det) :
    ENNReal.ofReal (fderiv ℝ (Z.mapT (Rk c b)) x).det
        * DetCofPos.H p sc q (mt (revGradV h Z (Rk c b) (Z.mapT (Rk c b) x)))
      ≤ ENNReal.ofReal C * DetCofPos.H p sc q (mt (h.grad x)) := by
  have hp : 0 < p := by linarith [H.hp]
  rw [H.gradV_mapT hx.1]
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
  obtain ⟨j, hij, hji, hj⟩ := H.image_index hi (H.mem_dom hx).2
  obtain ⟨t1, t2⟩ := (H.layersT.pieceMap.fderiv_bounds (g1.2.2 i hi) g1.1).2
  obtain ⟨a1, a2⟩ := (H.layersA.pieceMap.fderiv_bounds (g2.2.2 j hj) g2.1).2
  refine (energy_pointwise hp H.hq g2.2.1 g3 g1.2.1 a1 a2 t1 t2).trans ?_
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (H.budget i j hij hji)) le_rfl

/-! ### Integration -/

/-- The data for `Θ`, from the domain to the punctured ball. -/
theorem exists_data (H : ReverseSetup p sc q b M c C T h Z) :
    ∃ D, InvData (ENNReal.ofReal p) (revDom Z c) puncB (Z.mapT (Rk c b))
      (fderiv ℝ (Z.mapT (Rk c b))) D (revInv Z (Rk c b)) := by
  obtain ⟨D, hD⟩ := H.exists_dataT
  exact ⟨_, hD.restrict isOpen_puncB fun z hz => hz.1⟩

/-- **The energy of the filling.** -/
theorem energy_le (H : ReverseSetup p sc q b M c C T h Z) :
    ∫⁻ z in puncB, DetCofPos.H p sc q (mt (revGradV h Z (Rk c b) z)) ≤ ENNReal.ofReal C * T := by
  obtain ⟨D, hD⟩ := H.exists_data
  rw [← lintegral_indicator isOpen_puncB.measurableSet, hD.lintegral_eq fun y hy =>
    indicator_of_notMem hy _]
  calc ∫⁻ x in D, ENNReal.ofReal (fderiv ℝ (Z.mapT (Rk c b)) x).det *
        puncB.indicator (fun z => DetCofPos.H p sc q (mt (revGradV h Z (Rk c b) z)))
          (Z.mapT (Rk c b) x)
      ≤ ∫⁻ x in D, ENNReal.ofReal C * DetCofPos.H p sc q (mt (h.grad x)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hD.meas, ae_restrict_of_ae H.ae_good] with x hx hg
        have hxd := hD.sub hx
        obtain ⟨g1, g2, g3⟩ := hg hxd
        have hxB : Z.mapT (Rk c b) x ∈ puncB := hxd.2
        rw [indicator_of_mem hxB]
        exact H.pointwise hxd g1 g2 g3
    _ = ENNReal.ofReal C * ∫⁻ x in D, DetCofPos.H p sc q (mt (h.grad x)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ∫⁻ x in shellC, DetCofPos.H p sc q (gradM h x) :=
        mul_le_mul' le_rfl (lintegral_mono_set (hD.sub.trans H.dom_subset))
    _ ≤ _ := mul_le_mul' le_rfl H.hh.2.2

/-- **The filling is oriented.** -/
theorem ae_det_pos (H : ReverseSetup p sc q b M c C T h Z) :
    ∀ᵐ z : Sp 3, z ∈ puncB → 0 < (revGradV h Z (Rk c b) z).det := by
  have h1 := H.layersT.pieceMap.locLip.volume_image_null
    (Z := {x | ¬ (x ∈ revDom Z c → GoodPt (Z.mapT (Rk c b)) Z.piece x ∧
      GoodPt (Z.mapA (Rk c b)) (srcF Z.r) (h.toFun x) ∧ 0 < (h.grad x).det)})
    (fun x hx => by
      simp only [mem_ofPred_eq, Classical.not_imp] at hx
      exact hx.1.1) (ae_iff.1 H.ae_good)
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) h1
  simp only [mem_ofPred_eq, Classical.not_imp] at hz
  have h2 := H.inv_mem_dom hz.1
  have h3 := (H.inv_spec hz.1.1).2
  refine ⟨revInv Z (Rk c b) z, fun hcon => hz.2 ?_, h3⟩
  obtain ⟨g1, g2, g3⟩ := hcon h2
  have := H.det_gradV h2.1 g1 g2 g3
  rwa [h3] at this

end DetCofPos.ReverseFilling.ReverseSetup
