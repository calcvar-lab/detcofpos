import DetCofPos.CT.InverseMap
import DetCofPos.Annulus.Model

/-!
# Six charts of the spheres `S_t`

The central projection of the six faces of the cube `[-1, 1]³` gives the charts
`a ↦ t x / |x|`, where `x` is the point of the face with coordinates `a`. The charts are Lipschitz
in `a`, and the inverse of `(t, a) ↦ t x / |x|` is Lipschitz for `1/2 ≤ t ≤ 1`.

* `exists_chart_eq`: the charts cover the spheres.
* `lintegral_chart_le`: the integral over `(t, a)` is at most `C` times the integral over the image.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- The point of the face `x i = ε` with coordinates `a`. -/
def facePt (i : Fin 3) (ε : ℝ) (a : Sp 2) : Sp 3 := i.insertNth ε a

/-- The chart of the sphere of radius `t`. -/
noncomputable def sphChart (i : Fin 3) (ε t : ℝ) (a : Sp 2) : Sp 3 :=
  (t / eN (facePt i ε a)) • facePt i ε a

@[simp] theorem facePt_same (i : Fin 3) (ε : ℝ) (a : Sp 2) : facePt i ε a i = ε := by
  simp [facePt]

@[simp] theorem facePt_succAbove (i : Fin 3) (ε : ℝ) (a : Sp 2) (l : Fin 2) :
    facePt i ε a (i.succAbove l) = a l := by simp [facePt]

variable {i : Fin 3} {ε : ℝ}

theorem one_le_eN_facePt (hε : |ε| = 1) (a : Sp 2) : 1 ≤ eN (facePt i ε a) := by
  have := abs_le_eN (facePt i ε a) i
  rwa [facePt_same, hε] at this

theorem eN_facePt_le (hε : |ε| = 1) {a : Sp 2} (ha : ∀ l, |a l| ≤ 1) :
    eN (facePt i ε a) ≤ 2 := by
  have := eN_le_two_of_abs (x := facePt i ε a) (c := 1) fun j => by
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
    · rw [facePt_same, hε]
    · rw [facePt_succAbove]; exact ha l
  linarith

theorem eN_sphChart (hε : |ε| = 1) {t : ℝ} (ht : 0 ≤ t) (a : Sp 2) :
    eN (sphChart i ε t a) = t := by
  have h1 := one_le_eN_facePt (i := i) hε a
  rw [sphChart, eN_smul, abs_of_nonneg (by positivity), div_mul_cancel₀ _ (by linarith)]

theorem contDiff_facePt : ContDiff ℝ (⊤ : ℕ∞) (facePt i ε) := by
  refine contDiff_pi.2 fun j => ?_
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
  · simp only [facePt_same]; exact contDiff_const
  · simp only [facePt_succAbove]; exact contDiff_apply ℝ ℝ l

theorem continuous_sphChart (hε : |ε| = 1) :
    Continuous fun z : ℝ × Sp 2 => sphChart i ε z.1 z.2 := by
  have h1 : Continuous fun z : ℝ × Sp 2 => facePt i ε z.2 :=
    contDiff_facePt.continuous.comp continuous_snd
  refine (continuous_fst.div (continuous_eN.comp h1) fun z => ?_).smul h1
  have := one_le_eN_facePt (i := i) hε z.2
  positivity

theorem contDiff_sphChart (hε : |ε| = 1) (t : ℝ) : ContDiff ℝ 1 (sphChart i ε t) := by
  have h1 : ContDiff ℝ 1 (facePt i ε) := contDiff_facePt.of_le (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ 1 fun a => eN (facePt i ε a) := by
    have h3 : ContDiff ℝ 1 fun a => (WithLp.toLp 2 (facePt i ε a) : EuclideanSpace ℝ (Fin 3)) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp h1
    refine h3.norm ℝ fun a h => ?_
    have h4 := one_le_eN_facePt (i := i) hε a
    rw [eN, h, norm_zero] at h4
    linarith
  refine (contDiff_const.div h2 fun a => ?_).smul h1
  have := one_le_eN_facePt (i := i) hε a
  positivity

theorem norm_facePt_sub (a b : Sp 2) : ‖facePt i ε a - facePt i ε b‖ ≤ ‖a - b‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
  · simp
  · simpa using norm_le_pi_norm (a - b) l

/-- The chart is `4`-Lipschitz in `a`. -/
theorem lipschitz_sphChart (hε : |ε| = 1) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    LipschitzWith 4 (sphChart i ε t) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm]
  set X := facePt i ε a with hX
  set Y := facePt i ε b with hY
  have x1 : 1 ≤ eN X := one_le_eN_facePt hε a
  have y1 : 1 ≤ eN Y := one_le_eN_facePt hε b
  have hd : ‖X - Y‖ ≤ ‖a - b‖ := norm_facePt_sub a b
  have he : |eN Y - eN X| ≤ 2 * ‖X - Y‖ := by
    rw [abs_sub_comm]
    exact (abs_eN_sub_le X Y).trans (eN_le_two_of_abs fun j => norm_le_pi_norm (X - Y) j)
  have e : sphChart i ε t a - sphChart i ε t b =
      (t / eN X) • (X - Y) + (t * (eN Y - eN X) / (eN X * eN Y)) • Y := by
    have hx0 : eN X ≠ 0 := by positivity
    have hy0 : eN Y ≠ 0 := by positivity
    have : t * (eN Y - eN X) / (eN X * eN Y) = t / eN X - t / eN Y := by field_simp
    rw [this, sphChart, sphChart]
    module
  have hY1 := norm_le_eN Y
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_div, abs_mul, abs_of_nonneg ht, abs_of_pos (by positivity : 0 < eN X * eN Y)]
  have h1 : t / eN X * ‖X - Y‖ ≤ 1 * ‖a - b‖ := by
    refine mul_le_mul ?_ hd (norm_nonneg _) zero_le_one
    rw [div_le_one (by linarith)]; linarith
  have h2 : t * |eN Y - eN X| / (eN X * eN Y) * ‖Y‖ ≤ 2 * ‖a - b‖ := by
    have hn := norm_nonneg (a - b)
    calc t * |eN Y - eN X| / (eN X * eN Y) * ‖Y‖
        ≤ 1 * (2 * ‖a - b‖) / (1 * eN Y) * eN Y := by
          gcongr
          exact he.trans (by linarith)
      _ = 2 * ‖a - b‖ := by field_simp
  have hn := norm_nonneg (a - b)
  have h4 : ((4 : ℝ≥0) : ℝ) = 4 := rfl
  rw [h4]; linarith

/-- The inverse of `(t, a) ↦ sphChart i ε t a` is `8`-Lipschitz. -/
theorem sphChart_expand (hε : |ε| = 1) {t s : ℝ} (ht : 1 / 2 ≤ t) (hs : 1 / 2 ≤ s) {a b : Sp 2}
    (ha : ∀ l, |a l| ≤ 1) (hb : ∀ l, |b l| ≤ 1) :
    |t - s| ≤ 8 * ‖sphChart i ε t a - sphChart i ε s b‖ ∧
      ∀ l, |a l - b l| ≤ 8 * ‖sphChart i ε t a - sphChart i ε s b‖ := by
  set X := sphChart i ε t a with hX
  set Y := sphChart i ε s b with hY
  have hD := norm_nonneg (X - Y)
  constructor
  · have h1 := abs_eN_sub_le X Y
    rw [hX, hY, eN_sphChart hε (by linarith), eN_sphChart hε (by linarith)] at h1
    have h2 : eN (X - Y) ≤ 2 * ‖X - Y‖ := eN_le_two_of_abs fun j => norm_le_pi_norm (X - Y) j
    linarith
  · intro l
    have a1 := one_le_eN_facePt (i := i) hε a
    have a2 := eN_facePt_le (i := i) hε ha
    set α := t / eN (facePt i ε a) with hα
    set β := s / eN (facePt i ε b) with hβ
    have hα4 : 1 / 4 ≤ α := by rw [hα, le_div_iff₀ (by linarith)]; linarith
    have x1 : X i = α * ε := by simp [hX, sphChart, hα]
    have y1 : Y i = β * ε := by simp [hY, sphChart, hβ]
    have x2 : X (i.succAbove l) = α * a l := by simp [hX, sphChart, hα]
    have y2 : Y (i.succAbove l) = β * b l := by simp [hY, sphChart, hβ]
    have d1 : |α - β| ≤ ‖X - Y‖ := by
      have := norm_le_pi_norm (X - Y) i
      rwa [Pi.sub_apply, x1, y1, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hε,
        mul_one] at this
    have d2 : |α * a l - β * b l| ≤ ‖X - Y‖ := by
      have := norm_le_pi_norm (X - Y) (i.succAbove l)
      rwa [Pi.sub_apply, x2, y2, Real.norm_eq_abs] at this
    have e : α * (a l - b l) = (α * a l - β * b l) - (α - β) * b l := by ring
    have h1 : α * |a l - b l| ≤ 2 * ‖X - Y‖ := by
      have e0 : α * |a l - b l| = |α * (a l - b l)| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ α)]
      rw [e0, e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      nlinarith [hb l, abs_nonneg (b l), abs_nonneg (α - β)]
    nlinarith [abs_nonneg (a l - b l)]

/-- The six charts cover the sphere of radius `t`. -/
theorem exists_chart_eq {x : Sp 3} (hx : 0 < eN x) : ∃ (i : Fin 3) (ε : ℝ) (a : Sp 2),
    (ε = 1 ∨ ε = -1) ∧ (∀ l, |a l| ≤ 1) ∧ sphChart i ε (eN x) a = x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) ⟨0, Finset.mem_univ _⟩
  have hi0 : 0 < |x i| := by
    by_contra hcon
    have h1 : eN x ≤ 2 * 0 := eN_le_two_of_abs fun j =>
      (hi j (Finset.mem_univ _)).trans (not_lt.1 hcon)
    linarith
  have e : facePt i (x i / |x i|) (fun l => x (i.succAbove l) / |x i|) = |x i|⁻¹ • x := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
    · rw [facePt_same, Pi.smul_apply, smul_eq_mul]; ring
    · rw [facePt_succAbove, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨i, x i / |x i|, fun l => x (i.succAbove l) / |x i|, ?_, fun l => ?_, ?_⟩
  · rcases abs_cases (x i) with ⟨h, -⟩ | ⟨h, -⟩
    · left; rw [h]; exact div_self (abs_pos.1 hi0)
    · right; rw [h, div_neg, div_self (abs_pos.1 hi0)]
  · rw [abs_div, abs_abs, div_le_one hi0]; exact hi _ (Finset.mem_univ _)
  · rw [sphChart, e, eN_smul, abs_of_pos (inv_pos.2 hi0), smul_smul]
    have : eN x / (|x i|⁻¹ * eN x) * |x i|⁻¹ = 1 := by field_simp
    rw [this, one_smul]

/-- **Change of variables**, as an inequality: `∫∫ g (φ (t, a)) da dt ≤ 8³ ∫ g`. -/
theorem lintegral_chart_le (hε : |ε| = 1) {I : Set ℝ} (hI : MeasurableSet I)
    (hI2 : I ⊆ Icc (1 / 2) 1) {g : Sp 3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in I, ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1}, g (sphChart i ε t a) ≤
      8 ^ 3 * ∫⁻ x in {x | eN x ∈ I}, g x := by
  set B : Set (Sp 2) := {a : Sp 2 | ∀ l, |a l| ≤ 1} with hB
  have hBm : MeasurableSet B := by
    have : IsClosed B := by
      simp only [hB, ofPred_forall]
      exact isClosed_iInter fun l => isClosed_le (continuous_apply l).abs continuous_const
    exact this.measurableSet
  set P : ℝ × Sp 2 → Sp 3 := fun z => sphChart i ε z.1 z.2 with hP
  have hPm : Measurable P := (continuous_sphChart hε).measurable
  have hcN : Measurable (eN : Sp 3 → ℝ) := continuous_eN.measurable
  -- the comparison of the measures
  have hmeas : (((volume : Measure ℝ).prod (volume : Measure (Sp 2))).restrict (I ×ˢ B)).map P ≤
      (8 ^ 3 : ℝ≥0∞) • volume.restrict {x | eN x ∈ I} := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply hPm hA, Measure.restrict_apply (hPm hA), Measure.smul_apply,
      Measure.restrict_apply hA, smul_eq_mul]
    set D : Set (ℝ × Sp 2) := P ⁻¹' A ∩ I ×ˢ B with hD
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i with he
    have hvp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
    have hDm : MeasurableSet D := (hPm hA).inter (hI.prod hBm)
    rw [← hvp.measure_preimage hDm.nullMeasurableSet]
    have hinj : InjOn (fun u => P (e u)) (e ⁻¹' D) ∧
        ∀ u ∈ e ⁻¹' D, ∀ u' ∈ e ⁻¹' D, ‖u - u'‖ ≤ 8 * ‖P (e u) - P (e u')‖ := by
      have k : ∀ u ∈ e ⁻¹' D, ∀ u' ∈ e ⁻¹' D, ‖u - u'‖ ≤ 8 * ‖P (e u) - P (e u')‖ := by
        rintro u ⟨-, hu1, hu2⟩ u' ⟨-, hu1', hu2'⟩
        obtain ⟨k1, k2⟩ := sphChart_expand (i := i) hε (hI2 hu1).1 (hI2 hu1').1 hu2 hu2'
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
        · exact k1
        · exact k2 l
      refine ⟨fun u hu u' hu' h => ?_, k⟩
      have h1 := k u hu u' hu'
      simp only at h
      rw [h, sub_self, norm_zero, mul_zero] at h1
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    set F : Sp 3 → Sp 3 := fun u => P (e u) with hF
    set G := Function.invFunOn F (e ⁻¹' D) with hG
    have hGl : LeftInvOn G F (e ⁻¹' D) := hinj.1.leftInvOn_invFunOn
    have hlip : LipschitzOnWith 8 G (F '' (e ⁻¹' D)) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
      rw [hGl hu, hGl hu', dist_eq_norm, dist_eq_norm]
      exact hinj.2 u hu u' hu'
    have h1 := hlip.hausdorffMeasure_image_le (d := 3) (by norm_num)
    have h5 : (Measure.hausdorffMeasure 3 : Measure (Sp 3)) = volume := by
      have := hausdorffMeasure_pi_real (ι := Fin 3)
      simpa using this
    rw [hGl.image_image, h5] at h1
    refine h1.trans ?_
    have h8 : ((8 : ℝ≥0) : ℝ≥0∞) ^ (3 : ℝ) = 8 ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; rfl
    rw [h8]
    gcongr
    rintro _ ⟨u, ⟨hu1, hu2, -⟩, rfl⟩
    refine ⟨hu1, ?_⟩
    have h6 := eN_sphChart (i := i) hε (t := (e u).1) (by linarith [(hI2 hu2).1]) (e u).2
    change eN (sphChart i ε (e u).1 (e u).2) ∈ I
    rw [h6]; exact hu2
  calc ∫⁻ t in I, ∫⁻ a in B, g (sphChart i ε t a)
      = ∫⁻ z, g (P z) ∂((volume.prod volume).restrict (I ×ˢ B)) := by
        rw [← Measure.prod_restrict]
        exact (lintegral_prod (fun z => g (P z)) (hg.comp hPm).aemeasurable).symm
    _ = ∫⁻ x, g x ∂(((volume : Measure ℝ).prod (volume : Measure (Sp 2))).restrict
          (I ×ˢ B)).map P := (lintegral_map hg hPm).symm
    _ ≤ ∫⁻ x, g x ∂((8 ^ 3 : ℝ≥0∞) • volume.restrict {x | eN x ∈ I}) :=
        lintegral_mono' hmeas le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

end DetCofPos
