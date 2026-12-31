import DetCofPos.Weak.WeakInverse
import DetCofPos.Sel.FineCover

/-!
# Choice of a radius with a condition almost everywhere

* `ae_chart`: the preimage of a null set by a chart of `S_t` is null for almost every `t`.
* `exists_good_radius_ae`: `exists_good_radius` with an additional property which holds for almost
  every radius.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

variable {p : ℝ}

theorem isClosed_box : IsClosed {a : Sp 2 | ∀ l, |a l| ≤ 1} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun l => isClosed_le (continuous_apply l).abs continuous_const

theorem ae_chart {Z : Set (Sp 3)} (hZ : volume Z = 0) {i : Fin 3} {ε : ℝ} (hε : |ε| = 1)
    {I : Set ℝ} (hI : MeasurableSet I) (hI2 : I ⊆ Icc (1 / 2) 1) :
    ∀ᵐ t ∂volume.restrict I, ∀ᵐ a : Sp 2, (∀ l, |a l| ≤ 1) → sphChart i ε t a ∉ Z := by
  set Z' := toMeasurable volume Z with hZ'
  have hm : MeasurableSet Z' := measurableSet_toMeasurable _ _
  have h0 : volume Z' = 0 := by rw [hZ', measure_toMeasurable, hZ]
  set g : Sp 3 → ℝ≥0∞ := Z'.indicator fun _ => 1 with hg
  have hgm : Measurable g := measurable_const.indicator hm
  have hFm : Measurable fun t => ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1}, g (sphChart i ε t a) :=
    Measurable.lintegral_prod_right' (f := fun y : ℝ × Sp 2 => g (sphChart i ε y.1 y.2))
      (hgm.comp (continuous_sphChart hε).measurable)
  have hint : ∫⁻ t in I, ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1}, g (sphChart i ε t a) = 0 := by
    refine le_antisymm ((lintegral_chart_le hε hI hI2 hgm).trans ?_) zero_le
    have h1 : ∫⁻ x in {x | eN x ∈ I}, g x = 0 := by
      refine le_antisymm ((setLIntegral_le_lintegral _ _).trans ?_) zero_le
      rw [hg, lintegral_indicator hm]
      simp [h0]
    rw [h1, mul_zero]
  filter_upwards [(lintegral_eq_zero_iff hFm).1 hint] with t ht
  have hc : Measurable fun a : Sp 2 => g (sphChart i ε t a) :=
    hgm.comp (contDiff_sphChart hε t).continuous.measurable
  have h2 := (lintegral_eq_zero_iff hc).1 ht
  filter_upwards [(ae_restrict_iff' isClosed_box.measurableSet).1 h2] with a ha hab haZ
  have h3 := ha hab
  rw [hg, indicator_of_mem (subset_toMeasurable _ _ haZ)] at h3
  exact one_ne_zero h3

/-- **The choice of the radius**, with a property `P` which holds for almost every radius. -/
theorem exists_good_radius_ae (hp : 0 < p) {v : ℕ → Sp 3 → Tgt 3} (hv : ∀ n, ContDiff ℝ 1 (v n))
    {r w : ℝ} (hw : 0 < w) (h1 : 1 / 2 ≤ r - w) (h2 : r + w ≤ 1) {A : ℝ} (hA : 0 ≤ A)
    (hvA : ∀ᶠ n in atTop, ∫⁻ x in {x | eN x ∈ Icc (r - w) (r + w)}, ‖fderiv ℝ (v n) x‖ₑ ^ p ≤
      ENNReal.ofReal A) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Icc (r - w) (r + w)), P t) :
    ∃ t ∈ Icc (r - w) (r + w), P t ∧ ∃ᶠ n in atTop, ∀ (i : Fin 3) (b : Bool),
      ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1},
        ‖fderiv ℝ (fun a => v n (sphChart i (sgnB b) t a)) a‖ₑ ^ p ≤
          ENNReal.ofReal (4 ^ p * (3072 * A / (2 * w) + 1)) := by
  set I := Icc (r - w) (r + w) with hI
  have hI2 : I ⊆ Icc (1 / 2) 1 := fun t ht => ⟨h1.trans ht.1, ht.2.trans h2⟩
  have hc : ∀ n, Continuous fun x => ‖fderiv ℝ (v n) x‖ₑ ^ p := fun n =>
    ENNReal.continuous_rpow_const.comp ((hv n).continuous_fderiv one_ne_zero).enorm
  set Φ : ℕ → ℝ → ℝ≥0∞ := fun n t => ∑ z : Fin 3 × Bool,
    ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1}, ‖fderiv ℝ (v n) (sphChart z.1 (sgnB z.2) t a)‖ₑ ^ p
    with hΦ
  have hm1 : ∀ n (z : Fin 3 × Bool), Measurable fun t => ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1},
      ‖fderiv ℝ (v n) (sphChart z.1 (sgnB z.2) t a)‖ₑ ^ p := fun n z =>
    Measurable.lintegral_prod_right' (f := fun y : ℝ × Sp 2 =>
      ‖fderiv ℝ (v n) (sphChart z.1 (sgnB z.2) y.1 y.2)‖ₑ ^ p)
      ((hc n).comp (continuous_sphChart (abs_sgnB z.2))).measurable
  have hΦm : ∀ n, Measurable (Φ n) := fun n => Finset.measurable_sum _ fun z _ => hm1 n z
  have hΦi : ∀ᶠ n in atTop, ∫⁻ t in I, Φ n t ≤ ENNReal.ofReal (3072 * A) := by
    filter_upwards [hvA] with n hn
    rw [hΦ, lintegral_finsetSum _ fun z _ => hm1 n z]
    calc ∑ z : Fin 3 × Bool, ∫⁻ t in I, ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1},
          ‖fderiv ℝ (v n) (sphChart z.1 (sgnB z.2) t a)‖ₑ ^ p
        ≤ ∑ _z : Fin 3 × Bool, 8 ^ 3 * ENNReal.ofReal A := by
          refine Finset.sum_le_sum fun z _ => ?_
          exact (lintegral_chart_le (abs_sgnB z.2) measurableSet_Icc hI2 (hc n).measurable).trans
            (mul_le_mul_right hn _)
      _ = ENNReal.ofReal (3072 * A) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
          congr 1
          norm_num
  have hF : ∫⁻ t in I, liminf (fun n => Φ n t) atTop ≤ ENNReal.ofReal (3072 * A) :=
    (lintegral_liminf_le hΦm).trans (liminf_le_of_frequently_le' hΦi.frequently)
  have hvol : volume I = ENNReal.ofReal (2 * w) := by
    rw [hI, Real.volume_Icc]; congr 1; ring
  have hμ : volume.restrict I ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, hvol]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hN : volume.restrict I {t | ¬ (t ∈ I ∧ P t)} = 0 :=
    ae_iff.1 ((ae_restrict_mem measurableSet_Icc).and hP)
  obtain ⟨t, htN, hta⟩ := exists_notMem_null_le_laverage hμ
    (f := fun t => liminf (fun n => Φ n t) atTop) (Measurable.liminf hΦm).aemeasurable hN
  obtain ⟨ht, htP⟩ : t ∈ I ∧ P t := not_not.1 htN
  have hlt : liminf (fun n => Φ n t) atTop < ENNReal.ofReal (3072 * A / (2 * w) + 1) := by
    refine lt_of_le_of_lt (hta.trans ?_) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (lt_add_one (3072 * A / (2 * w))))
    rw [setLAverage_eq, hvol, ENNReal.ofReal_div_of_pos (by linarith)]
    gcongr
  refine ⟨t, ht, htP,
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).mono fun n hn i b => ?_⟩
  have ht0 := hI2 ht
  have hle : ∀ a : Sp 2, ‖fderiv ℝ (fun a => v n (sphChart i (sgnB b) t a)) a‖ₑ ^ p ≤
      ENNReal.ofReal (4 ^ p) * ‖fderiv ℝ (v n) (sphChart i (sgnB b) t a)‖ₑ ^ p := by
    intro a
    have hs := (contDiff_sphChart (i := i) (abs_sgnB b) t).differentiable one_ne_zero a
    have e := fderiv_comp a ((hv n).differentiable one_ne_zero (sphChart i (sgnB b) t a)) hs
    have h4 : ‖fderiv ℝ (sphChart i (sgnB b) t) a‖ ≤ 4 :=
      norm_fderiv_le_of_lipschitz ℝ
        (lipschitz_sphChart (abs_sgnB b) (by linarith [ht0.1]) ht0.2)
    have h5 : ‖fderiv ℝ (fun a => v n (sphChart i (sgnB b) t a)) a‖ ≤
        4 * ‖fderiv ℝ (v n) (sphChart i (sgnB b) t a)‖ := by
      rw [show (fun a => v n (sphChart i (sgnB b) t a)) = v n ∘ sphChart i (sgnB b) t from rfl, e]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      gcongr
    rw [← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le,
      ← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h5
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact (Finset.single_le_sum (f := fun z : Fin 3 × Bool =>
    ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1}, ‖fderiv ℝ (v n) (sphChart z.1 (sgnB z.2) t a)‖ₑ ^ p)
    (fun _ _ => zero_le) (Finset.mem_univ (i, b))).trans hn.le

end DetCofPos.ReverseFilling
