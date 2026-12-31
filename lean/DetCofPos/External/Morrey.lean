import DetCofPos.Common.SobolevTools

/-!
# Morrey's inequality on a cube

`morrey_C1_cube`: for `C¹` maps and `p > N`, the oscillation on a cube of side `r` is at most
`C r^{1 - N/p} ‖∇f‖_{Lᵖ}`. The proof averages the fundamental theorem of calculus along segments,
then uses Hölder's inequality on homothetic cubes.

Copied from `Homogenization/Morrey.lean`, `Homogenization/HomothetyMollify.lean` and
`Homogenization/Basic.lean` of the first project of `NOTICE` (Apache License 2.0), up to the
namespace. `setLIntegral_comp_homothety` has a new proof.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

variable {N m : ℕ}

theorem isOpen_cube (ρ : ℝ) (x : Sp N) : IsOpen (cube ρ x) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem cube_eq_empty_of_nonpos [NeZero N] {ρ : ℝ} (hρ : ρ ≤ 0) (x : Sp N) :
    cube ρ x = ∅ := by
  rw [cube]
  exact Set.univ_pi_eq_empty (i := 0) (Ioo_eq_empty (by linarith))

theorem volume_cube (ρ : ℝ) (x : Sp N) : volume (cube ρ x) = ENNReal.ofReal ρ ^ N := by
  simp [cube, Real.volume_pi_Ioo, Finset.prod_const, Finset.card_univ]

/-- The homothety of center `x₀` and ratio `s`. -/
def homothety (x₀ : Sp N) (s : ℝ) (x : Sp N) : Sp N := x₀ + s • (x - x₀)

/-- Change of variables along a homothety. -/
theorem setLIntegral_comp_homothety {F : Sp N → ℝ≥0∞} (hF : Measurable F) {s : ℝ} (hs : 0 < s)
    (x₀ : Sp N) {Ω : Set (Sp N)} (hΩ : MeasurableSet Ω) :
    ∫⁻ z in homothety x₀ s ⁻¹' Ω, F (homothety x₀ s z) =
      ENNReal.ofReal |(s ^ N)⁻¹| * ∫⁻ y in Ω, F y := by
  have hm : Measurable (homothety (N := N) x₀ s) := by unfold homothety; fun_prop
  have hmap : Measure.map (homothety (N := N) x₀ s) volume
      = ENNReal.ofReal |(s ^ N)⁻¹| • volume := by
    have e : homothety (N := N) x₀ s = (fun z => (x₀ - s • x₀) + z) ∘ fun z => s • z := by
      funext z; simp only [homothety, Function.comp_apply, smul_sub]; abel
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ hs.ne',
      Measure.map_smul, map_add_left_eq_self, Module.finrank_fin_fun]
  have h := setLIntegral_map (μ := volume) hΩ hF hm
  rw [hmap, Measure.restrict_smul, lintegral_smul_measure] at h
  exact h.symm

/-- Fundamental theorem of calculus along the segment `[y, w]`, in `enorm` form. -/
theorem enorm_sub_le_lintegral_fderiv {f : Sp N → Tgt m} (hf : ContDiff ℝ 1 f) (y w : Sp N) :
    ‖f w - f y‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (homothety y t w)‖ₑ * ‖w - y‖ₑ := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hh : Continuous fun t : ℝ => homothety y t w := by unfold homothety; fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (homothety y t w))
      (fderiv ℝ f (homothety y t w) (w - y)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => homothety y t w) (w - y) t := by
      simpa [homothety] using ((hasDerivAt_id t).smul_const (w - y)).const_add y
    exact (hd _).hasFDerivAt.comp_hasDerivAt t h1
  have hcont : Continuous fun t : ℝ => fderiv ℝ f (homothety y t w) (w - y) :=
    ((hf.continuous_fderiv one_ne_zero).comp hh).clm_apply continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable 0 1)
  have h0 : homothety y 0 w = y := by simp [homothety]
  have h1 : homothety y 1 w = w := by simp [homothety]
  simp only [h0, h1, intervalIntegral.integral_of_le zero_le_one] at hint
  rw [← hint]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
  exact ContinuousLinearMap.le_opENorm _ _

/-- The homothety of center `y` and ratio `t > 0` maps `Q_r(c)` into `Q_{tr}(y + t(c - y))`. -/
theorem homothety_mem_cube {r t : ℝ} (ht : 0 < t) {c y w : Sp N} (hw : w ∈ cube r c) :
    homothety y t w ∈ cube (t * r) (homothety y t c) := by
  simp only [cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo, homothety, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hw ⊢
  intro i
  obtain ⟨h1, h2⟩ := hw i
  constructor <;> nlinarith

/-- For `y ∈ Q_r(c)` and `t ≤ 1`, the homothetic cube `Q_{tr}(y + t(c - y))` lies in `Q_r(c)`. -/
theorem cube_homothety_subset {r t : ℝ} (ht1 : t ≤ 1) {c y : Sp N} (hy : y ∈ cube r c) :
    cube (t * r) (homothety y t c) ⊆ cube r c := by
  intro z hz
  simp only [cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo, homothety, Pi.add_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hy hz ⊢
  intro i
  obtain ⟨a1, a2⟩ := hz i
  obtain ⟨b1, b2⟩ := hy i
  have h1t : 0 ≤ 1 - t := by linarith
  constructor <;> nlinarith [mul_nonneg h1t (by linarith : (0 : ℝ) ≤ y i - (c i - r / 2)),
    mul_nonneg h1t (by linarith : (0 : ℝ) ≤ c i + r / 2 - y i)]

/-- Two points of `Q_r(c)` are at sup-distance at most `r`. -/
theorem norm_sub_le_of_mem_cube [NeZero N] {r : ℝ} {c y w : Sp N} (hy : y ∈ cube r c)
    (hw : w ∈ cube r c) :
    ‖w - y‖ ≤ r := by
  have hr : 0 ≤ r := by
    by_contra h
    rw [cube_eq_empty_of_nonpos (by linarith) c] at hy
    exact hy
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  simp only [cube, Set.mem_pi, mem_univ, true_implies, mem_Ioo] at hy hw
  obtain ⟨a1, a2⟩ := hy i
  obtain ⟨b1, b2⟩ := hw i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Exponent bookkeeping: `t^{-N} ((tr)^N)^{1 - 1/p} = t^{-N/p} r^{N - N/p}`. -/
theorem morrey_rpow_aux {p t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (t ^ N)⁻¹ * ((t * r) ^ N) ^ (1 - 1 / p) = t ^ (-((N : ℝ) / p)) * r ^ ((N : ℝ) - N / p) := by
  rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast t N,
    ← Real.rpow_natCast r N, ← Real.rpow_mul ht.le, ← Real.rpow_mul hr.le,
    ← Real.rpow_neg ht.le, ← mul_assoc, ← Real.rpow_add ht]
  congr 2 <;> ring

/-- `∫₀¹ t^{-a} dt = 1/(1 - a)` for `a < 1`. -/
theorem lintegral_Ioc_rpow_neg {a : ℝ} (ha : a < 1) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-a)) = ENNReal.ofReal (1 / (1 - a)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (-a)) (Ioc 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -a) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    Real.one_rpow, Real.zero_rpow (by linarith)]
  congr 1
  ring

/-- Change of variables along the homothety of center `y ∈ Q` and ratio `t ∈ (0,1]`, followed by
Hölder on the image cube `y + t(Q - y) ⊆ Q`. -/
theorem setLIntegral_fderiv_homothety_le {p : ℝ} (hp : 1 ≤ p) {f : Sp N → Tgt m}
    (hf : ContDiff ℝ 1 f) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1) {c y : Sp N}
    (hy : y ∈ cube r c) :
    ∫⁻ w in cube r c, ‖fderiv ℝ f (homothety y t w)‖ₑ ≤
      ENNReal.ofReal (t ^ (-((N : ℝ) / p)) * r ^ ((N : ℝ) - N / p)) *
        eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (cube r c)) := by
  set Qt := cube (t * r) (homothety y t c)
  set E := eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (cube r c))
  have hcont := hf.continuous_fderiv one_ne_zero
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hs : 0 ≤ 1 - 1 / p := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp
  calc ∫⁻ w in cube r c, ‖fderiv ℝ f (homothety y t w)‖ₑ
      ≤ ∫⁻ w in homothety y t ⁻¹' Qt, ‖fderiv ℝ f (homothety y t w)‖ₑ :=
        lintegral_mono_set fun w hw => homothety_mem_cube ht hw
    _ = ENNReal.ofReal |(t ^ N)⁻¹| * ∫⁻ z in Qt, ‖fderiv ℝ f z‖ₑ :=
        setLIntegral_comp_homothety (F := fun z => ‖fderiv ℝ f z‖ₑ) hcont.measurable.enorm ht y
          (isOpen_cube _ _).measurableSet
    _ ≤ ENNReal.ofReal ((t ^ N)⁻¹) * (E * volume Qt ^ (1 - 1 / p)) := by
        rw [abs_of_nonneg (by positivity)]
        gcongr
        have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Qt) hp1
          hcont.aestronglyMeasurable
        rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ, ENNReal.toReal_one,
          ENNReal.toReal_ofReal (by linarith), div_one] at h
        refine h.trans ?_
        gcongr
        exact eLpNorm_mono_measure _
          (Measure.restrict_mono (cube_homothety_subset ht1 hy) le_rfl)
    _ = ENNReal.ofReal (t ^ (-((N : ℝ) / p)) * r ^ ((N : ℝ) - N / p)) * E := by
        rw [volume_cube, ← ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hs, ← morrey_rpow_aux ht hr,
          ENNReal.ofReal_mul (by positivity)]
        ring

/-- **Morrey, integrated form, for `C¹` functions on a cube.** For `y ∈ Q = Q_r(c)` and `p > N`,
`∫_Q |f(w) - f(y)| dw ≤ r · r^{N - N/p} / (1 - N/p) · ‖∇f‖_{Lᵖ(Q)}`. -/
theorem setLIntegral_enorm_sub_le [NeZero N] {p : ℝ} (hp : 1 ≤ p) (hNp : (N : ℝ) < p)
    {f : Sp N → Tgt m} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r) {c y : Sp N}
    (hy : y ∈ cube r c) :
    ∫⁻ w in cube r c, ‖f w - f y‖ₑ ≤
      ENNReal.ofReal (r * (r ^ ((N : ℝ) - N / p) * (1 / (1 - N / p)))) *
        eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (cube r c)) := by
  set E := eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (cube r c))
  have hcont := hf.continuous_fderiv one_ne_zero
  have hh : Continuous (fun q : Sp N × ℝ => homothety y q.2 q.1) := by
    unfold homothety; fun_prop
  have hh1 : ∀ t : ℝ, Continuous (fun w : Sp N => homothety y t w) := by
    intro t; unfold homothety; fun_prop
  have hNp1 : (N : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; exact hNp
  calc ∫⁻ w in cube r c, ‖f w - f y‖ₑ
      ≤ ∫⁻ w in cube r c, ∫⁻ t in Ioc (0 : ℝ) 1,
          ‖fderiv ℝ f (homothety y t w)‖ₑ * ENNReal.ofReal r := by
        refine setLIntegral_mono' (isOpen_cube _ _).measurableSet fun w hw =>
          (enorm_sub_le_lintegral_fderiv hf y w).trans (lintegral_mono fun t => ?_)
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le_of_mem_cube hy hw)
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ w in cube r c,
          ‖fderiv ℝ f (homothety y t w)‖ₑ * ENNReal.ofReal r :=
        lintegral_lintegral_swap ((hcont.comp hh).measurable.enorm.mul_const _).aemeasurable
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-((N : ℝ) / p))) *
          (ENNReal.ofReal (r ^ ((N : ℝ) - N / p)) * E * ENNReal.ofReal r) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        rw [lintegral_mul_const _ (show Measurable fun w => ‖fderiv ℝ f (homothety y t w)‖ₑ from
          (hcont.comp (hh1 t)).measurable.enorm)]
        calc (∫⁻ w in cube r c, ‖fderiv ℝ f (homothety y t w)‖ₑ) * ENNReal.ofReal r
            ≤ ENNReal.ofReal (t ^ (-((N : ℝ) / p)) * r ^ ((N : ℝ) - N / p)) * E *
                ENNReal.ofReal r := by
              gcongr
              exact setLIntegral_fderiv_homothety_le hp hf hr ht.1 ht.2 hy
          _ = _ := by rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _)]; ring
    _ = ENNReal.ofReal (1 / (1 - N / p)) *
          (ENNReal.ofReal (r ^ ((N : ℝ) - N / p)) * E * ENNReal.ofReal r) := by
        rw [lintegral_mul_const _
          (show Measurable fun t : ℝ => ENNReal.ofReal (t ^ (-((N : ℝ) / p)))
          from (measurable_id.pow_const _).ennreal_ofReal),
          lintegral_Ioc_rpow_neg hNp1]
    _ = _ := by
        rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_mul (by positivity)]
        ring

/-- **Morrey's inequality for `C¹` functions on a cube.** For `p > N` and `y, z ∈ Q = Q_r(c)`,
`|f(y) - f(z)| ≤ 2/(1 - N/p) · r^{1 - N/p} ‖∇f‖_{Lᵖ(Q)}`. -/
theorem morrey_C1_cube [NeZero N] {p : ℝ} (hp : 1 ≤ p) (hNp : (N : ℝ) < p)
    {f : Sp N → Tgt m} (hf : ContDiff ℝ 1 f) {r : ℝ} (hr : 0 < r) {c y z : Sp N}
    (hy : y ∈ cube r c) (hz : z ∈ cube r c) :
    ‖f y - f z‖ₑ ≤ ENNReal.ofReal (2 / (1 - N / p) * r ^ (1 - (N : ℝ) / p)) *
      eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (cube r c)) := by
  set E := eLpNorm (fderiv ℝ f) (ENNReal.ofReal p) (volume.restrict (cube r c))
  set X : ℝ := r * (r ^ ((N : ℝ) - N / p) * (1 / (1 - N / p)))
  have hfm : Measurable f := hf.continuous.measurable
  have hQ : volume (cube r c) = ENNReal.ofReal (r ^ N) := by
    rw [volume_cube, ENNReal.ofReal_pow hr.le]
  have hQ0 : ENNReal.ofReal (r ^ N) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hmain : ‖f y - f z‖ₑ * ENNReal.ofReal (r ^ N) ≤ 2 * (ENNReal.ofReal X * E) := by
    rw [← hQ, ← setLIntegral_const]
    calc ∫⁻ _ in cube r c, ‖f y - f z‖ₑ
        ≤ ∫⁻ w in cube r c, (‖f w - f y‖ₑ + ‖f w - f z‖ₑ) := by
          refine lintegral_mono fun w => ?_
          rw [← edist_eq_enorm_sub, ← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
          exact edist_triangle_left _ _ _
      _ = (∫⁻ w in cube r c, ‖f w - f y‖ₑ) + ∫⁻ w in cube r c, ‖f w - f z‖ₑ :=
          lintegral_add_left (hfm.sub_const _).enorm _
      _ ≤ ENNReal.ofReal X * E + ENNReal.ofReal X * E :=
          add_le_add (setLIntegral_enorm_sub_le hp hNp hf hr hy)
            (setLIntegral_enorm_sub_le hp hNp hf hr hz)
      _ = 2 * (ENNReal.ofReal X * E) := (two_mul _).symm
  have h := (ENNReal.le_div_iff_mul_le (Or.inl hQ0) (Or.inl ENNReal.ofReal_ne_top)).2 hmain
  refine h.trans (le_of_eq ?_)
  have hreal : 2 * X / r ^ N = 2 / (1 - N / p) * r ^ (1 - (N : ℝ) / p) := by
    have h1 : r * r ^ ((N : ℝ) - N / p) = r ^ (1 + ((N : ℝ) - N / p)) := by
      rw [Real.rpow_add hr, Real.rpow_one]
    have h2 : r ^ (1 - (N : ℝ) / p) = r ^ (1 + ((N : ℝ) - N / p)) / r ^ N := by
      rw [← Real.rpow_natCast r N, ← Real.rpow_sub hr]; ring_nf
    rw [h2, ← h1]
    simp only [X]
    ring
  have e2 : ENNReal.ofReal (2 * X) = 2 * ENNReal.ofReal X := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [← hreal, ENNReal.ofReal_div_of_pos (by positivity), e2, div_eq_mul_inv, div_eq_mul_inv]
  ring

end DetCofPos
