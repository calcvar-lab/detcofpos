import DetCofPos.Analysis.Degree
import DetCofPos.Density

/-!
# The inverse of a map of finite energy, and injectivity everywhere

Lemma 2.1 of [CT], in an abstract form. Let `σ = (1 + 1/q) / (1/s + 1/q)`. In the regime
`3/s + 2/q < 1`, one has `σ > 3`.

* `rpow_inverse_mul_det_le`: `|L⁻¹|^σ det L ≤ 9^σ (|cof L|^s + (det L)^{-q})`.
* `InvData.volume_preimage_null`: the preimage of a null set is null.
* `InvData.exists_continuous_inverse`: near each compact subset of `U`, the inverse is a continuous
  map.
* `InvData.injOn_dom`: `A` is injective on `Ω`.

Here the integral of `|Dv|^σ` for the inverse `v` is only shown to be finite on compact sets. This
is enough for the theorem. The bound `∫ |Dv|^σ ≤ T` of the note is in `DetCofPos/CT/InverseMap.lean`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-! ### Norms of matrices -/

theorem abs_le_frob (A : M3) (i k : Fin 3) : |A i k| ≤ frob A := by
  refine abs_le_of_sq_le_sq ?_ (frob_nonneg A)
  rw [frob_sq]
  calc A i k ^ 2 ≤ ∑ k, A i k ^ 2 :=
        Finset.single_le_sum (f := fun k => A i k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ k, A i k ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem frob_le_norm (L : Mat 3 3) : frob (mt L) ≤ 3 * ‖L‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [frob_sq]
  have h : ∀ i k, mt L i k ^ 2 ≤ ‖L‖ ^ 2 := fun i k => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_mt_le L i k) 2
  calc ∑ i, ∑ k, mt L i k ^ 2 ≤ ∑ _i : Fin 3, ∑ _k : Fin 3, ‖L‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h i k
    _ = (3 * ‖L‖) ^ 2 := by simp; ring

theorem norm_le_frob (L : Mat 3 3) : ‖L‖ ≤ 9 * frob (mt L) := by
  refine (norm_le_sum_entry L).trans ?_
  calc ∑ ik, ‖entry ik L‖ ≤ ∑ _ik : Fin 3 × Fin 3, frob (mt L) := by
        refine Finset.sum_le_sum fun ik _ => ?_
        have h := abs_le_frob (mt L) ik.1 ik.2
        rwa [mt_apply] at h
    _ = 9 * frob (mt L) := by simp

theorem mt_comp (A B : Mat 3 3) : mt (A.comp B) = mt A * mt B :=
  LinearMap.toMatrix'_comp _ _

/-- The cofactors of a product of three maps. -/
theorem cofN_comp_le (A L B : Mat 3 3) :
    cofN (mt ((A.comp L).comp B)) ≤ (27 * (‖A‖ * ‖B‖)) ^ 2 * cofN (mt L) := by
  have a0 := cofN_nonneg (mt L)
  have h1 : cofN (mt A) ≤ (3 * ‖A‖) ^ 2 := (cofN_le_sq _).trans
    (pow_le_pow_left₀ (frob_nonneg _) (frob_le_norm A) 2)
  have h2 : cofN (mt B) ≤ (3 * ‖B‖) ^ 2 := (cofN_le_sq _).trans
    (pow_le_pow_left₀ (frob_nonneg _) (frob_le_norm B) 2)
  rw [mt_comp, mt_comp]
  calc cofN (mt A * mt L * mt B) ≤ cofN (mt A) * cofN (mt L) * cofN (mt B) :=
        (cofN_mul_le _ _).trans (mul_le_mul_of_nonneg_right (cofN_mul_le _ _) (cofN_nonneg _))
    _ ≤ (3 * ‖A‖) ^ 2 * cofN (mt L) * (3 * ‖B‖) ^ 2 := by
        have := cofN_nonneg (mt A)
        have := cofN_nonneg (mt B)
        gcongr
    _ = (9 * (‖A‖ * ‖B‖)) ^ 2 * cofN (mt L) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem mt_inverse {L : Mat 3 3} (hL : 0 < L.det) : mt L.inverse = (mt L)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  have e : L.inverse.comp L = ContinuousLinearMap.id ℝ (Sp 3) :=
    ContinuousLinearMap.ext fun v => inverse_apply_apply hL.ne' v
  rw [← mt_comp, e]
  exact LinearMap.toMatrix'_id

/-- `|L⁻¹| = |cof L| / det L`. -/
theorem frob_inverse_eq {L : Mat 3 3} (hL : 0 < L.det) :
    frob (mt L.inverse) = cofN (mt L) / L.det := by
  have hd : 0 < (mt L).det := by rwa [det_mt]
  rw [mt_inverse hL, cofN_eq hd, det_mt, mul_div_cancel_left₀ _ hL.ne']

/-- The exponent of the inverse map. -/
noncomputable def sigmaC (p : ℝ) (sc : CofExp) (q : ℝ) : ℝ :=
  (1 + 1 / q) / (1 / (sc : ℝ) + 1 / q)

theorem Regime.three_lt_sigmaC {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q) :
    3 < sigmaC p sc q := by
  obtain ⟨-, hq, h1⟩ := h
  have hs := sc.pos
  rw [sigmaC, lt_div_iff₀ (by positivity)]
  have e1 : 3 * (1 / (sc : ℝ) + 1 / q) = 3 / (sc : ℝ) + 2 / q + 1 / q := by ring
  rw [e1]; linarith

theorem sigmaC_eq {p : ℝ} {sc : CofExp} {q : ℝ} (hq : 0 < q) :
    sigmaC p sc q / (sc : ℝ) + (sigmaC p sc q - 1) / q = 1 := by
  have hs := sc.pos
  rw [sigmaC]; field_simp; ring

/-- **The pointwise inequality for the inverse map**: `|L⁻¹|^σ det L ≤ |cof L|^s + (det L)^{-q}`,
by Young's inequality. -/
theorem det_mul_frob_inverse_le_cof {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q)
    {L : Mat 3 3} (hL : 0 < L.det) :
    L.det * frob (mt L.inverse) ^ sigmaC p sc q
      ≤ cofN (mt L) ^ (sc : ℝ) + L.det ^ (-q) := by
  have hs := h.three_lt_sigmaC
  have hq := h.q_pos
  have s0 := sc.pos
  have e := sigmaC_eq (p := p) (sc := sc) hq
  set σ := sigmaC p sc q with hσ
  have hσ0 : 0 < σ := by linarith
  have a0 := cofN_nonneg (mt L)
  rw [frob_inverse_eq hL]
  have h3 : L.det * (cofN (mt L) / L.det) ^ σ
      = (cofN (mt L) ^ (sc : ℝ)) ^ (σ / sc) * (L.det ^ (-q)) ^ ((σ - 1) / q) := by
    rw [Real.div_rpow a0 hL.le, ← Real.rpow_mul a0, ← Real.rpow_mul hL.le]
    have e1 : (sc : ℝ) * (σ / sc) = σ := by field_simp
    have e2 : -q * ((σ - 1) / q) = 1 - σ := by field_simp; ring
    rw [e1, e2, Real.rpow_sub hL, Real.rpow_one]
    ring
  rw [h3]
  have h4 := Real.geom_mean_le_arith_mean2_weighted (w₁ := σ / sc) (w₂ := (σ - 1) / q)
    (p₁ := cofN (mt L) ^ (sc : ℝ)) (p₂ := L.det ^ (-q)) (by positivity)
    (div_nonneg (by linarith) hq.le) (by positivity) (by positivity) e
  have w1 : σ / sc ≤ 1 := by
    have : 0 ≤ (σ - 1) / q := div_nonneg (by linarith) hq.le
    linarith
  have w2 : (σ - 1) / q ≤ 1 := by
    have : 0 ≤ σ / sc := by positivity
    linarith
  have b0 : 0 ≤ L.det ^ (-q) := by positivity
  have a1 : 0 ≤ cofN (mt L) ^ (sc : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right w1 a1, mul_le_mul_of_nonneg_right w2 b0]

/-- The same inequality for the operator norm. -/
theorem rpow_inverse_mul_det_le {p : ℝ} {sc : CofExp} {q : ℝ} (h : Regime p sc q) {L : Mat 3 3}
    (hL : 0 < L.det) :
    L.det * ‖L.inverse‖ ^ sigmaC p sc q
      ≤ 9 ^ sigmaC p sc q * (cofN (mt L) ^ (sc : ℝ) + L.det ^ (-q)) := by
  have hσ0 : 0 < sigmaC p sc q := by linarith [h.three_lt_sigmaC]
  have h1 : ‖L.inverse‖ ^ sigmaC p sc q ≤
      9 ^ sigmaC p sc q * frob (mt L.inverse) ^ sigmaC p sc q := by
    rw [← Real.mul_rpow (by norm_num) (frob_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_le_frob _) hσ0.le
  calc L.det * ‖L.inverse‖ ^ sigmaC p sc q
      ≤ L.det * (9 ^ sigmaC p sc q * frob (mt L.inverse) ^ sigmaC p sc q) := by gcongr
    _ = 9 ^ sigmaC p sc q * (L.det * frob (mt L.inverse) ^ sigmaC p sc q) := by ring
    _ ≤ _ := by gcongr; exact det_mul_frob_inverse_le_cof h hL

namespace InvData

variable {r : ℝ≥0∞} {Ω U D : Set (Sp 3)} {A : Sp 3 → Tgt 3} {DA : Sp 3 → Mat 3 3}
  {B : Tgt 3 → Sp 3}

/-- The preimage of a null set is null. -/
theorem volume_preimage_null (h : InvData r Ω U A DA D B) {Z : Set (Tgt 3)} (hZ : volume Z = 0) :
    volume (Ω ∩ A ⁻¹' Z) = 0 := by
  refine measure_mono_null (t := (Ω \ D) ∪ (D ∩ A ⁻¹' Z)) (fun x hx => ?_)
    (measure_union_null h.full (volume_inter_preimage_null h.meas
      (fun x hx => (h.der x hx).hasFDerivWithinAt) (fun x hx => (h.pos x hx).ne') h.inj hZ))
  by_cases hxD : x ∈ D
  · exact Or.inr ⟨hxD, hx.2⟩
  · exact Or.inl ⟨hx.1, hxD⟩

theorem ae_comp (h : InvData r Ω U A DA D B) (hΩ : IsOpen Ω) {P : Tgt 3 → Prop}
    (hP : ∀ᵐ y, P y) : ∀ᵐ x ∂volume.restrict Ω, P (A x) := by
  rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
  refine measure_mono_null (fun x hx => ?_) (h.volume_preimage_null (ae_iff.1 hP))
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  exact hx

theorem ae_inv (h : InvData r Ω U A DA D B) (hΩ : IsOpen Ω) :
    ∀ᵐ x ∂volume.restrict Ω, B (A x) = x := by
  rw [ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [h.ae_mem_dom] with x hx hxΩ using h.inv x (hx hxΩ)

/-- On the compact subsets of `U`, the inverse map is bounded. -/
theorem memLp_inv (h : InvData r Ω U A DA D B) (hr3 : 3 ≤ r) {K : Set (Tgt 3)} (hK : IsCompact K)
    (hKU : K ⊆ U) (s : ℝ≥0∞) : MemLp B s (volume.restrict K) := by
  have := isFiniteMeasure_compact hK
  have h1 := h.integrableOn_fun hr3 (w := fun x => x) continuousOn_id hK hKU
  obtain ⟨C, hC⟩ := (h.proper K hKU hK).isBounded.exists_norm_le
  refine MemLp.of_bound h1.1 C ?_
  rw [ae_restrict_iff' hK.measurableSet]
  filter_upwards [h.ae_mem] with y hy hyK
  obtain ⟨x, hx, rfl⟩ := hy (hKU hyK)
  rw [h.inv x hx]
  exact hC x ⟨h.sub hx, hyK⟩

/-- The gradient of the inverse map is in `L^σ_loc`. -/
theorem memLp_grad_inv {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : Regime p sc q)
    (h : InvData (ENNReal.ofReal p) Ω U A DA D B)
    (hq : ∀ K ⊆ Ω, IsCompact K → ∫⁻ x in K, ENNReal.ofReal (cofN (mt (DA x)) ^ (sc : ℝ) +
      (DA x).det ^ (-q)) < ⊤)
    {K : Set (Tgt 3)} (hK : IsCompact K) (hKU : K ⊆ U) :
    MemLp (grad (fun _ => ContinuousLinearMap.id ℝ (Sp 3)) DA B) (ENNReal.ofReal (sigmaC p sc q))
      (volume.restrict K) := by
  have hσ := hpq.three_lt_sigmaC
  have hp3 := hpq.three_lt
  have hr3 : 3 ≤ ENNReal.ofReal p := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]; exact ENNReal.ofReal_le_ofReal hp3.le
  set σ := sigmaC p sc q
  have hσ0 : 0 < σ := by linarith
  have hid : WLoc (ENNReal.ofReal p) Ω (fun x => x) fun _ => ContinuousLinearMap.id ℝ (Sp 3) :=
    (wloc_of_contDiff _ _ (contDiff_id (𝕜 := ℝ) (E := Sp 3) (n := 1))).congr (fun _ _ => rfl)
      fun x _ => fderiv_id
  have hC := h.proper K hKU hK
  refine ⟨(h.integrableOn_grad hr3 hid hK hKU).1, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hσ0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hσ0.le, ← lintegral_indicator hK.measurableSet]
  rw [h.lintegral_eq (F := K.indicator fun y =>
    ‖grad (fun _ => ContinuousLinearMap.id ℝ (Sp 3)) DA B y‖ₑ ^ σ)
    fun y hy => indicator_of_notMem (fun h' => hy (hKU h')) _]
  -- pointwise bound
  have h1 : ∀ x ∈ D, ENNReal.ofReal (DA x).det * K.indicator (fun y =>
      ‖grad (fun _ => ContinuousLinearMap.id ℝ (Sp 3)) DA B y‖ₑ ^ σ) (A x)
      ≤ (Ω ∩ A ⁻¹' K).indicator (fun x => ENNReal.ofReal (9 ^ σ) *
        ENNReal.ofReal (cofN (mt (DA x)) ^ (sc : ℝ) + (DA x).det ^ (-q))) x := by
    intro x hx
    by_cases hxK : A x ∈ K
    · have hxO : x ∈ Ω ∩ A ⁻¹' K := ⟨h.sub hx, hxK⟩
      rw [indicator_of_mem hxK, indicator_of_mem hxO]
      have e : grad (fun _ => ContinuousLinearMap.id ℝ (Sp 3)) DA B (A x) = (DA x).inverse := by
        rw [grad, h.inv x hx]; exact ContinuousLinearMap.id_comp _
      have hd := h.pos x hx
      rw [e, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hσ0.le,
        ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (rpow_inverse_mul_det_le hpq hd)
    · rw [indicator_of_notMem hxK, mul_zero]; exact zero_le
  refine (setLIntegral_mono' h.meas h1).trans_lt ((setLIntegral_le_lintegral _ _).trans_lt ?_)
  rw [lintegral_indicator hC.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hq _ inter_subset_left hC)

/-- **The inverse map is continuous**: on every compact subset of `U`, there is a continuous map
`w` with `w (A x) = x`. -/
theorem exists_continuous_inverse {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : Regime p sc q)
    (h : InvData (ENNReal.ofReal p) Ω U A DA D B) (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hq : ∀ K ⊆ Ω, IsCompact K → ∫⁻ x in K, ENNReal.ofReal (cofN (mt (DA x)) ^ (sc : ℝ) +
      (DA x).det ^ (-q)) < ⊤)
    {K : Set (Tgt 3)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ w : Tgt 3 → Sp 3, Continuous w ∧ ∀ x ∈ Ω, A x ∈ interior K → w (A x) = x := by
  have hσ := hpq.three_lt_sigmaC
  have hp3 := hpq.three_lt
  have f1 := fact_one_lt (show 1 < p by linarith)
  have f2 := fact_ne_top (p := p)
  have hr3 : 3 ≤ ENNReal.ofReal p := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]; exact ENNReal.ofReal_le_ofReal hp3.le
  have hid : WLoc (ENNReal.ofReal p) Ω (fun x => x) fun _ => ContinuousLinearMap.id ℝ (Sp 3) :=
    (wloc_of_contDiff _ _ (contDiff_id (𝕜 := ℝ) (E := Sp 3) (n := 1))).congr (fun _ _ => rfl)
      fun x _ => fderiv_id
  obtain ⟨w, hw, hae⟩ := exists_continuous_ae_eq (N := 3) (by exact_mod_cast hσ) hU
    (fun K hKU hK => h.memLp_inv hr3 hK hKU _) (fun K hKU hK => h.memLp_grad_inv hpq hq hK hKU)
    (h.hasWeakGrad hr3 hΩ hid) hK hKU
  refine ⟨w, hw, fun x hx hxK => ?_⟩
  -- the identity holds almost everywhere near `x`, hence at `x` by continuity
  set O' := Ω ∩ A ⁻¹' interior K with hO'
  have hO'o : IsOpen O' := h.wloc.cont.isOpen_inter_preimage hΩ isOpen_interior
  have h1 : ∀ᵐ z ∂volume.restrict O', w (A z) = z := by
    have h2 := h.ae_comp hΩ ((ae_restrict_iff' hK.measurableSet).1 hae)
    rw [ae_restrict_iff' hO'o.measurableSet]
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).1 h2,
      (ae_restrict_iff' hΩ.measurableSet).1 (h.ae_inv hΩ)] with z h3 h4 hz
    rw [h3 hz.1 (interior_subset hz.2), h4 hz.1]
  have h2 : ContinuousOn (fun z => w (A z)) O' :=
    hw.comp_continuousOn (h.wloc.cont.mono inter_subset_left)
  exact Measure.eqOn_open_of_ae_eq h1 hO'o h2 continuousOn_id ⟨hx, hxK⟩

/-- **Injectivity everywhere.** -/
theorem injOn_dom {p : ℝ} {sc : CofExp} {q : ℝ} (hpq : Regime p sc q) (h : InvData (ENNReal.ofReal p) Ω U A DA D B)
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hAU : MapsTo A Ω U)
    (hq : ∀ K ⊆ Ω, IsCompact K → ∫⁻ x in K, ENNReal.ofReal (cofN (mt (DA x)) ^ (sc : ℝ) +
      (DA x).det ^ (-q)) < ⊤) :
    InjOn A Ω := by
  intro x hx x' hx' he
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU (hAU hx)
  obtain ⟨w, -, hw⟩ := h.exists_continuous_inverse hpq hΩ hU hq hK hKU
  rw [← hw x hx hxK, he, hw x' hx' (he ▸ hxK)]

end InvData

end DetCofPos
