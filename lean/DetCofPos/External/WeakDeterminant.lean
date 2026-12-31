import DetCofPos.External.GlobalDeterminant
import DetCofPos.Density

/-!
# Weak continuity of the determinant on an open set (first part of the proof of `closure_det_pos`)

`tendsto_integral_smooth_mul_det`: if `u_j ⇀ φ` in `W^{1,p}(Ω;ℝ³)` with `p > 3`, then
`∫ ψ det ∇u_j → ∫ ψ det ∇φ` for every smooth `ψ` with compact support in `Ω`.

Copied from `BoundedDistortion/WeakDeterminant.lean` of the project Bounded-distortion-lean
(same authors), up to the namespace.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-! ### Localization -/

/-- The `i`-th component as a map into `ℝ¹`. -/
noncomputable def cP (i : Fin 3) : Tgt 3 →L[ℝ] Tgt 1 :=
  ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj i

theorem norm_cP_le (i : Fin 3) (v : Tgt 3) : ‖cP i v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm v i

theorem norm_cP_comp_le (i : Fin 3) (A : Mat 3 3) : ‖(cP i).comp A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
    (norm_cP_le i _).trans (A.le_opNorm v)

theorem det_gradM_eq {p : ℝ≥0∞} {Ω : Set (Sp 3)} (u : W1p 3 3 p Ω) (x : Sp 3) :
    (gradM u x).det = det3 (row ((cP 0).comp (u.grad x))) (row ((cP 1).comp (u.grad x)))
      (row ((cP 2).comp (u.grad x))) := by
  have e : ∀ i k, gradM u x i k = u.grad x (Pi.single k 1) i := by
    intro i k; simp [gradM, LinearMap.toMatrix'_apply]
  rw [Matrix.det_fin_three]
  simp only [e, det3, row, cP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]
  ring

/-- Control in `L³(ℝ³)` of functions vanishing off a compact subset of `Ω`. -/
theorem exists_L3_bound {Ω : Set (Sp 3)} {p : ℝ≥0∞} (hp : 3 ≤ p) {K : Set (Sp 3)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (M : ℝ) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] (f : Sp 3 → E) (g : Sp 3 → F),
        MemLp f p (volume.restrict Ω) → AEStronglyMeasurable g (volume.restrict Ω) →
        (∀ y, ‖g y‖ ≤ M * ‖f y‖) → (∀ y ∉ K, g y = 0) →
        MemLp g 3 volume ∧ eLpNorm g 3 volume ≤ D * eLpNorm f p (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hle : volume.restrict K ≤ volume.restrict Ω := Measure.restrict_mono hKΩ le_rfl
  refine ⟨ENNReal.ofReal M * volume K ^ (1 / (3 : ℝ≥0∞).toReal - 1 / p.toReal), ?_, ?_⟩
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg ?_
      hK.measure_lt_top.ne)
    rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · have h3 : (3 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hpt hp
      have : (0 : ℝ) < (3 : ℝ≥0∞).toReal := by norm_num
      exact sub_nonneg.2 (one_div_le_one_div_of_le this h3)
  · intro E F _ _ f g hf hg hfg h0
    have hfK : MemLp f 3 (volume.restrict K) := (hf.mono_measure hle).mono_exponent hp
    have hgK : MemLp g 3 (volume.restrict K) :=
      hfK.of_le_mul (hg.mono_measure hle) (Eventually.of_forall hfg)
    have hi : K.indicator g = g := by
      funext y
      by_cases hy : y ∈ K
      · simp [hy]
      · simp [hy, h0 y hy]
    refine ⟨by rw [← hi]; exact (memLp_indicator_iff_restrict hK.measurableSet).2 hgK, ?_⟩
    calc eLpNorm g 3 volume = eLpNorm g 3 (volume.restrict K) := by
          conv_lhs => rw [← hi]
          exact eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet
      _ ≤ ENNReal.ofReal M * eLpNorm f 3 (volume.restrict K) :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall hfg) 3
      _ ≤ ENNReal.ofReal M * (eLpNorm f p (volume.restrict K)
            * volume K ^ (1 / (3 : ℝ≥0∞).toReal - 1 / p.toReal)) := by
          gcongr
          have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp (hf.mono_measure hle).1
          rwa [Measure.restrict_apply_univ] at this
      _ ≤ ENNReal.ofReal M * (eLpNorm f p (volume.restrict Ω)
            * volume K ^ (1 / (3 : ℝ≥0∞).toReal - 1 / p.toReal)) := by
          gcongr
      _ = _ := by ring

theorem holder_ofReal {p q : ℝ} (h : p.HolderConjugate q) :
    (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = 1 := by
  rw [← ENNReal.ofReal_inv_of_pos h.pos, ← ENNReal.ofReal_inv_of_pos h.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.2 h.pos.le) (inv_nonneg.2 h.symm.pos.le),
    h.inv_add_inv_eq_one, ENNReal.ofReal_one]

/-- Weakly convergent sequences are bounded in `Lᵖ`. -/
theorem WeakLpTendsto.exists_bound {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {p : ℝ} (hp : 1 < p) {Ω : Set (Sp 3)} {f : ℕ → Sp 3 → E} {g : Sp 3 → E}
    (h : WeakLpTendsto (ENNReal.ofReal p) Ω f g)
    (hf : ∀ j, MemLp (f j) (ENNReal.ofReal p) (volume.restrict Ω)) (ℓ : ι → E →L[ℝ] ℝ)
    (hℓ : ∀ v, ‖v‖ ≤ ∑ i, ‖ℓ i v‖) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j, eLpNorm (f j) (ENNReal.ofReal p) (volume.restrict Ω) ≤ C := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have h1 : ∀ i, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ j, eLpNorm (fun x => ℓ i (f j x)) (ENNReal.ofReal p) (volume.restrict Ω) ≤ C := by
    intro i
    refine exists_eLpNorm_le_of_weak hpq (fun j => (ℓ i).comp_memLp' (hf j))
      (L := fun k => ∫ x in Ω, k x * ℓ i (g x)) fun k hk => ?_
    have := h _ (fun x => k x • ℓ i) (holder_ofReal hpq)
      ((ContinuousLinearMap.toSpanSingleton ℝ (ℓ i)).comp_memLp' hk)
    simpa using this
  choose C hC hC' using h1
  refine ⟨∑ i, C i, ENNReal.sum_ne_top.2 fun i _ => hC i, fun j => ?_⟩
  calc eLpNorm (f j) (ENNReal.ofReal p) (volume.restrict Ω)
      ≤ eLpNorm (∑ i, fun x => ‖ℓ i (f j x)‖) (ENNReal.ofReal p) (volume.restrict Ω) := by
        refine eLpNorm_mono_real fun x => ?_
        simpa using hℓ (f j x)
    _ ≤ ∑ i, eLpNorm (fun x => ‖ℓ i (f j x)‖) (ENNReal.ofReal p) (volume.restrict Ω) :=
        eLpNorm_sum_le (fun i _ => ((ℓ i).comp_memLp' (hf j)).1.norm) (by simpa using hp.le)
    _ ≤ ∑ i, C i := Finset.sum_le_sum fun i _ => by
        rw [eLpNorm_norm (fun x => ℓ i (f j x))]; exact hC' i j

theorem norm_le_sum_coord (v : Tgt 3) :
    ‖v‖ ≤ ∑ i, ‖(ContinuousLinearMap.proj i : Tgt 3 →L[ℝ] ℝ) v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    Finset.single_le_sum (f := fun i => ‖v i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)

/-- The entries of a matrix. -/
noncomputable def entry (ik : Fin 3 × Fin 3) : Mat 3 3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj ik.1).comp (ContinuousLinearMap.apply ℝ (Tgt 3) (Pi.single ik.2 1))

theorem norm_le_sum_entry (A : Mat 3 3) : ‖A‖ ≤ ∑ ik, ‖entry ik A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h : A v i = ∑ k, v k * entry (i, k) A := by
    conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Sp 3) from by
      funext l; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, Finset.sum_apply]
    simp [entry]
  rw [h]
  calc ‖∑ k, v k * entry (i, k) A‖ ≤ ∑ k, ‖entry (i, k) A‖ * ‖v‖ :=
        norm_sum_le_of_le _ fun k _ => by
          rw [norm_mul, mul_comm]; gcongr; exact norm_le_pi_norm v k
    _ = (∑ k, ‖entry (i, k) A‖) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ _ := by
        gcongr
        rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun i => ∑ k, ‖entry (i, k) A‖)
          (fun i _ => by positivity) (Finset.mem_univ i)

section Main

variable {p : ℝ} {Ω : Set (Sp 3)} {φ : W1p 3 3 (ENNReal.ofReal p) Ω}
  {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}

theorem WeakW1pTendsto.exists_bound (hp : 1 < p) (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      (∀ j, eLpNorm (u j).toFun (ENNReal.ofReal p) (volume.restrict Ω) ≤ C) ∧
      ∀ j, eLpNorm (u j).grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ C := by
  obtain ⟨C, hC, h1⟩ := hw.1.exists_bound hp (fun j => (u j).memLp) _ norm_le_sum_coord
  obtain ⟨D, hD, h2⟩ := hw.2.exists_bound hp (fun j => (u j).memLp_grad) _ norm_le_sum_entry
  exact ⟨max C D, by simp [hC, hD], fun j => (h1 j).trans (le_max_left _ _),
    fun j => (h2 j).trans (le_max_right _ _)⟩

/-- Convergence of the determinants tested with a smooth function with compact support in `Ω`. -/
theorem tendsto_integral_smooth_mul_det (hp : 3 < p) (hΩ : IsOpen Ω)
    (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) {ψ : Sp 3 → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    Tendsto (fun j => ∫ x, ψ x * (gradM (u j) x).det) atTop
      (𝓝 (∫ x, ψ x * (gradM φ x).det)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using (by linarith : (1 : ℝ) ≤ p)
  have hp3 : (3 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    have := ENNReal.ofReal_le_ofReal hp.le
    simpa using this
  obtain ⟨C, hC, hC1, hC2⟩ := hw.exists_bound (by linarith)
  obtain ⟨χ, χ1, χ2, χ3, χ4, χ5⟩ := exists_cutoff hψc hΩ hψs
  have hdc : Continuous (fderiv ℝ χ) := χ1.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := hdc.bounded_above_of_compact_support (χ2.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have χz : ∀ y ∉ tsupport χ, χ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have χz' : ∀ y ∉ tsupport χ, fderiv ℝ χ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (tsupport_fderiv_subset ℝ h)
  obtain ⟨D1, hD1, B1⟩ := exists_L3_bound hp3 χ2 χ3 1
  obtain ⟨D2, hD2, B2⟩ := exists_L3_bound hp3 χ2 χ3 M
  -- the localized components
  let a : W1p 3 3 (ENNReal.ofReal p) Ω → Fin 3 → Sp 3 → Tgt 1 :=
    fun v i y => χ y • cP i (v.toFun y)
  let G1 : W1p 3 3 (ENNReal.ofReal p) Ω → Fin 3 → Sp 3 → Mat 1 3 :=
    fun v i y => χ y • (cP i).comp (v.grad y)
  let G2 : W1p 3 3 (ENNReal.ofReal p) Ω → Fin 3 → Sp 3 → Mat 1 3 :=
    fun v i y => (fderiv ℝ χ y).smulRight (cP i (v.toFun y))
  have ma : ∀ (v : W1p 3 3 (ENNReal.ofReal p) Ω) (i : Fin 3),
      MemLp (fun y => cP i (v.toFun y)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun v i => (cP i).comp_memLp' v.memLp
  have mg : ∀ v : W1p 3 3 (ENNReal.ofReal p) Ω, ∀ i,
      MemLp (fun y => (cP i).comp (v.grad y)) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun v i => ((ContinuousLinearMap.compL ℝ (Sp 3) (Tgt 3) (Tgt 1)) (cP i)).comp_memLp'
      v.memLp_grad
  have ba := fun (v : W1p 3 3 (ENNReal.ofReal p) Ω) (i : Fin 3) => B1 v.toFun (a v i) v.memLp
    (χ1.continuous.aestronglyMeasurable.smul (ma v i).1)
    (fun y => by
      simp only [a, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ4 y).1]
      exact mul_le_mul (χ4 y).2 (norm_cP_le i _) (norm_nonneg _) zero_le_one)
    (fun y hy => by simp [a, χz y hy])
  have b1 := fun (v : W1p 3 3 (ENNReal.ofReal p) Ω) (i : Fin 3) => B1 v.grad (G1 v i) v.memLp_grad
    (χ1.continuous.aestronglyMeasurable.smul (mg v i).1)
    (fun y => by
      simp only [G1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ4 y).1]
      exact mul_le_mul (χ4 y).2 (norm_cP_comp_le i _) (norm_nonneg _) zero_le_one)
    (fun y hy => by simp [G1, χz y hy])
  have b2 := fun (v : W1p 3 3 (ENNReal.ofReal p) Ω) (i : Fin 3) => B2 v.toFun (G2 v i) v.memLp
    (aestronglyMeasurable_smulRight hdc (ma v i).1)
    (fun y => by
      simp only [G2, ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hM y) (norm_cP_le i _) (norm_nonneg _) hM0)
    (fun y hy => by simp only [G2, χz' y hy]; ext; simp)
  have hW : ∀ v i, IsW3 (tsupport χ) (a v i) (fun y => G1 v i y + G2 v i y) := fun v i =>
    ⟨(ba v i).1, (b1 v i).1.add (b2 v i).1,
      HasWeakGrad.smul_cutoff hp1 (ma v i) (mg v i)
        (HasWeakGrad.comp_left hp1 v.memLp v.memLp_grad v.weak (cP i)) χ1 χ3,
      tsupport_smul_subset_left χ _⟩
  -- a common bound
  set C' := max C (max (eLpNorm φ.toFun (ENNReal.ofReal p) (volume.restrict Ω))
    (eLpNorm φ.grad (ENNReal.ofReal p) (volume.restrict Ω))) with hC'
  have hC't : C' ≠ ⊤ := by simp [hC', hC, φ.memLp.2.ne, φ.memLp_grad.2.ne]
  set D := D1 * C' + D2 * C' with hDd
  have hDt : D ≠ ⊤ := by finiteness
  have bg : ∀ v : W1p 3 3 (ENNReal.ofReal p) Ω,
      eLpNorm v.toFun (ENNReal.ofReal p) (volume.restrict Ω) ≤ C' →
      eLpNorm v.grad (ENNReal.ofReal p) (volume.restrict Ω) ≤ C' → ∀ i,
      eLpNorm (a v i) 3 volume ≤ D ∧ eLpNorm (fun y => G1 v i y + G2 v i y) 3 volume ≤ D := by
    intro v h1 h2 i
    refine ⟨((ba v i).2.trans (by gcongr)).trans le_self_add, ?_⟩
    refine (eLpNorm_add_le (b1 v i).1.1 (b2 v i).1.1 (by norm_num)).trans (add_le_add ?_ ?_)
    · exact (b1 v i).2.trans (by gcongr)
    · exact (b2 v i).2.trans (by gcongr)
  have bu := fun j => bg (u j) ((hC1 j).trans (le_max_left _ _)) ((hC2 j).trans (le_max_left _ _))
  have bφ := bg φ ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  -- strong convergence of the components
  have hs : ∀ i, Tendsto (fun j => eLpNorm (fun x => a (u j) i x - a φ i x) 3 volume) atTop
      (𝓝 0) := by
    intro i
    have hd := fun j => isW3_sub (isClosed_tsupport χ) (hW (u j) i) (hW φ i)
    refine tendsto_eLpNorm_of_weak (fun j => (hd j).memLp) (fun j => (hd j).memLp_grad)
      (fun j => (hd j).weak) χ2 (fun j => (hd j).supp) (B := D + D) (by finiteness) ?_ ?_ ?_
    · exact fun j => (eLpNorm_sub_le (ba _ _).1.1 (ba _ _).1.1 (by norm_num)).trans
        (add_le_add (bu j i).1 (bφ i).1)
    · exact fun j => (eLpNorm_sub_le (hW _ _).memLp_grad.1 (hW _ _).memLp_grad.1
        (by norm_num)).trans (add_le_add (bu j i).2 (bφ i).2)
    · intro k hk hkc
      rw [tendsto_pi_nhds]
      intro l
      have hpq := Real.HolderConjugate.conjExponent (by linarith : 1 < p)
      have hkχ : MemLp (fun x => k x * χ x) (ENNReal.ofReal p.conjExponent) (volume.restrict Ω) :=
        ((hk.mul χ1.continuous).memLp_of_hasCompactSupport hkc.mul_right).restrict Ω
      have h1 := hw.1 _ (fun x => (k x * χ x) • (ContinuousLinearMap.proj i : Tgt 3 →L[ℝ] ℝ))
        (holder_ofReal hpq) ((ContinuousLinearMap.toSpanSingleton ℝ _).comp_memLp' hkχ)
      have h2 := h1.sub_const (∫ x in Ω, (k x * χ x) • φ.toFun x i)
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
        sub_self] at h2
      rw [Pi.zero_apply]
      refine h2.congr fun j => ?_
      have ci : ∀ v : W1p 3 3 (ENNReal.ofReal p) Ω, (∫ y, k y • a v i y) l
          = ∫ x in Ω, (k x * χ x) • v.toFun x i := by
        intro v
        have i1 : Integrable fun y => (k y * χ y) • cP i (v.toFun y) :=
          integrable_smul_of_tsupport hp1 (hk.mul χ1.continuous) hkc.mul_right
            (tsupport_mul_subset_right.trans χ3) (ma v i)
        have e1 : (fun y => k y • a v i y) = fun y => (k y * χ y) • cP i (v.toFun y) := by
          funext y; simp only [a, smul_smul]
        rw [e1]
        have := (ContinuousLinearMap.proj l : Tgt 1 →L[ℝ] ℝ).integral_comp_comm i1
        rw [ContinuousLinearMap.proj_apply] at this
        rw [← this, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
        · rfl
        · intro y hy
          simp [χz y fun h => hy (χ3 h)]
      rw [← ci, ← ci]
      have ii : ∀ v : W1p 3 3 (ENNReal.ofReal p) Ω, Integrable fun y => k y • a v i y := by
        intro v
        have := integrable_smul_of_tsupport (Ω := univ) (p := 3) (by norm_num) hk hkc
          (subset_univ _) (f := a v i) (by simpa using (ba v i).1)
        exact this
      simp only [smul_sub]
      rw [integral_sub (ii _) (ii _), Pi.sub_apply]
  have h := tendsto_integral_smul_det3 χ2 (fun j i => hW (u j) i) (fun i => hW φ i) hDt
    (fun j i => (bu j i).2) (fun i => (bφ i).2) hs hψ hψc
  have e : ∀ v : W1p 3 3 (ENNReal.ofReal p) Ω,
      (∫ x, ψ x * det3 (row (G1 v 0 x + G2 v 0 x)) (row (G1 v 1 x + G2 v 1 x))
        (row (G1 v 2 x + G2 v 2 x))) = ∫ x, ψ x * (gradM v x).det := by
    intro v
    congr 1; funext x
    by_cases hx : x ∈ tsupport ψ
    · have h1 : ∀ᶠ y in 𝓝 x, χ y = 1 := χ5.filter_mono (nhds_le_nhdsSet hx)
      have h2 : fderiv ℝ χ x = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq (f₁ := χ) (f := fun _ => (1 : ℝ)) h1]
        simp
      have h3 : ∀ i, G1 v i x + G2 v i x = (cP i).comp (v.grad x) := by
        intro i
        simp only [G1, G2, h1.self_of_nhds, h2, one_smul]
        ext; simp
      rw [h3, h3, h3, det_gradM_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  simp_rw [e] at h
  exact h

end Main

end DetCofPos
