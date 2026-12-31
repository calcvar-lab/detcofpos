import DetCofPos.Analysis.WLoc
import DetCofPos.External.WeakDeterminant

/-!
# The Piola identity for Sobolev maps

For a linear map `L` of `ℝ³`, `cofv j L` is the `j`-th column of the adjugate of its matrix, so
`L (cofv j L) = det L • e_j`.

* `piola_smooth`: for smooth maps, `cofv j (Du)` has zero divergence.
* `piola_identity`: for `u, ψ ∈ W^{1,r}_loc`, continuous, `r ≥ 3`, a smooth function `G` and a
  cut-off function `χ`,
  `∫ G(u) D(χψ)(cofv j (Du)) + ∫ det Du ∂_jG(u) χψ = 0`.

This identity gives the degree formula, the regularity of an inverse map, and the sign of the
Jacobian. It is proved by smooth approximation from `integral_det3_smooth`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-! ### Linear algebra -/

/-- The matrix of a linear map of `ℝ³`. -/
noncomputable def mt (L : Mat 3 3) : M3 := LinearMap.toMatrix' (L : Sp 3 →ₗ[ℝ] Tgt 3)

theorem mt_apply (L : Mat 3 3) (i k : Fin 3) : mt L i k = L (Pi.single k 1) i := by
  simp [mt, LinearMap.toMatrix'_apply]

theorem det_mt (L : Mat 3 3) : (mt L).det = L.det := LinearMap.det_toMatrix' _

theorem mulVec_mt (L : Mat 3 3) (v : Sp 3) : (mt L).mulVec v = L v :=
  LinearMap.toMatrix'_mulVec _ _

/-- The `j`-th column of the adjugate of the matrix of `L`. -/
noncomputable def cofv (j : Fin 3) (L : Mat 3 3) : Sp 3 := fun i => (mt L).adjugate i j

theorem apply_cofv (j : Fin 3) (L : Mat 3 3) : L (cofv j L) = L.det • Pi.single j 1 := by
  rw [← mulVec_mt]
  funext i
  have h := congrFun (congrFun (Matrix.mul_adjugate (mt L)) i) j
  rw [Matrix.mul_apply] at h
  change ∑ k, mt L i k * (mt L).adjugate k j = _
  rw [h, det_mt, Matrix.smul_apply, Pi.smul_apply, Matrix.one_apply, Pi.single_apply]

/-- `A (cofv j L)` is a determinant of three rows. -/
theorem apply_cofv_eq_det3 (j : Fin 3) (L : Mat 3 3) (A : Mat 1 3) :
    A (cofv j L) 0 = det3 (row A) (row ((cP (j + 1)).comp L)) (row ((cP (j + 2)).comp L)) := by
  have h1 : A (cofv j L) 0 = ∑ i, cofv j L i * row A i := by
    conv_lhs => rw [pi_eq_sum_univ' (cofv j L)]
    simp [map_sum, row, Finset.sum_apply]
  have h2 : ∀ i k, row ((cP i).comp L) k = mt L i k := fun i k => by rw [mt_apply]; rfl
  rw [h1]
  simp only [cofv, Matrix.adjugate_fin_three, det3, h2, Fin.sum_univ_three]
  fin_cases j <;> simp <;> ring

theorem det_eq_det3 (L : Mat 3 3) : L.det = det3 (row ((cP 0).comp L)) (row ((cP 1).comp L))
    (row ((cP 2).comp L)) := by
  have h2 : ∀ i k, row ((cP i).comp L) k = mt L i k := fun i k => by rw [mt_apply]; rfl
  rw [← det_mt, Matrix.det_fin_three]
  simp only [det3, h2]
  ring

theorem continuous_mt : Continuous mt :=
  continuous_matrix fun i k => by simp only [mt_apply]; fun_prop

theorem continuous_cofv (j : Fin 3) : Continuous (cofv j) :=
  continuous_pi fun i => (continuous_mt.matrix_adjugate).matrix_elem i j

theorem continuous_clmDet : Continuous fun L : Mat 3 3 => L.det := by
  simp only [← det_mt]; exact continuous_mt.matrix_det

/-! ### Smooth maps -/

theorem fderiv_cP {u : Sp 3 → Tgt 3} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (i : Fin 3) (x : Sp 3) :
    fderiv ℝ (fun y => cP i (u y)) x = (cP i).comp (fderiv ℝ u x) :=
  ((cP i).hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt).fderiv

/-- For a smooth map `u`, the field `cofv j (Du)` has zero divergence. -/
theorem piola_smooth {Φ : Sp 3 → Tgt 1} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hc : HasCompactSupport Φ)
    {u : Sp 3 → Tgt 3} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (j : Fin 3) :
    ∫ x, fderiv ℝ Φ x (cofv j (fderiv ℝ u x)) 0 = 0 := by
  have h := integral_det3_smooth hΦ hc ((cP (j + 1)).contDiff.comp hu)
    ((cP (j + 2)).contDiff.comp hu)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change _ = det3 _ (row (fderiv ℝ (fun y => cP (j + 1) (u y)) x))
    (row (fderiv ℝ (fun y => cP (j + 2) (u y)) x))
  rw [fderiv_cP hu, fderiv_cP hu]
  exact apply_cofv_eq_det3 j _ _

/-- The identity for smooth maps, before the passage to the limit. -/
theorem piola_identity_smooth {u : Sp 3 → Tgt 3} (hu : ContDiff ℝ (⊤ : ℕ∞) u) {ψ : Sp 3 → Tgt 1}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {G : Tgt 3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {χ : Sp 3 → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : HasCompactSupport χ) (j : Fin 3) :
    ∫ x, (G (u x) * χ x * fderiv ℝ ψ x (cofv j (fderiv ℝ u x)) 0
      + G (u x) * ψ x 0 * fderiv ℝ χ x (cofv j (fderiv ℝ u x))
      + fderiv ℝ G (u x) (Pi.single j 1) * χ x * ψ x 0 * (fderiv ℝ u x).det) = 0 := by
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) fun x => (G (u x) * χ x) • ψ x := ((hG.comp hu).mul hχ).smul hψ
  have hΦc : HasCompactSupport fun x => (G (u x) * χ x) • ψ x := (hc.mul_left).smul_right
  rw [← piola_smooth hΦ hΦc hu j]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have d1 := (hu.differentiable (by simp) x).hasFDerivAt
  have d2 := (hψ.differentiable (by simp) x).hasFDerivAt
  have d3 := (hG.differentiable (by simp) (u x)).hasFDerivAt
  have d4 := (hχ.differentiable (by simp) x).hasFDerivAt
  have d := (((d3.comp x d1).mul d4).smul d2).fderiv
  have e : fderiv ℝ (fun x => (G (u x) * χ x) • ψ x) x = _ := d
  simp only [e, add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, smul_eq_mul,
    apply_cofv, map_smul]
  ring

/-! ### Passage to the limit -/

/-- Uniform convergence of `Φ (x, wₙ x)` on a compact set. -/
theorem tendstoUniformlyOn_comp {X E F : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [ProperSpace E] [PseudoMetricSpace F] {S : Set X} (hS : IsCompact S) {w : X → E}
    (hw : ContinuousOn w S) {wn : ℕ → X → E} (h : TendstoUniformlyOn wn w atTop S)
    {Φ : X × E → F} (hΦ : Continuous Φ) :
    TendstoUniformlyOn (fun n x => Φ (x, wn n x)) (fun x => Φ (x, w x)) atTop S := by
  have hC : IsCompact (S ×ˢ cthickening 1 (w '' S)) :=
    hS.prod (hS.image_of_continuousOn hw).cthickening
  have hu := hC.uniformContinuousOn_of_continuous hΦ.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (min δ 1) (lt_min hδ one_pos)] with n hn x hx
  have h1 := hn x hx
  refine H _ ⟨hx, self_subset_cthickening _ (mem_image_of_mem w hx)⟩ _ ⟨hx, ?_⟩ ?_
  · refine mem_cthickening_of_dist_le _ (w x) 1 _ (mem_image_of_mem w hx) ?_
    rw [dist_comm]
    exact (h1.trans_le (min_le_right _ _)).le
  · rw [Prod.dist_eq, dist_self, max_lt_iff]
    exact ⟨hδ, h1.trans_le (min_le_left _ _)⟩

/-- Product of a uniformly convergent bounded factor and of a sequence converging in `L³`. -/
theorem tendsto_eLpNorm_smul {S : Set (Sp 3)} (hS : MeasurableSet S) {mn : ℕ → Sp 3 → ℝ}
    {m0 : Sp 3 → ℝ} (hmn : ∀ n, AEStronglyMeasurable (mn n) (volume.restrict S))
    (hm0 : AEStronglyMeasurable m0 (volume.restrict S)) {C : ℝ} (hC : ∀ x ∈ S, ‖m0 x‖ ≤ C)
    (hu : TendstoUniformlyOn mn m0 atTop S) {an : ℕ → Sp 3 → Fin 3 → ℝ} {a : Sp 3 → Fin 3 → ℝ}
    (han : ∀ n, MemLp (an n) 3 (volume.restrict S)) (ha : MemLp a 3 (volume.restrict S))
    (hl : Tendsto (fun n => eLpNorm (fun x => an n x - a x) 3 (volume.restrict S)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => mn n x • an n x - m0 x • a x) 3 (volume.restrict S))
      atTop (𝓝 0) := by
  set μ := volume.restrict S
  have hmem : ∀ᵐ x ∂μ, x ∈ S := ae_restrict_mem hS
  -- first piece
  have t1 : Tendsto (fun n => eLpNorm (fun x => mn n x • (an n x - a x)) 3 μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal (C + 1)
        * eLpNorm (fun x => an n x - a x) 3 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hl (Or.inr (ENNReal.ofReal_ne_top (r := C + 1)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with n hn
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmem.mono fun x hx => ?_) 3
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h2 := hn x hx
    rw [dist_comm, dist_eq_norm] at h2
    calc ‖mn n x‖ = ‖m0 x + (mn n x - m0 x)‖ := by rw [add_sub_cancel]
      _ ≤ C + 1 := (norm_add_le _ _).trans (add_le_add (hC x hx) h2.le)
  -- second piece
  have t2 : Tendsto (fun n => eLpNorm (fun x => (mn n x - m0 x) • a x) 3 μ) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h0 : Tendsto (fun η : ℝ => ENNReal.ofReal η * eLpNorm a 3 μ) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr ha.2.ne)
    obtain ⟨η, hη, hηp⟩ := ((h0.eventually (ge_mem_nhds hε)).and self_mem_nhdsWithin).exists
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu η hηp] with n hn
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hmem.mono fun x hx => ?_) 3).trans hη
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h2 := hn x hx
    rw [dist_comm, dist_eq_norm] at h2
    exact h2.le
  have t3 := t1.add t2
  rw [add_zero] at t3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t3 (fun _ => zero_le)
    fun n => ?_
  have e : (fun x => mn n x • an n x - m0 x • a x)
      = (fun x => mn n x • (an n x - a x)) + fun x => (mn n x - m0 x) • a x := by
    funext x; simp only [Pi.add_apply]; module
  change eLpNorm (fun x => mn n x • an n x - m0 x • a x) 3 μ ≤ _
  rw [e]
  exact eLpNorm_add_le ((hmn n).smul ((han n).1.sub ha.1)) (((hmn n).sub hm0).smul ha.1)
    (by norm_num)

theorem det3_smul (m : ℝ) (a b c : Fin 3 → ℝ) : det3 (m • a) b c = m * det3 a b c := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

/-- Convergence of `∫ mₙ det (aₙ, bₙ, cₙ)`. -/
theorem tendsto_integral_mul_det3 {S : Set (Sp 3)} (hS : MeasurableSet S) {mn : ℕ → Sp 3 → ℝ}
    {m0 : Sp 3 → ℝ} (hmn : ∀ n, AEStronglyMeasurable (mn n) (volume.restrict S))
    (hmb : ∀ n, ∃ C, ∀ x ∈ S, ‖mn n x‖ ≤ C)
    (hm0 : AEStronglyMeasurable m0 (volume.restrict S)) {C : ℝ} (hC : ∀ x ∈ S, ‖m0 x‖ ≤ C)
    (hu : TendstoUniformlyOn mn m0 atTop S) {an bn cn : ℕ → Sp 3 → Fin 3 → ℝ}
    {a b c : Sp 3 → Fin 3 → ℝ}
    (han : ∀ n, MemLp (an n) 3 (volume.restrict S)) (ha : MemLp a 3 (volume.restrict S))
    (hbn : ∀ n, MemLp (bn n) 3 (volume.restrict S)) (hb : MemLp b 3 (volume.restrict S))
    (hcn : ∀ n, MemLp (cn n) 3 (volume.restrict S)) (hc : MemLp c 3 (volume.restrict S))
    (la : Tendsto (fun n => eLpNorm (fun x => an n x - a x) 3 (volume.restrict S)) atTop (𝓝 0))
    (lb : Tendsto (fun n => eLpNorm (fun x => bn n x - b x) 3 (volume.restrict S)) atTop (𝓝 0))
    (lc : Tendsto (fun n => eLpNorm (fun x => cn n x - c x) 3 (volume.restrict S)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in S, mn n x * det3 (an n x) (bn n x) (cn n x)) atTop
      (𝓝 (∫ x in S, m0 x * det3 (a x) (b x) (c x))) := by
  have hbd : ∀ {k : Sp 3 → ℝ} {f : Sp 3 → Fin 3 → ℝ},
      AEStronglyMeasurable k (volume.restrict S) → (∃ C, ∀ x ∈ S, ‖k x‖ ≤ C) →
      MemLp f 3 (volume.restrict S) → MemLp (fun x => k x • f x) 3 (volume.restrict S) := by
    rintro k f hk ⟨D, hD⟩ hf
    refine hf.of_le_mul (c := D) (hk.smul hf.1) ((ae_restrict_mem hS).mono fun x hx => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _)
  have h := tendsto_integral_det3 (fun n => hbd (hmn n) (hmb n) (han n)) hbn hcn
    (hbd hm0 ⟨C, hC⟩ ha) hb hc (tendsto_eLpNorm_smul hS hmn hm0 hC hu han ha la) lb lc
  simpa only [det3_smul] using h

section Sobolev

variable {r : ℝ≥0∞} [hr : Fact (1 < r)] [hrt : Fact (r ≠ ⊤)] {Ω : Set (Sp 3)}

theorem continuous_rowcP (i : Fin 3) : Continuous fun L : Mat 3 3 => row ((cP i).comp L) := by
  unfold row; fun_prop

theorem rowcP_sub (i : Fin 3) (A B : Mat 3 3) :
    row ((cP i).comp (A - B)) = row ((cP i).comp A) - row ((cP i).comp B) := by
  funext k; simp [row]

theorem norm_rowcP_le (i : Fin 3) (A : Mat 3 3) : ‖row ((cP i).comp A)‖ ≤ ‖A‖ :=
  (norm_row_le _).trans (norm_cP_comp_le i A)

omit hr hrt in
/-- The rows of a gradient, in `L³` of a compact set. -/
theorem memLp_rowcP (hr3 : 3 ≤ r) {S : Set (Sp 3)} (hS : IsCompact S) {g : Sp 3 → Mat 3 3}
    (hg : MemLp g r (volume.restrict S)) (i : Fin 3) :
    MemLp (fun x => row ((cP i).comp (g x))) 3 (volume.restrict S) := by
  have := isFiniteMeasure_compact hS
  exact (hg.mono_exponent hr3).mono ((continuous_rowcP i).comp_aestronglyMeasurable hg.1)
    (Eventually.of_forall fun x => norm_rowcP_le i _)

omit hr hrt in
/-- Convergence in `Lʳ` gives convergence in `L³` on a compact set. -/
theorem tendsto_L3_of_Lr {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (hr3 : 3 ≤ r) {S : Set (Sp 3)} (hS : IsCompact S) {f : ℕ → Sp 3 → E} {k : ℕ → Sp 3 → F}
    (hf : ∀ n, AEStronglyMeasurable (f n) (volume.restrict S)) (hle : ∀ n x, ‖k n x‖ ≤ ‖f n x‖)
    (h : Tendsto (fun n => eLpNorm (f n) r (volume.restrict S)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (k n) 3 (volume.restrict S)) atTop (𝓝 0) := by
  have := isFiniteMeasure_compact hS
  set c : ℝ≥0∞ := volume.restrict S univ ^ (1 / (3 : ℝ≥0∞).toReal - 1 / r.toReal)
  have hc : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_ne_top _ _)
    rcases eq_or_ne r ⊤ with rfl | hrt
    · simp
    · have h3 : (3 : ℝ≥0∞).toReal ≤ r.toReal := ENNReal.toReal_mono hrt hr3
      exact sub_nonneg.2 (one_div_le_one_div_of_le (by norm_num) h3)
  have h1 : Tendsto (fun n => eLpNorm (f n) r (volume.restrict S) * c) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  exact (eLpNorm_mono (hle n)).trans (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr3 (hf n))

/-- **The Piola identity for Sobolev maps.** -/
theorem piola_identity (hr3 : 3 ≤ r) (hΩ : IsOpen Ω) {u : Sp 3 → Tgt 3} {Du : Sp 3 → Mat 3 3}
    (hu : WLoc r Ω u Du) {ψ : Sp 3 → Tgt 1} {Dψ : Sp 3 → Mat 1 3} (hψ : WLoc r Ω ψ Dψ)
    {G : Tgt 3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {χ : Sp 3 → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (j : Fin 3) :
    (∫ x in tsupport χ, G (u x) * χ x * Dψ x (cofv j (Du x)) 0)
      + (∫ x in tsupport χ, G (u x) * ψ x 0 * fderiv ℝ χ x (cofv j (Du x)))
      + (∫ x in tsupport χ, fderiv ℝ G (u x) (Pi.single j 1) * χ x * ψ x 0 * (Du x).det) = 0 := by
  set S := tsupport χ with hSdef
  have hS : IsCompact S := hc.isCompact
  have hSm : MeasurableSet S := hS.measurableSet
  obtain ⟨un, u1, -, u3, u4⟩ := hu.exists_approx hΩ hS hs
  obtain ⟨ψn, p1, -, p3, p4⟩ := hψ.exists_approx hΩ hS hs
  have hw : ContinuousOn (fun x => (u x, ψ x)) S := (hu.cont.mono hs).prodMk (hψ.cont.mono hs)
  have hwn : TendstoUniformlyOn (fun n x => (un n x, ψn n x)) (fun x => (u x, ψ x)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at u3 p3 ⊢
    intro ε hε
    filter_upwards [u3 ε hε, p3 ε hε] with n h1 h2 x hx
    rw [Prod.dist_eq]
    exact max_lt (h1 x hx) (h2 x hx)
  have cGd : Continuous fun a : Tgt 3 => fderiv ℝ G a (Pi.single j 1) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have cχd : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have cun : ∀ n, Continuous (fderiv ℝ (un n)) := fun n => (u1 n).continuous_fderiv (by simp)
  have cψn : ∀ n, Continuous (fderiv ℝ (ψn n)) := fun n => (p1 n).continuous_fderiv (by simp)
  -- the rows of the gradients
  have mu := memLp_rowcP hr3 hS (hu.memLp S hs hS)
  have mun : ∀ (i : Fin 3) n, MemLp (fun x => row ((cP i).comp (fderiv ℝ (un n) x))) 3
      (volume.restrict S) := fun i n =>
    memLp_of_continuousOn hS ((continuous_rowcP i).comp (cun n)).continuousOn
  have lu : ∀ i : Fin 3, Tendsto (fun n => eLpNorm (fun x => row ((cP i).comp (fderiv ℝ (un n) x))
      - row ((cP i).comp (Du x))) 3 (volume.restrict S)) atTop (𝓝 0) := fun i =>
    tendsto_L3_of_Lr hr3 hS (fun n => (cun n).aestronglyMeasurable.sub (hu.memLp S hs hS).1)
      (fun n x => by rw [← rowcP_sub]; exact norm_rowcP_le i _) u4
  have mψ : MemLp (fun x => row (Dψ x)) 3 (volume.restrict S) := by
    have := isFiniteMeasure_compact hS
    exact memLp_row ((hψ.memLp S hs hS).mono_exponent hr3)
  have mψn : ∀ n, MemLp (fun x => row (fderiv ℝ (ψn n) x)) 3 (volume.restrict S) := fun n =>
    memLp_of_continuousOn hS (continuous_row.comp (cψn n)).continuousOn
  have lψ : Tendsto (fun n => eLpNorm (fun x => row (fderiv ℝ (ψn n) x) - row (Dψ x)) 3
      (volume.restrict S)) atTop (𝓝 0) :=
    tendsto_L3_of_Lr hr3 hS (fun n => (cψn n).aestronglyMeasurable.sub (hψ.memLp S hs hS).1)
      (fun n x => by rw [← row_sub]; exact norm_row_le _) p4
  -- the gradient of the cut-off function, as a map into `ℝ¹`
  set X : Sp 3 → Mat 1 3 := fun x => ContinuousLinearMap.pi fun _ => fderiv ℝ χ x with hX
  have cX : Continuous fun x => row (X x) := continuous_pi fun k => cχd.clm_apply continuous_const
  have mX : MemLp (fun x => row (X x)) 3 (volume.restrict S) :=
    memLp_of_continuousOn hS cX.continuousOn
  have lX : Tendsto (fun _ : ℕ => eLpNorm (fun x => row (X x) - row (X x)) 3
      (volume.restrict S)) atTop (𝓝 0) := by simp
  -- the multipliers
  have key : ∀ (Φ : Sp 3 × Tgt 3 × Tgt 1 → ℝ), Continuous Φ →
      ∀ {an bn cn : ℕ → Sp 3 → Fin 3 → ℝ} {a b c : Sp 3 → Fin 3 → ℝ},
      (∀ n, MemLp (an n) 3 (volume.restrict S)) → MemLp a 3 (volume.restrict S) →
      (∀ n, MemLp (bn n) 3 (volume.restrict S)) → MemLp b 3 (volume.restrict S) →
      (∀ n, MemLp (cn n) 3 (volume.restrict S)) → MemLp c 3 (volume.restrict S) →
      Tendsto (fun n => eLpNorm (fun x => an n x - a x) 3 (volume.restrict S)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun x => bn n x - b x) 3 (volume.restrict S)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun x => cn n x - c x) 3 (volume.restrict S)) atTop (𝓝 0) →
      Tendsto (fun n => ∫ x in S, Φ (x, un n x, ψn n x) * det3 (an n x) (bn n x) (cn n x)) atTop
        (𝓝 (∫ x in S, Φ (x, u x, ψ x) * det3 (a x) (b x) (c x))) := by
    intro Φ hΦ an bn cn a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
    have c0 : ContinuousOn (fun x => Φ (x, u x, ψ x)) S :=
      hΦ.comp_continuousOn (continuousOn_id.prodMk hw)
    have cn' : ∀ n, Continuous fun x => Φ (x, un n x, ψn n x) := fun n =>
      hΦ.comp (continuous_id.prodMk ((u1 n).continuous.prodMk (p1 n).continuous))
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn c0
    exact tendsto_integral_mul_det3 hSm (fun n => (cn' n).aestronglyMeasurable)
      (fun n => hS.exists_bound_of_continuousOn (cn' n).continuousOn)
      (c0.aestronglyMeasurable hSm) hC (tendstoUniformlyOn_comp hS hw hwn hΦ)
      h1 h2 h3 h4 h5 h6 h7 h8 h9
  have t1 := key (fun q => G q.2.1 * χ q.1) (by
    have := hG.continuous; have := hχ.continuous; fun_prop)
    mψn mψ (mun (j + 1)) (mu (j + 1)) (mun (j + 2)) (mu (j + 2)) lψ (lu (j + 1)) (lu (j + 2))
  have t2 := key (fun q => G q.2.1 * q.2.2 0) (by have := hG.continuous; fun_prop)
    (fun _ => mX) mX (mun (j + 1)) (mu (j + 1)) (mun (j + 2)) (mu (j + 2)) lX (lu (j + 1))
    (lu (j + 2))
  have t3 := key (fun q => fderiv ℝ G q.2.1 (Pi.single j 1) * χ q.1 * q.2.2 0)
    (by have := hχ.continuous; fun_prop) (mun 0) (mu 0) (mun 1) (mu 1) (mun 2) (mu 2)
    (lu 0) (lu 1) (lu 2)
  have hXa : ∀ x v, X x v 0 = fderiv ℝ χ x v := fun x v => rfl
  simp only [← apply_cofv_eq_det3, ← det_eq_det3, hXa] at t1 t2 t3
  refine tendsto_nhds_unique ((t1.add t2).add t3) ?_
  -- the identity for smooth maps
  refine tendsto_const_nhds.congr fun n => ?_
  have cc : Continuous fun x => cofv j (fderiv ℝ (un n) x) := (continuous_cofv j).comp (cun n)
  have cd : Continuous fun x => (fderiv ℝ (un n) x).det := continuous_clmDet.comp (cun n)
  have cG' := hG.continuous.comp (u1 n).continuous
  have c1 : Continuous fun x => G (un n x) * χ x
      * fderiv ℝ (ψn n) x (cofv j (fderiv ℝ (un n) x)) 0 :=
    (cG'.mul hχ.continuous).mul ((continuous_apply 0).comp ((cψn n).clm_apply cc))
  have c2 : Continuous fun x => G (un n x) * ψn n x 0
      * fderiv ℝ χ x (cofv j (fderiv ℝ (un n) x)) :=
    (cG'.mul ((continuous_apply 0).comp (p1 n).continuous)).mul (cχd.clm_apply cc)
  have c3 : Continuous fun x => fderiv ℝ G (un n x) (Pi.single j 1) * χ x * ψn n x 0
      * (fderiv ℝ (un n) x).det :=
    (((cGd.comp (u1 n).continuous).mul hχ.continuous).mul
      ((continuous_apply 0).comp (p1 n).continuous)).mul cd
  have i1 := c1.continuousOn.integrableOn_compact (μ := volume) hS
  have i2 := c2.continuousOn.integrableOn_compact (μ := volume) hS
  have i3 := c3.continuousOn.integrableOn_compact (μ := volume) hS
  have h := piola_identity_smooth (u1 n) (p1 n) hG hχ hc j
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun x hx => ?_] at h
  · rw [← h, ← integral_add i1 i2]
    exact integral_add (i1.add i2) i3
  · have h1 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h2 : fderiv ℝ χ x = 0 := by
      by_contra hne
      exact hx (tsupport_fderiv_subset ℝ (subset_tsupport _ hne))
    simp [h1, h2]

end Sobolev

end DetCofPos
