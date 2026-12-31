import DetCofPos.Paper.Trace
import DetCofPos.RT.Uniform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Weak compactness in `W^{1,p}_0(Ω)`

`exists_limit` is the compactness result used in the proof of `co:existence`. A sequence of maps of
`W^{1,p}_0(Ω)`, `p > 3`, with gradients bounded in `Lᵖ`, has a subsequence which converges uniformly
to a map of `W^{1,p}_0(Ω)`. Morrey's inequality and the Arzelà–Ascoli theorem give the uniform
limit. The sequential Banach–Alaoglu theorem in `L²` gives the weak limit of the gradients, and
Young's inequality shows that this limit belongs to `Lᵖ`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff InnerProductSpace

namespace DetCofPos.Paper

/-! ## Weak limits in `L²` -/

section Hilbert

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- A bounded sequence of `L²` has a weakly convergent subsequence. -/
theorem exists_weak_limit_two [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [IsSeparable μ] {G : ℕ → X → E} (hG : ∀ j, MemLp (G j) 2 μ) {R : ℝ}
    (hR : ∀ j, eLpNorm (G j) 2 μ ≤ ENNReal.ofReal R) (hR0 : 0 ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Y : X → E, StronglyMeasurable Y ∧ MemLp Y 2 μ ∧
      ∀ ψ : X → E, MemLp ψ 2 μ →
        Tendsto (fun j => ∫ x, ⟪G (φ j) x, ψ x⟫_ℝ ∂μ) atTop (𝓝 (∫ x, ⟪Y x, ψ x⟫_ℝ ∂μ)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  set x : ℕ → Lp E 2 μ := fun j => (hG j).toLp _ with hx
  set L : ℕ → WeakDual ℝ (Lp E 2 μ) := fun j =>
    WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ (Lp E 2 μ) (x j)) with hL
  have hmem : ∀ j, L j ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (Lp E 2 μ)) R := by
    intro j
    refine (dist_zero_right (InnerProductSpace.toDual ℝ (Lp E 2 μ) (x j))).le.trans ?_
    rw [LinearIsometryEquiv.norm_map, hx, Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hR0 (hR j)
  obtain ⟨l, -, φ, hφ, hl⟩ := WeakDual.isSeqCompact_closedBall ℝ (Lp E 2 μ) 0 R hmem
  set y : Lp E 2 μ := (InnerProductSpace.toDual ℝ (Lp E 2 μ)).symm (WeakDual.toStrongDual l) with hy
  refine ⟨φ, hφ, y, Lp.stronglyMeasurable y, Lp.memLp y, fun ψ hψ => ?_⟩
  have h1 : Tendsto (fun j => (L (φ j)) (hψ.toLp ψ)) atTop (𝓝 (l (hψ.toLp ψ))) :=
    ((WeakDual.eval_continuous (hψ.toLp ψ)).tendsto l).comp hl
  have e1 : ∀ j, (L (φ j)) (hψ.toLp ψ) = ∫ x, ⟪G (φ j) x, ψ x⟫_ℝ ∂μ := fun j => by
    change ⟪x (φ j), hψ.toLp ψ⟫_ℝ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hG (φ j)).coeFn_toLp, hψ.coeFn_toLp] with z h2 h3
    rw [hx]; simp only [h2, h3]
  have e2 : l (hψ.toLp ψ) = ∫ x, ⟪y x, ψ x⟫_ℝ ∂μ := by
    have h2 : l (hψ.toLp ψ) = ⟪y, hψ.toLp ψ⟫_ℝ := by
      rw [hy, InnerProductSpace.toDual_symm_apply]; rfl
    rw [h2, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with z h3
    rw [h3]
  simpa only [e1, e2] using h1

/-- A weak limit of a sequence bounded in `Lᵖ` belongs to `Lᵖ`. -/
theorem memLp_of_weak [IsFiniteMeasure μ] {p : ℝ} (hp : 2 < p) {G : ℕ → X → E}
    (hG : ∀ j, MemLp (G j) 2 μ) (hGp : ∀ j, Integrable (fun x => ‖G j x‖ ^ p) μ) {K : ℝ}
    (hK : ∀ j, ∫ x, ‖G j x‖ ^ p ∂μ ≤ K) {Y : X → E} (hYm : StronglyMeasurable Y)
    (h : ∀ ψ : X → E, MemLp ψ 2 μ →
      Tendsto (fun j => ∫ x, ⟪G j x, ψ x⟫_ℝ ∂μ) atTop (𝓝 (∫ x, ⟪Y x, ψ x⟫_ℝ ∂μ))) :
    MemLp Y (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent (show 1 < p by linarith)
  set q := p.conjExponent with hq
  have hSm : ∀ n : ℕ, MeasurableSet {x | ‖Y x‖ ≤ n} := fun n =>
    hYm.norm.measurable measurableSet_Iic
  have key : ∀ n : ℕ, ∫⁻ x, ({x | ‖Y x‖ ≤ n}.indicator (fun x => ‖Y x‖ₑ ^ p)) x ∂μ ≤
      ENNReal.ofReal K := by
    intro n
    set A := {x | ‖Y x‖ ≤ n} with hA
    set a : X → ℝ := A.indicator fun x => ‖Y x‖ ^ p with ha
    set ψ : X → E := A.indicator fun x => ‖Y x‖ ^ (p - 2) • Y x with hψ
    have ha0 : ∀ x, 0 ≤ a x := fun x => indicator_nonneg (fun _ _ => by positivity) x
    have hψm : StronglyMeasurable ψ :=
      ((hYm.norm.measurable.pow_const (p - 2)).stronglyMeasurable.smul hYm).indicator (hSm n)
    have ham : StronglyMeasurable a :=
      (hYm.norm.measurable.pow_const p).stronglyMeasurable.indicator (hSm n)
    have hψn : ∀ x, ‖ψ x‖ ^ q = a x := fun x => by
      by_cases hx : x ∈ A
      · rw [hψ, ha, indicator_of_mem hx, indicator_of_mem hx, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        rcases (norm_nonneg (Y x)).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero, Real.zero_rpow hpq.symm.pos.ne', Real.zero_rpow hp0.ne']
        · rw [← Real.rpow_add_one h0.ne', ← Real.rpow_mul h0.le]
          congr 1
          have := hpq.sub_one_mul_conj
          linarith [this, show (p - 2 + 1) * q = (p - 1) * q by ring]
      · rw [hψ, ha, indicator_of_notMem hx, indicator_of_notMem hx, norm_zero,
          Real.zero_rpow hpq.symm.pos.ne']
    have haB : ∀ x, a x ≤ (n : ℝ) ^ p := fun x => by
      by_cases hx : x ∈ A
      · rw [ha, indicator_of_mem hx]
        exact Real.rpow_le_rpow (norm_nonneg _) hx hp0.le
      · rw [ha, indicator_of_notMem hx]; positivity
    have hψB : ∀ x, ‖ψ x‖ ≤ (n : ℝ) ^ (p - 2) * n := fun x => by
      by_cases hx : x ∈ A
      · rw [hψ, indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hx' : ‖Y x‖ ≤ n := hx
        exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hx' (by linarith)) hx'
          (norm_nonneg _) (by positivity)
      · rw [hψ, indicator_of_notMem hx, norm_zero]; positivity
    have hψ2 : MemLp ψ 2 μ := MemLp.of_bound hψm.aestronglyMeasurable _ (Eventually.of_forall hψB)
    have hai : Integrable a μ := Integrable.of_bound ham.aestronglyMeasurable ((n : ℝ) ^ p)
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (ha0 x)]; exact haB x)
    have hYψ : ∀ x, ⟪Y x, ψ x⟫_ℝ = a x := fun x => by
      by_cases hx : x ∈ A
      · rw [hψ, ha, indicator_of_mem hx, indicator_of_mem hx, inner_smul_right,
          real_inner_self_eq_norm_sq]
        rcases (norm_nonneg (Y x)).eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow hp0.ne']; simp
        · rw [← Real.rpow_natCast, ← Real.rpow_add h0]; congr 1; push_cast; ring
      · rw [hψ, ha, indicator_of_notMem hx, indicator_of_notMem hx, inner_zero_right]
    have hle : ∀ j, ∫ x, ⟪G j x, ψ x⟫_ℝ ∂μ ≤ K / p + (∫ x, a x ∂μ) / q := fun j => by
      have hi : Integrable (fun x => ‖G j x‖ ^ p / p + a x / q) μ :=
        ((hGp j).div_const p).add (hai.div_const q)
      calc ∫ x, ⟪G j x, ψ x⟫_ℝ ∂μ ≤ ∫ x, (‖G j x‖ ^ p / p + a x / q) ∂μ := by
            have hin : Integrable (fun x => ⟪G j x, ψ x⟫_ℝ) μ := by
              refine (L2.integrable_inner ((hG j).toLp _) (hψ2.toLp _) (𝕜 := ℝ)).congr ?_
              filter_upwards [(hG j).coeFn_toLp, hψ2.coeFn_toLp] with z h2 h3
              rw [h2, h3]
            refine integral_mono hin hi fun x => ?_
            refine (real_inner_le_norm _ _).trans ?_
            have := Real.young_inequality_of_nonneg (norm_nonneg (G j x)) (norm_nonneg (ψ x)) hpq
            rwa [hψn] at this
        _ = (∫ x, ‖G j x‖ ^ p ∂μ) / p + (∫ x, a x ∂μ) / q := by
            rw [integral_add ((hGp j).div_const p) (hai.div_const q), integral_div, integral_div]
        _ ≤ _ := by gcongr; exact hK j
    have h1 := le_of_tendsto' (h ψ hψ2) hle
    simp only [hYψ] at h1
    have h2 : ∫ x, a x ∂μ ≤ K := by
      have h3 := hpq.inv_add_inv_eq_one
      have h4 : (∫ x, a x ∂μ) * p⁻¹ ≤ K * p⁻¹ := by
        have : (∫ x, a x ∂μ) / q = (∫ x, a x ∂μ) * (1 - p⁻¹) := by
          rw [div_eq_mul_inv, ← h3]; ring
        rw [this, div_eq_mul_inv] at h1
        linarith
      exact le_of_mul_le_mul_right h4 (inv_pos.2 hp0)
    calc _ = ∫⁻ x, ENNReal.ofReal (a x) ∂μ := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ A
          · rw [ha, indicator_of_mem hx, indicator_of_mem hx,
              ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
          · rw [ha, indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (∫ x, a x ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hai (Eventually.of_forall ha0)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h2
  have hfat : ∫⁻ x, ‖Y x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal K := by
    have e : ∀ x, ‖Y x‖ₑ ^ p =
        liminf (fun n : ℕ => ({x | ‖Y x‖ ≤ n}.indicator (fun x => ‖Y x‖ₑ ^ p)) x) atTop := by
      intro x
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖Y x‖
      filter_upwards [eventually_ge_atTop n₀] with n hn
      rw [indicator_of_mem]
      exact hn₀.trans (by exact_mod_cast hn)
    calc _ = _ := lintegral_congr e
      _ ≤ _ := lintegral_liminf_le fun n => (hYm.enorm.pow_const p).indicator (hSm n)
      _ ≤ ENNReal.ofReal K := liminf_le_of_le (by isBoundedDefault) fun b hb => by
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (key n)
  refine ⟨hYm.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  exact hfat.trans_lt ENNReal.ofReal_lt_top

end Hilbert

/-! ## Uniform limits -/

section Uniform

variable {p : ℝ} {Ω : Set (Sp 3)}

/-- **Morrey's inequality** for a map of `W^{1,p}` of the whole space. -/
theorem ZeroMap.holder (hp : 3 < p) {A : Set (Sp 3)} {ζ : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}
    (h : ZeroMap p A ζ g) {ρ : ℝ} {y z : Sp 3} (hyz : dist z y < ρ) :
    ‖ζ y - ζ z‖ₑ ≤ ENNReal.ofReal (morreyC 3 p (2 * ρ)) *
      eLpNorm g (ENNReal.ofReal p) volume := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt hyz
  have h1 := h.wloc.morrey (by exact_mod_cast hp) isOpen_univ (c := y) hρ (subset_univ _) 0
    (mem_ball_self hρ) hyz
  simp only [zero_apply, sub_zero] at h1
  exact h1.trans (by gcongr; exact Measure.restrict_le_self)

/-- The maps of `W^{1,p}_0(Ω)` are bounded by the norm of their gradients. -/
theorem exists_sup_bound (hp : 3 < p) (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ≥0, ∀ ζ g, ZeroMap p Ω ζ g →
      ∀ x, ‖ζ x‖ₑ ≤ C * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Sp 3)
  set z : Sp 3 := fun _ => |R| + 1 with hz
  have hzn : ‖z‖ = |R| + 1 := by
    rw [hz, pi_norm_const, Real.norm_of_nonneg (by positivity)]
  have hzΩ : z ∉ Ω := fun h => by
    have := mem_ball_zero_iff.1 (hR h)
    rw [hzn] at this
    linarith [le_abs_self R]
  refine ⟨(morreyC 3 p (2 * (2 * |R| + 2))).toNNReal, fun ζ g h x => ?_⟩
  by_cases hx : x ∈ Ω
  · have h1 : dist z x < 2 * |R| + 2 := by
      have := mem_ball_zero_iff.1 (hR hx)
      have h2 := dist_le_norm_add_norm z x
      rw [hzn] at h2
      linarith [le_abs_self R]
    have h2 := h.holder hp h1
    rwa [h.zero z hzΩ, sub_zero] at h2
  · rw [h.zero x hx, enorm_zero]; exact zero_le

/-- **The uniform limit.** -/
theorem exists_uniform_limit (hp : 3 < p) (hb : Bornology.IsBounded Ω) {ζ : ℕ → Sp 3 → Sp 3}
    {g : ℕ → Sp 3 → Mat 3 3} (h : ∀ j, ZeroMap p Ω (ζ j) (g j)) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hgB : ∀ j, eLpNorm (g j) (ENNReal.ofReal p) volume ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ξ : Sp 3 → Sp 3, Continuous ξ ∧ (∀ x ∉ Ω, ξ x = 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ x, ‖ζ (φ j) x - ξ x‖ ≤ ε := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Sp 3)
  obtain ⟨C, hC⟩ := exists_sup_bound hp hb
  set K : Set (Sp 3) := closedBall 0 R with hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set f : ℕ → BoundedContinuousFunction K (Sp 3) := fun j =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => ζ j x, (h j).cont.comp continuous_subtype_val⟩
    with hf
  have hbd : ∀ j x, ‖ζ j x‖ ≤ (C * B).toReal := fun j x => by
    have h1 : ‖ζ j x‖ₑ ≤ C * B := (hC _ _ (h j) x).trans (by gcongr; exact hgB j)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hB) h1
    rwa [toReal_enorm] at h2
  have hcpt : IsCompact (closure (range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 (C * B).toReal)
      (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ x ⟨j, rfl⟩
      exact mem_closedBall_zero_iff.2 (hbd j x)
    · simp_rw [Equicontinuous, Metric.equicontinuousAt_iff_pair]
      intro x₀ ε hε
      obtain ⟨s, hs0, -, hs2, hs3⟩ := exists_morrey_small hp B.toReal (half_pos hε)
      refine ⟨ball x₀ (s / 2), ball_mem_nhds _ (half_pos hs0), fun x hx y hy => ?_⟩
      rintro ⟨_, j, rfl⟩
      have hd : dist (y : Sp 3) x < s := by
        have := dist_triangle_right (y : Sp 3) x x₀
        have h1 : dist (x : Sp 3) x₀ < s / 2 := hx
        have h2 : dist (y : Sp 3) x₀ < s / 2 := hy
        linarith
      have h1 := ((h j).holder hp hd).trans (mul_le_mul_right (hgB j) _)
      rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul hs2, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hs2 ENNReal.toReal_nonneg)] at h1
      change dist (ζ j x) (ζ j y) < ε
      rw [dist_eq_norm]
      linarith
  obtain ⟨F, -, φ, hφ, hF⟩ := hcpt.isSeqCompact fun j => subset_closure (mem_range_self (f := f) j)
  classical
  set ξ : Sp 3 → Sp 3 := fun x => if hx : x ∈ K then F ⟨x, hx⟩ else 0 with hξ
  have hu : ∀ ε > 0, ∀ᶠ j in atTop, ∀ x, ‖ζ (φ j) x - ξ x‖ ≤ ε := by
    intro ε hε
    filter_upwards [(Metric.tendsto_atTop'.1 hF ε hε |> fun ⟨N, hN⟩ =>
      (eventually_gt_atTop N).mono hN)] with j hj x
    by_cases hx : x ∈ K
    · rw [hξ]; simp only [dif_pos hx]
      rw [← dist_eq_norm]
      exact ((f (φ j)).dist_coe_le_dist (g := F) ⟨x, hx⟩).trans hj.le
    · rw [hξ]; simp only [dif_neg hx]
      rw [(h _).zero x fun h' => hx (hR h'), sub_zero, norm_zero]
      exact hε.le
  have hun : TendstoUniformly (fun j => ζ (φ j)) ξ atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hu (ε / 2) (half_pos hε)] with j hj x
    rw [dist_comm, dist_eq_norm]; linarith [hj x]
  refine ⟨φ, hφ, ξ, hun.continuous (Frequently.of_forall fun j => (h _).cont), fun x hx => ?_, hu⟩
  refine tendsto_nhds_unique (hun.tendsto_at x) ?_
  simp only [fun j => (h (φ j)).zero x hx]
  exact tendsto_const_nhds

end Uniform

/-! ## The limit in `W^{1,p}_0(Ω)` -/

section Limit

variable {p : ℝ} {Ω : Set (Sp 3)}

/-- The space of the entries, with the Euclidean norm. -/
abbrev Ent := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- The entries of a matrix. -/
noncomputable def toEnt : Mat 3 3 →L[ℝ] Ent :=
  ((EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm : (Fin 3 × Fin 3 → ℝ) →L[ℝ] Ent).comp
    (ContinuousLinearMap.pi entry)

/-- The matrix with given entries. -/
noncomputable def ofEnt : Ent →L[ℝ] Mat 3 3 :=
  ∑ ik, (EuclideanSpace.proj ik : Ent →L[ℝ] ℝ).smulRight (unitMat ik)

theorem ofEnt_toEnt (A : Mat 3 3) : ofEnt (toEnt A) = A := by
  conv_rhs => rw [eq_sum_unitMat A]
  simp only [ofEnt, sum_apply]
  rfl

/-- **Weak compactness in `W^{1,p}_0(Ω)`**, `p > 3`, with uniform convergence. -/
theorem exists_limit (hp : 3 < p) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ζ : ℕ → Sp 3 → Sp 3} {g : ℕ → Sp 3 → Mat 3 3} (h : ∀ j, ZeroMap p Ω (ζ j) (g j))
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (hgB : ∀ j, eLpNorm (g j) (ENNReal.ofReal p) volume ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ξ D, ZeroMap p Ω ξ D ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ x, ‖ζ (φ j) x - ξ x‖ ≤ ε := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨φ₁, hφ₁, ξ, hξc, hξ0, hu⟩ := exists_uniform_limit hp hb h hB hgB
  set μ := volume.restrict Ω with hμ
  have hGp : ∀ j, MemLp (fun x => toEnt (g (φ₁ j) x)) (ENNReal.ofReal p) μ := fun j =>
    toEnt.comp_memLp' ((h _).memLp.mono_measure Measure.restrict_le_self)
  have h2p : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hG2 : ∀ j, MemLp (fun x => toEnt (g (φ₁ j) x)) 2 μ := fun j => (hGp j).mono_exponent h2p
  -- the bounds
  set B' : ℝ≥0∞ := ENNReal.ofReal ‖toEnt‖ * B with hB'
  have hB't : B' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have hGb : ∀ j, eLpNorm (fun x => toEnt (g (φ₁ j) x)) (ENNReal.ofReal p) μ ≤ B' := fun j =>
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => toEnt.le_opNorm _) _).trans
      (by
        rw [hB']
        gcongr
        exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hgB _))
  set c := μ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal) with hc
  have hct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
    rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat, sub_nonneg]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)) (measure_ne_top _ _)
  have hG2b : ∀ j, eLpNorm (fun x => toEnt (g (φ₁ j) x)) 2 μ ≤ ENNReal.ofReal (B' * c).toReal :=
    fun j => by
      rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top hB't hct)]
      exact (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2p (hGp j).1).trans (by gcongr; exact hGb j)
  obtain ⟨φ₂, hφ₂, Y, hYm, hY2, hY⟩ := exists_weak_limit_two hG2 hG2b ENNReal.toReal_nonneg
  have hint : ∀ j, ∫ x, ‖toEnt (g (φ₁ j) x)‖ ^ p ∂μ ≤ (B' ^ p).toReal := fun j => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
      ((hGp j).1.norm.aemeasurable.pow_const p).aestronglyMeasurable]
    refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hp0.le hB't) ?_
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow (hGb j) hp0.le)
    rw [eLpNorm_ofReal_rpow hp1]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
  have hYp : MemLp Y (ENNReal.ofReal p) μ :=
    memLp_of_weak (by linarith) (fun j => hG2 (φ₂ j)) (fun j => by
      have := (hGp (φ₂ j)).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp0.le] at this) (fun j => hint (φ₂ j)) hYm hY
  set D : Sp 3 → Mat 3 3 := Ω.indicator fun x => ofEnt (Y x) with hD
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, ξ, D, ⟨hξc, hξ0, fun x hx => indicator_of_notMem hx _,
    memLp_indicator_volume hΩ.measurableSet (ofEnt.comp_memLp' hYp), ?_⟩,
    fun ε hε => hφ₂.tendsto_atTop.eventually (hu ε hε)⟩
  -- the weak gradient
  intro ψ hψ hψc _ v
  have hdψ : Continuous fun y => fderiv ℝ ψ y v := (contDiff_fderiv_apply hψ v).continuous
  have hdc : HasCompactSupport fun y => fderiv ℝ ψ y v := hψc.fderiv_apply (𝕜 := ℝ) v
  have hdi : Integrable fun y => fderiv ℝ ψ y v := hdψ.integrable_of_hasCompactSupport hdc
  have L1 : Tendsto (fun j => ∫ y, fderiv ℝ ψ y v • ζ (φ₁ (φ₂ j)) y) atTop
      (𝓝 (∫ y, fderiv ℝ ψ y v • ξ y)) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    set I := ∫ y, ‖fderiv ℝ ψ y v‖ with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ₂.tendsto_atTop.eventually
      (hu (ε / 2 / (I + 1)) (by positivity)))
    refine ⟨N, fun j hj => ?_⟩
    have i1 : ∀ {w : Sp 3 → Sp 3}, Continuous w → Integrable fun y => fderiv ℝ ψ y v • w y :=
      fun hw => (hdψ.smul hw).integrable_of_hasCompactSupport hdc.smul_right
    rw [dist_eq_norm, ← integral_sub (i1 (h _).cont) (i1 hξc)]
    calc _ ≤ ∫ y, ‖fderiv ℝ ψ y v‖ * (ε / 2 / (I + 1)) := by
          refine norm_integral_le_of_norm_le (hdi.norm.mul_const _)
            (Eventually.of_forall fun y => ?_)
          rw [← smul_sub, norm_smul]
          exact mul_le_mul_of_nonneg_left (hN j hj.le y) (norm_nonneg _)
      _ = I * (ε / 2 / (I + 1)) := integral_mul_const _ _
      _ ≤ (I + 1) * (ε / 2 / (I + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  funext i
  -- one component of the gradient, as an inner product
  set ℓ : Mat 3 3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Tgt 3) v) with hℓ
  set w : Ent := (InnerProductSpace.toDual ℝ Ent).symm (ℓ.comp ofEnt) with hw
  have hin : ∀ (y : Ent) (t : ℝ), ⟪y, t • w⟫_ℝ = t * (ofEnt y v) i := fun y t => by
    rw [inner_smul_right, real_inner_comm, hw, InnerProductSpace.toDual_symm_apply]; rfl
  have hψ2 : MemLp (fun y => ψ y • w) 2 μ :=
    ((hψ.continuous.smul continuous_const).memLp_of_hasCompactSupport hψc.smul_right).mono_measure
      Measure.restrict_le_self
  have L2 := hY _ hψ2
  simp only [hin, ofEnt_toEnt] at L2
  have comp : ∀ {G : Sp 3 → Mat 3 3}, MemLp G (ENNReal.ofReal p) volume → (∀ x ∉ Ω, G x = 0) →
      (∫ y, ψ y • G y v) i = ∫ y, ψ y * (G y v) i ∂μ := by
    intro G hG hG0
    have i2 : Integrable fun y => ψ y • G y v := by
      have := integrable_smul_of_tsupport (Ω := univ) (p := ENNReal.ofReal p) f1.out.le
        hψ.continuous hψc (subset_univ _) (f := fun y => G y v) (by
          rw [Measure.restrict_univ]
          exact (ContinuousLinearMap.apply ℝ (Tgt 3) v).comp_memLp' hG)
      exact this
    have h3 := (ContinuousLinearMap.proj i : Tgt 3 →L[ℝ] ℝ).integral_comp_comm i2
    rw [ContinuousLinearMap.proj_apply] at h3
    rw [← h3]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [hG0 y hy]; simp).symm
  have L3 := ((continuous_apply i).tendsto _).comp L1
  have e1 : ∀ j, (∫ y, fderiv ℝ ψ y v • ζ (φ₁ (φ₂ j)) y) i =
      -∫ y, ψ y * (g (φ₁ (φ₂ j)) y v) i ∂μ := fun j => by
    rw [(h _).weak ψ hψ hψc (subset_univ _) v, Pi.neg_apply, comp (h _).memLp (h _).gzero]
  have e2 : ∫ y, ψ y * (ofEnt (Y y) v) i ∂μ = ∫ y, ψ y * (D y v) i ∂μ :=
    setIntegral_congr_fun hΩ.measurableSet fun y hy => by simp only [hD, indicator_of_mem hy]
  have hDp : MemLp D (ENNReal.ofReal p) volume :=
    memLp_indicator_volume hΩ.measurableSet (ofEnt.comp_memLp' hYp)
  rw [Pi.neg_apply, comp hDp fun x hx => indicator_of_notMem hx _, ← e2]
  refine tendsto_nhds_unique (L3.congr fun j => ?_) L2.neg
  exact e1 j

end Limit

end DetCofPos.Paper
