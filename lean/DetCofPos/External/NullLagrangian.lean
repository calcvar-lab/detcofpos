import DetCofPos.Common.SobolevTools

/-!
# The determinant as a null Lagrangian on `ℝ³` (tools for `closure_det_pos`)

* `integral_det3_eq_zero`: `∫ det (∇f, ∇b, ∇c) = 0` for `f, b, c ∈ W^{1,3}(ℝ³)` with compact
  support, first for smooth functions by symmetry of the second derivatives, then by approximation.
* `lintegral_det3_le`: Hölder's inequality with exponents `(3, 3, 3)` for the determinant.

Copied from `BoundedDistortion/NullLagrangian.lean` of the project Bounded-distortion-lean
(same authors), up to the namespace.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- The determinant of three rows. -/
def det3 (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0)

theorem abs_det3_le (a b c : Fin 3 → ℝ) : ‖det3 a b c‖ ≤ 6 * (‖a‖ * ‖b‖ * ‖c‖) := by
  have h : ∀ i j k : Fin 3, |a i * b j * c k| ≤ ‖a‖ * ‖b‖ * ‖c‖ := fun i j k => by
    rw [abs_mul, abs_mul]
    have h1 := norm_le_pi_norm a i
    have h2 := norm_le_pi_norm b j
    have h3 := norm_le_pi_norm c k
    simp only [Real.norm_eq_abs] at h1 h2 h3
    gcongr
  have e : det3 a b c = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 + a 1 * b 2 * c 0 - a 1 * b 0 * c 2
      + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 := by unfold det3; ring
  rw [e, Real.norm_eq_abs, abs_le]
  have := fun i j k => abs_le.1 (h i j k)
  constructor <;> linarith [this 0 1 2, this 0 2 1, this 1 2 0, this 1 0 2, this 2 0 1, this 2 1 0]

/-- The vector of partial derivatives of a scalar map. -/
def row (A : Mat 1 3) : Fin 3 → ℝ := fun k => A (Pi.single k 1) 0

theorem norm_row_le (A : Mat 1 3) : ‖row A‖ ≤ ‖A‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
  calc ‖A (Pi.single k 1) 0‖ ≤ ‖A (Pi.single k 1)‖ := norm_le_pi_norm _ 0
    _ ≤ ‖A‖ * ‖(Pi.single k 1 : Sp 3)‖ := A.le_opNorm _
    _ = ‖A‖ := by rw [Pi.norm_single]; simp

theorem row_sub (A B : Mat 1 3) : row (A - B) = row A - row B := by ext; simp [row]

theorem continuous_row : Continuous row := by unfold row; fun_prop

theorem memLp_row {g : Sp 3 → Mat 1 3} {p : ℝ≥0∞} {μ : Measure (Sp 3)} (hg : MemLp g p μ) :
    MemLp (fun x => row (g x)) p μ :=
  hg.mono (continuous_row.comp_aestronglyMeasurable hg.1)
    (Eventually.of_forall fun _ => norm_row_le _)

/-- Hölder's inequality with exponents `(3, 3, 3)`. -/
theorem lintegral_det3_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → Fin 3 → ℝ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c μ) :
    ∫⁻ x, ‖det3 (a x) (b x) (c x)‖ₑ ∂μ ≤ 6 * (eLpNorm a 3 μ * eLpNorm b 3 μ * eLpNorm c 3 μ) := by
  have h1 := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (Finset.univ : Finset (Fin 3))
    (f := fun i x => (![‖a x‖ₑ, ‖b x‖ₑ, ‖c x‖ₑ] i) ^ (3 : ℝ)) (p := fun _ => 1 / 3)
    (by intro i _; fin_cases i
        · exact ha.enorm.pow_const _
        · exact hb.enorm.pow_const _
        · exact hc.enorm.pow_const _) (by norm_num) (by intros; norm_num)
  have h2 : ∀ f : X → Fin 3 → ℝ, eLpNorm f 3 μ = (∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
    intro f
    rw [← eLpNorm_three_rpow, ← ENNReal.rpow_mul]; norm_num
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← ENNReal.rpow_mul] at h1
  norm_num at h1
  rw [h2, h2, h2]
  calc ∫⁻ x, ‖det3 (a x) (b x) (c x)‖ₑ ∂μ ≤ ∫⁻ x, 6 * (‖a x‖ₑ * ‖b x‖ₑ * ‖c x‖ₑ) ∂μ := by
        refine lintegral_mono fun x => ?_
        have h3 := ENNReal.ofReal_le_ofReal (abs_det3_le (a x) (b x) (c x))
        rw [ofReal_norm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ofReal_norm, ofReal_norm, ofReal_norm] at h3
        simpa using h3
    _ = 6 * ∫⁻ x, ‖a x‖ₑ * ‖b x‖ₑ * ‖c x‖ₑ ∂μ := lintegral_const_mul' _ _ (by norm_num)
    _ ≤ _ := by gcongr; simpa using h1

theorem continuous_det3 : Continuous fun z : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
    det3 z.1 z.2.1 z.2.2 := by unfold det3; fun_prop

theorem integrable_det3 {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b c : X → Fin 3 → ℝ}
    (ha : MemLp a 3 μ) (hb : MemLp b 3 μ) (hc : MemLp c 3 μ) :
    Integrable (fun x => det3 (a x) (b x) (c x)) μ :=
  ⟨continuous_det3.comp_aestronglyMeasurable (ha.1.prodMk (hb.1.prodMk hc.1)),
    (lintegral_det3_le ha.1 hb.1 hc.1).trans_lt (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ha.2 hb.2) hc.2))⟩

theorem enorm_integral_det3_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → Fin 3 → ℝ} (ha : MemLp a 3 μ) (hb : MemLp b 3 μ) (hc : MemLp c 3 μ) :
    ‖∫ x, det3 (a x) (b x) (c x) ∂μ‖ₑ ≤ 6 * (eLpNorm a 3 μ * eLpNorm b 3 μ * eLpNorm c 3 μ) :=
  (enorm_integral_le_lintegral_enorm _).trans (lintegral_det3_le ha.1 hb.1 hc.1)

/-! ### Smooth functions -/

/-- Partial derivative. -/
noncomputable def pd (k : Fin 3) (f : Sp 3 → ℝ) (x : Sp 3) : ℝ := fderiv ℝ f x (Pi.single k 1)

theorem contDiff_pd {f : Sp 3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (pd k f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

theorem pd_comm {f : Sp 3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j k : Fin 3) (x : Sp 3) :
    pd j (pd k f) x = pd k (pd j f) x := by
  have hs : IsSymmSndFDerivAt ℝ f x := by
    refine hf.contDiffAt.isSymmSndFDerivAt ?_
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) x
  have h : ∀ i l : Fin 3, pd i (pd l f) x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single l 1) := by
    intro i l
    change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single l 1)) x (Pi.single i 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h, hs.eq]

theorem pd_mul_sub {f g h k : Sp 3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (i : Fin 3) (x : Sp 3) : pd i (fun y => f y * g y - h y * k y) x
      = f x * pd i g x + g x * pd i f x - (h x * pd i k x + k x * pd i h x) := by
  have d : ∀ {u : Sp 3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → HasFDerivAt u (fderiv ℝ u x) x :=
    fun hu => (hu.differentiable (by simp) x).hasFDerivAt
  have := (((d hf).mul (d hg)).sub ((d hh).mul (d hk))).fderiv
  unfold pd
  erw [this]
  simp

theorem integral_pd_mul {f g : Sp 3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : Fin 3) :
    Integrable (fun x => pd k f x * g x) ∧ Integrable (fun x => f x * pd k g x) ∧
      ∫ x, pd k f x * g x = -∫ x, f x * pd k g x := by
  have hs' : HasCompactSupport (pd k f) := (hs.fderiv_apply (𝕜 := ℝ) (Pi.single k 1))
  have i1 : Integrable (fun x => pd k f x * g x) :=
    ((contDiff_pd hf k).continuous.mul hg.continuous).integrable_of_hasCompactSupport hs'.mul_right
  have i2 : Integrable (fun x => f x * pd k g x) :=
    (hf.continuous.mul (contDiff_pd hg k).continuous).integrable_of_hasCompactSupport hs.mul_right
  have i3 : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hs.mul_right
  refine ⟨i1, i2, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := (Pi.single k 1 : Sp 3))
    i1 i2 i3 (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  change ∫ x, f x * pd k g x = -∫ x, pd k f x * g x at h
  rw [h, neg_neg]

/-- The null Lagrangian property for smooth functions. -/
theorem integral_det3_pd_eq_zero {f b c : Sp 3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    ∫ x, det3 (fun k => pd k f x) (fun k => pd k b x) (fun k => pd k c x) = 0 := by
  have hC : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) fun x => pd i b x * pd j c x - pd j b x * pd i c x :=
    fun i j => ((contDiff_pd hb i).mul (contDiff_pd hc j)).sub
      ((contDiff_pd hb j).mul (contDiff_pd hc i))
  obtain ⟨a0, b0, e0⟩ := integral_pd_mul hf hs (hC 1 2) 0
  obtain ⟨a1, b1, e1⟩ := integral_pd_mul hf hs (hC 2 0) 1
  obtain ⟨a2, b2, e2⟩ := integral_pd_mul hf hs (hC 0 1) 2
  have s1 := (integral_add (a0.add a1) a2).trans (congrArg (· + _) (integral_add a0 a1))
  have s2 := (integral_add (b0.add b1) b2).trans (congrArg (· + _) (integral_add b0 b1))
  refine s1.trans ?_
  rw [e0, e1, e2, ← neg_add, ← neg_add, neg_eq_zero]
  refine s2.symm.trans ?_
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.zero_apply, Pi.add_apply,
    pd_mul_sub (contDiff_pd hb _) (contDiff_pd hc _) (contDiff_pd hb _) (contDiff_pd hc _)]
  rw [pd_comm hb 1 0, pd_comm hb 2 0, pd_comm hb 2 1, pd_comm hc 1 0, pd_comm hc 2 0,
    pd_comm hc 2 1]
  ring

theorem integral_det3_smooth {f b c : Sp 3 → Tgt 1} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    ∫ x, det3 (row (fderiv ℝ f x)) (row (fderiv ℝ b x)) (row (fderiv ℝ c x)) = 0 := by
  have e : ∀ {u : Sp 3 → Tgt 1}, ContDiff ℝ (⊤ : ℕ∞) u → ∀ x,
      row (fderiv ℝ u x) = fun k => pd k (fun y => u y 0) x := by
    intro u hu x
    funext k
    have h1 := (hasFDerivAt_pi'.1 (hu.differentiable (by simp) x).hasFDerivAt) 0
    unfold pd row
    rw [h1.fderiv]; rfl
  simp_rw [e hf, e hb, e hc]
  have p : ∀ {u : Sp 3 → Tgt 1}, ContDiff ℝ (⊤ : ℕ∞) u →
      ContDiff ℝ (⊤ : ℕ∞) fun y => u y 0 := fun hu => contDiff_pi.1 hu 0
  exact integral_det3_pd_eq_zero (p hf) (hs.comp_left (g := fun v : Tgt 1 => v 0) rfl) (p hb) (p hc)

/-! ### Sobolev functions -/

/-- `a ∈ W^{1,3}(ℝ³)` with weak gradient `g` and support in `S`. -/
structure IsW3 (S : Set (Sp 3)) (a : Sp 3 → Tgt 1) (g : Sp 3 → Mat 1 3) : Prop where
  memLp : MemLp a 3 volume
  memLp_grad : MemLp g 3 volume
  weak : HasWeakGrad univ a g
  supp : tsupport a ⊆ S

/-- Smooth approximating sequence. -/
theorem IsW3.exists_seq {S : Set (Sp 3)} (hS : IsCompact S) {a : Sp 3 → Tgt 1}
    {g : Sp 3 → Mat 1 3} (h : IsW3 S a g) : ∃ v : ℕ → Sp 3 → Tgt 1,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n)) ∧ (∀ n, HasCompactSupport (v n)) ∧
      Tendsto (fun n => eLpNorm (fun x => row (fderiv ℝ (v n) x) - row (g x)) 3 volume)
        atTop (𝓝 0) := by
  have hc : HasCompactSupport a := hS.of_isClosed_subset (isClosed_tsupport _) h.supp
  choose v h1 h2 _ h4 using fun n : ℕ => exists_smooth_approx h.memLp h.memLp_grad h.weak hc
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  refine ⟨v, h1, h2, ?_⟩
  have h5 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => bot_le)
    fun n => ?_
  refine le_trans ?_ (h4 n)
  rw [eLpNorm_sub_comm]
  refine eLpNorm_mono fun x => ?_
  rw [← row_sub]
  exact norm_row_le _

/-- Continuity of `(a, b, c) ↦ ∫ det (a, b, c)` in `L³`. -/
theorem tendsto_integral_det3 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : ℕ → X → Fin 3 → ℝ} {a' b' c' : X → Fin 3 → ℝ}
    (ha : ∀ n, MemLp (a n) 3 μ) (hb : ∀ n, MemLp (b n) 3 μ) (hc : ∀ n, MemLp (c n) 3 μ)
    (ha' : MemLp a' 3 μ) (hb' : MemLp b' 3 μ) (hc' : MemLp c' 3 μ)
    (la : Tendsto (fun n => eLpNorm (fun x => a n x - a' x) 3 μ) atTop (𝓝 0))
    (lb : Tendsto (fun n => eLpNorm (fun x => b n x - b' x) 3 μ) atTop (𝓝 0))
    (lc : Tendsto (fun n => eLpNorm (fun x => c n x - c' x) 3 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, det3 (a n x) (b n x) (c n x) ∂μ) atTop
      (𝓝 (∫ x, det3 (a' x) (b' x) (c' x) ∂μ)) := by
  rw [tendsto_iff_edist_tendsto_0]
  have bd : ∀ {u : ℕ → X → Fin 3 → ℝ} {u' : X → Fin 3 → ℝ}, (∀ n, MemLp (u n) 3 μ) →
      MemLp u' 3 μ → ∀ n,
      eLpNorm (u n) 3 μ ≤ eLpNorm (fun x => u n x - u' x) 3 μ + eLpNorm u' 3 μ := by
    intro u u' hu hu' n
    calc eLpNorm (u n) 3 μ = eLpNorm ((fun x => u n x - u' x) + u') 3 μ := by
          congr 1; funext x; simp
      _ ≤ _ := eLpNorm_add_le ((hu n).1.sub hu'.1) hu'.1 (by norm_num)
  set A := eLpNorm a' 3 μ
  set B := eLpNorm b' 3 μ
  set C := eLpNorm c' 3 μ
  have hA : A ≠ ⊤ := ha'.2.ne
  have hB : B ≠ ⊤ := hb'.2.ne
  have hC : C ≠ ⊤ := hc'.2.ne
  set α := fun n => eLpNorm (fun x => a n x - a' x) 3 μ
  set β := fun n => eLpNorm (fun x => b n x - b' x) 3 μ
  set γ := fun n => eLpNorm (fun x => c n x - c' x) 3 μ
  have hle : ∀ n, edist (∫ x, det3 (a n x) (b n x) (c n x) ∂μ) (∫ x, det3 (a' x) (b' x) (c' x) ∂μ)
      ≤ 6 * (α n * (β n + B) * (γ n + C)) + 6 * (A * β n * (γ n + C)) + 6 * (A * B * γ n) := by
    intro n
    have i1 := integrable_det3 ((ha n).sub ha') (hb n) (hc n)
    have i2 := integrable_det3 ha' ((hb n).sub hb') (hc n)
    have i3 := integrable_det3 ha' hb' ((hc n).sub hc')
    have e : (∫ x, det3 (a n x) (b n x) (c n x) ∂μ) - ∫ x, det3 (a' x) (b' x) (c' x) ∂μ
        = ((∫ x, det3 ((a n - a') x) (b n x) (c n x) ∂μ)
          + ∫ x, det3 (a' x) ((b n - b') x) (c n x) ∂μ)
          + ∫ x, det3 (a' x) (b' x) ((c n - c') x) ∂μ := by
      rw [← integral_sub (integrable_det3 (ha n) (hb n) (hc n)) (integrable_det3 ha' hb' hc')]
      refine Eq.trans ?_ ((integral_add (i1.add i2) i3).trans
        (congrArg (· + _) (integral_add i1 i2)))
      congr 1; funext x
      simp only [det3, Pi.sub_apply, Pi.add_apply]; ring
    rw [edist_eq_enorm_sub, e]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · refine (enorm_integral_det3_le ((ha n).sub ha') (hb n) (hc n)).trans ?_
      gcongr
      · exact le_rfl
      · exact bd hb hb' n
      · exact bd hc hc' n
    · refine (enorm_integral_det3_le ha' ((hb n).sub hb') (hc n)).trans ?_
      gcongr
      · exact le_rfl
      · exact bd hc hc' n
    · exact enorm_integral_det3_le ha' hb' ((hc n).sub hc')
  have t0 : Tendsto (fun n => γ n + C) atTop (𝓝 (0 + C)) := lc.add tendsto_const_nhds
  have t1 : Tendsto (fun n => β n + B) atTop (𝓝 (0 + B)) := lb.add tendsto_const_nhds
  have s1 : Tendsto (fun n => 6 * (α n * (β n + B) * (γ n + C))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 6) (ENNReal.Tendsto.mul
      (ENNReal.Tendsto.mul la (Or.inr (by simpa using hB)) t1 (Or.inr (by simp)))
      (Or.inr (by simpa using hC)) t0 (Or.inr (by simp))) (Or.inr (by norm_num))
    simpa using this
  have s2 : Tendsto (fun n => 6 * (A * β n * (γ n + C))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 6) (ENNReal.Tendsto.mul
      (ENNReal.Tendsto.const_mul (a := A) lb (Or.inr hA))
      (Or.inr (by simpa using hC)) t0 (Or.inr (by simp))) (Or.inr (by norm_num))
    simpa using this
  have s3 : Tendsto (fun n => 6 * (A * B * γ n)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 6) (ENNReal.Tendsto.const_mul (a := A * B) lc
      (Or.inr (ENNReal.mul_ne_top hA hB))) (Or.inr (by norm_num))
    simpa using this
  have s := (s1.add s2).add s3
  simp only [add_zero] at s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s (fun _ => bot_le) hle

/-- `∫ det (∇f, ∇b, ∇c) = 0` for Sobolev functions with compact support. -/
theorem integral_det3_eq_zero {S : Set (Sp 3)} (hS : IsCompact S) {f b c : Sp 3 → Tgt 1}
    {F B C : Sp 3 → Mat 1 3} (hf : IsW3 S f F) (hb : IsW3 S b B) (hc : IsW3 S c C) :
    ∫ x, det3 (row (F x)) (row (B x)) (row (C x)) = 0 := by
  obtain ⟨u, u1, u2, u3⟩ := hf.exists_seq hS
  obtain ⟨v, v1, v2, v3⟩ := hb.exists_seq hS
  obtain ⟨w, w1, w2, w3⟩ := hc.exists_seq hS
  have m : ∀ {z : ℕ → Sp 3 → Tgt 1}, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (z n)) →
      (∀ n, HasCompactSupport (z n)) → ∀ n, MemLp (fun x => row (fderiv ℝ (z n) x)) 3 volume :=
    fun h1 h2 n => memLp_row (((h1 n).continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      ((h2 n).fderiv ℝ))
  have h := tendsto_integral_det3 (m u1 u2) (m v1 v2) (m w1 w2) (memLp_row hf.memLp_grad)
    (memLp_row hb.memLp_grad) (memLp_row hc.memLp_grad) u3 v3 w3
  simp_rw [fun n => integral_det3_smooth (u1 n) (u2 n) (v1 n) (w1 n)] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)

end DetCofPos
