import DetCofPos.Sel.Margin
import DetCofPos.Sel.SquareCover
import DetCofPos.Sel.SphereChart

/-!
# The area bound of Theorem 2.1 of [v2], with fine covers

The first inequality of (2.1) of [v2] is `ℋ² (h (S_ρ)) ≤ C w_k^(-2/p)` for a good radius `ρ` in
the middle third of the band. The proof of the theorem uses it only through covers of `h (S_ρ)` by
small balls. `exists_fine_covers` gives them directly: for every `η > 0` there is a finite cover by
closed balls of radius at most `η`, whose radii satisfy `∑ d² ≤ C w_k^(-2/p)`.

The radius is chosen with Fatou's lemma, along smooth approximations of `h`. The trace of `h` on the
sphere and the Hausdorff measure are not used.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos

variable {p : ℝ} {sc : CofExp} {q : ℝ}

/-- The `Lᵖ` bound of the gradient of `h ∈ V(T)`. -/
theorem VClass.eLpNorm_grad_le (hpq : Regime p sc q) {T : ℝ≥0}
    {h : W1p 3 3 (ENNReal.ofReal p) shellC} (hh : h ∈ VClass p sc q T (1 / 1000)) :
    eLpNorm h.grad (ENNReal.ofReal p) (volume.restrict shellC) ≤
      ENNReal.ofReal (9 * (T : ℝ) ^ (1 / p)) := by
  refine eLpNorm_le_of_lintegral_frob hpq.p_pos (le_trans ?_ hh.2.2)
  refine lintegral_mono fun x => ?_
  rw [gradM_eq_mt]
  by_cases hd : 0 < (mt (h.grad x)).det
  · rw [H_of_pos hd, Hr, add_assoc]
    have h0 : 0 ≤ (mt (h.grad x)).det ^ (-q) := by positivity
    have h1 := Real.rpow_nonneg (cofN_nonneg (mt (h.grad x))) (sc : ℝ)
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (add_nonneg h1 h0))
  · rw [H_of_nonpos hd]; exact le_top

/-- The sign of a face of the cube. -/
def sgnB (b : Bool) : ℝ := if b then 1 else -1

theorem abs_sgnB (b : Bool) : |sgnB b| = 1 := by cases b <;> simp [sgnB]

/-- **The good radius.** Let `v n` be `C¹` maps with `∫_{|x| ∈ I} |D v_n|^p ≤ A` for large `n`.
There is a radius `t ∈ I` such that for infinitely many `n` the energies in the six charts of `S_t`
are at most `4^p · 3072 · A / |I| + 1`. -/
theorem exists_good_radius (hp : 0 < p) {v : ℕ → Sp 3 → Tgt 3} (hv : ∀ n, ContDiff ℝ 1 (v n))
    {r w : ℝ} (hw : 0 < w) (h1 : 1 / 2 ≤ r - w) (h2 : r + w ≤ 1) {A : ℝ} (hA : 0 ≤ A)
    (hvA : ∀ᶠ n in atTop, ∫⁻ x in {x | eN x ∈ Icc (r - w) (r + w)}, ‖fderiv ℝ (v n) x‖ₑ ^ p ≤
      ENNReal.ofReal A) :
    ∃ t ∈ Icc (r - w) (r + w), ∃ᶠ n in atTop, ∀ (i : Fin 3) (b : Bool),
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
  obtain ⟨t, ht, hta⟩ := exists_le_setLAverage (μ := volume) (s := I)
    (f := fun t => liminf (fun n => Φ n t) atTop)
    (by rw [hvol]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne')
    (by rw [hvol]; exact ENNReal.ofReal_ne_top) (Measurable.liminf hΦm).aemeasurable
  have hlt : liminf (fun n => Φ n t) atTop < ENNReal.ofReal (3072 * A / (2 * w) + 1) := by
    refine lt_of_le_of_lt (hta.trans ?_) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (lt_add_one (3072 * A / (2 * w))))
    rw [setLAverage_eq, hvol, ENNReal.ofReal_div_of_pos (by linarith)]
    gcongr
  refine ⟨t, ht, (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).mono fun n hn i b => ?_⟩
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

/-- **Fine covers of `h (S_ρ)`** for a good radius `ρ` in the middle third of the band. The constant
depends only on `p, sc, q, T`. -/
theorem exists_fine_covers (hpq : Regime p sc q) (T : ℝ≥0) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), ∀ k : ℕ, ∃ ρ : ℝ, |ρ - rr k| ≤ ww k / 3 ∧
      ∀ η > 0, ∃ (ι : Type) (_ : Fintype ι) (y : ι → Sp 3) (d : ι → ℝ),
        (∀ j, 0 < d j ∧ d j ≤ η) ∧ h.toFun '' sph ρ ⊆ ⋃ j, closedBall (y j) (d j) ∧
        ∑ j, d j ^ 2 ≤ C * ww k ^ (-(2 / p)) := by
  have hp3 := hpq.three_lt
  have hp0 : 0 < p := hpq.p_pos
  have h2p : 2 / p < 1 := (div_lt_one hp0).2 (by linarith)
  have hs : 0 < 1 - 2 / p := by linarith
  set A : ℝ := (9 * (T : ℝ) ^ (1 / p) + 1) ^ p with hA
  have hA0 : 0 ≤ A := by positivity
  set D : ℝ := 4 ^ p * (4608 * A + 1) with hD
  have hD0 : 0 < D := by positivity
  set M : ℝ := 4 * (2 / (1 - 2 / p)) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨12 * M * D ^ (2 / p) + 1, by have : 0 ≤ 12 * M * D ^ (2 / p) := by positivity
                                       linarith, fun h hh k => ?_⟩
  have hw := ww_pos k
  have hw1 := ww_le k
  obtain ⟨r1, r2⟩ := rr_mem k
  -- smooth approximation on a compact annulus
  set K : Set (Sp 3) := annulus (79 / 100) (89 / 100) with hK
  have hKc : IsCompact K := isCompact_annulus _ _
  have hKs : K ⊆ shellC := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub : {x | eN x ∈ Icc (rr k - ww k / 3) (rr k + ww k / 3)} ⊆ K := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have f1 := fact_one_lt (p := p) (by linarith)
  have f2 := fact_ne_top (p := p)
  obtain ⟨v, hv, -, hvu, hvg⟩ := (VClass.wloc hh).exists_approx isOpen_shellC hKc hKs
  have hv1 : ∀ n, ContDiff ℝ 1 (v n) := fun n => (hv n).of_le (by exact_mod_cast le_top)
  have hvA : ∀ᶠ n in atTop, ∫⁻ x in {x | eN x ∈ Icc (rr k - ww k / 3) (rr k + ww k / 3)},
      ‖fderiv ℝ (v n) x‖ₑ ^ p ≤ ENNReal.ofReal A := by
    filter_upwards [hvg.eventually (ge_mem_nhds zero_lt_one)] with n hn
    have hgm := ((VClass.wloc hh).memLp K hKs hKc).1
    have hdm : AEStronglyMeasurable (fderiv ℝ (v n)) (volume.restrict K) :=
      ((hv1 n).continuous_fderiv one_ne_zero).aestronglyMeasurable
    have k1 : eLpNorm (fderiv ℝ (v n)) (ENNReal.ofReal p) (volume.restrict K) ≤
        ENNReal.ofReal (9 * (T : ℝ) ^ (1 / p) + 1) := by
      have e : fderiv ℝ (v n) = (fun x => fderiv ℝ (v n) x - h.grad x) + h.grad := by
        funext x; simp
      rw [e]
      refine (eLpNorm_add_le (hdm.sub hgm) hgm ?_).trans ?_
      · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      rw [add_comm, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
      exact add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono hKs le_rfl)).trans
        (VClass.eLpNorm_grad_le hpq hh)) hn
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le] at k1
    have k2 := ENNReal.rpow_le_rpow k1 hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le] at k2
    exact (lintegral_mono_set hsub).trans k2
  obtain ⟨ρ, hρ, hfr⟩ := exists_good_radius hp0 hv1 (r := rr k) (w := ww k / 3) (by linarith)
    (by linarith) (by linarith) hA0 hvA
  refine ⟨ρ, abs_le.2 ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, fun η hη => ?_⟩
  -- the energy is at most `D / w`
  set E : ℝ := D / ww k with hE
  have hE0 : 0 < E := by positivity
  have hDE : 4 ^ p * (3072 * A / (2 * (ww k / 3)) + 1) ≤ E := by
    have e0 : E = 4 ^ p * ((4608 * A + 1) / ww k) := by rw [hE, hD, mul_div_assoc]
    rw [e0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_div]
    have e : 3072 * A / (2 * (ww k / 3)) = 4608 * A / ww k := by field_simp; ring
    have : 1 ≤ 1 / ww k := by rw [le_div_iff₀ hw]; linarith
    linarith
  -- the number of squares
  obtain ⟨m, hm0, hmη⟩ : ∃ m : ℕ, 0 < m ∧
      2 / (1 - 2 / p) * (2 / m) ^ (1 - 2 / p) * E ^ (1 / p) ≤ η / 2 := by
    have t1 : Tendsto (fun m : ℕ => (2 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have t2 := ((t1.rpow_const (p := 1 - 2 / p) (Or.inr hs.le)).const_mul
      (2 / (1 - 2 / p))).mul_const (E ^ (1 / p))
    rw [Real.zero_rpow hs.ne', mul_zero, zero_mul] at t2
    obtain ⟨m, h1, h2⟩ := ((t2.eventually (ge_mem_nhds (half_pos hη))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨m, h2, h1⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set δ : ℝ := min (η / 4) (1 / (7 * m)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨n, hn, hnu⟩ := (hfr.and_eventually (Metric.tendstoUniformlyOn_iff.1 hvu δ hδ0)).exists
  -- the covers of the six charts
  have hcov := fun z : Fin 3 × Bool => exists_square_cover (p := p) (by linarith)
    ((hv1 n).comp (contDiff_sphChart (i := z.1) (abs_sgnB z.2) ρ)) hE0.le
    ((hn z.1 z.2).trans (ENNReal.ofReal_le_ofReal hDE)) hm0
  choose d hd0 hd1 hd2 hd3 using hcov
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hchK : ∀ (z : Fin 3 × Bool) a, sphChart z.1 (sgnB z.2) ρ a ∈ K := fun z a => by
    have e := eN_sphChart (i := z.1) (abs_sgnB z.2) hρ0.le a
    exact hsub (show eN (sphChart z.1 (sgnB z.2) ρ a) ∈ _ from e.symm ▸ hρ)
  refine ⟨(Fin 3 × Bool) × (Fin 2 → Fin m), inferInstance,
    fun j => h.toFun (sphChart j.1.1 (sgnB j.1.2) ρ (sqCtr m j.2)), fun j => d j.1 j.2 + 2 * δ,
    fun j => ⟨by linarith [hd0 j.1 j.2], ?_⟩, ?_, ?_⟩
  · have := (hd3 j.1 j.2).trans hmη
    linarith [min_le_left (η / 4) (1 / (7 * (m : ℝ)))]
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : eN x = ρ := hx
    obtain ⟨i, ε, a, hε, ha, hax⟩ := exists_chart_eq (x := x) (by rw [hx']; exact hρ0)
    obtain ⟨b, rfl⟩ : ∃ b, ε = sgnB b := by
      rcases hε with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    rw [hx'] at hax
    obtain ⟨j, hj⟩ := exists_mem_square hm0 ha
    refine mem_iUnion.2 ⟨((i, b), j), ?_⟩
    rw [mem_closedBall, ← hax]
    have k1 := hd1 (i, b) j a hj
    have k2 := hnu _ (hchK (i, b) a)
    have k3 := hnu _ (hchK (i, b) (sqCtr m j))
    rw [← dist_eq_norm] at k1
    simp only [Function.comp_apply] at k1
    have k4 := dist_triangle4 (h.toFun (sphChart i (sgnB b) ρ a)) (v n (sphChart i (sgnB b) ρ a))
      (v n (sphChart i (sgnB b) ρ (sqCtr m j))) (h.toFun (sphChart i (sgnB b) ρ (sqCtr m j)))
    rw [dist_comm (v n (sphChart i (sgnB b) ρ (sqCtr m j)))] at k4
    simp only at k2 k3
    linarith
  · have hwp : 1 ≤ ww k ^ (-(2 / p)) := by
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw (by linarith) ?_
      have : 0 < 2 / p := by positivity
      linarith
    have hEp : E ^ (2 / p) = D ^ (2 / p) * ww k ^ (-(2 / p)) := by
      rw [hE, Real.div_rpow hD0.le hw.le, Real.rpow_neg hw.le, div_eq_mul_inv]
    have hsq : ∀ z j, (d z j + 2 * δ) ^ 2 ≤ 2 * d z j ^ 2 + 8 * δ ^ 2 := fun z j => by
      nlinarith [sq_nonneg (d z j - 2 * δ)]
    have hδm : 48 * (m : ℝ) ^ 2 * δ ^ 2 ≤ 1 := by
      have h1 : δ * (7 * m) ≤ 1 := by
        rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      have h2 : 0 ≤ δ * (7 * m) := by positivity
      nlinarith
    rw [Fintype.sum_prod_type]
    calc ∑ z, ∑ j, (d z j + 2 * δ) ^ 2
        ≤ ∑ _z : Fin 3 × Bool, (2 * (M * E ^ (2 / p)) + (m : ℝ) ^ 2 * (8 * δ ^ 2)) := by
          refine Finset.sum_le_sum fun z _ => (Finset.sum_le_sum fun j _ => hsq z j).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          refine add_le_add (mul_le_mul_of_nonneg_left (hd2 z) zero_le_two) (le_of_eq ?_)
          simp
      _ = 12 * M * E ^ (2 / p) + 48 * (m : ℝ) ^ 2 * δ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
      _ ≤ 12 * M * D ^ (2 / p) * ww k ^ (-(2 / p)) + 1 * ww k ^ (-(2 / p)) := by
          rw [hEp]; refine add_le_add (le_of_eq (by ring)) (by linarith)
      _ = _ := by ring

end DetCofPos
