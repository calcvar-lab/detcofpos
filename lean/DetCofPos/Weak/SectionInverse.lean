import DetCofPos.Weak.WeakInverse
import DetCofPos.Sel.FineCover
import DetCofPos.Weak.SectionApprox
import DetCofPos.Weak.SectionRadius
import DetCofPos.Weak.SectionLimit
import DetCofPos.Weak.SectionCover

/-!
# The inverse map on a sphere

`exists_section`: for `σ > 2`, the weak inverse of `h ∈ V(T)` has a continuous trace `f` on a sphere
whose radius `ρ` is in the central third of the band. Everywhere on this sphere, `h ∘ f = Id` and
`|f y - y| ≤ 1/1000`. The image of `f` has fine covers with a uniform constant.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

variable {p : ℝ} {sc : CofExp} {q : ℝ}

/-- Bound of the energy of the smooth approximations on a subset of `K`. -/
theorem lintegral_approx_le {s : ℝ} (hs : 1 < s) {g : Sp 3 → Mat 3 3} {K S : Set (Sp 3)}
    (hSK : S ⊆ K) (hg : AEStronglyMeasurable g (volume.restrict K)) {B : ℝ} (hB : 0 ≤ B)
    (hgB : eLpNorm g (ENNReal.ofReal s) (volume.restrict K) ≤ ENNReal.ofReal B)
    {v : Sp 3 → Tgt 3} (hv : ContDiff ℝ 1 v)
    (hvg : eLpNorm (fun x => fderiv ℝ v x - g x) (ENNReal.ofReal s) (volume.restrict K) ≤ 1) :
    ∫⁻ x in S, ‖fderiv ℝ v x‖ₑ ^ s ≤ ENNReal.ofReal ((B + 1) ^ s) := by
  have hs0 : 0 < s := by linarith
  have hdm : AEStronglyMeasurable (fderiv ℝ v) (volume.restrict K) :=
    (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have k1 : eLpNorm (fderiv ℝ v) (ENNReal.ofReal s) (volume.restrict K) ≤
      ENNReal.ofReal (B + 1) := by
    have e : fderiv ℝ v = (fun x => fderiv ℝ v x - g x) + g := by
      funext x; simp
    rw [e]
    refine (eLpNorm_add_le (hdm.sub hg) hg ?_).trans ?_
    · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs.le
    rw [add_comm, ENNReal.ofReal_add hB zero_le_one, ENNReal.ofReal_one]
    exact add_le_add hgB hvg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hs0).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs0.le] at k1
  have k2 := ENNReal.rpow_le_rpow k1 hs0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le] at k2
  exact (lintegral_mono_set hSK).trans k2

/-- The relations which hold almost everywhere in the six charts hold everywhere on the sphere. -/
theorem section_everywhere {h f : Sp 3 → Sp 3} (hh : ContinuousOn h shellC) {ρ : ℝ}
    (hρ1 : 79 / 100 ≤ ρ) (hρ2 : ρ ≤ 89 / 100) (hf : ContinuousOn f (sph ρ))
    (hae : ∀ (i : Fin 3) (b : Bool), ∀ᵐ a : Sp 2, (∀ l, |a l| ≤ 1) →
      h (f (sphChart i (sgnB b) ρ a)) = sphChart i (sgnB b) ρ a ∧
        eN (f (sphChart i (sgnB b) ρ a) - sphChart i (sgnB b) ρ a) ≤ 1 / 1000) :
    ∀ y ∈ sph ρ, f y ∈ shellC ∧ h (f y) = y ∧ eN (f y - y) ≤ 1 / 1000 := by
  have hρ : 0 < ρ := by linarith
  intro y hy
  have hy' : eN y = ρ := hy
  obtain ⟨i, ε, a, hε, ha, hay⟩ := exists_chart_eq (x := y) (by rw [hy']; exact hρ)
  obtain ⟨b, rfl⟩ : ∃ b, ε = sgnB b := by
    rcases hε with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  rw [hy'] at hay
  set c : Sp 2 → Sp 3 := sphChart i (sgnB b) ρ with hc
  have hcc : Continuous c := (contDiff_sphChart (abs_sgnB b) ρ).continuous
  have hcs : ∀ a, c a ∈ sph ρ := fun a => eN_sphChart (abs_sgnB b) hρ.le a
  have hfc : Continuous fun a => f (c a) := hf.comp_continuous hcc hcs
  set S : Set (Sp 2) := {a | (∀ l, |a l| ≤ 1) ∧
    a ∈ {a | h (f (c a)) = c a ∧ eN (f (c a) - c a) ≤ 1 / 1000}} with hS
  have haS : a ∈ closure S := box_subset_closure (hae i b) ha
  have h1 : ∀ x : Sp 2, x ∈ closure S → eN (f (c x) - c x) ≤ 1 / 1000 := fun x hx =>
    closure_minimal (fun z hz => hz.2.2)
      (isClosed_le (continuous_eN.comp (hfc.sub hcc)) continuous_const) hx
  have h2 := h1 a haS
  have h3 : f (c a) ∈ shellC := by
    have k := abs_eN_sub_le (f (c a)) (c a)
    have e : eN (c a) = ρ := hcs a
    rw [e] at k
    obtain ⟨k1, k2⟩ := abs_le.1 (k.trans h2)
    exact ⟨by linarith, by linarith⟩
  have h4 : h (f (c a)) = c a := by
    have t1 : ContinuousAt (fun x => h (f (c x))) a :=
      ContinuousAt.comp (f := fun x => f (c x)) (g := h)
        (hh.continuousAt (isOpen_shellC.mem_nhds h3)) hfc.continuousAt
    have t2 : Tendsto (fun x => h (f (c x))) (𝓝[S] a) (𝓝 (h (f (c a)))) :=
      t1.tendsto.mono_left nhdsWithin_le_nhds
    have t3 : Tendsto (fun x => h (f (c x))) (𝓝[S] a) (𝓝 (c a)) :=
      (hcc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun x hx => hx.2.1.symm)
    have : (𝓝[S] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 haS
    exact tendsto_nhds_unique t2 t3
  rw [← hay]
  exact ⟨h3, h4, h2⟩

/-- **The inverse map on a sphere.** The constant depends only on `p, s, q, T`. -/
theorem exists_section (hp : 3 < p) (hq : 0 < q) (hs : 2 < sigmaC p sc q) (T : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h ∈ VClass p sc q T (1 / 1000), ∀ k : ℕ, ∃ ρ : ℝ, |ρ - rr k| ≤ ww k / 3 ∧
      ∃ f : Sp 3 → Sp 3, ContinuousOn f (sph ρ) ∧
        (∀ y ∈ sph ρ, f y ∈ shellC ∧ h.toFun (f y) = y ∧ eN (f y - y) ≤ 1 / 1000) ∧
        InjOn f (sph ρ) ∧ FineCovers (f '' sph ρ) (C * ww k ^ (-(2 / sigmaC p sc q))) := by
  set s := sigmaC p sc q with hsdef
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have h2s : 2 / s < 1 := (div_lt_one hs0).2 hs
  have hs2 : 0 < 1 - 2 / s := by linarith
  set B : ℝ := 9 * (T : ℝ) ^ (1 / s) with hB
  have hB0 : 0 ≤ B := by positivity
  set A : ℝ := (B + 1) ^ s with hA
  have hA0 : 0 ≤ A := by positivity
  set D : ℝ := 4 ^ s * (4608 * A + 1) with hD
  have hD0 : 0 < D := by positivity
  set M : ℝ := 4 * (2 / (1 - 2 / s)) ^ 2 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨12 * M * D ^ (2 / s) + 1, by
    have : 0 ≤ 12 * M * D ^ (2 / s) := by positivity
    linarith, fun h hh k => ?_⟩
  have hw := ww_pos k
  have hw1 := ww_le k
  obtain ⟨r1, r2⟩ := rr_mem k
  obtain ⟨w, hwr, -, hwe, -⟩ := weakInverse hp hq (by linarith) hh
  have f1 : Fact (1 < ENNReal.ofReal s) := fact_one_lt hs1
  have f2 : Fact (ENNReal.ofReal s ≠ ⊤) := fact_ne_top s
  set K : Set (Sp 3) := annulus (79 / 100) (89 / 100) with hK
  have hKc : IsCompact K := isCompact_annulus _ _
  have hKs : K ⊆ shellY := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub : {x | eN x ∈ Icc (rr k - ww k / 3) (rr k + ww k / 3)} ⊆ K := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- smooth approximation of the inverse
  obtain ⟨v, hv, hvu, hvg⟩ := exists_ae_approx DetCofPos.isOpen_shellY w.memLp w.memLp_grad w.weak
    hKc hKs
  have hv1 : ∀ n, ContDiff ℝ 1 (v n) := fun n => (hv n).of_le (by exact_mod_cast le_top)
  have hgB : eLpNorm w.grad (ENNReal.ofReal s) (volume.restrict K) ≤ ENNReal.ofReal B :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hKs le_rfl)).trans
      (eLpNorm_le_of_lintegral_frob hs0 hwe)
  have hvA : ∀ᶠ n in atTop, ∫⁻ x in {x | eN x ∈ Icc (rr k - ww k / 3) (rr k + ww k / 3)},
      ‖fderiv ℝ (v n) x‖ₑ ^ s ≤ ENNReal.ofReal A := by
    filter_upwards [hvg.eventually (ge_mem_nhds zero_lt_one)] with n hn
    exact lintegral_approx_le hs1 hsub
      (w.memLp_grad.1.mono_measure (Measure.restrict_mono hKs le_rfl)) hB0 hgB (hv1 n) hn
  -- the exceptional set
  set Z : Set (Sp 3) := {x | ¬ (x ∈ K → Tendsto (fun n => v n x) atTop (𝓝 (w.toFun x)) ∧
    h.toFun (w.toFun x) = x ∧ eN (w.toFun x - x) ≤ 1 / 1000)} with hZ
  have hZ0 : volume Z = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hvu, (ae_restrict_iff' DetCofPos.isOpen_shellY.measurableSet).1 hwr]
      with x h1 h2 hx
    exact ⟨h1 hx, (h2 (hKs hx)).2.1, (h2 (hKs hx)).2.2⟩
  have hI2 : Icc (rr k - ww k / 3) (rr k + ww k / 3) ⊆ Icc (1 / 2) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hP : ∀ᵐ t ∂volume.restrict (Icc (rr k - ww k / 3) (rr k + ww k / 3)),
      ∀ (i : Fin 3) (b : Bool), ∀ᵐ a : Sp 2, (∀ l, |a l| ≤ 1) → sphChart i (sgnB b) t a ∉ Z :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun b => ae_chart hZ0 (abs_sgnB b) measurableSet_Icc hI2
  -- the radius and the subsequence
  obtain ⟨ρ, hρ, hρP, hfr⟩ := exists_good_radius_ae hs0 hv1 (r := rr k) (w := ww k / 3)
    (by linarith) (by linarith) (by linarith) hA0 hvA hP
  obtain ⟨φ, hφ, hφE⟩ := extraction_of_frequently_atTop hfr
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hρK : ∀ y ∈ sph ρ, y ∈ K := fun y hy =>
    hsub (show eN y ∈ _ from (show eN y = ρ from hy).symm ▸ hρ)
  set E : ℝ := D / ww k with hE
  have hE0 : 0 < E := by positivity
  have hDE : 4 ^ s * (3072 * A / (2 * (ww k / 3)) + 1) ≤ E := by
    have e0 : E = 4 ^ s * ((4608 * A + 1) / ww k) := by rw [hE, hD, mul_div_assoc]
    rw [e0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [add_div]
    have e : 3072 * A / (2 * (ww k / 3)) = 4608 * A / ww k := by field_simp; ring
    have : 1 ≤ 1 / ww k := by rw [le_div_iff₀ hw]; linarith
    linarith
  have hvE : ∀ n (i : Fin 3) (b : Bool), ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1},
      ‖fderiv ℝ (fun a => v (φ n) (sphChart i (sgnB b) ρ a)) a‖ₑ ^ s ≤ ENNReal.ofReal E :=
    fun n i b => (hφE n i b).trans (ENNReal.ofReal_le_ofReal hDE)
  have hgood : ∀ (i : Fin 3) (b : Bool), ∀ᵐ a : Sp 2, (∀ l, |a l| ≤ 1) →
      Tendsto (fun n => v (φ n) (sphChart i (sgnB b) ρ a)) atTop
        (𝓝 (w.toFun (sphChart i (sgnB b) ρ a))) ∧
      h.toFun (w.toFun (sphChart i (sgnB b) ρ a)) = sphChart i (sgnB b) ρ a ∧
      eN (w.toFun (sphChart i (sgnB b) ρ a) - sphChart i (sgnB b) ρ a) ≤ 1 / 1000 := by
    intro i b
    filter_upwards [hρP i b] with a ha hab
    obtain ⟨k1, k2, k3⟩ := not_not.1 (ha hab) (hρK _ (eN_sphChart (abs_sgnB b) hρ0.le a))
    exact ⟨k1.comp hφ.tendsto_atTop, k2, k3⟩
  -- the continuous limit
  obtain ⟨f, hfu, hfc⟩ := exists_sphere_limit hs (v := fun n => v (φ n)) (fun n => hv1 _) hE0.le
    hρ0 hvE fun i b => (hgood i b).mono fun a ha hab => ⟨_, (ha hab).1⟩
  have hall := section_everywhere (h := h.toFun) hh.1.1 (ρ := ρ) (by linarith [hρ.1])
    (by linarith [hρ.2]) hfc fun i b => by
      filter_upwards [hgood i b] with a ha hab
      obtain ⟨k1, k2, k3⟩ := ha hab
      have e : f (sphChart i (sgnB b) ρ a) = w.toFun (sphChart i (sgnB b) ρ a) :=
        tendsto_nhds_unique (hfu.tendsto_at (eN_sphChart (abs_sgnB b) hρ0.le a)) k1
      rw [e]
      exact ⟨k2, k3⟩
  refine ⟨ρ, abs_le.2 ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, f, hfc, hall, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [← (hall x hx).2.1, ← (hall y hy).2.1, hxy]
  · have hF := fineCovers_of_limit hs (v := fun n => v (φ n)) (fun n => hv1 _) hE0.le hρ0 hvE hfu
    have hwp : 1 ≤ ww k ^ (-(2 / s)) := by
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw (by linarith) ?_
      have : 0 < 2 / s := by positivity
      linarith
    have hEp : E ^ (2 / s) = D ^ (2 / s) * ww k ^ (-(2 / s)) := by
      rw [hE, Real.div_rpow hD0.le hw.le, Real.rpow_neg hw.le, div_eq_mul_inv]
    intro η hη
    obtain ⟨J, hJ, y, d, k1, k2, k3⟩ := hF η hη
    refine ⟨J, hJ, y, d, k1, k2, k3.trans ?_⟩
    rw [hEp]
    calc 12 * M * (D ^ (2 / s) * ww k ^ (-(2 / s))) + 1
        ≤ 12 * M * (D ^ (2 / s) * ww k ^ (-(2 / s))) + ww k ^ (-(2 / s)) := by linarith
      _ = _ := by ring

end DetCofPos.ReverseFilling
