import DetCofPos.Analysis.Injective
import DetCofPos.Checks

/-!
# Lemma 2.1 of [CT]: injectivity of the maps of the class `V(T)`

Let `h ∈ V(T)` and `Y = {3/4 + 2δ < |y| < 1 - 2δ}` with `δ = 10⁻³`.

* `VClass.exists_invData`: `h` is injective on a set of full measure of `𝒞 ∩ h⁻¹(Y)`, and its image
  covers almost all of `Y`.
* `VClass.injOn`: `h` is injective on `𝒞 ∩ h⁻¹(Y)`.
* `mem_shellO`: this set contains `{3/4 + 3δ < |x| < 1 - 3δ}`.

The proof does not use the topological degree nor a cited area formula: the facts needed are proved
in `DetCofPos/Analysis`. The bound `∫ |Dv|^σ ≤ T` for the inverse is in `DetCofPos/CT/InverseMap.lean`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- The open set `Y = {3/4 + 2δ < |y| < 1 - 2δ}`, `δ = 10⁻³`. -/
def shellY : Set (Sp 3) := {y | 752 / 1000 < eN y ∧ eN y < 998 / 1000}

/-- The open set `O = 𝒞 ∩ h⁻¹(Y)`. -/
def shellO (h : Sp 3 → Sp 3) : Set (Sp 3) := shellC ∩ h ⁻¹' shellY

theorem isOpen_shellY : IsOpen shellY :=
  (isOpen_lt continuous_const continuous_eN).inter (isOpen_lt continuous_eN continuous_const)

theorem isCompact_annulus (s t : ℝ) : IsCompact (annulus s t) := by
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const continuous_eN).inter
    (isClosed_le continuous_eN continuous_const)) ((isBounded_eN_lt (t + 1)).subset fun x hx => ?_)
  have : eN x ≤ t := hx.2
  change eN x < t + 1
  linarith

theorem abs_eN_sub_le (x y : Sp 3) : |eN x - eN y| ≤ eN (x - y) := by
  rw [abs_le]
  have h1 := eN_add_le (x - y) y
  have h2 := eN_add_le (y - x) x
  rw [sub_add_cancel] at h1 h2
  rw [eN_sub_comm y x] at h2
  constructor <;> linarith

section

variable {h : Sp 3 → Sp 3}

theorem near_id {x : Sp 3} (hx : eN (h x - x) ≤ 1 / 1000) :
    eN x - 1 / 1000 ≤ eN (h x) ∧ eN (h x) ≤ eN x + 1 / 1000 := by
  have := abs_le.1 ((abs_eN_sub_le (h x) x).trans hx)
  constructor <;> linarith [this.1, this.2]

theorem mem_shellO (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) {x : Sp 3}
    (h1 : 753 / 1000 < eN x) (h2 : eN x < 997 / 1000) : x ∈ shellO h := by
  have hx : x ∈ shellC := ⟨by linarith, by linarith⟩
  have := near_id (hh x hx)
  exact ⟨hx, by constructor <;> linarith [this.1, this.2]⟩

theorem homotopicId_of_near (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) :
    HomotopicId shellC shellY h := by
  refine ⟨isOpen_shellC, isOpen_shellY, fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    fun K hKY _ => ⟨annulus (751 / 1000) (999 / 1000), fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩, isCompact_annulus _ _, fun x hx t ht hxK => ?_⟩⟩
  have h1 := hKY hxK
  have h2 : eN (x + t • (h x - x) - x) ≤ 1 / 1000 := by
    rw [add_sub_cancel_left, eN_smul, abs_of_nonneg ht.1]
    nlinarith [hh x hx, ht.1, ht.2, eN_nonneg (h x - x)]
  have h3 := abs_le.1 ((abs_eN_sub_le _ _).trans h2)
  exact ⟨by linarith [h1.1, h3.2], by linarith [h1.2, h3.1]⟩

end

section VClass

variable {p : ℝ} {sc : CofExp} {q : ℝ} {T : ℝ≥0∞} {h : W1p 3 3 (ENNReal.ofReal p) shellC}

theorem gradM_eq_mt {r : ℝ≥0∞} {Ω : Set (Sp 3)} (u : W1p 3 3 r Ω) (x : Sp 3) :
    gradM u x = mt (u.grad x) := rfl

theorem VClass.wloc (hh : h ∈ VClass p sc q T (1 / 1000)) :
    WLoc (ENNReal.ofReal p) shellC h.toFun h.grad := h.wloc hh.1.1

theorem VClass.det_pos (hh : h ∈ VClass p sc q T (1 / 1000)) :
    ∀ᵐ x ∂volume.restrict shellC, 0 < (h.grad x).det := by
  filter_upwards [hh.1.2] with x hx
  rwa [gradM_eq_mt, det_mt] at hx

/-- The part of `H` which controls the inverse map. -/
theorem ofReal_cof_add_det_le_H (L : Mat 3 3) :
    ENNReal.ofReal (cofN (mt L) ^ (sc : ℝ) + L.det ^ (-q)) ≤ H p sc q (mt L) := by
  by_cases hd : 0 < (mt L).det
  · rw [H_of_pos hd, Hr, det_mt, add_assoc]
    have h0 := frob_nonneg (mt L)
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
  · rw [H_of_nonpos hd]; exact le_top

theorem VClass.lintegral_det_lt_top (hT : T < ⊤) (hh : h ∈ VClass p sc q T (1 / 1000))
    {K : Set (Sp 3)} (hK : K ⊆ shellC) :
    ∫⁻ x in K, ENNReal.ofReal (cofN (mt (h.grad x)) ^ (sc : ℝ) + (h.grad x).det ^ (-q)) < ⊤ :=
  calc ∫⁻ x in K, ENNReal.ofReal (cofN (mt (h.grad x)) ^ (sc : ℝ) + (h.grad x).det ^ (-q))
      ≤ ∫⁻ x in K, H p sc q (gradM h x) :=
        lintegral_mono fun x => ofReal_cof_add_det_le_H (h.grad x)
    _ ≤ ∫⁻ x in shellC, H p sc q (gradM h x) := lintegral_mono_set hK
    _ ≤ T := hh.2.2
    _ < ⊤ := hT

theorem VClass.exists_invData (hpq : Regime p sc q) (hh : h ∈ VClass p sc q T (1 / 1000)) :
    ∃ D v, InvData (ENNReal.ofReal p) (shellO h.toFun) shellY h.toFun h.grad D v :=
  DetCofPos.exists_invData hpq.three_lt (homotopicId_of_near hh.2.1) (VClass.wloc hh)
    (VClass.det_pos hh)

theorem VClass.isOpen_shellO (hh : h ∈ VClass p sc q T (1 / 1000)) : IsOpen (shellO h.toFun) :=
  hh.1.1.isOpen_inter_preimage isOpen_shellC isOpen_shellY

/-- **Lemma 2.1 of [CT], injectivity.** -/
theorem VClass.injOn (hpq : Regime p sc q) (hT : T < ⊤) (hh : h ∈ VClass p sc q T (1 / 1000)) :
    InjOn h.toFun (shellO h.toFun) := by
  obtain ⟨D, v, hD⟩ := VClass.exists_invData hpq hh
  exact hD.injOn_dom hpq (VClass.isOpen_shellO hh) isOpen_shellY (fun x hx => hx.2)
    fun K hK _ => VClass.lintegral_det_lt_top hT hh (hK.trans inter_subset_left)

end VClass

end DetCofPos
