import DetCofPos.Weak.WeakInverse
import DetCofPos.CT.Position
import DetCofPos.Sel.ChartSel

/-!
# The two sides of a sphere contained in the preimage of a band

The only property of the fibres used here is `connectedPreimage`.
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

variable {p : ℝ} {sc : CofExp} {q : ℝ} {T : ℝ≥0} {h : W1p 3 3 (ENNReal.ofReal p) shellC}

/-- The bands are in the target of the deformation. -/
def sourceBand (u : Sp 3 → Sp 3) (k : ℕ) : Set (Sp 3) :=
  shellC ∩ u ⁻¹' band (rr k) (ww k)

/-- The position of a sphere given by the construction on a grid. -/
structure Placed (u : Sp 3 → Sp 3) (k : ℕ) (S : Set (Sp 3)) : Prop where
  band : S ⊆ sourceBand u k
  surrounds : (0 : Sp 3) ∈ inner S

theorem band_bounds (k : ℕ) :
    4 / 5 < rr k - ww k ∧ rr k + ww k < 89 / 100 := by
  constructor
  · linarith [(rr_mem (k + 1)).1, ww_add_le k, ww_pos (k + 1)]
  · linarith [(rr_mem k).2, ww_le k]

theorem band_near (hh : h ∈ VClass p sc q T (1 / 1000)) {k : ℕ} {x : Sp 3}
    (hx : x ∈ sourceBand h.toFun k) : 78 / 100 < eN x ∧ eN x < 90 / 100 := by
  have he := near_id (hh.2.1 x hx.1)
  have he' := abs_lt.mp (show |eN (h.toFun x) - rr k| < ww k from hx.2)
  obtain ⟨hl,hu⟩ := band_bounds k
  constructor <;> linarith [he.1,he.2,he'.1,he'.2]

theorem preimage_annulus (hp : 3 < p) (hh : h ∈ VClass p sc q T (1 / 1000))
    {a b : ℝ} (ha : 752 / 1000 ≤ a) (hb : b ≤ 998 / 1000) (hab : a < b) :
    IsConnected (shellC ∩ h.toFun ⁻¹' {y | eN y ∈ Ioo a b}) := by
  obtain ⟨z,hz⟩ := exists_eN_eq (show (0 : ℝ) ≤ (a+b)/2 by linarith)
  refine connectedPreimage hp hh (isOpen_Ioo.preimage continuous_eN)
    ⟨⟨z,?_⟩,isPreconnected_radii isPreconnected_Ioo ?_⟩ ?_
  · change eN z ∈ Ioo a b
    rw [hz]
    constructor <;> linarith
  · intro t ht
    exact show 0 < t by linarith [ht.1]
  · intro y hy
    exact ⟨ha.trans_lt hy.1,lt_of_lt_of_le hy.2 hb⟩

namespace Placed
variable {k : ℕ} {S : Set (Sp 3)} (hs : Placed h.toFun k S)
    (hh : h ∈ VClass p sc q T (1 / 1000))

include hs hh

theorem small {x : Sp 3} (hx : eN x ≤ 78 / 100) : x ∈ inner S := by
  have hcv : Convex ℝ {y : Sp 3 | eN y ≤ 78 / 100} := by
    intro u hu v hv a b ha hb hab
    have hu' := mul_le_mul_of_nonneg_left (show eN u ≤ 78 / 100 from hu) ha
    have hv' := mul_le_mul_of_nonneg_left (show eN v ≤ 78 / 100 from hv) hb
    refine (eN_add_le (a • u) (b • v)).trans ?_
    rw [eN_smul, eN_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith
  exact subset_inner_of_isPreconnected hcv.isPreconnected
    (fun y hy hyS => not_lt_of_ge hy (band_near hh (hs.band hyS)).1)
    (show eN (0 : Sp 3) ≤ 78 / 100 by rw [eN_eq_zero.2 rfl]; norm_num) hs.surrounds hx

theorem far {x : Sp 3} (hx : 90 / 100 ≤ eN x) : x ∈ outer S := by
  exact ⟨fun hxs => not_lt_of_ge hx (band_near hh (hs.band hxs)).2,
    fun hb => not_mem_inner_of_far (by norm_num : (0 : ℝ) < 90 / 100)
      (fun _ hy => (band_near hh (hs.band hy)).2) hx
      ⟨fun hxs => not_lt_of_ge hx (band_near hh (hs.band hxs)).2,hb⟩⟩

/-- A point whose image is below the band is inside the sphere. -/
theorem inside (hp : 3 < p) {x : Sp 3} (hx : x ∈ shellC)
    (hlo : eN (h.toFun x) < rr k - ww k) : x ∈ inner S := by
  by_cases ht : eN (h.toFun x) ≤ 752 / 1000
  · exact hs.small hh (by linarith [(near_id (hh.2.1 x hx)).1])
  obtain ⟨hl,hu⟩ := band_bounds k
  have hc := preimage_annulus hp hh (a := 752/1000) (b := rr k - ww k)
    le_rfl (by linarith [ww_pos k]) (by linarith)
  obtain ⟨z,hz⟩ := exists_eN_eq (by norm_num : (0 : ℝ) ≤ 77/100)
  have hzC : z ∈ shellC := ⟨by linarith, by linarith⟩
  have hz' := near_id (hh.2.1 z hzC)
  refine subset_inner_of_isPreconnected hc.isPreconnected ?_
    ⟨hzC, by exact ⟨by linarith [hz'.1],by linarith [hz'.2]⟩⟩
    (hs.small hh (by linarith)) ⟨hx,lt_of_not_ge ht,hlo⟩
  intro y hy hyS
  have hband := abs_lt.mp (show |eN (h.toFun y) - rr k| < ww k from (hs.band hyS).2)
  have hlow : eN (h.toFun y) < rr k - ww k := hy.2.2
  linarith [hband.1]

/-- A point whose image is above the band is outside the sphere. -/
theorem outside (hp : 3 < p) {x : Sp 3} (hx : x ∈ shellC)
    (hhi : rr k + ww k < eN (h.toFun x)) : x ∈ outer S := by
  by_cases ht : 998 / 1000 ≤ eN (h.toFun x)
  · exact hs.far hh (by linarith [(near_id (hh.2.1 x hx)).2])
  obtain ⟨hl,hu⟩ := band_bounds k
  have hc := preimage_annulus hp hh (a := rr k + ww k) (b := 998/1000)
    (by linarith [ww_pos k]) le_rfl (by linarith)
  obtain ⟨z,hz⟩ := exists_eN_eq (by norm_num : (0 : ℝ) ≤ 92/100)
  have hzC : z ∈ shellC := ⟨by linarith, by linarith⟩
  have hz' := near_id (hh.2.1 z hzC)
  have hf := hs.far hh (x := z) (by linarith)
  rw [← compl_inner_union,mem_compl_iff] at hf ⊢
  have hd : ∀ y ∈ shellC ∩ h.toFun ⁻¹' {y | eN y ∈ Ioo (rr k + ww k) (998/1000)}, y ∉ S := by
    intro y hy hyS
    have hband := abs_lt.mp (show |eN (h.toFun y) - rr k| < ww k from (hs.band hyS).2)
    have hhigh : rr k + ww k < eN (h.toFun y) := hy.2.1
    linarith [hband.2]
  rintro (hin|hon)
  · apply hf
    exact Or.inl (subset_inner_of_isPreconnected hc.isPreconnected hd
      ⟨hx,hhi,lt_of_not_ge ht⟩ hin ⟨hzC,by linarith [hz'.1],by linarith [hz'.2]⟩)
  · exact hd _ ⟨hx,hhi,lt_of_not_ge ht⟩ hon

theorem next_band (hp : 3 < p) : sourceBand h.toFun (k+1) ⊆ inner S := by
  intro x hx
  have hband := abs_lt.mp (show |eN (h.toFun x) - rr (k+1)| < ww (k+1) from hx.2)
  exact hs.inside hh hp hx.1 (by linarith [hband.2,ww_add_le k])

theorem layer (hp : 3 < p) {S' : Set (Sp 3)} (hs' : Placed h.toFun (k+1) S')
    {x : Sp 3} (hx : x ∈ gap S S') :
    x ∈ shellC ∧ rr (k+1) - ww (k+1) ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ rr k + ww k := by
  have hlo : 78 / 100 < eN x := lt_of_not_ge fun hle => hx.2 (hs'.small hh hle)
  have hhi : eN x < 90 / 100 := by
    by_contra! hle
    have hf := hs.far hh hle
    rw [← compl_inner_union,mem_compl_iff] at hf
    exact hf hx.1
  have hxC : x ∈ shellC := ⟨by linarith, by linarith⟩
  refine ⟨hxC,le_of_not_gt fun hlt => hx.2 (hs'.inside hh hp hxC hlt),le_of_not_gt fun hgt => ?_⟩
  have hf := hs.outside hh hp hxC hgt
  rw [← compl_inner_union,mem_compl_iff] at hf
  exact hf hx.1

end Placed
end DetCofPos.ReverseFilling
