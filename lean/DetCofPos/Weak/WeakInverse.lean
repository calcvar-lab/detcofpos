import DetCofPos.Paper.ShellInverse
import DetCofPos.CT.Theorem
import DetCofPos.RT.Comp
import DetCofPos.Weak.Regime

/-!
# The inverse map almost everywhere

* `WeakRegime.two_lt_sigma`: `2/s + 1/q < 1` gives `σ > 2`.
* `weakInverse` (`lem:shellinverse`): every `h ∈ V(T)` has an inverse almost everywhere, in `W^{1,σ}(Y)`. No continuity of
  the inverse is stated.
* `connectedPreimage` (`lem:connected`): the preimage of a connected open subset of `Y` is connected.

Adapted from `DetCofPos.CT.InverseMap`, `DetCofPos.Analysis.Injective`,
`DetCofPos.Paper.ShellInverse` and `DetCofPos.Analysis.Pieces`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

variable {p : ℝ} {sc : CofExp} {q : ℝ}

theorem _root_.DetCofPos.WeakRegime.two_lt_sigma (h : WeakRegime p sc q) : 2 < sigmaC p sc q := by
  obtain ⟨-, hq, h⟩ := h
  have hs := sc.pos
  rw [sigmaC, lt_div_iff₀ (by positivity)]
  have e : 2 * (1 / (sc : ℝ) + 1 / q) = 2 / (sc : ℝ) + 1 / q + 1 / q := by ring
  rw [e]; linarith

/-- The pointwise bound of the inverse matrix, for `σ > 1`. -/
theorem inverse_cost (hq : 0 < q) (h1 : 1 < sigmaC p sc q) {L : Mat 3 3} (hL : 0 < L.det) :
    L.det * frob (mt L.inverse) ^ sigmaC p sc q ≤ Hr p sc q (mt L) := by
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
  rw [h3, Hr, det_mt]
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
  have a2 : 0 ≤ frob (mt L) ^ p := Real.rpow_nonneg (frob_nonneg _) _
  have a1 : 0 ≤ cofN (mt L) ^ (sc : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right w1 a1, mul_le_mul_of_nonneg_right w2 b0]
/-- The inverse almost everywhere. The continuity of this inverse is not assumed or proved. -/
theorem weakInverse (hp : 3 < p) (hq : 0 < q) (h1s : 1 < sigmaC p sc q) {T : ℝ≥0}
    {h : W1p 3 3 (ENNReal.ofReal p) shellC} (hh : h ∈ VClass p sc q T (1/1000)) :
    ∃ w : W1p 3 3 (ENNReal.ofReal (sigmaC p sc q)) shellY,
      (∀ᵐ y ∂volume.restrict shellY, w.toFun y ∈ shellC ∧ h.toFun (w.toFun y) = y ∧
        eN (w.toFun y - y) ≤ 1/1000) ∧
      (∀ᵐ x ∂volume.restrict (shellO h.toFun), w.toFun (h.toFun x) = x) ∧
      (∫⁻ y in shellY, ENNReal.ofReal (frob (gradM w y) ^ sigmaC p sc q)) ≤ T ∧
      ∀ Z : Set (Sp 3), volume Z = 0 → volume (shellO h.toFun ∩ h.toFun ⁻¹' Z) = 0 := by
  obtain ⟨D,B,hD⟩ := DetCofPos.exists_invData hp (homotopicId_of_near hh.2.1)
    (VClass.wloc hh) (VClass.det_pos hh)
  have f1 := fact_one_lt (show 1 < p by linarith)
  have f2 := fact_ne_top (p := p)
  have hr3 : 3 ≤ ENNReal.ofReal p := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hid : WLoc (ENNReal.ofReal p) (shellO h.toFun) (fun x => x)
      (fun _ => ContinuousLinearMap.id ℝ (Sp 3)) :=
    (wloc_of_contDiff _ _ (contDiff_id (𝕜 := ℝ) (E := Sp 3) (n := 1))).congr (fun _ _ => rfl)
      fun x _ => fderiv_id
  let G := InvData.grad (fun _ => ContinuousLinearMap.id ℝ (Sp 3)) h.grad B
  have hO := VClass.isOpen_shellO hh
  have hY := DetCofPos.isOpen_shellY
  have hw : HasWeakGrad shellY B G := hD.hasWeakGrad hr3 hO hid
  have he : ∫⁻ y in shellY, ENNReal.ofReal (frob (mt (G y)) ^ sigmaC p sc q) ≤ T := by
    rw [← lintegral_indicator hY.measurableSet, hD.lintegral_eq fun y hy => indicator_of_notMem hy _]
    refine le_trans ?_ ((lintegral_mono_set (hD.sub.trans inter_subset_left) :
      (∫⁻ x in D, H p sc q (gradM h x)) ≤ ∫⁻ x in shellC, H p sc q (gradM h x)).trans hh.2.2)
    refine setLIntegral_mono_ae' hD.meas (Eventually.of_forall fun x hx => ?_)
    have hpos := hD.pos x hx
    have eg : G (h.toFun x) = (h.grad x).inverse := by
      unfold G InvData.grad
      rw [hD.inv x hx]
      exact ContinuousLinearMap.id_comp _
    rw [indicator_of_mem (show h.toFun x ∈ shellY from (hD.sub hx).2), eg, ← ENNReal.ofReal_mul hpos.le, gradM_eq_mt,
      H_of_pos (by rwa [det_mt])]
    exact ENNReal.ofReal_le_ofReal (inverse_cost hq h1s hpos)
  have hr : ∀ᵐ y ∂volume.restrict shellY, B y ∈ shellC ∧ h.toFun (B y) = y ∧
      eN (B y - y) ≤ 1/1000 := by
    rw [ae_restrict_iff' hY.measurableSet]
    filter_upwards [hD.ae_mem] with y hy hyY
    obtain ⟨x,hx,rfl⟩ := hy hyY
    rw [hD.inv x hx]
    have hxc : x ∈ shellC := (hD.sub hx).1
    exact ⟨hxc,rfl,by rw [eN_sub_comm]; exact hh.2.1 x hxc⟩
  have : IsFiniteMeasure (volume.restrict shellY) :=
    ⟨by simpa using Paper.volume_shellY_ne_top.lt_top⟩
  have mb : MemLp B (ENNReal.ofReal (sigmaC p sc q)) (volume.restrict shellY) := by
    have hm : LocallyIntegrableOn B shellY :=
      (locallyIntegrableOn_iff hY.isLocallyClosed).2 fun K hK hKc =>
        hD.integrableOn_fun hr3 (w := fun x => x) continuousOn_id hKc hK
    refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
    filter_upwards [hr] with y hy using (norm_le_eN _).trans hy.1.2.le
  have mg : MemLp G (ENNReal.ofReal (sigmaC p sc q)) (volume.restrict shellY) := by
    refine ⟨?_, (eLpNorm_le_of_lintegral_frob (by linarith [h1s]) he).trans_lt
      ENNReal.ofReal_lt_top⟩
    refine LocallyIntegrableOn.aestronglyMeasurable
      ((locallyIntegrableOn_iff hY.isLocallyClosed).2 fun K hK hKc => ?_)
    exact hD.integrableOn_grad hr3 hid hKc hK
  exact ⟨⟨B,G,mb,mg,hw⟩,hr,hD.ae_inv hO,he,fun _ hZ => hD.volume_preimage_null hZ⟩

/-- The preimage of a connected open subset of `Y` is connected. The proof composes a locally
constant function with the inverse almost everywhere. -/
theorem connectedPreimage (hp : 3 < p) {T : ℝ≥0}
    {h : W1p 3 3 (ENNReal.ofReal p) shellC} (hh : h ∈ VClass p sc q T (1/1000))
    {U : Set (Sp 3)} (hU : IsOpen U) (hc : IsConnected U) (hsub : U ⊆ shellY) :
    IsConnected (shellC ∩ h.toFun ⁻¹' U) := by
  classical
  have hn := homotopicId_of_near hh.2.1
  have hn' : HomotopicId shellC U h.toFun :=
    ⟨hn.isOpen_dom, hU, hsub.trans hn.sub, fun K hK => hn.proper K (hK.trans hsub)⟩
  let O := shellC ∩ h.toFun ⁻¹' U
  have hO : IsOpen O := hh.1.1.isOpen_inter_preimage isOpen_shellC hU
  obtain ⟨D,B,hD⟩ := DetCofPos.exists_invData hp hn' (VClass.wloc hh) (VClass.det_pos hh)
  have f1 := fact_one_lt (show 1 < p by linarith)
  have f2 := fact_ne_top (p := p)
  have hr3 : 3 ≤ ENNReal.ofReal p := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hne : O.Nonempty := by
    obtain ⟨y,hy⟩ := hc.nonempty
    obtain ⟨x,hx,-⟩ := hD.subset_image hU hy
    exact ⟨x,hx⟩
  refine ⟨hne, ?_⟩
  intro P R hP hR hcov hOP hOR
  by_contra hsep
  have hnP : ∀ x ∈ O ∩ R, x ∉ P := fun x hx hxP => hsep ⟨x,hx.1,hxP,hx.2⟩
  let s : Sp 3 → Tgt 1 := fun x => if x ∈ P then 1 else 0
  have hw : WLoc (ENNReal.ofReal p) O s (fun _ => 0) := by
    refine wloc_of_locally f1.out.le fun x hx => ?_
    rcases hcov hx with ha | ha
    · refine ⟨P,hP,ha,?_⟩
      exact (wloc_of_contDiff _ _ (u := fun _ => (1 : Tgt 1)) contDiff_const).congr
        (fun y hy => by simp [s, hy]) (fun y _ => by simp)
    · refine ⟨O ∩ R,hO.inter hR,⟨hx,ha⟩,?_⟩
      exact (wloc_of_contDiff _ _ (u := fun _ => (0 : Tgt 1)) contDiff_const).congr
        (fun y hy => by simp [s, hnP y hy]) (fun y _ => by simp)
  have hgrad : HasWeakGrad U (fun y => s (B y)) (fun _ => 0) := by
    have eg : InvData.grad (fun _ => (0 : Mat 1 3)) h.grad B = fun _ => 0 := by
      funext y
      exact ContinuousLinearMap.zero_comp _
    rw [← eg]
    exact hD.hasWeakGrad hr3 hO hw
  have hmem : ∀ K ⊆ U, IsCompact K →
      MemLp (fun y => s (B y)) (ENNReal.ofReal 4) (volume.restrict K) := by
    intro K hK hk
    have := isFiniteMeasure_compact hk
    refine MemLp.of_bound (hD.integrableOn_fun hr3 hw.cont hk hK).1 1
      (Eventually.of_forall fun y => ?_)
    dsimp [s]
    split <;> simp
  let Q : Tgt 1 → Set (Sp 3) := fun c =>
    {z | ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧ ∀ᵐ y, y ∈ V → s (B y) = c}
  have hQo : ∀ c, IsOpen (Q c) := fun c => isOpen_iff_mem_nhds.2 fun z ⟨V,hV,hz,hVU,he⟩ =>
    mem_of_superset (hV.mem_nhds hz) fun y hy => ⟨V,hV,hy,hVU,he⟩
  have hcov' : U ⊆ Q 1 ∪ Q 0 := by
    intro z hz
    obtain ⟨c,V,hV,hzV,hVU,he⟩ := ae_const_of_weakGrad_zero hU hmem hgrad hz
    have heQ : z ∈ Q c := ⟨V,hV,hzV,hVU,he⟩
    obtain ⟨y,hy,hy'⟩ := PieceMap.exists_mem_of_ae hV ⟨z,hzV⟩ he
    have ec := (hy' hy).symm
    dsimp [s] at ec
    split at ec
    · exact Or.inl (ec ▸ heQ)
    · exact Or.inr (ec ▸ heQ)
  have hval : ∀ x ∈ O, ∀ c, h.toFun x ∈ Q c → s x = c := by
    intro x hx c hc'
    obtain ⟨V,hV,hxV,-,he⟩ := hc'
    have hVs : IsOpen (O ∩ h.toFun ⁻¹' V) :=
      hD.wloc.cont.isOpen_inter_preimage hO hV
    have hae : ∀ᵐ t, t ∈ O → h.toFun t ∈ V → s t = c := by
      rw [← ae_restrict_iff' hO.measurableSet]
      filter_upwards [hD.ae_comp hO he, hD.ae_inv hO] with t ht heq hv
      simpa only [heq] using ht hv
    have hloc : ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ t ∈ O ∩ W, s t = s x := by
      rcases hcov hx with ha | ha
      · exact ⟨P,hP,ha,fun t ht => by simp [s,ht.2,ha]⟩
      · exact ⟨R,hR,ha,fun t ht => by simp [s,hnP t ht,hnP x ⟨hx,ha⟩]⟩
    obtain ⟨W,hW,hxW,hw'⟩ := hloc
    obtain ⟨t,⟨⟨ht,htV⟩,htW⟩,het⟩ := PieceMap.exists_mem_of_ae (hVs.inter hW)
      ⟨x,⟨hx,hxV⟩,hxW⟩ hae
    exact (hw' t ⟨ht,htW⟩).symm.trans (het ht htV)
  obtain ⟨x,hx,hxP⟩ := hOP
  obtain ⟨z,hz,hzR⟩ := hOR
  have h1 : h.toFun x ∈ Q 1 := (hcov' hx.2).resolve_right fun he =>
    one_ne_zero (show (1 : Tgt 1) = 0 by simpa [s,hxP] using hval x hx 0 he)
  have h0 : h.toFun z ∈ Q 0 := (hcov' hz.2).resolve_left fun he =>
    zero_ne_one (show (0 : Tgt 1) = 1 by simpa [s,hnP z ⟨hz,hzR⟩] using hval z hz 1 he)
  obtain ⟨y,hy,hy1,hy0⟩ := hc.isPreconnected (Q 1) (Q 0) (hQo 1) (hQo 0)
    hcov' ⟨h.toFun x,hx.2,h1⟩ ⟨h.toFun z,hz.2,h0⟩
  obtain ⟨t,ht,rfl⟩ := hD.subset_image hU hy
  exact one_ne_zero ((hval t ht 1 hy1).symm.trans (hval t ht 0 hy0))

end DetCofPos.ReverseFilling
