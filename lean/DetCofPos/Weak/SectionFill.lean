import DetCofPos.Weak.ReverseSetup
import DetCofPos.Weak.SectionChain

/-!
# The filling `V = A ∘ h ∘ Θ⁻¹`

`Θ = Z.mapT` acts in the source and `A = Z.mapA` in the target. The map `u` of the system of spheres
is only a parametrization, and it is not used here.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

section Defs

variable {p b M : ℝ} {u : Sp 3 → Sp 3}

/-- The inverse of the change of variables of the source. -/
noncomputable def revInv (Z : SphereSystem u b M) (R : ℕ → ℝ) : Sp 3 → Sp 3 :=
  invFunOn (Z.mapT R) Z.domT

/-- The gradient of `A ∘ h`. -/
noncomputable def revGradW (h : W1p 3 3 (ENNReal.ofReal p) shellC) (Z : SphereSystem u b M)
    (R : ℕ → ℝ) (x : Sp 3) : Mat 3 3 :=
  (fderiv ℝ (Z.mapA R) (h.toFun x)).comp (h.grad x)

/-- The map `V = A ∘ h ∘ Θ⁻¹`, with `V 0 = 0`. -/
noncomputable def revV (h : W1p 3 3 (ENNReal.ofReal p) shellC) (Z : SphereSystem u b M)
    (R : ℕ → ℝ) (z : Sp 3) : Sp 3 := by
  classical
  exact if z = 0 then 0 else Z.mapA R (h.toFun (revInv Z R z))

/-- The gradient of `V`. -/
noncomputable def revGradV (h : W1p 3 3 (ENNReal.ofReal p) shellC) (Z : SphereSystem u b M)
    (R : ℕ → ℝ) : Sp 3 → Mat 3 3 :=
  InvData.grad (revGradW h Z R) (fderiv ℝ (Z.mapT R)) (revInv Z R)

/-- The domain of `V ∘ Θ`. -/
def revDom (Z : SphereSystem u b M) (c : ℝ) : Set (Sp 3) :=
  Z.domT ∩ Z.mapT (Rk c b) ⁻¹' puncB

variable (h : W1p 3 3 (ENNReal.ofReal p) shellC) (Z : SphereSystem u b M) (R : ℕ → ℝ)

theorem revV_zero : revV h Z R 0 = 0 := by simp [revV]

theorem revV_of_ne {z : Sp 3} (hz : z ≠ 0) :
    revV h Z R z = Z.mapA R (h.toFun (revInv Z R z)) := by simp [revV, hz]

end Defs

namespace ReverseSetup

variable {p : ℝ} {sc : CofExp} {q b M c C : ℝ} {T : ℝ≥0} {h : W1p 3 3 (ENNReal.ofReal p) shellC} {u : Sp 3 → Sp 3}
  {Z : SphereSystem u b M}

theorem halving (H : ReverseSetup p sc q b M c C T h Z) : Halving (Rk c b) :=
  halving_Rk H.hb H.hc H.hc2

theorem hcont (H : ReverseSetup p sc q b M c C T h Z) : ContinuousOn h.toFun shellC := H.hh.1.1

theorem near (H : ReverseSetup p sc q b M c C T h Z) {x : Sp 3} (hx : x ∈ shellC) :
    eN x - 1 / 1000 ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ eN x + 1 / 1000 :=
  near_id (H.hh.2.1 x hx)

theorem hS (H : ReverseSetup p sc q b M c C T h Z) (k : ℕ) : Z.S (k + 1) ⊆ inner (Z.S k) :=
  (H.pos (k + 1)).band.trans ((H.pos k).next_band H.hh H.hp)

theorem layersA (H : ReverseSetup p sc q b M c C T h Z) :
    Layers (srcF Z.r) (srcf Z.r (Rk c b)) (node (Rk c b)) (srcℓ (Rk c b)) (srcL Z.r (Rk c b))
      (94 / 100) := sourceLayers Z.r_anti Z.r_zero Z.lt_r H.halving

theorem layersT (H : ReverseSetup p sc q b M c C T h Z) :
    Layers Z.piece (Z.tgtf (Rk c b)) (Rk c b) (Z.tgtℓ (Rk c b)) (Z.tgtL (Rk c b)) (93 / 100) :=
  Z.targetLayers H.hS H.halving fun y hy => by
    linarith [(band_near H.hh ((H.pos 0).band hy)).2]

theorem mapA_far (H : ReverseSetup p sc q b M c C T h Z) {y : Sp 3} (hy : 94 / 100 < eN y) :
    Z.mapA (Rk c b) y = y := H.layersA.glue_far hy

theorem mapT_far (H : ReverseSetup p sc q b M c C T h Z) {x : Sp 3} (hx : 93 / 100 < eN x) :
    Z.mapT (Rk c b) x = x := H.layersT.glue_far hx

theorem far_nonempty : {x : Sp 3 | 94 / 100 < eN x}.Nonempty := by
  obtain ⟨x, hx⟩ := exists_eN_eq (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨x, by change _ < eN x; rw [hx]; norm_num⟩

/-- The data for the inverse of `Θ`. -/
theorem exists_dataT (H : ReverseSetup p sc q b M c C T h Z) :
    ∃ D, InvData (ENNReal.ofReal p) Z.domT {z | z ≠ 0} (Z.mapT (Rk c b))
      (fderiv ℝ (Z.mapT (Rk c b))) D (revInv Z (Rk c b)) := by
  have hlt : ∀ x : Sp 3, x ∈ {x : Sp 3 | 94 / 100 < eN x} → 93 / 100 < eN x := fun x hx => by
    have : (94 : ℝ) / 100 < eN x := hx
    linarith
  obtain ⟨D, hD, -⟩ := H.layersT.pieceMap.exists_invData isPreconnected_ne_zero
    (isOpen_lt continuous_const continuous_eN) far_nonempty
    (fun x hx => mem_iUnion.2 ⟨0, (H.layersT.far x (hlt x hx)).1⟩)
    (fun x hx => H.mapT_far (hlt x hx)) (ENNReal.ofReal p)
  exact ⟨D, hD⟩

/-- The data for the map of the target. -/
theorem exists_dataA (H : ReverseSetup p sc q b M c C T h Z) :
    ∃ D, InvData (ENNReal.ofReal p) Z.domA {z | z ≠ 0} (Z.mapA (Rk c b))
      (fderiv ℝ (Z.mapA (Rk c b))) D (invFunOn (Z.mapA (Rk c b)) Z.domA) := by
  obtain ⟨D, hD, -⟩ := H.layersA.pieceMap.exists_invData isPreconnected_ne_zero
    (isOpen_lt continuous_const continuous_eN) far_nonempty
    (fun x hx => mem_iUnion.2 ⟨0, (H.layersA.far x hx).1⟩) (fun x hx => H.mapA_far hx)
    (ENNReal.ofReal p)
  exact ⟨D, hD⟩

/-- The data for the inverse of `h` almost everywhere, without injectivity. -/
theorem exists_dataH (H : ReverseSetup p sc q b M c C T h Z) :
    ∃ D v, InvData (ENNReal.ofReal p) (shellO h.toFun) shellY h.toFun h.grad D v :=
  DetCofPos.exists_invData H.hp (homotopicId_of_near H.hh.2.1) (VClass.wloc H.hh)
    (VClass.det_pos H.hh)

theorem injOn_mapT (H : ReverseSetup p sc q b M c C T h Z) : InjOn (Z.mapT (Rk c b)) Z.domT :=
  H.layersT.pieceMap.injOn

theorem inv_mapT (H : ReverseSetup p sc q b M c C T h Z) {x : Sp 3} (hx : x ∈ Z.domT) :
    revInv Z (Rk c b) (Z.mapT (Rk c b) x) = x := H.injOn_mapT.leftInvOn_invFunOn hx

theorem inv_spec (H : ReverseSetup p sc q b M c C T h Z) {z : Sp 3} (hz : z ≠ 0) :
    revInv Z (Rk c b) z ∈ Z.domT ∧ Z.mapT (Rk c b) (revInv Z (Rk c b) z) = z := by
  have h1 : z ∈ Z.mapT (Rk c b) '' Z.domT := by
    have := H.layersT.pieceMap.image
    change Z.mapT (Rk c b) '' Z.domT = _ at this
    rw [this]; exact hz
  exact invFunOn_pos h1

/-! ### The domain -/

theorem gt_of_piece (H : ReverseSetup p sc q b M c C T h Z) {i : ℕ} {x : Sp 3}
    (hx : x ∈ Z.piece i) : 78 / 100 < eN x :=
  lt_of_not_ge fun hle => Z.notMem_inner_of_piece hx ((H.pos i).small H.hh hle)

theorem mem_dom (H : ReverseSetup p sc q b M c C T h Z) {x : Sp 3} (hx : x ∈ revDom Z c) :
    78 / 100 < eN x ∧ eN x < 1 := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
  refine ⟨H.gt_of_piece hi, ?_⟩
  by_contra hge
  have h1 : 1 ≤ eN x := not_lt.1 hge
  have h2 : eN (Z.mapT (Rk c b) x) < 1 := hx.2.2
  rw [H.mapT_far (by linarith)] at h2
  linarith

theorem dom_subset (H : ReverseSetup p sc q b M c C T h Z) : revDom Z c ⊆ shellC := fun x hx => by
  have := H.mem_dom hx
  exact ⟨by linarith [this.1], this.2⟩

theorem inv_mem_dom (H : ReverseSetup p sc q b M c C T h Z) {z : Sp 3} (hz : z ∈ puncB) :
    revInv Z (Rk c b) z ∈ revDom Z c := by
  obtain ⟨h1, h2⟩ := H.inv_spec hz.1
  exact ⟨h1, by change Z.mapT _ _ ∈ puncB; rwa [h2]⟩

/-- The map `h` sends the polyhedral layer `i` into the radial layers `i, i + 1, i + 2`. -/
theorem image_index (H : ReverseSetup p sc q b M c C T h Z) {i : ℕ} {x : Sp 3}
    (hx : x ∈ Z.piece i) (hx1 : eN x < 1) :
    ∃ j, i ≤ j ∧ j ≤ i + 2 ∧ h.toFun x ∈ srcF Z.r j := by
  have hxC : x ∈ shellC := ⟨by linarith [H.gt_of_piece hx], hx1⟩
  rw [H.hr]
  rcases i with - | k
  · have hlo : rr 0 - ww 0 ≤ eN (h.toFun x) := le_of_not_gt fun hlt =>
      Z.notMem_inner_of_piece hx ((H.pos 0).inside H.hh H.hp hxC hlt)
    have a1 := ww_add_le 0
    have a2 := ww_pos (0 + 1)
    by_cases h1 : 94 / 100 ≤ eN (h.toFun x)
    · exact ⟨0, by omega, by omega, h1⟩
    by_cases h2 : rr 0 ≤ eN (h.toFun x)
    · refine ⟨1, by omega, by omega, ?_⟩
      change rr 0 ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ 94 / 100
      exact ⟨h2, (not_le.1 h1).le⟩
    · refine ⟨2, by omega, by omega, ?_⟩
      change rr (0 + 1) ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ rr 0
      exact ⟨by linarith, (not_le.1 h2).le⟩
  · obtain ⟨-, hlo, hhi⟩ := (H.pos k).layer H.hh H.hp (H.pos (k + 1)) hx
    have a1 := ww_add_le (k + 1)
    have a2 := ww_pos (k + 1 + 1)
    by_cases h1 : rr k ≤ eN (h.toFun x)
    · refine ⟨k + 1, le_rfl, by omega, ?_⟩
      rcases k with - | k
      · change rr 0 ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ 94 / 100
        exact ⟨h1, by linarith [(band_bounds 0).2]⟩
      · change rr (k + 1) ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ rr k
        exact ⟨h1, by linarith [ww_add_le k, ww_pos k]⟩
    by_cases h2 : rr (k + 1) ≤ eN (h.toFun x)
    · refine ⟨k + 2, by omega, by omega, ?_⟩
      change rr (k + 1) ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ rr k
      exact ⟨h2, (not_le.1 h1).le⟩
    · refine ⟨k + 3, by omega, by omega, ?_⟩
      change rr (k + 1 + 1) ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ rr (k + 1)
      exact ⟨by linarith, (not_le.1 h2).le⟩

theorem image_mem_domA (H : ReverseSetup p sc q b M c C T h Z) {x : Sp 3} (hx : x ∈ Z.domT)
    (hx1 : eN x < 1) : h.toFun x ∈ Z.domA := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨j, -, -, hj⟩ := H.image_index hi hx1
  exact mem_iUnion.2 ⟨j, hj⟩

/-! ### The composition `A ∘ h` -/

/-- **`A ∘ h` is a Sobolev map**, with the chain rule. -/
theorem wloc_mapW (H : ReverseSetup p sc q b M c C T h Z) :
    WLoc (ENNReal.ofReal p) (revDom Z c) (fun x => Z.mapA (Rk c b) (h.toFun x))
      (revGradW h Z (Rk c b)) := by
  have hp3 := H.hp
  have f1 : Fact (1 < ENNReal.ofReal p) := fact_one_lt (by linarith)
  have f2 : Fact (ENNReal.ofReal p ≠ ⊤) := fact_ne_top p
  obtain ⟨D, v, hD⟩ := H.exists_dataH
  have hOo' := VClass.isOpen_shellO H.hh
  have w1 := wloc_comp_locLip hOo' hD.wloc (fun _ hZ => hD.volume_preimage_null hZ)
    H.layersA.pieceMap.isOpen_dom H.layersA.pieceMap.locLip
  set O : Set (Sp 3) := {x | 945 / 1000 < eN x ∧ eN x < 1} with hO
  have hOo : IsOpen O :=
    (isOpen_lt continuous_const continuous_eN).inter (isOpen_lt continuous_eN continuous_const)
  have hOC : O ⊆ shellC := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hfar : ∀ x ∈ O, 94 / 100 < eN (h.toFun x) := fun x hx => by
    linarith [(H.near (hOC hx)).1, hx.1]
  have w2 : WLoc (ENNReal.ofReal p) O (fun x => Z.mapA (Rk c b) (h.toFun x))
      (revGradW h Z (Rk c b)) := by
    refine ((VClass.wloc H.hh).mono hOC).congr (fun x hx => (H.mapA_far (hfar x hx)).symm)
      fun x hx => ?_
    rw [revGradW, fderiv_eq_id_of_far (fun y hy => H.mapA_far hy) (hfar x hx)]
    exact (ContinuousLinearMap.id_comp _).symm
  have hO1 : IsOpen (shellO h.toFun ∩ h.toFun ⁻¹' ⋃ j, srcF Z.r j) :=
    (H.hcont.mono inter_subset_left).isOpen_inter_preimage hOo' H.layersA.pieceMap.isOpen_dom
  refine (WLoc.union f1.out.le hO1 hOo w1 w2).mono fun x hx => ?_
  have h1 := H.mem_dom hx
  by_cases h2 : 945 / 1000 < eN x
  · exact Or.inr ⟨h2, h1.2⟩
  · exact Or.inl ⟨mem_shellO H.hh.2.1 (by linarith [h1.1]) (by linarith),
      H.image_mem_domA hx.1 h1.2⟩

/-! ### The map `V` -/

theorem continuousOn_inv (H : ReverseSetup p sc q b M c C T h Z) :
    ContinuousOn (revInv Z (Rk c b)) {z | z ≠ 0} := by
  obtain ⟨D, hD⟩ := H.exists_dataT
  exact hD.continuousOn_inv isOpen_ne H.injOn_mapT

theorem continuousOn_revV_punc (H : ReverseSetup p sc q b M c C T h Z) :
    ContinuousOn (revV h Z (Rk c b)) puncB := by
  have h1 : ContinuousOn (fun z => Z.mapA (Rk c b) (h.toFun (revInv Z (Rk c b) z))) puncB :=
    H.wloc_mapW.cont.comp (H.continuousOn_inv.mono fun z hz => hz.1) fun z hz => H.inv_mem_dom hz
  exact h1.congr fun z hz => revV_of_ne h Z _ hz.1

/-- `|V z| ≤ R_k` for `|z| < R_{k+1}`. -/
theorem eN_revV_le (H : ReverseSetup p sc q b M c C T h Z) {k : ℕ} {z : Sp 3}
    (hz : eN z < Rk c b (k + 1)) : eN (revV h Z (Rk c b) z) ≤ Rk c b k := by
  by_cases h0 : z = 0
  · rw [h0, revV_zero, eN_eq_zero.2 rfl]; exact (Rk_pos c b k).le
  have hz1 : eN z < 1 := by linarith [H.halving.le_half (k + 1)]
  have hxd := H.inv_mem_dom (z := z) ⟨h0, hz1⟩
  rw [revV_of_ne h Z _ h0]
  obtain ⟨h1, h2⟩ := H.inv_spec h0
  set x := revInv Z (Rk c b) z with hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  have h3 := H.layersT.lower hi
  change Rk c b i ≤ eN (Z.mapT (Rk c b) x) at h3
  rw [h2] at h3
  have h4 : k + 2 ≤ i := by
    by_contra hle
    have h5 : Rk c b (k + 1) ≤ Rk c b i := H.halving.anti.antitone (by omega)
    linarith
  obtain ⟨j, hij, -, hj⟩ := H.image_index hi (H.mem_dom hxd).2
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have h6 : eN (Z.mapA (Rk c b) (h.toFun x)) ≤ Rk c b m := H.layersA.upper hj
  exact h6.trans (H.halving.anti.antitone (by omega))

/-- **`V` is continuous on the unit ball.** -/
theorem continuousOn_revV (H : ReverseSetup p sc q b M c C T h Z) :
    ContinuousOn (revV h Z (Rk c b)) unitBall := by
  intro z hz
  by_cases h0 : z = 0
  · subst h0
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := (H.halving.lim.eventually (gt_mem_nhds hε)).exists
    have h1 : {z : Sp 3 | eN z < Rk c b (k + 1)} ∈ 𝓝 (0 : Sp 3) :=
      (isOpen_lt continuous_eN continuous_const).mem_nhds (by
        change eN 0 < _; rw [eN_eq_zero.2 rfl]; exact Rk_pos c b _)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨δ, hδ, fun {y} hy => ?_⟩
    rw [revV_zero, dist_zero_right]
    exact ((norm_le_eN _).trans (H.eN_revV_le (hball hy))).trans_lt hk
  · exact (H.continuousOn_revV_punc.continuousAt
      (isOpen_puncB.mem_nhds ⟨h0, hz⟩)).continuousWithinAt

/-- **`V = h` near the unit sphere.** -/
theorem revV_eq (H : ReverseSetup p sc q b M c C T h Z) {z : Sp 3} (h1 : 95 / 100 < eN z)
    (h2 : eN z < 1) : revV h Z (Rk c b) z = h.toFun z := by
  have h0 : z ≠ 0 := by
    rintro rfl; rw [eN_eq_zero.2 rfl] at h1; linarith
  have h3 : revInv Z (Rk c b) z = z := by
    have := H.inv_mapT (x := z) (mem_iUnion.2 ⟨0, (H.layersT.far z (by linarith)).1⟩)
    rwa [H.mapT_far (by linarith)] at this
  rw [revV_of_ne h Z _ h0, h3]
  exact H.mapA_far (by linarith [(H.near ⟨by linarith, h2⟩).1])

end ReverseSetup

end DetCofPos.ReverseFilling
