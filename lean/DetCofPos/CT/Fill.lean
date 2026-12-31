import DetCofPos.Analysis.Extend
import DetCofPos.CT.Energy

/-!
# The filling `V = Θ ∘ h ∘ A⁻¹` of the proof of Theorem 1.2 of [CT]

* `Setup`: the hypotheses, with the constant `c` of the radii `R_k`.
* `Setup.wloc_mapW`: `Θ ∘ h` is a Sobolev map on `{4/5 < |x| < 1}`.
* `Setup.continuousOn_mapV`: `V`, with `V (0) = 0`, is continuous on the unit ball.
* `Setup.mapV_eq`: `V = h` for `|z| ≥ 0.94`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- The punctured open unit ball. -/
def puncB : Set (Sp 3) := {z | z ≠ 0 ∧ eN z < 1}

theorem isOpen_puncB : IsOpen puncB :=
  isOpen_ne.inter (isOpen_lt continuous_eN continuous_const)

theorem isOpen_unitBall : IsOpen unitBall := isOpen_lt continuous_eN continuous_const

theorem unitBall_diff_zero : unitBall \ {0} = puncB := by
  ext z; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem isPreconnected_ne_zero : IsPreconnected {z : Sp 3 | z ≠ 0} := by
  convert isPreconnected_radii (J := Ioi 0) isPreconnected_Ioi le_rfl using 1
  ext z
  exact ⟨fun hz => eN_pos hz, fun hz h0 => by
    have h1 : 0 < eN z := hz
    rw [h0, eN_eq_zero.2 rfl] at h1; exact lt_irrefl _ h1⟩

/-- A map equal to the identity near a point has the identity as derivative. -/
theorem fderiv_eq_id_of_far {f : Sp 3 → Sp 3} {ρ : ℝ} (hf : ∀ x, ρ < eN x → f x = x) {x : Sp 3}
    (hx : ρ < eN x) : fderiv ℝ f x = ContinuousLinearMap.id ℝ (Sp 3) := by
  have h1 : f =ᶠ[𝓝 x] fun y => y := by
    filter_upwards [(isOpen_lt continuous_const continuous_eN).mem_nhds hx] with y hy using hf y hy
  rw [h1.fderiv_eq]; exact fderiv_id

namespace SphereSystem

variable {h : Sp 3 → Sp 3} {b M : ℝ}

/-- The domain of the source map. -/
def domA (Z : SphereSystem h b M) : Set (Sp 3) := ⋃ j, srcF Z.r j

/-- The source map `A`. -/
noncomputable def mapA (Z : SphereSystem h b M) (R : ℕ → ℝ) : Sp 3 → Sp 3 :=
  glue (srcF Z.r) (srcf Z.r R)

/-- The domain of the target map. -/
def domT (Z : SphereSystem h b M) : Set (Sp 3) := ⋃ j, Z.piece j

/-- The target map `Θ`. -/
noncomputable def mapT (Z : SphereSystem h b M) (R : ℕ → ℝ) : Sp 3 → Sp 3 := glue Z.piece (Z.tgtf R)

/-- The gradient of `Θ ∘ h`. -/
noncomputable def gradW (Z : SphereSystem h b M) (R : ℕ → ℝ) (Dh : Sp 3 → Mat 3 3) (x : Sp 3) :
    Mat 3 3 := (fderiv ℝ (Z.mapT R) (h x)).comp (Dh x)

/-- The inverse of `A`. -/
noncomputable def invA (Z : SphereSystem h b M) (R : ℕ → ℝ) : Sp 3 → Sp 3 :=
  invFunOn (Z.mapA R) Z.domA

/-- The map `V = Θ ∘ h ∘ A⁻¹`, with `V (0) = 0`. -/
noncomputable def mapV (Z : SphereSystem h b M) (R : ℕ → ℝ) (z : Sp 3) : Sp 3 := by
  classical
  exact if z = 0 then 0 else Z.mapT R (h (Z.invA R z))

/-- The gradient of `V`. -/
noncomputable def gradV (Z : SphereSystem h b M) (R : ℕ → ℝ) (Dh : Sp 3 → Mat 3 3) :
    Sp 3 → Mat 3 3 := InvData.grad (Z.gradW R Dh) (fderiv ℝ (Z.mapA R)) (Z.invA R)

theorem mapV_zero (Z : SphereSystem h b M) (R : ℕ → ℝ) : Z.mapV R 0 = 0 := by simp [mapV]

theorem mapV_of_ne (Z : SphereSystem h b M) (R : ℕ → ℝ) {z : Sp 3} (hz : z ≠ 0) :
    Z.mapV R z = Z.mapT R (h (Z.invA R z)) := by simp [mapV, hz]

end SphereSystem

/-- The hypotheses of the construction, with the constant `c` of the radii. -/
structure Setup (p : ℝ) (sc : CofExp) (q b M : ℝ) (T : ℝ≥0∞) (h : W1p 3 3 (ENNReal.ofReal p) shellC)
    (Z : SphereSystem h.toFun b M) (c : ℝ) : Prop where
  hpq : Regime p sc q
  hb : 1 < b
  hM : 1 ≤ M
  hc : 0 < c
  hc2 : Real.log 2 ≤ c * (b - 1)
  hcη : M * (3 + p * b ^ 2 + 2 * (sc : ℝ) * b ^ 2 + 3 * q * (1 + b ^ 2)) ≤ c * etaC p sc q b
  hT : T < ⊤
  hh : h ∈ VClass p sc q T (1 / 1000)

namespace Setup

variable {p : ℝ} {sc : CofExp} {q b M c : ℝ} {T : ℝ≥0∞} {h : W1p 3 3 (ENNReal.ofReal p) shellC}
  {Z : SphereSystem h.toFun b M}

theorem halving (H : Setup p sc q b M T h Z c) : Halving (Rk c b) := halving_Rk H.hb H.hc H.hc2

theorem hcont (H : Setup p sc q b M T h Z c) : ContinuousOn h.toFun shellC := H.hh.1.1

theorem hnear (H : Setup p sc q b M T h Z c) : ∀ x ∈ shellC, eN (h.toFun x - x) ≤ 1 / 1000 := H.hh.2.1

theorem hinj (H : Setup p sc q b M T h Z c) : InjOn h.toFun (shellO h.toFun) :=
  VClass.injOn H.hpq H.hT H.hh

theorem hS (H : Setup p sc q b M T h Z c) (k : ℕ) : Z.S (k + 1) ⊆ inner (Z.S k) :=
  Z.sphere_succ_subset H.hcont H.hnear H.hinj k

theorem layersA (H : Setup p sc q b M T h Z c) :
    Layers (srcF Z.r) (srcf Z.r (Rk c b)) (node (Rk c b)) (srcℓ (Rk c b)) (srcL Z.r (Rk c b))
      (94 / 100) := sourceLayers Z.r_anti Z.r_zero Z.lt_r H.halving

theorem layersT (H : Setup p sc q b M T h Z c) :
    Layers Z.piece (Z.tgtf (Rk c b)) (Rk c b) (Z.tgtℓ (Rk c b)) (Z.tgtL (Rk c b)) (93 / 100) :=
  Z.targetLayers H.hS H.halving fun y hy => by linarith [(Z.eN_S H.hnear hy).2]

theorem mapA_far (H : Setup p sc q b M T h Z c) {x : Sp 3} (hx : 94 / 100 < eN x) :
    Z.mapA (Rk c b) x = x := H.layersA.glue_far hx

theorem mapT_far (H : Setup p sc q b M T h Z c) {y : Sp 3} (hy : 93 / 100 < eN y) :
    Z.mapT (Rk c b) y = y := H.layersT.glue_far hy

theorem far_nonempty : {x : Sp 3 | 94 / 100 < eN x}.Nonempty := by
  obtain ⟨x, hx⟩ := exists_eN_eq (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨x, by change _ < eN x; rw [hx]; norm_num⟩

/-- The data for the inverse of `A`. -/
theorem exists_dataA (H : Setup p sc q b M T h Z c) :
    ∃ D, InvData (ENNReal.ofReal p) Z.domA {z | z ≠ 0} (Z.mapA (Rk c b))
      (fderiv ℝ (Z.mapA (Rk c b))) D (Z.invA (Rk c b)) := by
  obtain ⟨D, hD, -⟩ := H.layersA.pieceMap.exists_invData isPreconnected_ne_zero
    (isOpen_lt continuous_const continuous_eN) far_nonempty
    (fun x hx => mem_iUnion.2 ⟨0, (H.layersA.far x hx).1⟩) (fun x hx => H.mapA_far hx)
    (ENNReal.ofReal p)
  exact ⟨D, hD⟩

/-- The data for the target map. -/
theorem exists_dataT (H : Setup p sc q b M T h Z c) :
    ∃ D, InvData (ENNReal.ofReal p) Z.domT {z | z ≠ 0} (Z.mapT (Rk c b))
      (fderiv ℝ (Z.mapT (Rk c b))) D (invFunOn (Z.mapT (Rk c b)) Z.domT) := by
  obtain ⟨D, hD, -⟩ := H.layersT.pieceMap.exists_invData isPreconnected_ne_zero
    (isOpen_lt continuous_const continuous_eN) far_nonempty
    (fun x hx => mem_iUnion.2 ⟨0, (H.layersT.far x (by
      have : (94 : ℝ) / 100 < eN x := hx
      linarith)).1⟩) (fun x hx => H.mapT_far (by
      have : (94 : ℝ) / 100 < eN x := hx
      linarith)) (ENNReal.ofReal p)
  exact ⟨D, hD⟩

theorem injOn_mapA (H : Setup p sc q b M T h Z c) : InjOn (Z.mapA (Rk c b)) Z.domA :=
  H.layersA.pieceMap.injOn

theorem invA_mapA (H : Setup p sc q b M T h Z c) {x : Sp 3} (hx : x ∈ Z.domA) :
    Z.invA (Rk c b) (Z.mapA (Rk c b) x) = x := H.injOn_mapA.leftInvOn_invFunOn hx

theorem invA_spec (H : Setup p sc q b M T h Z c) {z : Sp 3} (hz : z ≠ 0) :
    Z.invA (Rk c b) z ∈ Z.domA ∧ Z.mapA (Rk c b) (Z.invA (Rk c b) z) = z := by
  have h1 : z ∈ Z.mapA (Rk c b) '' Z.domA := by
    have := H.layersA.pieceMap.image
    change Z.mapA (Rk c b) '' Z.domA = _ at this
    rw [this]; exact hz
  exact invFunOn_pos h1

/-! ### The domain -/

theorem node_gt (j : ℕ) : 4 / 5 < node Z.r j := by
  rcases j with - | j
  · change (4 : ℝ) / 5 < 94 / 100; norm_num
  · exact Z.lt_r j

theorem node_le {j : ℕ} {x : Sp 3} (hx : x ∈ srcF Z.r j) : node Z.r j ≤ eN x := by
  rcases j with - | j
  · exact hx
  · exact hx.1

theorem gt_of_mem_domA {x : Sp 3} (hx : x ∈ Z.domA) : 4 / 5 < eN x := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  exact (node_gt j).trans_le (node_le hj)

/-- The domain of `V ∘ A`. -/
def dom (Z : SphereSystem h.toFun b M) (c : ℝ) : Set (Sp 3) :=
  Z.domA ∩ Z.mapA (Rk c b) ⁻¹' puncB

theorem mem_dom (H : Setup p sc q b M T h Z c) {x : Sp 3} (hx : x ∈ dom Z c) :
    4 / 5 < eN x ∧ eN x < 1 := by
  refine ⟨gt_of_mem_domA hx.1, ?_⟩
  by_contra hge
  have h1 : 1 ≤ eN x := not_lt.1 hge
  have h2 : eN (Z.mapA (Rk c b) x) < 1 := hx.2.2
  rw [H.mapA_far (by linarith)] at h2
  linarith

theorem dom_subset (H : Setup p sc q b M T h Z c) : dom Z c ⊆ shellC := fun x hx => by
  have := H.mem_dom hx
  exact ⟨by linarith [this.1], this.2⟩

theorem invA_mem_dom (H : Setup p sc q b M T h Z c) {z : Sp 3} (hz : z ∈ puncB) :
    Z.invA (Rk c b) z ∈ dom Z c := by
  obtain ⟨h1, h2⟩ := H.invA_spec hz.1
  exact ⟨h1, by change Z.mapA _ _ ∈ puncB; rwa [h2]⟩

/-- The pieces that can contain `h x`, on the first two layers. -/
theorem image_layer_zero (H : Setup p sc q b M T h Z c) {j : ℕ} (hj : j ≤ 1) {x : Sp 3}
    (hx : x ∈ srcF Z.r j) (hx1 : eN x < 1) : h.toFun x ∈ Z.piece 0 ∪ Z.piece 1 := by
  refine Z.mem_layers_zero H.hcont H.hnear H.hinj ?_ hx1
  have h1 := node_le hx
  rcases j with - | j
  · have h2 : (94 : ℝ) / 100 ≤ eN x := h1
    linarith [Z.r_le 0]
  · obtain rfl : j = 0 := by omega
    exact h1

/-- The pieces that can contain `h x`, on the other layers. -/
theorem image_layer (H : Setup p sc q b M T h Z c) {k : ℕ} {x : Sp 3} (hx : x ∈ srcF Z.r (k + 2)) :
    h.toFun x ∈ Z.piece k ∪ Z.piece (k + 1) ∪ Z.piece (k + 2) :=
  Z.mem_layers H.hcont H.hnear H.hinj hx.1 hx.2

theorem image_mem_domT (H : Setup p sc q b M T h Z c) {x : Sp 3} (hx : x ∈ Z.domA) (hx1 : eN x < 1) :
    h.toFun x ∈ Z.domT := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  rcases Nat.lt_or_ge j 2 with h1 | h1
  · rcases H.image_layer_zero (by omega) hj hx1 with h2 | h2
    · exact mem_iUnion.2 ⟨0, h2⟩
    · exact mem_iUnion.2 ⟨1, h2⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    rcases H.image_layer hj with (h2 | h2) | h2
    · exact mem_iUnion.2 ⟨_, h2⟩
    · exact mem_iUnion.2 ⟨_, h2⟩
    · exact mem_iUnion.2 ⟨_, h2⟩

/-! ### The composition `Θ ∘ h` -/

theorem near (H : Setup p sc q b M T h Z c) {x : Sp 3} (hx : x ∈ shellC) :
    eN x - 1 / 1000 ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ eN x + 1 / 1000 := near_id (H.hnear x hx)

/-- **`Θ ∘ h` is a Sobolev map**, with the gradient given by the chain rule. -/
theorem wloc_mapW (H : Setup p sc q b M T h Z c) :
    WLoc (ENNReal.ofReal p) (dom Z c) (fun x => Z.mapT (Rk c b) (h.toFun x))
      (Z.gradW (Rk c b) h.grad) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [ENNReal.one_le_ofReal]; linarith [H.hpq.three_lt]
  obtain ⟨D, v, hD⟩ := VClass.exists_invData H.hpq H.hh
  have w1 := hD.wloc_comp H.hpq (VClass.isOpen_shellO H.hh) isOpen_shellY (fun x hx => hx.2)
    (fun K hK _ => VClass.lintegral_det_lt_top H.hT H.hh (hK.trans inter_subset_left))
    H.layersT.pieceMap.isOpen_dom H.layersT.pieceMap.locLip
  set O : Set (Sp 3) := {x | 935 / 1000 < eN x ∧ eN x < 1} with hO
  have hOo : IsOpen O :=
    (isOpen_lt continuous_const continuous_eN).inter (isOpen_lt continuous_eN continuous_const)
  have hOC : O ⊆ shellC := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hfar : ∀ x ∈ O, 93 / 100 < eN (h.toFun x) := fun x hx => by
    linarith [(H.near (hOC hx)).1, hx.1]
  have w2 : WLoc (ENNReal.ofReal p) O (fun x => Z.mapT (Rk c b) (h.toFun x))
      (Z.gradW (Rk c b) h.grad) := by
    refine ((VClass.wloc H.hh).mono hOC).congr (fun x hx => (H.mapT_far (hfar x hx)).symm)
      fun x hx => ?_
    rw [SphereSystem.gradW, fderiv_eq_id_of_far (fun y hy => H.mapT_far hy) (hfar x hx)]
    exact (ContinuousLinearMap.id_comp _).symm
  have hO1 : IsOpen (shellO h.toFun ∩ h.toFun ⁻¹' ⋃ j, Z.piece j) :=
    (H.hcont.mono inter_subset_left).isOpen_inter_preimage (VClass.isOpen_shellO H.hh)
      H.layersT.pieceMap.isOpen_dom
  refine (WLoc.union hp1 hO1 hOo w1 w2).mono fun x hx => ?_
  have h1 := H.mem_dom hx
  by_cases h2 : 935 / 1000 < eN x
  · exact Or.inr ⟨h2, h1.2⟩
  · exact Or.inl ⟨mem_shellO H.hnear (by linarith [h1.1]) (by linarith),
      H.image_mem_domT hx.1 h1.2⟩

/-! ### The map `V` -/

theorem continuousOn_invA (H : Setup p sc q b M T h Z c) :
    ContinuousOn (Z.invA (Rk c b)) {z | z ≠ 0} := by
  obtain ⟨D, hD⟩ := H.exists_dataA
  exact hD.continuousOn_inv isOpen_ne H.injOn_mapA

theorem continuousOn_mapV_punc (H : Setup p sc q b M T h Z c) :
    ContinuousOn (Z.mapV (Rk c b)) puncB := by
  have h1 : ContinuousOn (fun z => Z.mapT (Rk c b) (h.toFun (Z.invA (Rk c b) z))) puncB :=
    H.wloc_mapW.cont.comp (H.continuousOn_invA.mono fun z hz => hz.1) fun z hz => H.invA_mem_dom hz
  exact h1.congr fun z hz => Z.mapV_of_ne _ hz.1

/-- `|V (z)| ≤ R_k` for `|z| < R_{k+1}`. -/
theorem eN_mapV_le (H : Setup p sc q b M T h Z c) {k : ℕ} {z : Sp 3} (hz : eN z < Rk c b (k + 1)) :
    eN (Z.mapV (Rk c b) z) ≤ Rk c b k := by
  by_cases h0 : z = 0
  · rw [h0, Z.mapV_zero, eN_eq_zero.2 rfl]; exact (Rk_pos c b k).le
  rw [Z.mapV_of_ne _ h0]
  obtain ⟨h1, h2⟩ := H.invA_spec h0
  set x := Z.invA (Rk c b) z with hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 h1
  have h3 := H.layersA.lower hj
  change node (Rk c b) j ≤ eN (Z.mapA (Rk c b) x) at h3
  rw [h2] at h3
  have h4 : k + 2 < j := by
    by_contra hle
    have h5 : node (Rk c b) (k + 2) ≤ node (Rk c b) j :=
      H.layersA.v_anti.antitone (by omega)
    have h6 : node (Rk c b) (k + 2) = Rk c b (k + 1) := rfl
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  have hu : ∀ i, k ≤ i → h.toFun x ∈ Z.piece (i + 1) →
      eN (Z.mapT (Rk c b) (h.toFun x)) ≤ Rk c b k := fun i hi hxi =>
    (H.layersT.upper hxi).trans (H.halving.anti.antitone hi)
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rcases H.image_layer hj with (h5 | h5) | h5
  · exact hu m (by omega) h5
  · exact hu (m + 1) (by omega) h5
  · exact hu (m + 2) (by omega) h5

/-- **`V` is continuous on the unit ball.** -/
theorem continuousOn_mapV (H : Setup p sc q b M T h Z c) :
    ContinuousOn (Z.mapV (Rk c b)) unitBall := by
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
    rw [Z.mapV_zero, dist_zero_right]
    exact ((norm_le_eN _).trans (H.eN_mapV_le (hball hy))).trans_lt hk
  · exact (H.continuousOn_mapV_punc.continuousAt
      (isOpen_puncB.mem_nhds ⟨h0, hz⟩)).continuousWithinAt

/-- **`V = h` near the unit sphere.** -/
theorem mapV_eq (H : Setup p sc q b M T h Z c) {z : Sp 3} (h1 : 94 / 100 < eN z) (h2 : eN z < 1) :
    Z.mapV (Rk c b) z = h.toFun z := by
  have h0 : z ≠ 0 := by
    rintro rfl; rw [eN_eq_zero.2 rfl] at h1; linarith
  have h3 : Z.invA (Rk c b) z = z := by
    have := H.invA_mapA (x := z) (mem_iUnion.2 ⟨0, (H.layersA.far z h1).1⟩)
    rwa [H.mapA_far h1] at this
  rw [Z.mapV_of_ne _ h0, h3]
  exact H.mapT_far (by linarith [(H.near ⟨by linarith, h2⟩).1])

end Setup

end DetCofPos
