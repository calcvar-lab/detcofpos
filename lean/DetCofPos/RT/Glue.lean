import DetCofPos.RT.Zero

/-!
# The glued map

The lift is defined outside the balls of radius `(3/4) rad a`, `a ∈ P`. In the ball of radius
`rad a` around `a` it is replaced by a rescaled filling.

* `HFill`: the fillings of all the holes, with a common bound on the energies.
* `exists_hfill`: they exist if `Φ_N (C T, δ) < ∞`.
* `glu`, `Dglu`: the glued map and its gradient; `wloc_glu`: it is a Sobolev map of the part
  of the solid torus where the data are regular.
* `glu_energy`: the energy in the collar is at most a constant times the thickness.
* `glu_far`: far from the boundary, the glued map is `u`.
* `glu_near`: the distance to the identity is at most a constant times the depth.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

/-- The open hole around `a`. -/
def hole (r₀ B h : ℝ) (a : Sp 3) : Set (Sp 3) := {x | eN (x - a) < rad r₀ B h a}

theorem isOpen_hole (r₀ B h : ℝ) (a : Sp 3) : IsOpen (hole r₀ B h a) :=
  isOpen_lt (continuous_eN.comp (continuous_id.sub continuous_const)) continuous_const

/-- The part of the solid torus at depth less than `s`. -/
def col (s : ℝ) : Set (Sp 3) := {x | 0 < dep x ∧ dep x < s}

theorem isOpen_col (s : ℝ) : IsOpen (col s) :=
  (isOpen_lt continuous_const continuous_dep).inter (isOpen_lt continuous_dep continuous_const)

/-- The solid torus. -/
def tors : Set (Sp 3) := {x | 0 < dep x}

theorem isOpen_tors : IsOpen tors := isOpen_lt continuous_const continuous_dep

/-- Fillings of all the holes, with a common bound `E` on the energies and a common bound `M` on the
distances to the identity. -/
structure HFill (p : ℝ) (sc : CofExp) (q c₀ r₀ B h : ℝ) (γ u : Sp 3 → Sp 3) (P : Set (Sp 3)) (E : ℝ≥0∞) (M : ℝ)
    (G : Sp 3 → W1p 3 3 (ENNReal.ofReal p) unitBall) (σ : Sp 3 → ℝ) : Prop where
  cont : ∀ a ∈ P, ContinuousOn (G a).toFun unitBall
  pos : ∀ a ∈ P, ∀ᵐ ξ, ξ ∈ unitBall → 0 < ((G a).grad ξ).det
  sig : ∀ a ∈ P, σ a ∈ Ioo (3 / 4 : ℝ) 1
  eq : ∀ a ∈ P, ∀ ξ, σ a < eN ξ → eN ξ < 1 →
    (G a).toFun ξ = (rad r₀ B h a)⁻¹ • (lft c₀ B h γ u (a + rad r₀ B h a • ξ) - a)
  energy : ∀ a ∈ P, ∫⁻ ξ in unitBall, H p sc q (mt ((G a).grad ξ)) ≤ E
  bound : ∀ a ∈ P, ∀ ξ ∈ unitBall, ‖(G a).toFun ξ - ξ‖ ≤ M

section Def

variable {p : ℝ} (c₀ r₀ B h : ℝ) (γ u : Sp 3 → Sp 3) (g : Sp 3 → Mat 3 3) (P : Set (Sp 3))
  (G : Sp 3 → W1p 3 3 (ENNReal.ofReal p) unitBall)

open Classical in
/-- The glued map. -/
noncomputable def glu (x : Sp 3) : Sp 3 :=
  if H : ∃ a ∈ P, x ∈ hole r₀ B h a then
    H.choose + rad r₀ B h H.choose • (G H.choose).toFun ((rad r₀ B h H.choose)⁻¹ • (x - H.choose))
  else lft c₀ B h γ u x

open Classical in
/-- The gradient of the glued map. -/
noncomputable def Dglu (x : Sp 3) : Mat 3 3 :=
  if H : ∃ a ∈ P, x ∈ hole r₀ B h a then
    (G H.choose).grad ((rad r₀ B h H.choose)⁻¹ • (x - H.choose))
  else Dlft c₀ B h γ u g x

end Def

namespace RTSet

variable {C₀ c₀ r₀ B h : ℝ} {γ : Sp 3 → Sp 3} {P : Set (Sp 3)} (S : RTSet C₀ c₀ r₀ B h γ P)
  {s₀ p : ℝ} {sc : CofExp} {q ε ρ : ℝ} {T : ℝ≥0∞} {u : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}
include S

/-- **The fillings exist** if `Φ_N` is finite. The bound `M` of the distances to the identity
is given by `fill_bound`. -/
theorem exists_hfill_of_bound (hp : 3 < p) (hq : 0 < q) (hT : T ≠ ⊤) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {δ : ℝ} (hδ1 : δ ≤ 1) (hδ : 7 * C₀ * ε ≤ δ * (r₀ * h))
    (hε0 : 0 ≤ ε) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ c₀) (ht' : t ≤ r₀) (hρ : ρ = 2 * C₀ * t * h)
    {N : ℕ} (hN : 1 ≤ N) (htN : t * N ≤ r₀)
    (hΦ : PhiN p sc q N (ENNReal.ofReal (kV p sc q C₀) * T) δ < ⊤) {M : ℝ}
    (hM : ∀ G : W1p 3 3 (ENNReal.ofReal p) unitBall, ContinuousOn G.toFun unitBall →
      (∃ s < 1, ∀ x, s < eN x → eN x < 1 → ‖G.toFun x - x‖ ≤ 1) →
        ∫⁻ x in unitBall, H p sc q (mt (G.grad x)) ≤
          PhiN p sc q N (ENNReal.ofReal (kV p sc q C₀) * T) δ + 1 → ∀ ξ ∈ unitBall, ‖G.toFun ξ - ξ‖ ≤ M) :
    ∃ G σ, HFill p sc q c₀ r₀ B h γ u P (PhiN p sc q N (ENNReal.ofReal (kV p sc q C₀) * T) δ + 1) M
      G σ := by
  have hp1 : 1 < p := by linarith
  set Φ := PhiN p sc q N (ENNReal.ofReal (kV p sc q C₀) * T) δ with hΦdef
  have key : ∀ a : Sp 3, ∃ (F : W1p 3 3 (ENNReal.ofReal p) unitBall) (s : ℝ), a ∈ P →
      ContinuousOn F.toFun unitBall ∧ (∀ᵐ ξ, ξ ∈ unitBall → 0 < (F.grad ξ).det) ∧
        s ∈ Ioo (3 / 4 : ℝ) 1 ∧ (∀ ξ, s < eN ξ → eN ξ < 1 →
          F.toFun ξ = (rad r₀ B h a)⁻¹ • (lft c₀ B h γ u (a + rad r₀ B h a • ξ) - a)) ∧
            ∫⁻ ξ in unitBall, H p sc q (mt (F.grad ξ)) ≤ Φ + 1 := by
    intro a
    by_cases ha : a ∈ P
    · have h1 := S.hol_mem hp1 hq hT hu hs₀ hε hδ hε0 ht0 ht ht' hρ hN htN ha
      have h2 : fillJ p sc q (S.hol hp1 hq hT hu hs₀ hε hδ hε0 ht0 ht ht' hρ ha) < Φ + 1 := by
        have h3 : fillJ p sc q (S.hol hp1 hq hT hu hs₀ hε hδ hε0 ht0 ht ht' hρ ha) ≤ Φ :=
          le_biSup (fillJ p sc q) h1
        exact h3.trans_lt (ENNReal.lt_add_right hΦ.ne one_ne_zero)
      rw [fillJ, iInf_lt_iff] at h2
      obtain ⟨F, hF⟩ := h2
      rw [iInf_lt_iff] at hF
      obtain ⟨⟨⟨f1, f2⟩, s, hs, f3⟩, f4⟩ := hF
      refine ⟨F, s, fun _ => ⟨f1, ?_, hs, f3, f4.le⟩⟩
      rw [ae_restrict_iff' isOpen_unitBall.measurableSet] at f2
      filter_upwards [f2] with ξ hξ hξ1
      have h4 : 0 < (mt (F.grad ξ)).det := hξ hξ1
      rwa [det_mt] at h4
    · exact ⟨W1p.ofWLoc (sc := sc) (q := q) hp1 isOpen_unitBall (isBounded_eN_lt 1).measure_lt_top.ne
        (u := fun x => x) (g := fun _ => ContinuousLinearMap.id ℝ (Sp 3))
        ((wloc_of_contDiff _ _ (contDiff_id (𝕜 := ℝ) (E := Sp 3) (n := 1))).congr
          (fun _ _ => rfl) fun x _ => fderiv_id)
        (C := 1) (fun x hx => ((norm_le_eN x).trans (le_of_lt hx)))
        (by
          rw [setLIntegral_const]
          refine ENNReal.mul_lt_top ?_ (isBounded_eN_lt 1).measure_lt_top
          rw [H_of_pos (by rw [det_mt]; exact lt_of_lt_of_eq one_pos LinearMap.det_id.symm)]
          exact ENNReal.ofReal_lt_top), 0, fun h' => absurd h' ha⟩
  choose G σ hG using key
  refine ⟨G, σ, fun a ha => (hG a ha).1, fun a ha => (hG a ha).2.1, fun a ha => (hG a ha).2.2.1,
    fun a ha => (hG a ha).2.2.2.1, fun a ha => (hG a ha).2.2.2.2, fun a ha => ?_⟩
  obtain ⟨f1, -, f3, f4, f5⟩ := hG a ha
  refine hM (G a) f1 ⟨σ a, f3.2, fun ξ h1 h2 => ?_⟩ f5
  rw [f4 ξ h1 h2]
  exact (norm_le_eN _).trans ((S.hol_near hu hε hδ hε0 ha ⟨f3.1.trans h1, h2⟩).trans hδ1)

/-- **The fillings exist** if `Φ_N` is finite. -/
theorem exists_hfill (hp : 3 < p) (hq : 0 < q) (hT : T ≠ ⊤) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {δ : ℝ} (hδ1 : δ ≤ 1) (hδ : 7 * C₀ * ε ≤ δ * (r₀ * h))
    (hε0 : 0 ≤ ε) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ c₀) (ht' : t ≤ r₀) (hρ : ρ = 2 * C₀ * t * h)
    {N : ℕ} (hN : 1 ≤ N) (htN : t * N ≤ r₀)
    (hΦ : PhiN p sc q N (ENNReal.ofReal (kV p sc q C₀) * T) δ < ⊤) :
    ∃ M G σ, HFill p sc q c₀ r₀ B h γ u P (PhiN p sc q N (ENNReal.ofReal (kV p sc q C₀) * T) δ + 1) M
      G σ := by
  obtain ⟨M, hM⟩ := fill_bound hp sc q (ENNReal.add_ne_top.2 ⟨hΦ.ne, ENNReal.one_ne_top⟩)
  obtain ⟨G, σ, hG⟩ := S.exists_hfill_of_bound hp hq hT hu hs₀ hε hδ1 hδ hε0 ht0 ht ht' hρ hN htN
    hΦ hM
  exact ⟨M, G, σ, hG⟩

/-- The holes are disjoint. -/
theorem hole_unique {a a' x : Sp 3} (ha : a ∈ P) (ha' : a' ∈ P) (h1 : x ∈ hole r₀ B h a)
    (h2 : x ∈ hole r₀ B h a') : a = a' := by
  by_contra hne
  have h3 := S.gam.sep a ha a' ha' hne
  have h4 := (norm_le_eN (x - a)).trans_lt h1
  have h5 := (norm_le_eN (x - a')).trans_lt h2
  have h6 : ‖a - a'‖ ≤ ‖x - a'‖ + ‖x - a‖ := by
    calc ‖a - a'‖ = ‖(x - a') - (x - a)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have h7 : 0 < r₀ * msc B h a' := mul_pos S.hr (S.mpos (S.gam.mem a' ha').1)
  have h8 : 0 < r₀ * msc B h a := mul_pos S.hr (S.mpos (S.gam.mem a ha).1)
  rw [rad] at h4 h5
  linarith

variable {E : ℝ≥0∞} {M : ℝ} {G : Sp 3 → W1p 3 3 (ENNReal.ofReal p) unitBall} {σ : Sp 3 → ℝ}

theorem glu_hole {a x : Sp 3} (ha : a ∈ P) (hx : x ∈ hole r₀ B h a) :
    glu c₀ r₀ B h γ u P G x =
        a + rad r₀ B h a • (G a).toFun ((rad r₀ B h a)⁻¹ • (x - a)) ∧
      Dglu c₀ r₀ B h γ u g P G x = (G a).grad ((rad r₀ B h a)⁻¹ • (x - a)) := by
  have H : ∃ a ∈ P, x ∈ hole r₀ B h a := ⟨a, ha, hx⟩
  have e : H.choose = a := S.hole_unique H.choose_spec.1 ha H.choose_spec.2 hx
  constructor
  · rw [glu, dif_pos H, e]
  · rw [Dglu, dif_pos H, e]

omit S in
theorem glu_out {x : Sp 3} (hx : ∀ a ∈ P, x ∉ hole r₀ B h a) :
    glu c₀ r₀ B h γ u P G x = lft c₀ B h γ u x ∧
      Dglu c₀ r₀ B h γ u g P G x = Dlft c₀ B h γ u g x := by
  have H : ¬ ∃ a ∈ P, x ∈ hole r₀ B h a := fun ⟨a, ha, h'⟩ => hx a ha h'
  exact ⟨by rw [glu, dif_neg H], by rw [Dglu, dif_neg H]⟩

/-- A point outside the holes is in `outSet`. -/
theorem out_of_not_hole {x : Sp 3} (hx0 : 0 < dep x) (hx : ∀ a ∈ P, x ∉ hole r₀ B h a) :
    x ∈ outSet r₀ B h P := by
  refine ⟨hx0, fun a ha => ?_⟩
  have h1 : rad r₀ B h a ≤ eN (x - a) := not_lt.1 (hx a ha)
  have h2 := S.rad_pos ha
  linarith

/-- The glued map is a Sobolev map in every hole. -/
theorem wloc_hole (hp : 1 < p) (hG : HFill p sc q c₀ r₀ B h γ u P E M G σ) {a : Sp 3} (ha : a ∈ P) :
    WLoc (ENNReal.ofReal p) (hole r₀ B h a) (glu c₀ r₀ B h γ u P G)
      (Dglu c₀ r₀ B h γ u g P G) := by
  have f1 := fact_one_lt hp
  have f2 := fact_ne_top (p := p)
  have hR := S.rad_pos ha
  set R := rad r₀ B h a with hRdef
  have h1 := ((G a).wloc (hG.cont a ha)).rescale isOpen_unitBall (-(R⁻¹ • a)) (inv_pos.2 hR)
  have e1 : ∀ x : Sp 3, -(R⁻¹ • a) + R⁻¹ • x = R⁻¹ • (x - a) := fun x => by
    rw [smul_sub]; abel
  have hpre : (fun ξ => -(R⁻¹ • a) + R⁻¹ • ξ) ⁻¹' unitBall = hole r₀ B h a := by
    ext x
    change eN (-(R⁻¹ • a) + R⁻¹ • x) < 1 ↔ eN (x - a) < R
    rw [e1, eN_smul, abs_of_pos (inv_pos.2 hR), inv_mul_lt_iff₀ hR, mul_one]
  rw [hpre] at h1
  refine h1.congr (fun x hx => ?_) fun x hx => ?_
  · rw [(S.glu_hole (g := g) ha hx).1]
    simp only [e1]
    rw [inv_inv, smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_neg_eq_add,
      add_comm]
  · rw [(S.glu_hole ha hx).2]
    simp only [e1]
    rfl

/-- **The glued map is a Sobolev map** of the part of the solid torus at depth less than `s₀`. -/
theorem wloc_glu (hp : 3 < p) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀) (hε : 16 * C₀ * ε ≤ c₀ * h)
    (hG : HFill p sc q c₀ r₀ B h γ u P E M G σ) :
    WLoc (ENNReal.ofReal p) (tors ∩ {x | dep x < s₀}) (glu c₀ r₀ B h γ u P G)
      (Dglu c₀ r₀ B h γ u g P G) := by
  have hp1 : 1 < p := by linarith
  have f1 := fact_one_lt hp1
  refine wloc_of_locally f1.out.le fun x ⟨hx0, hxs⟩ => ?_
  by_cases hx : ∃ a ∈ P, x ∈ hole r₀ B h a
  · obtain ⟨a, ha, hxa⟩ := hx
    exact ⟨_, isOpen_hole _ _ _ _, hxa, S.wloc_hole hp1 hG ha⟩
  · push Not at hx
    have hxo := S.out_of_not_hole hx0 hx
    obtain ⟨U, hU, hxU, -, hw⟩ := S.wloc_lft hp1 hu hs₀ hε hxo hxs
    set s := r₀ / 32 * msc B h x with hs
    have hs0 : 0 < s := by
      have := S.mpos hx0
      have := S.hr
      positivity
    by_cases hne : ∃ a ∈ P, ∃ y ∈ ball x s, y ∈ hole r₀ B h a
    · obtain ⟨a, ha, y, hy, hya⟩ := hne
      have hR := S.rad_pos ha
      have hσ := hG.sig a ha
      set V := U ∩ ball x s ∩ {y | σ a * rad r₀ B h a < eN (y - a)} with hV
      have hVo : IsOpen V := (hU.inter isOpen_ball).inter
        (isOpen_lt continuous_const (continuous_eN.comp (continuous_id.sub continuous_const)))
      have hxV : x ∈ V := by
        refine ⟨⟨hxU, mem_ball_self hs0⟩, ?_⟩
        have h1 : rad r₀ B h a ≤ eN (x - a) := not_lt.1 (hx a ha)
        change σ a * rad r₀ B h a < eN (x - a)
        nlinarith [hσ.2]
      have huniq : ∀ z ∈ V, ∀ b ∈ P, z ∈ hole r₀ B h b → b = a := by
        intro z hz b hb hzb
        refine S.one_hole hx0 hb ha (y := z) (y' := y) ?_ ?_ (le_of_lt hzb) (le_of_lt hya)
        · rw [← dist_eq_norm]; exact hz.1.2
        · rw [← dist_eq_norm]; exact hy
      have heq : EqOn (lft c₀ B h γ u) (glu c₀ r₀ B h γ u P G) V := by
        intro z hz
        by_cases hza : z ∈ hole r₀ B h a
        · rw [(S.glu_hole (g := g) ha hza).1, hG.eq a ha]
          · rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel, smul_smul,
              mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
          · rw [eN_smul, abs_of_pos (inv_pos.2 hR), lt_inv_mul_iff₀ hR, mul_comm]
            exact hz.2
          · rw [eN_smul, abs_of_pos (inv_pos.2 hR), inv_mul_lt_iff₀ hR, mul_one]
            exact hza
        · exact (glu_out (g := g) fun b hb hzb =>
            hza (by rw [← huniq z hz b hb hzb]; exact hzb)).1.symm
      refine ⟨V, hVo, hxV, (hw.mono fun z hz => hz.1.1).congr_ae heq ?_⟩
      have h1 := WLoc.ae_eq_grad hp (hVo.inter (isOpen_hole r₀ B h a))
        (hw.mono fun z hz => hz.1.1.1) ((S.wloc_hole (g := g) hp1 hG ha).mono fun z hz => hz.2)
        (heq.mono inter_subset_left)
      filter_upwards [h1] with z hz1 hzV
      by_cases hza : z ∈ hole r₀ B h a
      · exact hz1 ⟨hzV, hza⟩
      · exact (glu_out fun b hb hzb => hza (by rw [← huniq z hzV b hb hzb]; exact hzb)).2.symm
    · push Not at hne
      refine ⟨U ∩ ball x s, hU.inter isOpen_ball, ⟨hxU, mem_ball_self hs0⟩,
        (hw.mono inter_subset_left).congr (fun z hz => ?_) fun z hz => ?_⟩
      · exact (glu_out (g := g) fun b hb => hne b hb z hz.2).1.symm
      · exact (glu_out fun b hb => hne b hb z hz.2).2.symm

/-- The change of scale in a hole. -/
theorem hole_preimage {a : Sp 3} (ha : a ∈ P) :
    (fun ξ => a + rad r₀ B h a • ξ) ⁻¹' hole r₀ B h a = unitBall := by
  have hR := S.rad_pos ha
  ext ξ
  change eN (a + rad r₀ B h a • ξ - a) < rad r₀ B h a ↔ eN ξ < 1
  rw [add_sub_cancel_left, eN_smul, abs_of_pos hR]
  constructor <;> intro h1 <;> nlinarith

/-- The holes are in the collar. -/
theorem hole_col {a : Sp 3} (ha : a ∈ P) : hole r₀ B h a ⊆ col (C₀ * h) := by
  intro x hx
  have h1 := S.hole_scale ha (le_of_lt hx)
  have h2 := (S.gam.mem a ha).2
  have h3 := (norm_le_eN (x - a)).trans_lt hx
  have h4 := (abs_le.1 (dep_lip x a)).2
  have hm := S.mpos (S.gam.mem a ha).1
  have h5 := msc_le B h a
  have h6 : r₀ * msc B h a ≤ 1 / 60 * msc B h a := by gcongr; exact S.hr'
  rw [rad] at h3
  exact ⟨h1.1, by linarith⟩

/-- The energy of the glued map in one hole. -/
theorem hole_energy (hG : HFill p sc q c₀ r₀ B h γ u P E M G σ) {a : Sp 3} (ha : a ∈ P) :
    ∫⁻ x in hole r₀ B h a, H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x)) ≤
      E * volume (ball a (rad r₀ B h a / 2)) := by
  have hR := S.rad_pos ha
  have h1 := setLIntegral_rescale (isOpen_hole r₀ B h a).measurableSet a hR
    fun x => H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x))
  rw [S.hole_preimage ha] at h1
  have h2 : ∫⁻ ξ in unitBall, H p sc q (mt (Dglu c₀ r₀ B h γ u g P G (a + rad r₀ B h a • ξ))) =
      ∫⁻ ξ in unitBall, H p sc q (mt ((G a).grad ξ)) := by
    refine setLIntegral_congr_fun isOpen_unitBall.measurableSet fun ξ hξ => ?_
    have h3 : a + rad r₀ B h a • ξ ∈ hole r₀ B h a := (Set.ext_iff.1 (S.hole_preimage ha) ξ).2 hξ
    simp only [(S.glu_hole ha h3).2]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have h4 : ∫⁻ x in hole r₀ B h a, H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x)) =
      ENNReal.ofReal (rad r₀ B h a ^ 3) *
        ∫⁻ ξ in unitBall, H p sc q (mt ((G a).grad ξ)) := by
    rw [← h2, h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  rw [h4, volume_ball_three _ (by positivity), mul_comm,
    show 2 * (rad r₀ B h a / 2) = rad r₀ B h a by ring]
  gcongr
  exact hG.energy a ha

/-- **The energy of the glued map in the collar.** -/
theorem glu_energy (hp : 1 < p) (hq : 0 < q) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀)
    (hε : 16 * C₀ * ε ≤ c₀ * h) (hG : HFill p sc q c₀ r₀ B h γ u P E M G σ) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ c₀) (hρ : ρ = 2 * C₀ * t * h) :
    ∫⁻ x in col (2 * C₀ * h), H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x)) ≤
      (E + 64 * (ENNReal.ofReal (kT p sc q C₀) * T)) * volume (col (3 * C₀ * h)) := by
  have hC := S.C0pos
  have hh := S.hh
  have hCh : 0 < C₀ * h := by positivity
  have hcnt : Countable P := S.gam.count.to_subtype
  set Hs : Set (Sp 3) := ⋃ a : P, hole r₀ B h a with hHs
  have hHo : IsOpen Hs := isOpen_iUnion fun a => isOpen_hole _ _ _ _
  set O := col (2 * C₀ * h) \ Hs with hO
  have hOm : MeasurableSet O := (isOpen_col _).measurableSet.diff hHo.measurableSet
  have hOout : ∀ x ∈ O, ∀ a ∈ P, x ∉ hole r₀ B h a := fun x hx a ha h' =>
    hx.2 (mem_iUnion.2 ⟨⟨a, ha⟩, h'⟩)
  have hOo : O ⊆ outSet r₀ B h P := fun x hx => S.out_of_not_hole hx.1.1 (hOout x hx)
  -- outside the holes
  have e1 : ∫⁻ x in O, H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x)) ≤
      64 * (ENNReal.ofReal (kT p sc q C₀) * T) * volume (col (3 * C₀ * h)) := by
    rw [setLIntegral_congr_fun hOm fun x hx => by rw [(glu_out (hOout x hx)).2]]
    refine S.energy_le hp hq hu hs₀ hε ht0 ht hρ hOm hOo (fun x hx => hx.1.2.trans_le (by linarith))
      fun x hx y hy => ?_
    rw [mem_ball, dist_eq_norm] at hy
    have h1 := abs_le.1 (dep_lip y x)
    have hm := S.mpos hx.1.1
    have h2 := msc_le_dep (h := h) S.hB hx.1.1
    have h3 := msc_le B h x
    have h4 : t * msc B h x ≤ 1 / 40 * msc B h x := by gcongr; exact ht.trans S.hc'
    have h5 : dep x < 2 * C₀ * h := hx.1.2
    have h6 : h ≤ C₀ * h := le_mul_of_one_le_left hh.le S.hC
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  -- in the holes
  have e2 : ∫⁻ x in Hs, H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x)) ≤
      E * volume (col (3 * C₀ * h)) := by
    have hb : ∀ a : P, ball (a : Sp 3) (rad r₀ B h a / 2) ⊆ hole r₀ B h a := by
      intro a x hx
      rw [mem_ball, dist_eq_norm] at hx
      have := eN_le_two_mul_norm (x - a)
      change eN (x - a) < rad r₀ B h a
      linarith
    calc _ ≤ ∑' a : P, ∫⁻ x in hole r₀ B h a, H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x)) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' a : P, E * volume (ball (a : Sp 3) (rad r₀ B h a / 2)) :=
          ENNReal.tsum_le_tsum fun a => S.hole_energy hG a.2
      _ = E * volume (⋃ a : P, ball (a : Sp 3) (rad r₀ B h a / 2)) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion (fun a b hab => ?_) fun a => measurableSet_ball]
          refine disjoint_left.2 fun x hx hx' => hab (Subtype.ext ?_)
          exact S.hole_unique a.2 b.2 (hb a hx) (hb b hx')
      _ ≤ _ := by
          gcongr
          refine iUnion_subset fun a x hx => ?_
          have h1 := S.hole_col a.2 (hb a hx)
          exact ⟨h1.1, h1.2.trans (by linarith)⟩
  have hsub : col (2 * C₀ * h) ⊆ Hs ∪ O := fun x hx => by
    by_cases hxH : x ∈ Hs
    · exact Or.inl hxH
    · exact Or.inr ⟨hx, hxH⟩
  calc _ ≤ ∫⁻ x in Hs ∪ O, H p sc q (mt (Dglu c₀ r₀ B h γ u g P G x)) := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add e2 e1

end RTSet

end DetCofPos
