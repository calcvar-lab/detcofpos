import DetCofPos.RT.Scale

/-!
# The maps around the holes belong to the class `V_N (T, δ)`

Around a point `a ∈ P`, the lift is rescaled to the shell `{3/4 < |ξ| < 1}`:
`V (ξ) = R⁻¹ (lft (a + R ξ) - a)`, with `R = rad a`.

* `shell_out`: the shell around `a` avoids the small balls of all the points of `P`.
* `energy_le`: the energy of the lift on a set, by the averaging lemma.
* `hol`: the rescaled map, as a Sobolev map of the shell.
* `hol_mem`: it belongs to `V_N (C T, δ)`, with `C` depending only on `C₀`, `p`, `q`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos

/-- The shell around a point `a`. -/
def shl (r₀ B h : ℝ) (a : Sp 3) : Set (Sp 3) :=
  {x | 3 / 4 * rad r₀ B h a < eN (x - a) ∧ eN (x - a) < rad r₀ B h a}

theorem isOpen_shl (r₀ B h : ℝ) (a : Sp 3) : IsOpen (shl r₀ B h a) :=
  (isOpen_lt continuous_const (continuous_eN.comp (continuous_id.sub continuous_const))).inter
    (isOpen_lt (continuous_eN.comp (continuous_id.sub continuous_const)) continuous_const)

/-- The constant in the energy of the lift. -/
noncomputable def kT (p : ℝ) (sc : CofExp) (q C₀ : ℝ) : ℝ := kH p sc q C₀ * (384 * C₀ ^ 6)

theorem kT_nonneg (p : ℝ) (sc : CofExp) (q C₀ : ℝ) : 0 ≤ kT p sc q C₀ := by
  have h1 : 0 ≤ (27 * (4 * C₀ ^ 2)) ^ p := Real.rpow_nonneg (by positivity) _
  have h2 : (0 : ℝ) ≤ (1 / 48) ^ (-q) := Real.rpow_nonneg (by norm_num) _
  have h3 : (0 : ℝ) ≤ ((27 * (4 * C₀ ^ 2)) ^ 2) ^ (sc : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [kT, kH]; positivity

/-- The constant in the energy of the rescaled maps. -/
noncomputable def kV (p : ℝ) (sc : CofExp) (q C₀ : ℝ) : ℝ := 13824 * kT p sc q C₀

/-- An orthogonal matrix preserves the Euclidean norm. -/
theorem eN_mulVec {R : M3} (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Sp 3) :
    eN (R.mulVec v) = eN v := by
  have h1 : R.transpose * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR
  have h2 : ∀ w : Sp 3, eN w ^ 2 = w ⬝ᵥ w := fun w => by
    rw [eN, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Fin.sum_univ_three, pow_two]
  have h3 : eN (R.mulVec v) ^ 2 = eN v ^ 2 := by
    rw [h2, h2, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h1, Matrix.vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- The cubes of the definition of `V_N` are measurable, and their diameter is controlled. -/
theorem IsCube.props {ℓ : ℝ} (hℓ : 0 < ℓ) {D : Set (Sp 3)} (hD : IsCube ℓ D) :
    MeasurableSet D ∧ ∀ ξ ∈ D, ∀ ξ' ∈ D, ‖ξ - ξ'‖ < 2 * ℓ := by
  obtain ⟨c, R, hR, rfl⟩ := hD
  have h1 : R.transpose * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR
  have h2 : R * R.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hR
  constructor
  · have e : (fun y => c + ℓ • R.mulVec y) '' unitQ =
        (fun ξ : Sp 3 => R.transpose.mulVec (ℓ⁻¹ • (ξ - c))) ⁻¹' unitQ := by
      ext ξ
      constructor
      · rintro ⟨y, hy, rfl⟩
        change R.transpose.mulVec (ℓ⁻¹ • (c + ℓ • R.mulVec y - c)) ∈ unitQ
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul,
          Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
        exact hy
      · intro hξ
        refine ⟨_, hξ, ?_⟩
        change c + ℓ • R.mulVec (R.transpose.mulVec (ℓ⁻¹ • (ξ - c))) = ξ
        rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hℓ.ne',
          one_smul, add_sub_cancel]
    rw [e]
    have hc : Continuous fun ξ : Sp 3 => R.transpose.mulVec (ℓ⁻¹ • (ξ - c)) :=
      continuous_const.matrix_mulVec (by fun_prop)
    refine (IsOpen.preimage hc ?_).measurableSet
    rw [unitQ_eq_ball]; exact isOpen_ball
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    have h3 : ‖y - y'‖ < 1 := by
      refine (pi_norm_lt_iff one_pos).2 fun i => ?_
      have k1 := hy i (mem_univ i)
      have k2 := hy' i (mem_univ i)
      rw [Real.norm_eq_abs, abs_lt, Pi.sub_apply]
      constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
    have h4 : (c + ℓ • R.mulVec y) - (c + ℓ • R.mulVec y') = ℓ • R.mulVec (y - y') := by
      rw [Matrix.mulVec_sub, smul_sub]; abel
    simp only [h4]
    calc ‖ℓ • R.mulVec (y - y')‖ ≤ eN (ℓ • R.mulVec (y - y')) := norm_le_eN _
      _ = ℓ * eN (y - y') := by rw [eN_smul, eN_mulVec hR, abs_of_pos hℓ]
      _ ≤ ℓ * (2 * ‖y - y'‖) := by gcongr; exact eN_le_two_mul_norm _
      _ < ℓ * (2 * 1) := by gcongr
      _ = _ := by ring

theorem ae_comp_affine {Q : Sp 3 → Prop} (hQ : ∀ᵐ x, Q x) (a : Sp 3) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ξ, Q (a + R • ξ) := by
  have h1 : Measure.QuasiMeasurePreserving (fun ξ : Sp 3 => a + R • ξ) volume volume :=
    (measurePreserving_add_left volume a).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hR.ne')
  exact h1.ae hQ

namespace RTSet

variable {C₀ c₀ r₀ B h : ℝ} {γ : Sp 3 → Sp 3} {P : Set (Sp 3)} (S : RTSet C₀ c₀ r₀ B h γ P)
  {s₀ p : ℝ} {sc : CofExp} {q ε ρ : ℝ} {T : ℝ≥0∞} {u : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}
include S

/-- Comparison of the scales in a hole. -/
theorem hole_scale {a x : Sp 3} (ha : a ∈ P) (hx : eN (x - a) ≤ rad r₀ B h a) :
    0 < dep x ∧ 7 / 12 * msc B h a ≤ msc B h x ∧ msc B h x ≤ 17 / 12 * msc B h a := by
  have hda := (S.gam.mem a ha).1
  have hm := S.mpos hda
  have h1 := (norm_le_eN (x - a)).trans hx
  have hr : r₀ * msc B h a ≤ 1 / 60 * msc B h a := by gcongr; exact S.hr'
  rw [rad] at h1
  have h2 := S.mlip x a
  have h3 := S.mlip a x
  rw [norm_sub_rev] at h3
  have h4 := (abs_le.1 (dep_lip x a)).1
  have h5 := msc_le_dep (h := h) S.hB hda
  refine ⟨by linarith, by linarith, by linarith⟩

theorem hole_out {a x : Sp 3} (ha : a ∈ P) (h1 : 3 / 4 * rad r₀ B h a ≤ eN (x - a))
    (h2 : eN (x - a) ≤ rad r₀ B h a) : x ∈ outSet r₀ B h P := by
  refine ⟨(S.hole_scale ha h2).1, fun a' ha' => ?_⟩
  by_cases he : a' = a
  · rw [he]; exact h1
  · have h3 := S.gam.sep a ha a' ha' (Ne.symm he)
    have h4 := norm_le_eN (x - a')
    have h5 := (norm_le_eN (x - a)).trans h2
    have h6 : ‖a - a'‖ ≤ ‖x - a'‖ + ‖x - a‖ := by
      calc ‖a - a'‖ = ‖(x - a') - (x - a)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have h7 : 0 < r₀ * msc B h a' := mul_pos S.hr (S.mpos (S.gam.mem a' ha').1)
    have h8 : 0 < r₀ * msc B h a := mul_pos S.hr (S.mpos (S.gam.mem a ha).1)
    rw [rad] at h5 ⊢
    linarith

theorem shell_out {a : Sp 3} (ha : a ∈ P) : shl r₀ B h a ⊆ outSet r₀ B h P :=
  fun _ hx => S.hole_out ha hx.1.le hx.2.le

theorem shell_lt (hs₀ : 32 * C₀ * h ≤ s₀) {a : Sp 3} (ha : a ∈ P) :
    ∀ x ∈ shl r₀ B h a, dep x < s₀ := by
  intro x hx
  have h3 := (norm_le_eN (x - a)).trans_lt hx.2
  have h4 := (abs_le.1 (dep_lip x a)).2
  have hm := S.mpos (S.gam.mem a ha).1
  have h5 := msc_le B h a
  have h6 : r₀ * msc B h a ≤ 1 / 60 * msc B h a := by gcongr; exact S.hr'
  have h7 := (S.gam.mem a ha).2
  have h8 : 0 < C₀ * h := mul_pos S.C0pos S.hh
  rw [rad] at h3
  linarith

/-- The lift is a Sobolev map on every open subset of `outSet`. -/
theorem wloc_open (hp : 1 < p) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀) (hε : 16 * C₀ * ε ≤ c₀ * h)
    {O : Set (Sp 3)} (hO : O ⊆ outSet r₀ B h P) (hOs : ∀ x ∈ O, dep x < s₀) :
    WLoc (ENNReal.ofReal p) O (lft c₀ B h γ u) (Dlft c₀ B h γ u g) := by
  have f1 := fact_one_lt hp
  refine wloc_of_locally f1.out.le fun x hx => ?_
  obtain ⟨U, h1, h2, -, h4⟩ := S.wloc_lft hp hu hs₀ hε (hO hx) (hOs x hx)
  exact ⟨U, h1, h2, h4⟩

/-- The gradient of the lift is measurable on `outSet`. -/
theorem aesm_Dlft (hp : 1 < p) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀) (hε : 16 * C₀ * ε ≤ c₀ * h)
    {E : Set (Sp 3)} (hE : E ⊆ outSet r₀ B h P) (hEs : ∀ x ∈ E, dep x < s₀) :
    AEStronglyMeasurable (Dlft c₀ B h γ u g) (volume.restrict E) := by
  have f1 := fact_one_lt hp
  choose! U h1 h2 h3 h4 using fun x (hx : x ∈ E) => S.wloc_lft hp hu hs₀ hε (hE hx) (hEs x hx)
  have hO : IsOpen (⋃ x ∈ E, U x) := isOpen_biUnion fun x hx => h1 x hx
  have hw : WLoc (ENNReal.ofReal p) (⋃ x ∈ E, U x) (lft c₀ B h γ u)
      (Dlft c₀ B h γ u g) := by
    refine wloc_of_locally f1.out.le fun y hy => ?_
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
    exact ⟨U x, h1 x hx, hxy, h4 x hx⟩
  exact (hw.aesm f1.out.le hO).mono_measure (Measure.restrict_mono
    (fun x hx => mem_biUnion hx (h2 x hx)) le_rfl)

/-- **The energy of the lift on a set**, by averaging. -/
theorem energy_le (hp : 1 < p) (hq : 0 < q) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ c₀) (hρ : ρ = 2 * C₀ * t * h)
    {E E' : Set (Sp 3)} (hE : MeasurableSet E) (hEo : E ⊆ outSet r₀ B h P)
    (hEs : ∀ x ∈ E, dep x < s₀)
    (hEE : ∀ x ∈ E, ball x (t * msc B h x / 4) ⊆ E') :
    ∫⁻ x in E, H p sc q (mt (Dlft c₀ B h γ u g x)) ≤
      64 * (ENNReal.ofReal (kT p sc q C₀) * T) * volume E' := by
  refine lintegral_le_of_balls hE (r := fun x => t * msc B h x)
    ((continuous_const.mul (continuous_msc B h)).measurable)
    (fun x hx => mul_pos ht0 (S.mpos (hEo hx).1)) (fun x hx y hy hxy => ?_) hEE
    ((measurable_H_mt p sc q).comp_aemeasurable (S.aesm_Dlft hp hu hs₀ hε hEo hEs).aemeasurable)
    fun x hx => ?_
  · have h1 := S.mlip x y
    have h2 := S.mpos (hEo hx).1
    have h3 := S.mpos (hEo hy).1
    have h4 : t ≤ 1 / 40 := ht.trans S.hc'
    have h5 : t * msc B h x ≤ 1 / 40 * msc B h x := by gcongr
    have h6 : t * msc B h y ≤ 1 / 40 * msc B h y := by gcongr
    have h7 : msc B h x ≤ 2 * msc B h y := by linarith
    calc t * msc B h x ≤ t * (2 * msc B h y) := by gcongr
      _ = _ := by ring
  · exact S.ball_energy (by linarith) hq hu hε ht0 ht hρ (S.out_sub_ok (hEo hx)) hE
      (hEo.trans S.out_sub_ok)

/-- The preimage of the shell under the change of scale. -/
theorem preimage_shl {a : Sp 3} (ha : a ∈ P) :
    (fun ξ => a + rad r₀ B h a • ξ) ⁻¹' shl r₀ B h a = shellC := by
  have hR := S.rad_pos ha
  ext ξ
  change (3 / 4 * rad r₀ B h a < eN (a + rad r₀ B h a • ξ - a) ∧
    eN (a + rad r₀ B h a • ξ - a) < rad r₀ B h a) ↔ (3 / 4 < eN ξ ∧ eN ξ < 1)
  rw [add_sub_cancel_left, eN_smul, abs_of_pos hR, mul_comm (3 / 4 : ℝ),
    mul_lt_mul_iff_right₀ hR]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩

/-- The rescaled lift is close to the identity. -/
theorem hol_near (hu : UDataOn s₀ p sc q ε ρ T u g) (hε : 16 * C₀ * ε ≤ c₀ * h) {δ : ℝ}
    (hδ : 7 * C₀ * ε ≤ δ * (r₀ * h)) (hε0 : 0 ≤ ε) {a ξ : Sp 3} (ha : a ∈ P) (hξ : ξ ∈ shellC) :
    eN ((rad r₀ B h a)⁻¹ • (lft c₀ B h γ u (a + rad r₀ B h a • ξ) - a) - ξ) ≤ δ := by
  have hR := S.rad_pos ha
  have hh := S.hh
  have hr := S.hr
  have hC := S.C0pos
  set x := a + rad r₀ B h a • ξ with hx
  have hxs : x ∈ shl r₀ B h a := by
    have := S.preimage_shl ha
    exact (Set.ext_iff.1 this ξ).2 hξ
  have hok := S.out_sub_ok (S.shell_out ha hxs)
  have h1 := (S.lft_spec hε hok (hu.near _ (S.maps' hok.1))).2.2
  obtain ⟨-, -, h2⟩ := S.hole_scale ha hxs.2.le
  have hm := S.mpos (S.gam.mem a ha).1
  have e : (rad r₀ B h a)⁻¹ • (lft c₀ B h γ u x - a) - ξ =
      (rad r₀ B h a)⁻¹ • (lft c₀ B h γ u x - x) := by
    rw [hx, ← sub_sub, smul_sub _ _ (rad r₀ B h a • ξ), smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  rw [e, eN_smul, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR]
  have h3 : ‖lft c₀ B h γ u x - x‖ ≤ 2 * C₀ * (17 / 12 * msc B h a / h) * ε :=
    h1.trans (by gcongr)
  have h4 : 2 * C₀ * (17 / 12 * msc B h a / h) * ε = 17 / 6 * (msc B h a / h) * (C₀ * ε) := by
    ring
  have h5 : C₀ * ε ≤ δ * (r₀ * h) / 7 := by linarith
  have h6 : 17 / 6 * (msc B h a / h) * (C₀ * ε) ≤
      17 / 6 * (msc B h a / h) * (δ * (r₀ * h) / 7) := by gcongr
  have h7 : 17 / 6 * (msc B h a / h) * (δ * (r₀ * h) / 7) = 17 / 42 * (δ * (r₀ * msc B h a)) := by
    field_simp; ring
  have h8 : 0 ≤ δ * (r₀ * msc B h a) := by
    have h9 : 0 ≤ δ * (r₀ * h) := by
      have : 0 ≤ 7 * C₀ * ε := by positivity
      linarith
    have h10 : 0 ≤ δ := nonneg_of_mul_nonneg_left h9 (by positivity)
    positivity
  calc _ ≤ 2 * ‖lft c₀ B h γ u x - x‖ := eN_le_two_mul_norm _
    _ ≤ 2 * (17 / 42 * (δ * (r₀ * msc B h a))) := by linarith
    _ ≤ rad r₀ B h a * δ := by rw [rad]; linarith

/-- The energy of the rescaled lift on a subset of the shell. -/
theorem hol_energy (hp : 1 < p) (hq : 0 < q) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ c₀) (hρ : ρ = 2 * C₀ * t * h)
    {a : Sp 3} (ha : a ∈ P) {D : Set (Sp 3)} (hD : MeasurableSet D) {x₀ : Sp 3} {s : ℝ} (hs : 0 < s)
    (hE : ∀ x, (rad r₀ B h a)⁻¹ • (x - a) ∈ D → x ∈ shl r₀ B h a →
      ball x (t * msc B h x / 4) ⊆ ball x₀ (rad r₀ B h a * s)) :
    ∫⁻ ξ in D ∩ shellC, H p sc q (mt (Dlft c₀ B h γ u g (a + rad r₀ B h a • ξ))) ≤
      ENNReal.ofReal (64 * kT p sc q C₀ * (2 * s) ^ 3) * T := by
  have hR := S.rad_pos ha
  set R := rad r₀ B h a with hRdef
  set E : Set (Sp 3) := (fun x => R⁻¹ • (x - a)) ⁻¹' D ∩ shl r₀ B h a with hEdef
  have hm : Measurable fun x : Sp 3 => R⁻¹ • (x - a) := by fun_prop
  have hEm : MeasurableSet E := (hm hD).inter (isOpen_shl _ _ _ _).measurableSet
  have hpre : (fun ξ => a + R • ξ) ⁻¹' E = D ∩ shellC := by
    rw [← S.preimage_shl ha, ← hRdef]
    ext ξ
    change (R⁻¹ • (a + R • ξ - a) ∈ D ∧ _) ↔ _
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    rfl
  have h1 := setLIntegral_rescale hEm a hR fun x => H p sc q (mt (Dlft c₀ B h γ u g x))
  rw [hpre] at h1
  rw [h1]
  have h2 := S.energy_le hp hq hu hs₀ hε ht0 ht hρ hEm (inter_subset_right.trans (S.shell_out ha))
    (fun x hx => S.shell_lt hs₀ ha x hx.2)
    (E' := ball x₀ (R * s)) fun x hx => hE x hx.1 hx.2
  have hk := kT_nonneg p sc q C₀
  calc _ ≤ ENNReal.ofReal (R ^ 3)⁻¹ *
        (64 * (ENNReal.ofReal (kT p sc q C₀) * T) * volume (ball x₀ (R * s))) := by gcongr
    _ = ENNReal.ofReal (R ^ 3)⁻¹ * (ENNReal.ofReal 64 * (ENNReal.ofReal (kT p sc q C₀) * T) *
        ENNReal.ofReal ((2 * (R * s)) ^ 3)) := by
        rw [volume_ball_three _ (by positivity)]; norm_num
    _ = ENNReal.ofReal (R ^ 3)⁻¹ * ENNReal.ofReal 64 * ENNReal.ofReal (kT p sc q C₀) *
        ENNReal.ofReal ((2 * (R * s)) ^ 3) * T := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp

/-- The energy of the rescaled lift on the whole shell. -/
theorem hol_energy_shell (hp : 1 < p) (hq : 0 < q) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ c₀) (ht' : t ≤ r₀)
    (hρ : ρ = 2 * C₀ * t * h) {a : Sp 3} (ha : a ∈ P) :
    ∫⁻ ξ in shellC, H p sc q (mt (Dlft c₀ B h γ u g (a + rad r₀ B h a • ξ))) ≤
      ENNReal.ofReal (kV p sc q C₀) * T := by
  have h1 := S.hol_energy hp hq hu hs₀ hε ht0 ht hρ ha (D := univ) MeasurableSet.univ (x₀ := a)
    (s := 2) two_pos fun x _ hx => ?_
  · rw [univ_inter] at h1
    refine h1.trans ?_
    have hk := kT_nonneg p sc q C₀
    gcongr
    rw [kV]; linarith
  · obtain ⟨-, -, h2⟩ := S.hole_scale ha hx.2.le
    have h3 := (norm_le_eN _).trans_lt hx.2
    have hm := S.mpos (S.gam.mem a ha).1
    have hm' := S.mpos (S.shell_out ha hx).1
    have hr := S.hr
    have h4 : t * msc B h x ≤ r₀ * (17 / 12 * msc B h a) := by gcongr
    have h5 : 0 < r₀ * msc B h a := mul_pos S.hr hm
    refine ball_subset_ball' ?_
    rw [dist_eq_norm]
    rw [rad] at h3 ⊢
    linarith

/-- The rescaled lift on the shell, as a Sobolev map. -/
noncomputable def hol (hp : 1 < p) (hq : 0 < q) (hT : T ≠ ⊤) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {δ : ℝ} (hδ : 7 * C₀ * ε ≤ δ * (r₀ * h)) (hε0 : 0 ≤ ε) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ c₀) (ht' : t ≤ r₀) (hρ : ρ = 2 * C₀ * t * h) {a : Sp 3} (ha : a ∈ P) :
    W1p 3 3 (ENNReal.ofReal p) shellC :=
  W1p.ofWLoc (q := q) hp isOpen_shellC
    ((isBounded_eN_lt 1).subset fun x hx => hx.2).measure_lt_top.ne
    (u := fun ξ => (rad r₀ B h a)⁻¹ • (lft c₀ B h γ u (a + rad r₀ B h a • ξ) - a))
    (g := fun ξ => Dlft c₀ B h γ u g (a + rad r₀ B h a • ξ))
    (by
      have f1 := fact_one_lt hp
      have f2 := fact_ne_top (p := p)
      have h1 := (S.wloc_open hp hu hs₀ hε (S.shell_out ha)
        (S.shell_lt hs₀ ha)).rescale (isOpen_shl _ _ _ _) a
        (S.rad_pos ha)
      rwa [S.preimage_shl ha] at h1)
    (C := 1 + δ) (fun ξ hξ => by
      have h1 := S.hol_near hu hε hδ hε0 ha hξ
      have h2 := (norm_le_eN _).trans h1
      have h3 : ‖ξ‖ ≤ 1 := (norm_le_eN ξ).trans hξ.2.le
      calc _ = ‖ξ + ((rad r₀ B h a)⁻¹ • (lft c₀ B h γ u (a + rad r₀ B h a • ξ) - a) - ξ)‖ := by
            rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h3 h2))
    ((S.hol_energy_shell hp hq hu hs₀ hε ht0 ht ht' hρ ha).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT.lt_top))

/-- **The rescaled lift belongs to the class `V_N`.** -/
theorem hol_mem (hp : 1 < p) (hq : 0 < q) (hT : T ≠ ⊤) (hu : UDataOn s₀ p sc q ε ρ T u g)
    (hs₀ : 32 * C₀ * h ≤ s₀)
    (hε : 16 * C₀ * ε ≤ c₀ * h) {δ : ℝ} (hδ : 7 * C₀ * ε ≤ δ * (r₀ * h)) (hε0 : 0 ≤ ε) {t : ℝ}
    (ht0 : 0 < t) (ht : t ≤ c₀) (ht' : t ≤ r₀) (hρ : ρ = 2 * C₀ * t * h) {N : ℕ} (hN : 1 ≤ N)
    (htN : t * N ≤ r₀) {a : Sp 3} (ha : a ∈ P) :
    S.hol hp hq hT hu hs₀ hε hδ hε0 ht0 ht ht' hρ ha ∈
      VNClass p sc q N (ENNReal.ofReal (kV p sc q C₀) * T) δ := by
  have hR := S.rad_pos ha
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have f1 := fact_one_lt hp
  have f2 := fact_ne_top (p := p)
  refine ⟨⟨⟨?_, ?_⟩, fun ξ hξ => S.hol_near hu hε hδ hε0 ha hξ,
    S.hol_energy_shell hp hq hu hs₀ hε ht0 ht ht' hρ ha⟩, fun D hD => ?_⟩
  · have h1 := (S.wloc_open hp hu hs₀ hε (S.shell_out ha)
        (S.shell_lt hs₀ ha)).rescale (isOpen_shl _ _ _ _) a hR
    rw [S.preimage_shl ha] at h1
    exact h1.cont
  · rw [ae_restrict_iff' isOpen_shellC.measurableSet]
    filter_upwards [ae_comp_affine (S.ae_det_Dlft hu hε) a hR] with ξ h1 hξ
    have h2 : a + rad r₀ B h a • ξ ∈ shl r₀ B h a := (Set.ext_iff.1 (S.preimage_shl ha) ξ).2 hξ
    change 0 < (mt (Dlft c₀ B h γ u g (a + rad r₀ B h a • ξ))).det
    rw [det_mt]
    exact h1 (S.shell_out ha h2)
  · obtain ⟨hDm, hDd⟩ := hD.props (by positivity)
    change ∫⁻ ξ in D ∩ shellC, H p sc q (mt (Dlft c₀ B h γ u g (a + rad r₀ B h a • ξ))) ≤ _
    by_cases hne : (D ∩ shellC).Nonempty
    · obtain ⟨ξ₀, hξ₀, -⟩ := hne
      have h1 := S.hol_energy hp hq hu hs₀ hε ht0 ht hρ ha hDm (x₀ := a + rad r₀ B h a • ξ₀)
        (s := 3 / N) (by positivity) fun x hxD hx => ?_
      · refine h1.trans (le_of_eq ?_)
        have hk := kT_nonneg p sc q C₀
        have e : 64 * kT p sc q C₀ * (2 * (3 / (N : ℝ))) ^ 3 = kV p sc q C₀ * ((N : ℝ) ^ 3)⁻¹ := by
          rw [kV]; field_simp; ring
        rw [e, ENNReal.ofReal_mul (by rw [kV]; positivity),
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]
        ring
      · obtain ⟨-, -, h2⟩ := S.hole_scale ha hx.2.le
        have hm := S.mpos (S.gam.mem a ha).1
        have hm' := S.mpos (S.shell_out ha hx).1
        have hr := S.hr
        have h3 := hDd _ hxD _ hξ₀
        have h4 : x - (a + rad r₀ B h a • ξ₀) =
            rad r₀ B h a • ((rad r₀ B h a)⁻¹ • (x - a) - ξ₀) := by
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_sub]
        refine ball_subset_ball' ?_
        rw [dist_eq_norm, h4, norm_smul_of_nonneg hR.le]
        have h5 : t ≤ r₀ / N := by rw [le_div_iff₀ (by linarith)]; exact htN
        have h6 : t * msc B h x ≤ r₀ / N * (17 / 12 * msc B h a) := by gcongr
        have h7 : r₀ / N * (17 / 12 * msc B h a) / 4 ≤ rad r₀ B h a * (1 / N) := by
          rw [rad]
          have : 0 < r₀ * msc B h a / N := by have := S.hr; positivity
          calc _ = 17 / 48 * (r₀ * msc B h a / N) := by ring
            _ ≤ 5 / 6 * (r₀ * msc B h a / N) := by linarith
            _ = _ := by ring
        have h8 : rad r₀ B h a * ‖(rad r₀ B h a)⁻¹ • (x - a) - ξ₀‖ ≤
            rad r₀ B h a * (2 * (1 / N)) := by gcongr
        calc _ ≤ rad r₀ B h a * (1 / N) + rad r₀ B h a * (2 * (1 / N)) := by linarith
          _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty.1 hne, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le

end RTSet

end DetCofPos
