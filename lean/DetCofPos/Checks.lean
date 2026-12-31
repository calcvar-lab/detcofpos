import DetCofPos.Weak.Regime
import DetCofPos.Topology
import DetCofPos.Growth

/-!
# Checks on the definitions

Lean does not check that a definition says what it should. This file proves that the definitions of
the notes are not empty or contradictory. Only the two lemmas on radial maps, `radial_image` and
`radial_biLip`, are used elsewhere, in the exterior chart of `DetCofPos/Annulus/Statement.lean`.

* `inner_sph`: the bounded side of a round sphere is the open ball.
* `gap_sph`: the region between two round spheres is the closed annulus.
* `exists_sphereSystem_id`: for every `b > 1`, the identity has a system of spheres of type
  `(b, M)` for some `M`. The conditions (S1)–(S4) are thus compatible.
* `idShell_mem_VClass`: the identity belongs to `V(T, δ)` for some finite `T` and every `δ ≥ 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DetCofPos

/-! ## Round spheres -/

theorem abs_apply_le_eN (x : Sp 3) (i : Fin 3) : |x i| ≤ eN x := by
  refine abs_le_of_sq_le_sq ?_ (eN_nonneg x)
  rw [eN_sq]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem isBounded_eN_lt (r : ℝ) : Bornology.IsBounded {x : Sp 3 | eN x < r} := by
  refine (Metric.isBounded_closedBall (x := (0 : Sp 3)) (r := |r|)).subset fun x hx => ?_
  have hx' : eN x < r := hx
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg r)).2 fun i =>
    (abs_apply_le_eN x i).trans (hx'.le.trans (le_abs_self r))

/-- The bounded side of the round sphere `S_r` is the open ball `B_r`. -/
theorem inner_sph {r : ℝ} (hr : 0 < r) : inner (sph r) = {x | eN x < r} := by
  ext x
  constructor
  · intro hx
    by_contra hlt
    have hne : eN x ≠ r := hx.1
    have hgt : r < eN x := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    refine not_mem_inner_of_far (ρ := eN x) (by linarith) (fun y hy => ?_) le_rfl hx
    have hy' : eN y = r := hy
    linarith
  · intro hx
    have hx' : eN x < r := hx
    refine ⟨fun h => hx'.ne h, (isBounded_eN_lt r).subset fun y hy => ?_⟩
    by_contra hlt
    have hc : IsPreconnected (connectedComponentIn (sph r)ᶜ x) :=
      isPreconnected_connectedComponentIn
    have hxm : x ∈ connectedComponentIn (sph r)ᶜ x := mem_connectedComponentIn fun h => hx'.ne h
    obtain ⟨z, hz, hzr⟩ := hc.intermediate_value hxm hy continuous_eN.continuousOn
      (show r ∈ Icc (eN x) (eN y) from ⟨hx'.le, not_lt.1 hlt⟩)
    exact connectedComponentIn_subset _ _ hz hzr

/-- The region between two round spheres is the closed annulus. -/
theorem gap_sph {r r' : ℝ} (hr' : 0 < r') (h : r' < r) : gap (sph r) (sph r') = annulus r' r := by
  rw [gap, inner_sph hr', inner_sph (hr'.trans h)]
  ext x
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨not_lt.1 h2, le_of_lt h1⟩
    · exact ⟨not_lt.1 h2, le_of_eq h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, not_lt.2 h1⟩
    rcases lt_or_eq_of_le h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr h3

theorem nonempty_sph_homeomorph {r : ℝ} (hr : 0 < r) : Nonempty (sph r ≃ₜ sph 1) := by
  have h0 : r⁻¹ ≠ 0 := (inv_pos.2 hr).ne'
  have himg : (Homeomorph.smulOfNeZero r⁻¹ h0 : Sp 3 ≃ₜ Sp 3) '' sph r = sph 1 := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : eN y = r := hy
      change eN (r⁻¹ • y) = 1
      rw [eN_smul, abs_of_pos (inv_pos.2 hr), hy', inv_mul_cancel₀ hr.ne']
    · intro hz
      have hz' : eN z = 1 := hz
      refine ⟨r • z, ?_, ?_⟩
      · change eN _ = r
        rw [eN_smul, abs_of_pos hr, hz', mul_one]
      · change r⁻¹ • r • z = z
        rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  exact ⟨((Homeomorph.smulOfNeZero r⁻¹ h0).image (sph r)).trans (Homeomorph.setCongr himg)⟩

/-! ## Radial maps -/

/-- The radial map `ρ u ↦ g (ρ) u`. -/
noncomputable def radial (g : ℝ → ℝ) (z : Sp 3) : Sp 3 := (g (eN z) / eN z) • z

theorem eN_radial {g : ℝ → ℝ} {z : Sp 3} (hz : 0 < eN z) (hg : 0 ≤ g (eN z)) :
    eN (radial g z) = g (eN z) := by
  rw [radial, eN_smul, abs_of_nonneg (by positivity)]; field_simp

theorem radial_image {A : Set ℝ} (hA : A ⊆ Ioi 0) {g : ℝ → ℝ} (hg : ∀ ρ ∈ A, 0 < g ρ) :
    radial g '' {z | eN z ∈ A} = {z | eN z ∈ g '' A} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨eN y, hy, (eN_radial (hA hy) (hg _ hy).le).symm⟩
  · rintro ⟨ρ, hρ, hz⟩
    have hρ0 : 0 < ρ := hA hρ
    have hz0 : 0 < eN z := hz ▸ hg ρ hρ
    have h1 : eN ((ρ / eN z) • z) = ρ := by
      rw [eN_smul, abs_of_pos (by positivity)]; field_simp
    refine ⟨(ρ / eN z) • z, by change eN _ ∈ A; rw [h1]; exact hρ, ?_⟩
    rw [radial, h1, hz, smul_smul, show eN z / ρ * (ρ / eN z) = 1 by field_simp, one_smul]

theorem radial_biLip {A : Set ℝ} (hA : A ⊆ Ioi 0) {g : ℝ → ℝ} {D : ℝ} (hD : 1 ≤ D)
    (h1 : ∀ ρ ∈ A, ∀ ρ' ∈ A, D⁻¹ * |ρ - ρ'| ≤ |g ρ - g ρ'| ∧ |g ρ - g ρ'| ≤ D * |ρ - ρ'|)
    (h2 : ∀ ρ ∈ A, D⁻¹ * ρ ≤ g ρ ∧ g ρ ≤ D * ρ) : BiLip D (radial g) {z | eN z ∈ A} := by
  intro z hz z' hz'
  have hr : 0 < eN z := hA hz
  have hr' : 0 < eN z' := hA hz'
  set r := eN z with hrd
  set r' := eN z' with hrd'
  set u : Sp 3 := r⁻¹ • z with hu
  set v : Sp 3 := r'⁻¹ • z' with hv
  have hu1 : eN u = 1 := by rw [hu, eN_smul, abs_of_pos (inv_pos.2 hr), ← hrd]; field_simp
  have hv1 : eN v = 1 := by rw [hv, eN_smul, abs_of_pos (inv_pos.2 hr'), ← hrd']; field_simp
  have ez : z = r • u := by rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have ez' : z' = r' • v := by rw [hv, smul_smul, mul_inv_cancel₀ hr'.ne', one_smul]
  have eg : radial g z = g r • u := by rw [radial, ← hrd, hu, smul_smul, div_eq_mul_inv]
  have eg' : radial g z' = g r' • v := by rw [radial, ← hrd', hv, smul_smul, div_eq_mul_inv]
  have s1 := eN_smul_sub_smul_sq hu1 hv1 r r'
  have s2 := eN_smul_sub_smul_sq hu1 hv1 (g r) (g r')
  rw [← ez, ← ez'] at s1
  rw [← eg, ← eg'] at s2
  have hD0 : 0 < D := by linarith
  have hDi : 0 < D⁻¹ := inv_pos.2 hD0
  obtain ⟨a1, a2⟩ := h1 r hz r' hz'
  obtain ⟨b1, b2⟩ := h2 r hz
  obtain ⟨c1, c2⟩ := h2 r' hz'
  have sq1 : D⁻¹ ^ 2 * (r - r') ^ 2 ≤ (g r - g r') ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) a1 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have sq2 : (g r - g r') ^ 2 ≤ D ^ 2 * (r - r') ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) a2 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have pr1 : D⁻¹ ^ 2 * (r * r') ≤ g r * g r' := by
    have := mul_le_mul b1 c1 (by positivity) ((by positivity : (0 : ℝ) ≤ D⁻¹ * r).trans b1)
    nlinarith
  have pr2 : g r * g r' ≤ D ^ 2 * (r * r') := by
    have := mul_le_mul b2 c2 ((by positivity : (0 : ℝ) ≤ D⁻¹ * r').trans c1) (by positivity)
    nlinarith
  have hsq := sq_nonneg (eN (u - v))
  constructor
  · refine le_of_sq_le_sq ?_ (eN_nonneg _)
    rw [mul_pow, s1, s2]
    have := mul_le_mul_of_nonneg_right pr1 hsq
    nlinarith
  · refine le_of_sq_le_sq ?_ (mul_nonneg hD0.le (eN_nonneg _))
    rw [mul_pow, s1, s2]
    have := mul_le_mul_of_nonneg_right pr2 hsq
    nlinarith

/-! ## The identity has a system of spheres -/

theorem rr_gt (k : ℕ) : 4 / 5 < rr k := by
  rw [rr]
  have : (0 : ℝ) < 3 / (40 * ((k : ℝ) + 1)) := by positivity
  linarith

theorem rr_le (k : ℕ) : rr k ≤ 7 / 8 := by
  rw [← rr_zero]; exact rr_strictAnti.antitone (Nat.zero_le k)

/-- The radial profile of `ψ_k`: affine from `[r_{k+1}, r_k]` onto `[1, 2]`. -/
noncomputable def profile (k : ℕ) (ρ : ℝ) : ℝ := 1 + (ρ - rr (k + 1)) / (rr k - rr (k + 1))

/-- The radial profile of `ψ_*`. -/
noncomputable def profileS (ρ : ℝ) : ℝ :=
  if ρ ≤ 93 / 100 then 1 / 2 + (ρ - 7 / 8) * (86 / 11) else ρ

theorem exists_sphereSystem_id {b : ℝ} (hb : 1 < b) :
    ∃ M : ℝ, 1 ≤ M ∧ Nonempty (SphereSystem (fun x => x) b M) := by
  obtain ⟨M₀, hM₀, hpow⟩ := exists_pow_le 2 hb
  refine ⟨3 + 57 * M₀, by linarith, ?_⟩
  have ht : ∀ k, 0 < rr k - rr (k + 1) := rr_sub_pos
  have ht1 : ∀ k, rr k - rr (k + 1) ≤ 3 / 40 := fun k => by linarith [rr_gt (k + 1), rr_le k]
  have hgap : ∀ k, gap (sph (rr k)) (sph (rr (k + 1))) = {z | eN z ∈ Icc (rr (k + 1)) (rr k)} :=
    fun k => gap_sph (by linarith [rr_gt (k + 1)]) (sub_pos.1 (ht k))
  have hpos : ∀ k, Icc (rr (k + 1)) (rr k) ⊆ Ioi 0 := fun k ρ hρ =>
    lt_of_lt_of_le (by linarith [rr_gt (k + 1)]) hρ.1
  have hp1 : ∀ k, profile k (rr (k + 1)) = 1 := fun k => by
    rw [profile, sub_self, zero_div, add_zero]
  have hp2 : ∀ k, profile k (rr k) = 2 := fun k => by
    rw [profile, div_self (ht k).ne']; norm_num
  have hprange : ∀ k, ∀ ρ ∈ Icc (rr (k + 1)) (rr k), 1 ≤ profile k ρ ∧ profile k ρ ≤ 2 := by
    intro k ρ hρ
    have h1 : 0 ≤ (ρ - rr (k + 1)) / (rr k - rr (k + 1)) :=
      div_nonneg (by linarith [hρ.1]) (ht k).le
    have h2 : (ρ - rr (k + 1)) / (rr k - rr (k + 1)) ≤ 1 := by
      rw [div_le_one (ht k)]; linarith [hρ.2]
    rw [profile]; constructor <;> linarith
  have hpimg : ∀ k, profile k '' Icc (rr (k + 1)) (rr k) = Icc 1 2 := by
    intro k
    ext t
    constructor
    · rintro ⟨ρ, hρ, rfl⟩; exact hprange k ρ hρ
    · intro h
      have := ht k
      refine ⟨rr (k + 1) + (t - 1) * (rr k - rr (k + 1)),
        ⟨by nlinarith [h.1], by nlinarith [h.2]⟩, ?_⟩
      rw [profile]; field_simp; ring
  have himg1 : ∀ (g : ℝ → ℝ) (r : ℝ), 0 < r → 0 < g r → radial g '' sph r = sph (g r) := by
    intro g r hr hg
    have := radial_image (A := {r}) (by rintro _ rfl; exact hr) (g := g) (by rintro _ rfl; exact hg)
    rw [image_singleton] at this
    exact this
  have hsmul : ∀ (g : ℝ → ℝ) (r : ℝ) (y : Sp 3), y ∈ sph r → radial g y = (g r / r) • y := by
    intro g r y hy
    have hy' : eN y = r := hy
    rw [radial, hy']
  have hs0 : profileS (7 / 8) = 1 / 2 := by rw [profileS, if_pos (by norm_num)]; norm_num
  have hcompl : (inner (sph (rr 0)))ᶜ = {z | eN z ∈ Ici (7 / 8 : ℝ)} := by
    rw [rr_zero, inner_sph (by norm_num)]
    ext z
    change ¬ eN z < 7 / 8 ↔ 7 / 8 ≤ eN z
    exact not_lt
  have hIci : Ici (7 / 8 : ℝ) ⊆ Ioi 0 := fun ρ hρ => lt_of_lt_of_le (by norm_num) (mem_Ici.1 hρ)
  refine ⟨{
    r := rr
    w := ww
    S := fun k => sph (rr k)
    ψ := fun k => radial (profile k)
    ψs := radial profileS
    D := fun k => 3 / (rr k - rr (k + 1))
    Ds := 8
    r_anti := rr_strictAnti
    r_lim := tendsto_rr
    r_zero := rr_zero
    w_pos := ww_pos
    w_zero := ww_zero_le
    w_add := ww_add_le
    S_subset := fun k y hy => ⟨y, by
      have hy' : eN y = rr k := hy
      change |eN y - rr k| < ww k
      rw [hy', sub_self, abs_zero]; exact ww_pos k, rfl⟩
    S_sphere := fun k => nonempty_sph_homeomorph (by linarith [rr_gt k])
    h_inner := ?_
    D_one := ?_
    ψ_lip := ?_
    ψ_image := ?_
    ψ_in := ?_
    ψ_out := ?_
    Ds_one := by norm_num
    ψs_lip := ?_
    ψs_image := ?_
    ψs_id := ?_
    ψ_zero := ?_
    ψ_succ := ?_
    log_Ds := ?_
    log_D := ?_ }⟩
  · -- `h (S_a)` is inside every sphere
    rintro k _ ⟨y, hy, rfl⟩
    have hy' : eN y = 4 / 5 := hy
    rw [inner_sph (by linarith [rr_gt k])]
    change eN y < rr k
    rw [hy']; exact rr_gt k
  · intro k
    rw [le_div_iff₀ (ht k)]; linarith [ht1 k]
  · intro k
    have hk := ht k
    have hk1 := ht1 k
    rw [hgap k]
    refine radial_biLip (hpos k) (by rw [le_div_iff₀ hk]; linarith) (fun ρ _ ρ' _ => ?_)
      fun ρ hρ => ?_
    · have e : profile k ρ - profile k ρ' = (ρ - ρ') / (rr k - rr (k + 1)) := by
        rw [profile, profile]; ring
      rw [e, abs_div, abs_of_pos hk, inv_div]
      have h0 := abs_nonneg (ρ - ρ')
      constructor
      · rw [le_div_iff₀ hk]
        have h5 : (rr k - rr (k + 1)) / 3 * (rr k - rr (k + 1)) ≤ 1 := by nlinarith
        calc (rr k - rr (k + 1)) / 3 * |ρ - ρ'| * (rr k - rr (k + 1))
            = (rr k - rr (k + 1)) / 3 * (rr k - rr (k + 1)) * |ρ - ρ'| := by ring
          _ ≤ 1 * |ρ - ρ'| := by gcongr
          _ = _ := one_mul _
      · rw [div_mul_eq_mul_div]; gcongr; linarith
    · obtain ⟨h1, h2⟩ := hprange k ρ hρ
      have h3 : ρ ≤ 7 / 8 := hρ.2.trans (rr_le k)
      have h4 : 4 / 5 ≤ ρ := (rr_gt (k + 1)).le.trans hρ.1
      constructor
      · rw [inv_div]; nlinarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ hk]; nlinarith
  · intro k
    rw [hgap k, radial_image (hpos k) fun ρ hρ => by linarith [(hprange k ρ hρ).1], hpimg k]
    rfl
  · intro k
    rw [himg1 _ _ (by linarith [rr_gt (k + 1)]) (by rw [hp1]; norm_num), hp1]
  · intro k
    rw [himg1 _ _ (by linarith [rr_gt k]) (by rw [hp2]; norm_num), hp2]
  · rw [hcompl]
    refine radial_biLip hIci (by norm_num)
      (fun ρ hρ ρ' hρ' => ?_) fun ρ hρ => ?_
    · have h1 : 7 / 8 ≤ ρ := hρ
      have h2 : 7 / 8 ≤ ρ' := hρ'
      rw [profileS, profileS]
      split_ifs with h3 h4 h4 <;> constructor <;> cases abs_cases (ρ - ρ') <;>
        first
          | (refine le_trans ?_ (le_abs_self _); linarith)
          | (refine le_trans ?_ (neg_le_abs _); linarith)
          | (rw [abs_le]; constructor <;> linarith)
    · have h1 : 7 / 8 ≤ ρ := hρ
      rw [profileS]
      split_ifs with h3 <;> constructor <;> linarith
  · rw [hcompl, radial_image hIci]
    · have : profileS '' Ici (7 / 8) = Ici (1 / 2) := by
        ext t
        constructor
        · rintro ⟨ρ, hρ, rfl⟩
          have h1 : 7 / 8 ≤ ρ := hρ
          rw [mem_Ici, profileS]; split_ifs <;> linarith
        · intro h
          have h1 : 1 / 2 ≤ t := h
          rcases le_or_gt t (93 / 100) with h2 | h2
          · refine ⟨7 / 8 + (t - 1 / 2) * (11 / 86), mem_Ici.2 (by linarith), ?_⟩
            rw [profileS, if_pos (by linarith)]; ring
          · exact ⟨t, mem_Ici.2 (by linarith), by rw [profileS, if_neg (not_le.2 h2)]⟩
      rw [this]; rfl
    · intro ρ hρ
      have h1 : 7 / 8 ≤ ρ := hρ
      rw [profileS]; split_ifs <;> linarith
  · intro y hy
    have h0 : 0 < eN y := by linarith
    have h1 : profileS (eN y) = eN y := by
      rw [profileS]
      split_ifs with h
      · have : eN y = 93 / 100 := le_antisymm h hy
        rw [this]; norm_num
      · rfl
    rw [radial, h1, div_self h0.ne', one_smul]
  · intro y hy
    rw [hsmul _ _ y hy, hsmul _ _ y hy, hp2, rr_zero, hs0, smul_smul]
    norm_num
  · intro k y hy
    rw [hsmul _ _ y hy, hsmul _ _ y hy, hp2, hp1, smul_smul]
    ring_nf
  · have h1 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9
      push_cast; linarith
    have : 0 ≤ 57 * M₀ := by positivity
    linarith
  · intro k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : Real.log (3 / (rr k - rr (k + 1))) ≤ 40 * ((k : ℝ) + 2) ^ 2 := by
      refine (Real.log_le_self (by have := ht k; positivity)).trans ?_
      rw [rr_sub, div_div_eq_mul_div, mul_div_assoc, mul_div_assoc]
      nlinarith
    have h2 : Real.log (1 / (rr k - rr (k + 1))) ≤ 14 * ((k : ℝ) + 2) ^ 2 := by
      rw [rr_sub, one_div_div]
      refine (Real.log_le_self (by positivity)).trans ?_
      nlinarith
    have h3 := hpow k
    have h4 : 0 < b ^ k := by positivity
    nlinarith

/-! ## The identity belongs to the class `V(T, δ)` -/

theorem shellC_subset : shellC ⊆ {x | eN x < 1} := fun _ hx => hx.2

theorem isOpen_shellC : IsOpen shellC :=
  (isOpen_lt continuous_const continuous_eN).inter (isOpen_lt continuous_eN continuous_const)

theorem volume_shellC_lt_top : volume shellC < ⊤ :=
  ((isBounded_eN_lt 1).subset shellC_subset).measure_lt_top

instance : IsFiniteMeasure (volume.restrict shellC) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_shellC_lt_top⟩

/-- The identity as an element of `W^{1,p}` of the shell. -/
noncomputable def idShell (p : ℝ≥0∞) : W1p 3 3 p shellC where
  toFun := fun x => x
  grad := fun _ => ContinuousLinearMap.id ℝ (Sp 3)
  memLp := by
    refine MemLp.of_bound continuous_id.aestronglyMeasurable 1 ?_
    refine (ae_restrict_mem isOpen_shellC.measurableSet).mono fun x hx => ?_
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (abs_apply_le_eN x i).trans hx.2.le
  memLp_grad := memLp_const _
  weak := by
    have h := hasWeakGrad_of_contDiff (N := 3) (m := 3) (φ := fun x => x) contDiff_id shellC
    have h2 : fderiv ℝ (fun x : Sp 3 => x) = fun _ => ContinuousLinearMap.id ℝ (Sp 3) := by
      funext x; exact fderiv_fun_id
    rwa [h2] at h

/-- The identity belongs to `V(T, δ)` for some finite `T` and every `δ ≥ 0`. -/
theorem idShell_mem_VClass (p : ℝ) (sc : CofExp) (q : ℝ) :
    ∃ T : ℝ≥0, ∀ δ : ℝ, 0 ≤ δ → idShell (ENNReal.ofReal p) ∈ VClass p sc q T δ := by
  have hg : ∀ x, gradM (idShell (ENNReal.ofReal p)) x = 1 := fun x => by simp [gradM, idShell]
  have h1 : (0 : ℝ) < (1 : M3).det := by rw [Matrix.det_one]; exact one_pos
  have hfin : H p sc q 1 * volume shellC < ⊤ :=
    ENNReal.mul_lt_top (by rw [H_of_pos h1]; exact ENNReal.ofReal_lt_top) volume_shellC_lt_top
  refine ⟨(H p sc q 1 * volume shellC).toNNReal, fun δ hδ =>
    ⟨⟨continuous_id.continuousOn, ?_⟩, ?_, ?_⟩⟩
  · exact Eventually.of_forall fun x => by rw [hg]; exact h1
  · intro x _
    change eN (x - x) ≤ δ
    rw [sub_self, eN_eq_zero.2 rfl]; exact hδ
  · simp only [hg, lintegral_const, Measure.restrict_apply_univ]
    rw [ENNReal.coe_toNNReal hfin.ne]

/-- The exponents `p = 7/2`, `s = 3`, `q = 4` satisfy `2/s + 1/q < 1`, and not `3/s + 2/q < 1`. -/
theorem weakRegime_example : WeakRegime (7 / 2) ⟨3, by norm_num⟩ 4 ∧
    ¬ Regime (7 / 2) ⟨3, by norm_num⟩ 4 := by
  constructor
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · rintro ⟨-, -, h⟩; norm_num at h

end DetCofPos
