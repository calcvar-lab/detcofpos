import DetCofPos.Selection

/-!
# Correcting the charts on the spheres (Lemma 5.2 and Proposition 5.3 of [CT])

* `cone_biLip`: the radial extension of an `L`-bi-Lipschitz map of a round sphere is
  `L`-bi-Lipschitz, Lemma 5.2 of [CT].
* `exists_compatible_charts`: Proposition 5.3 of [CT]. Charts of the regions between nested spheres
  can be corrected so that they agree on the spheres up to the factors `4` and `2`, with
  `D_* ≤ D'_*²` and `D_k ≤ 4^{k+1} D_* ∏_{j ≤ k} D'_j²`.

Both results are proved here without any hypothesis of the notes. The proof of Proposition 5.3 uses
`φ_*(S_{0.93}) = S_{0.93}`, which is a field of `AnnulusCharts`.
-/

open Set Function

namespace DetCofPos

/-! ## The Euclidean norm on `Sp 3` -/

theorem eN_nonneg (x : Sp 3) : 0 ≤ eN x := norm_nonneg _

theorem eN_smul (c : ℝ) (x : Sp 3) : eN (c • x) = |c| * eN x := by
  rw [eN, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]; rfl

theorem eN_neg (x : Sp 3) : eN (-x) = eN x := by
  have := eN_smul (-1) x; simpa using this

theorem eN_sub_comm (x y : Sp 3) : eN (x - y) = eN (y - x) := by
  rw [← eN_neg (x - y), neg_sub]

theorem eN_add_le (x y : Sp 3) : eN (x + y) ≤ eN x + eN y := by
  rw [eN, WithLp.toLp_add]; exact norm_add_le _ _

theorem eN_sub_le (x y z : Sp 3) : eN (x - z) ≤ eN (x - y) + eN (y - z) := by
  have := eN_add_le (x - y) (y - z); rwa [sub_add_sub_cancel] at this

theorem eN_eq_zero {x : Sp 3} : eN x = 0 ↔ x = 0 := by
  rw [eN, norm_eq_zero, WithLp.toLp_eq_zero]

theorem eN_pos {x : Sp 3} (hx : x ≠ 0) : 0 < eN x :=
  (eN_nonneg x).lt_of_ne fun h => hx (eN_eq_zero.1 h.symm)

theorem eN_sq (x : Sp 3) : eN x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [eN, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

theorem continuous_eN : Continuous eN :=
  continuous_norm.comp (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ)

/-! ## Bi-Lipschitz maps -/

theorem BiLip.injOn {D : ℝ} {f : Sp 3 → Sp 3} {E : Set (Sp 3)} (hD : 1 ≤ D) (h : BiLip D f E) :
    InjOn f E := by
  intro x hx y hy hxy
  have h1 := (h x hx y hy).1
  rw [hxy, sub_self, eN_eq_zero.2 rfl] at h1
  have h2 : 0 < D⁻¹ := inv_pos.2 (by linarith)
  have h3 : eN (x - y) = 0 := le_antisymm (by nlinarith [eN_nonneg (x - y)]) (eN_nonneg _)
  exact sub_eq_zero.1 (eN_eq_zero.1 h3)

theorem BiLip.mono {D D' : ℝ} {f : Sp 3 → Sp 3} {E : Set (Sp 3)} (hD : 1 ≤ D) (hDD : D ≤ D')
    (h : BiLip D f E) : BiLip D' f E := fun x hx y hy => by
  have h1 := h x hx y hy
  have h2 : D'⁻¹ ≤ D⁻¹ := inv_anti₀ (by linarith) hDD
  exact ⟨(mul_le_mul_of_nonneg_right h2 (eN_nonneg _)).trans h1.1,
    h1.2.trans (mul_le_mul_of_nonneg_right hDD (eN_nonneg _))⟩

theorem BiLip.subset {D : ℝ} {f : Sp 3 → Sp 3} {E E' : Set (Sp 3)} (h : BiLip D f E)
    (hE : E' ⊆ E) : BiLip D f E' := fun x hx y hy => h x (hE hx) y (hE hy)

theorem BiLip.congr {D : ℝ} {f g : Sp 3 → Sp 3} {E : Set (Sp 3)} (h : BiLip D f E)
    (hfg : EqOn g f E) : BiLip D g E := fun x hx y hy => by
  rw [hfg hx, hfg hy]; exact h x hx y hy

theorem BiLip.comp {D D' : ℝ} {f g : Sp 3 → Sp 3} {E E' : Set (Sp 3)} (hD' : 1 ≤ D')
    (hg : BiLip D' g E') (hf : BiLip D f E) (hm : MapsTo f E E') :
    BiLip (D' * D) (g ∘ f) E := fun x hx y hy => by
  have h1 := hf x hx y hy
  have h2 := hg _ (hm hx) _ (hm hy)
  have hi : 0 ≤ D'⁻¹ := by positivity
  constructor
  · calc (D' * D)⁻¹ * eN (x - y) = D'⁻¹ * (D⁻¹ * eN (x - y)) := by rw [mul_inv, mul_assoc]
      _ ≤ D'⁻¹ * eN (f x - f y) := by gcongr; exact h1.1
      _ ≤ _ := h2.1
  · calc eN (g (f x) - g (f y)) ≤ D' * eN (f x - f y) := h2.2
      _ ≤ D' * (D * eN (x - y)) := by gcongr; exact h1.2
      _ = _ := by rw [mul_assoc]

theorem BiLip.inv {D : ℝ} {f : Sp 3 → Sp 3} {E : Set (Sp 3)} (hD : 1 ≤ D) (h : BiLip D f E) :
    BiLip D (invFunOn f E) (f '' E) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hD0 : 0 < D := by linarith
  rw [(h.injOn hD).leftInvOn_invFunOn hx, (h.injOn hD).leftInvOn_invFunOn hy]
  have h1 := h x hx y hy
  constructor
  · rw [inv_mul_le_iff₀ hD0]; exact h1.2
  · have := h1.1; rwa [inv_mul_le_iff₀ hD0] at this

theorem BiLip.const_smul {D c : ℝ} {f : Sp 3 → Sp 3} {E : Set (Sp 3)} (hD : 1 ≤ D) (hc : 1 ≤ c)
    (h : BiLip D f E) : BiLip (c * D) (fun x => c • f x) E := fun x hx y hy => by
  have h1 := h x hx y hy
  have hc0 : 0 < c := by linarith
  rw [← smul_sub, eN_smul, abs_of_pos hc0]
  constructor
  · have e1 : c⁻¹ ≤ c := (inv_le_one_of_one_le₀ hc).trans hc
    have e2 : 0 ≤ D⁻¹ * eN (x - y) := mul_nonneg (by positivity) (eN_nonneg _)
    calc (c * D)⁻¹ * eN (x - y) = c⁻¹ * (D⁻¹ * eN (x - y)) := by rw [mul_inv, mul_assoc]
      _ ≤ c * eN (f x - f y) := mul_le_mul e1 h1.1 e2 hc0.le
  · calc c * eN (f x - f y) ≤ c * (D * eN (x - y)) := by gcongr; exact h1.2
      _ = _ := by rw [mul_assoc]

/-! ## The radial extension -/

/-- The identity `|r u - r' v|² = (r - r')² + r r' |u - v|²` for unit vectors. -/
theorem eN_smul_sub_smul_sq {u v : Sp 3} (hu : eN u = 1) (hv : eN v = 1) (r r' : ℝ) :
    eN (r • u - r' • v) ^ 2 = (r - r') ^ 2 + r * r' * eN (u - v) ^ 2 := by
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← eN_sq, hu, one_pow]
  have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by rw [← eN_sq, hv, one_pow]
  rw [eN_sq, eN_sq]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (r ^ 2 - r * r') * hu' + (r' ^ 2 - r * r') * hv'

/-- The radial extension of a map of the sphere `S_ρ`. -/
noncomputable def cone (ρ : ℝ) (χ : Sp 3 → Sp 3) (z : Sp 3) : Sp 3 :=
  (eN z / ρ) • χ ((ρ / eN z) • z)

theorem mem_sph_smul {ρ : ℝ} (hρ : 0 < ρ) {z : Sp 3} (hz : z ≠ 0) : (ρ / eN z) • z ∈ sph ρ := by
  have := eN_pos hz
  change eN _ = ρ
  rw [eN_smul, abs_of_pos (by positivity)]; field_simp

theorem eN_cone {ρ : ℝ} (hρ : 0 < ρ) {χ : Sp 3 → Sp 3} (hχ : MapsTo χ (sph ρ) (sph ρ)) {z : Sp 3}
    (hz : z ≠ 0) : eN (cone ρ χ z) = eN z := by
  have := eN_pos hz
  have h1 : eN (χ ((ρ / eN z) • z)) = ρ := hχ (mem_sph_smul hρ hz)
  rw [cone, eN_smul, abs_of_pos (by positivity), h1]; field_simp

theorem cone_eq {ρ : ℝ} (hρ : 0 < ρ) (χ : Sp 3 → Sp 3) {z : Sp 3} (hz : z ∈ sph ρ) :
    cone ρ χ z = χ z := by
  have hz' : eN z = ρ := hz
  rw [cone, hz', div_self hρ.ne', one_smul, one_smul]

/-- **Lemma 5.2 of [CT].** The radial extension of an `L`-bi-Lipschitz map of `S_ρ` into itself is
`L`-bi-Lipschitz on `ℝ³ \ {0}`. -/
theorem cone_biLip {ρ L : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L) {χ : Sp 3 → Sp 3}
    (hχ : MapsTo χ (sph ρ) (sph ρ)) (hb : BiLip L χ (sph ρ)) :
    BiLip L (cone ρ χ) {z | z ≠ 0} := by
  intro z hz z' hz'
  have hr := eN_pos hz
  have hr' := eN_pos hz'
  set r := eN z with hrd
  set r' := eN z' with hrd'
  set u : Sp 3 := r⁻¹ • z with hu
  set v : Sp 3 := r'⁻¹ • z' with hv
  have hu1 : eN u = 1 := by rw [hu, eN_smul, abs_of_pos (by positivity), ← hrd]; field_simp
  have hv1 : eN v = 1 := by rw [hv, eN_smul, abs_of_pos (by positivity), ← hrd']; field_simp
  have ez : z = r • u := by rw [hu, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have ez' : z' = r' • v := by rw [hv, smul_smul, mul_inv_cancel₀ hr'.ne', one_smul]
  have ea : (ρ / r) • z = ρ • u := by rw [hu, smul_smul, div_eq_mul_inv]
  have eb : (ρ / r') • z' = ρ • v := by rw [hv, smul_smul, div_eq_mul_inv]
  have ha : ρ • u ∈ sph ρ := ea ▸ mem_sph_smul hρ hz
  have hb' : ρ • v ∈ sph ρ := eb ▸ mem_sph_smul hρ hz'
  set a : Sp 3 := ρ⁻¹ • χ (ρ • u) with had
  set b : Sp 3 := ρ⁻¹ • χ (ρ • v) with hbd
  have ha1 : eN a = 1 := by
    have : eN (χ (ρ • u)) = ρ := hχ ha
    rw [had, eN_smul, abs_of_pos (by positivity), this]; field_simp
  have hb1 : eN b = 1 := by
    have : eN (χ (ρ • v)) = ρ := hχ hb'
    rw [hbd, eN_smul, abs_of_pos (by positivity), this]; field_simp
  have ec : cone ρ χ z = r • a := by
    rw [cone, ← hrd, ea, had, smul_smul r ρ⁻¹, div_eq_mul_inv]
  have ec' : cone ρ χ z' = r' • b := by
    rw [cone, ← hrd', eb, hbd, smul_smul r' ρ⁻¹, div_eq_mul_inv]
  have hab := hb _ ha _ hb'
  have e1 : eN (ρ • u - ρ • v) = ρ * eN (u - v) := by rw [← smul_sub, eN_smul, abs_of_pos hρ]
  have e2 : eN (χ (ρ • u) - χ (ρ • v)) = ρ * eN (a - b) := by
    rw [had, hbd, ← smul_sub, eN_smul, abs_of_pos (by positivity : (0 : ℝ) < ρ⁻¹), ← mul_assoc,
      mul_inv_cancel₀ hρ.ne', one_mul]
  rw [e1, e2] at hab
  have hL0 : 0 < L := by linarith
  have low : L⁻¹ * eN (u - v) ≤ eN (a - b) := by
    have : ρ * (L⁻¹ * eN (u - v)) ≤ ρ * eN (a - b) := by linarith [hab.1]
    exact le_of_mul_le_mul_left this hρ
  have up : eN (a - b) ≤ L * eN (u - v) := by
    have : ρ * eN (a - b) ≤ ρ * (L * eN (u - v)) := by linarith [hab.2]
    exact le_of_mul_le_mul_left this hρ
  have hrr : 0 < r * r' := by positivity
  have s1 := eN_smul_sub_smul_sq hu1 hv1 r r'
  have s2 := eN_smul_sub_smul_sq ha1 hb1 r r'
  rw [← ez, ← ez'] at s1
  rw [← ec, ← ec'] at s2
  have hLi : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hLi0 : 0 < L⁻¹ := by positivity
  constructor
  · refine le_of_sq_le_sq ?_ (eN_nonneg _)
    rw [mul_pow, s1, s2]
    have q1 : (L⁻¹ * eN (u - v)) ^ 2 ≤ eN (a - b) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hLi0.le (eN_nonneg _)) low 2
    have q2 : L⁻¹ ^ 2 * (r - r') ^ 2 ≤ (r - r') ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hLi0.le hLi)
    have q3 := mul_le_mul_of_nonneg_left q1 hrr.le
    rw [mul_pow] at q3
    nlinarith
  · refine le_of_sq_le_sq ?_ (mul_nonneg hL0.le (eN_nonneg _))
    rw [mul_pow, s1, s2]
    have q1 : eN (a - b) ^ 2 ≤ (L * eN (u - v)) ^ 2 := pow_le_pow_left₀ (eN_nonneg _) up 2
    have q2 : (r - r') ^ 2 ≤ L ^ 2 * (r - r') ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hL)
    have q3 := mul_le_mul_of_nonneg_left q1 hrr.le
    rw [mul_pow] at q3
    nlinarith

/-- The radial extension maps every radial set `{|z| ∈ R}`, `R ⊆ ]0, ∞[`, onto itself. -/
theorem cone_image {ρ : ℝ} (hρ : 0 < ρ) {χ : Sp 3 → Sp 3} (hχ : χ '' sph ρ = sph ρ) {R : Set ℝ}
    (hR : R ⊆ Ioi 0) : cone ρ χ '' {z | eN z ∈ R} = {z | eN z ∈ R} := by
  have hm : MapsTo χ (sph ρ) (sph ρ) := fun x hx => hχ ▸ mem_image_of_mem χ hx
  have h0 : ∀ z : Sp 3, eN z ∈ R → z ≠ 0 := by
    rintro z hz rfl
    have : (0 : ℝ) < eN 0 := hR hz
    rw [eN_eq_zero.2 rfl] at this; exact lt_irrefl _ this
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change eN _ ∈ R
    rw [eN_cone hρ hm (h0 y hy)]; exact hy
  · intro hz
    have hz0 := h0 z hz
    have ht := eN_pos hz0
    obtain ⟨a, ha, hat⟩ : (ρ / eN z) • z ∈ χ '' sph ρ := by
      rw [hχ]; exact mem_sph_smul hρ hz0
    have ha' : eN a = ρ := ha
    have hy : eN ((eN z / ρ) • a) = eN z := by
      rw [eN_smul, abs_of_pos (by positivity), ha']; field_simp
    refine ⟨(eN z / ρ) • a, by change eN _ ∈ R; rw [hy]; exact hz, ?_⟩
    rw [cone, hy, smul_smul, show ρ / eN z * (eN z / ρ) = 1 by field_simp, one_smul, hat, smul_smul,
      show eN z / ρ * (ρ / eN z) = 1 by field_simp, one_smul]

/-! ## One correction -/

/-- A chart `φ` of `E` can be corrected so that it takes prescribed values `g` on the outer sphere
`S'`, and keeps the images of all the sets sent by `φ` onto radial sets. -/
theorem exists_corrected {D L : ℝ} (hD : 1 ≤ D) (hL : 1 ≤ L) {φ g : Sp 3 → Sp 3}
    {E S' : Set (Sp 3)} (hS : S' ⊆ E) (hφ : BiLip D φ E) (h0 : ∀ y ∈ E, φ y ≠ 0)
    (hout : φ '' S' = sph 2) (hg : BiLip L g S') (hg2 : g '' S' = sph 2) :
    ∃ ψ : Sp 3 → Sp 3, BiLip (L * D ^ 2) ψ E ∧ (∀ y ∈ S', ψ y = g y) ∧
      ∀ (R : Set ℝ) (A : Set (Sp 3)), R ⊆ Ioi 0 → φ '' A = {z | eN z ∈ R} →
        ψ '' A = {z | eN z ∈ R} := by
  have hinj : InjOn φ S' := (hφ.injOn hD).mono hS
  set χ : Sp 3 → Sp 3 := g ∘ invFunOn φ S' with hχd
  have hinv : BiLip D (invFunOn φ S') (sph 2) := hout ▸ (hφ.subset hS).inv hD
  have himg : invFunOn φ S' '' sph 2 = S' := by
    rw [← hout]; exact hinj.invFunOn_image Subset.rfl
  have hmaps : MapsTo (invFunOn φ S') (sph 2) S' := fun x hx =>
    himg.subset (mem_image_of_mem _ hx)
  have hχ : BiLip (L * D) χ (sph 2) := hg.comp hL hinv hmaps
  have hχi : χ '' sph 2 = sph 2 := by rw [hχd, image_comp, himg, hg2]
  have hLD : 1 ≤ L * D := one_le_mul_of_one_le_of_one_le hL hD
  have hcone := cone_biLip two_pos hLD (fun x hx => hχi ▸ mem_image_of_mem χ hx) hχ
  refine ⟨cone 2 χ ∘ φ, ?_, fun y hy => ?_, fun R A hR hA => ?_⟩
  · have := hcone.comp hLD hφ h0
    rwa [show L * D ^ 2 = L * D * D by ring]
  · have hy2 : φ y ∈ sph 2 := hout ▸ mem_image_of_mem φ hy
    rw [comp_apply, cone_eq two_pos χ hy2, hχd, comp_apply, hinj.leftInvOn_invFunOn hy]
  · rw [image_comp, hA, cone_image two_pos hχi hR]

/-! ## Gluing with the identity across a round sphere -/

/-- A segment that joins `{|y| ≤ ρ}` to `{|y| ≥ ρ}` meets `S_ρ`. -/
theorem exists_crossing {ρ : ℝ} {x y : Sp 3} (hx : eN x ≤ ρ) (hy : ρ ≤ eN y) :
    ∃ c ∈ sph ρ, eN (x - y) = eN (x - c) + eN (c - y) := by
  have hc : ContinuousOn (fun t : ℝ => eN (x + t • (y - x))) (Icc 0 1) :=
    (continuous_eN.comp (by fun_prop)).continuousOn
  have h1 : ρ ∈ Icc (eN (x + (0 : ℝ) • (y - x))) (eN (x + (1 : ℝ) • (y - x))) := by
    rw [zero_smul, add_zero, one_smul, add_sub_cancel]; exact ⟨hx, hy⟩
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc zero_le_one hc h1
  refine ⟨x + t • (y - x), hte, ?_⟩
  have e1 : x - (x + t • (y - x)) = t • (x - y) := by
    rw [sub_add_cancel_left, ← smul_neg, neg_sub]
  have e2 : x + t • (y - x) - y = (1 - t) • (x - y) := by
    rw [sub_smul, one_smul, ← neg_sub x y, smul_neg]; abel
  rw [e1, e2, eN_smul, eN_smul, abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.2])]
  ring

theorem biLip_glue {D ρ : ℝ} (hD : 1 ≤ D) {f : Sp 3 → Sp 3} {P : Set (Sp 3)}
    (hP : ∀ y ∈ P, eN y ≤ ρ) (hs : sph ρ ⊆ P) (hf : BiLip D f P)
    (hid : ∀ y, ρ ≤ eN y → f y = y) (hfn : ∀ y ∈ P, eN (f y) ≤ ρ) :
    BiLip D f (P ∪ {y | ρ ≤ eN y}) := by
  have hD0 : 0 < D := by linarith
  have hDi : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
  have mixed : ∀ x ∈ P, ∀ y, ρ ≤ eN y →
      D⁻¹ * eN (x - y) ≤ eN (f x - f y) ∧ eN (f x - f y) ≤ D * eN (x - y) := by
    intro x hx y hy
    rw [hid y hy]
    constructor
    · obtain ⟨c, hc, hce⟩ := exists_crossing (hfn x hx) hy
      have h1 := (hf x hx c (hs hc)).1
      rw [hid c (le_of_eq (Eq.symm hc)), inv_mul_le_iff₀ hD0] at h1
      rw [inv_mul_le_iff₀ hD0, hce, mul_add]
      have h2 := eN_sub_le x c y
      nlinarith [eN_nonneg (c - y)]
    · obtain ⟨c, hc, hce⟩ := exists_crossing (hP x hx) hy
      have h1 := (hf x hx c (hs hc)).2
      rw [hid c (le_of_eq (Eq.symm hc))] at h1
      have h2 := eN_sub_le (f x) c y
      rw [hce, mul_add]
      nlinarith [eN_nonneg (c - y)]
  rintro x (hx | hx) y (hy | hy)
  · exact hf x hx y hy
  · exact mixed x hx y hy
  · have := mixed y hy x hx
    rwa [eN_sub_comm x y, eN_sub_comm (f x) (f y)]
  · rw [hid x hx, hid y hy]
    have := eN_nonneg (x - y)
    exact ⟨mul_le_of_le_one_left this hDi, le_mul_of_one_le_left this hD⟩

/-! ## Proposition 5.3 of [CT] -/

/-- **Proposition 5.3 of [CT].** Let `A` be charts of the regions between the spheres `S k`, without
compatibility. Suppose that `S k` and `S (k + 1)` are contained in the region between them, and
that `{|y| ≥ 0.93}` does not meet `inner (S 0)`. Then there are charts with the compatibility
relations of (S3), and with `D_* ≤ D'_*²` and `D_k ≤ 4^{k+1} D_* ∏_{j ≤ k} D'_j²`. -/
theorem exists_compatible_charts {S : ℕ → Set (Sp 3)} (A : AnnulusCharts S)
    (hS : ∀ k, S k ⊆ gap (S k) (S (k + 1))) (hS' : ∀ k, S (k + 1) ⊆ gap (S k) (S (k + 1)))
    (h0 : ∀ y ∈ S 0, eN y ≤ 93 / 100) (h0' : ∀ y ∈ S 0, y ∉ inner (S 0))
    (hfar : ∀ y, 93 / 100 ≤ eN y → y ∉ inner (S 0)) :
    ∃ (ψ : ℕ → Sp 3 → Sp 3) (ψs : Sp 3 → Sp 3) (D : ℕ → ℝ) (Ds : ℝ),
      (∀ k, 1 ≤ D k) ∧ (∀ k, BiLip (D k) (ψ k) (gap (S k) (S (k + 1)))) ∧
      (∀ k, ψ k '' gap (S k) (S (k + 1)) = annulus 1 2) ∧ (∀ k, ψ k '' S (k + 1) = sph 1) ∧
      (∀ k, ψ k '' S k = sph 2) ∧ 1 ≤ Ds ∧ BiLip Ds ψs (inner (S 0))ᶜ ∧
      ψs '' (inner (S 0))ᶜ = {z | 1 / 2 ≤ eN z} ∧ (∀ y, 93 / 100 ≤ eN y → ψs y = y) ∧
      (∀ y ∈ S 0, ψ 0 y = (4 : ℝ) • ψs y) ∧ (∀ k, ∀ y ∈ S (k + 1), ψ (k + 1) y = (2 : ℝ) • ψ k y) ∧
      Ds ≤ A.Ds ^ 2 ∧ ∀ k, D k ≤ 4 ^ (k + 1) * Ds * ∏ j ∈ Finset.range (k + 1), A.D j ^ 2 := by
  classical
  set ρ : ℝ := 93 / 100 with hρd
  have hρ : 0 < ρ := by norm_num [hρd]
  set P : Set (Sp 3) := {y | eN y ≤ ρ} \ inner (S 0) with hPd
  have hsP : sph ρ ⊆ P := fun y hy => ⟨le_of_eq hy, hfar y (le_of_eq (Eq.symm hy))⟩
  have hinj : InjOn A.φs (sph ρ) := (A.φs_lip.injOn A.Ds_one).mono hsP
  -- the exterior chart
  set χ : Sp 3 → Sp 3 := invFunOn A.φs (sph ρ) with hχd
  have hχ : BiLip A.Ds χ (sph ρ) := by
    have := (A.φs_lip.subset hsP).inv A.Ds_one
    rwa [A.φs_out] at this
  have hχi : χ '' sph ρ = sph ρ := by
    have := hinj.invFunOn_image Subset.rfl
    rwa [A.φs_out] at this
  have hχm : MapsTo χ (sph ρ) (sph ρ) := fun x hx => hχi ▸ mem_image_of_mem χ hx
  have hne : ∀ y ∈ P, A.φs y ≠ 0 := by
    intro y hy h
    have : A.φs y ∈ annulus (1 / 2) ρ := A.φs_image ▸ mem_image_of_mem _ hy
    rw [h] at this
    have h1 := this.1
    rw [eN_eq_zero.2 rfl] at h1
    norm_num at h1
  set ψs : Sp 3 → Sp 3 := fun y => if eN y < ρ then cone ρ χ (A.φs y) else y with hψsd
  have hψid : ∀ y, ρ ≤ eN y → ψs y = y := fun y hy => if_neg (not_lt.2 hy)
  have hψP : EqOn ψs (cone ρ χ ∘ A.φs) P := by
    intro y hy
    rcases lt_or_eq_of_le (show eN y ≤ ρ from hy.1) with h | h
    · exact if_pos h
    · rw [hψid y h.ge]
      have h1 : A.φs y ∈ sph ρ := A.φs_out ▸ mem_image_of_mem _ h
      rw [comp_apply, cone_eq hρ χ h1, hχd, hinj.leftInvOn_invFunOn h]
  have hDs : 1 ≤ A.Ds * A.Ds := one_le_mul_of_one_le_of_one_le A.Ds_one A.Ds_one
  have hψPlip : BiLip (A.Ds * A.Ds) ψs P :=
    ((cone_biLip hρ A.Ds_one hχm hχ).comp A.Ds_one A.φs_lip hne).congr hψP
  have hψPimg : ψs '' P = annulus (1 / 2) ρ := by
    rw [hψP.image_eq, image_comp, A.φs_image]
    exact cone_image hρ hχi (R := Icc (1 / 2) ρ) fun t ht => lt_of_lt_of_le (by norm_num) ht.1
  have hcompl : (inner (S 0))ᶜ = P ∪ {y | ρ ≤ eN y} := by
    ext y
    constructor
    · intro hy
      rcases le_total (eN y) ρ with h | h
      · exact Or.inl ⟨h, hy⟩
      · exact Or.inr h
    · rintro (hy | hy)
      · exact hy.2
      · exact hfar y hy
  have hψslip : BiLip (A.Ds * A.Ds) ψs (inner (S 0))ᶜ := by
    rw [hcompl]
    refine biLip_glue hDs (fun y hy => hy.1) hsP hψPlip hψid fun y hy => ?_
    have : ψs y ∈ annulus (1 / 2) ρ := hψPimg ▸ mem_image_of_mem _ hy
    exact this.2
  have hψsimg : ψs '' (inner (S 0))ᶜ = {z | 1 / 2 ≤ eN z} := by
    rw [hcompl, image_union, hψPimg]
    have : ψs '' {y | ρ ≤ eN y} = {y | ρ ≤ eN y} := by
      rw [show ψs '' {y | ρ ≤ eN y} = id '' {y | ρ ≤ eN y} from
        image_congr fun y hy => hψid y hy, image_id]
    rw [this]
    ext z
    constructor
    · rintro (hz | hz)
      · exact hz.1
      · exact le_trans (by norm_num [hρd]) (show ρ ≤ eN z from hz)
    · intro hz
      rcases le_total (eN z) ρ with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr h
  -- values on the first sphere
  have hS0P : S 0 ⊆ P := fun y hy => ⟨h0 y hy, h0' y hy⟩
  have hS0c : S 0 ⊆ (inner (S 0))ᶜ := h0'
  have hψS0 : ψs '' S 0 = sph (1 / 2) := by
    rw [(hψP.mono hS0P).image_eq, image_comp, A.φs_in]
    exact cone_image hρ hχi (R := {1 / 2}) (by rintro _ rfl; norm_num)
  have scale : ∀ {c r : ℝ} {f : Sp 3 → Sp 3} {B : Set (Sp 3)}, 0 < c → f '' B = sph r →
      (fun x => c • f x) '' B = sph (c * r) := by
    intro c r f B hc hf
    rw [show (fun x => c • f x) '' B = (fun z => c • z) '' (f '' B) by rw [image_image], hf]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : eN y = r := hy
      change eN _ = _
      rw [eN_smul, abs_of_pos hc, hy']
    · intro hz
      have hz' : eN z = c * r := hz
      refine ⟨c⁻¹ • z, ?_, by simp only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩
      change eN _ = _
      rw [eN_smul, abs_of_pos (inv_pos.2 hc), hz', ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  -- the constants
  set Dc : ℕ → ℝ := fun k => 4 ^ (k + 1) * (A.Ds * A.Ds) * ∏ j ∈ Finset.range (k + 1), A.D j ^ 2
    with hDc
  have hDsq : ∀ k, 1 ≤ A.D k ^ 2 := fun k => one_le_pow₀ (A.D_one k)
  have hDc1 : ∀ k, 1 ≤ Dc k := fun k =>
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hDs)
      (Finset.prod_induction _ (fun t : ℝ => 1 ≤ t)
        (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun j _ => hDsq j)
  have hφne : ∀ k, ∀ y ∈ gap (S k) (S (k + 1)), A.φ k y ≠ 0 := by
    intro k y hy h
    have : A.φ k y ∈ annulus 1 2 := A.φ_image k ▸ mem_image_of_mem _ hy
    rw [h] at this
    have h1 := this.1
    rw [eN_eq_zero.2 rfl] at h1
    norm_num at h1
  -- the chart number `k`, with its properties
  let Good : ℕ → (Sp 3 → Sp 3) → Prop := fun k ψ =>
    BiLip (Dc k) ψ (gap (S k) (S (k + 1))) ∧ ψ '' gap (S k) (S (k + 1)) = annulus 1 2 ∧
      ψ '' S (k + 1) = sph 1 ∧ ψ '' S k = sph 2
  have correct : ∀ (k : ℕ) (L : ℝ) (g : Sp 3 → Sp 3), 1 ≤ L → BiLip L g (S k) →
      g '' S k = sph 2 → L * A.D k ^ 2 ≤ Dc k → ∃ ψ, Good k ψ ∧ ∀ y ∈ S k, ψ y = g y := by
    intro k L g hL hg hg2 hle
    obtain ⟨ψ, h1, h2, h3⟩ :=
      exists_corrected (A.D_one k) hL (hS k) (A.φ_lip k) (hφne k) (A.φ_out k) hg hg2
    refine ⟨ψ, ⟨h1.mono (one_le_mul_of_one_le_of_one_le hL (hDsq k)) hle, ?_, ?_, ?_⟩, h2⟩
    · exact h3 (Icc 1 2) _ (fun t ht => lt_of_lt_of_le one_pos ht.1) (A.φ_image k)
    · exact h3 {1} _ (by rintro _ rfl; exact mem_Ioi.2 one_pos) (A.φ_in k)
    · exact h3 {2} _ (by rintro _ rfl; exact mem_Ioi.2 two_pos) (A.φ_out k)
  obtain ⟨ψ0, hψ0, hψ0e⟩ : ∃ ψ, Good 0 ψ ∧ ∀ y ∈ S 0, ψ y = (4 : ℝ) • ψs y := by
    refine correct 0 (4 * (A.Ds * A.Ds)) _ (one_le_mul_of_one_le_of_one_le (by norm_num) hDs)
      ((hψslip.subset hS0c).const_smul hDs (by norm_num)) ?_ ?_
    · rw [scale (by norm_num) hψS0]; norm_num
    · simp [hDc]
  have step : ∀ (k : ℕ) (ψ : Sp 3 → Sp 3), Good k ψ →
      ∃ ψ', Good (k + 1) ψ' ∧ ∀ y ∈ S (k + 1), ψ' y = (2 : ℝ) • ψ y := by
    intro k ψ hψ
    refine correct (k + 1) (2 * Dc k) _ (one_le_mul_of_one_le_of_one_le one_le_two (hDc1 k))
      ((hψ.1.subset (hS' k)).const_smul (hDc1 k) one_le_two) ?_ ?_
    · rw [scale two_pos hψ.2.2.1, mul_one]
    · have h1 : Dc (k + 1) = 4 * Dc k * A.D (k + 1) ^ 2 := by
        simp only [hDc]; rw [Finset.prod_range_succ _ (k + 1), pow_succ (4 : ℝ) (k + 1)]; ring
      rw [h1]
      have := hDc1 k
      gcongr
      norm_num
  choose! next hnext using step
  let ψ : ℕ → Sp 3 → Sp 3 := fun k => Nat.rec ψ0 (fun k ψ => next k ψ) k
  have hgood : ∀ k, Good k (ψ k) := by
    intro k
    induction k with
    | zero => exact hψ0
    | succ k ih => exact (hnext k _ ih).1
  exact ⟨ψ, ψs, Dc, A.Ds * A.Ds, hDc1, fun k => (hgood k).1, fun k => (hgood k).2.1,
    fun k => (hgood k).2.2.1, fun k => (hgood k).2.2.2, hDs, hψslip, hψsimg, hψid, hψ0e,
    fun k => (hnext k _ (hgood k)).2, le_of_eq (sq _).symm, fun k => le_rfl⟩

end DetCofPos
