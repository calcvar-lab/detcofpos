import DetCofPos.Analysis.Pieces
import DetCofPos.Checks

/-!
# Maps defined on a sequence of layers

`Layers F f v ℓ L ρ`: a sequence of closed sets `F j` and maps `f j`; `f 0` sends `F 0` onto
`{v 0 ≤ |z|}` and `f (j+1)` sends `F (j+1)` onto `{v (j+1) ≤ |z| ≤ v j}`, where `v j` decreases
to `0`; two consecutive maps agree on the common part of the layers.

* `glue`: the map equal to `f j` on `F j`.
* `Layers.pieceMap`: the glued map is a `PieceMap` from `⋃ F j` onto `ℝ³ \ {0}`.
* `radial_aff_bi`: bi-Lipschitz bounds for a radial map with an affine profile.
* `volume_sph`: round spheres are null sets.

Both the source map `A` and the target map `Θ` of the proof of Theorem 1.2 of [CT] are of this
form.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-! ### Round spheres and null sets -/

theorem volume_sph (r : ℝ) : volume (sph r) = 0 := by
  have h2 : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r) = 0 :=
    Measure.addHaar_sphere volume 0 r
  have h3 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
  rw [h2] at h3
  convert h3 using 2
  ext x
  simp only [mem_preimage, mem_sphere_zero_iff_norm]
  rfl

/-- A set with a null image by a bi-Lipschitz map is null. -/
theorem BiLip.volume_null {D : ℝ} (hD : 1 ≤ D) {f : Sp 3 → Sp 3} {E E' : Set (Sp 3)}
    (h : BiLip D f E) (hE : E' ⊆ E) (h0 : volume (f '' E') = 0) : volume E' = 0 := by
  have h1 := (h.subset hE).inv hD
  have h2 : LipschitzOnWith (2 * D).toNNReal (invFunOn f E') (f '' E') := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by linarith)]
    calc ‖invFunOn f E' y - invFunOn f E' z‖ ≤ eN (invFunOn f E' y - invFunOn f E' z) :=
          norm_le_eN _
      _ ≤ D * eN (y - z) := (h1 y hy z hz).2
      _ ≤ D * (2 * ‖y - z‖) := by gcongr; exact eN_le_two_mul_norm _
      _ = 2 * D * ‖y - z‖ := by ring
  obtain ⟨g, hg, he⟩ := h2.extend_pi
  refine measure_mono_null (fun x hx => ?_) (volume_image_null_of_lipschitz hg h0)
  refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
  rw [← he ⟨x, hx, rfl⟩, ((h.subset hE).injOn hD).leftInvOn_invFunOn hx]

/-! ### Radial maps with an affine profile -/

theorem radial_bi {J : Set ℝ} (hJ : J ⊆ Ioi 0) {g : ℝ → ℝ} {ℓ L : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : ∀ ρ ∈ J, ∀ ρ' ∈ J, ℓ * |ρ - ρ'| ≤ |g ρ - g ρ'| ∧ |g ρ - g ρ'| ≤ L * |ρ - ρ'|)
    (h2 : ∀ ρ ∈ J, ℓ * ρ ≤ g ρ ∧ g ρ ≤ L * ρ) : Bi ℓ L (radial g) {z | eN z ∈ J} := by
  intro z hz z' hz'
  have hr : 0 < eN z := hJ hz
  have hr' : 0 < eN z' := hJ hz'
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
  obtain ⟨a1, a2⟩ := h1 r hz r' hz'
  obtain ⟨b1, b2⟩ := h2 r hz
  obtain ⟨c1, c2⟩ := h2 r' hz'
  have hL : 0 ≤ L := by
    have : 0 ≤ L * r := (mul_nonneg hℓ hr.le).trans (b1.trans b2)
    exact nonneg_of_mul_nonneg_left this hr
  have sq1 : ℓ ^ 2 * (r - r') ^ 2 ≤ (g r - g r') ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) a1 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have sq2 : (g r - g r') ^ 2 ≤ L ^ 2 * (r - r') ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) a2 2
    rwa [mul_pow, sq_abs, sq_abs] at this
  have e0 := sq_nonneg (eN (u - v))
  have p1 : ℓ ^ 2 * (r * r') ≤ g r * g r' := by
    calc ℓ ^ 2 * (r * r') = (ℓ * r) * (ℓ * r') := by ring
      _ ≤ g r * g r' := mul_le_mul b1 c1 (by positivity) ((mul_nonneg hℓ hr.le).trans b1)
  have p2 : g r * g r' ≤ L ^ 2 * (r * r') := by
    calc g r * g r' ≤ (L * r) * (L * r') :=
          mul_le_mul b2 c2 ((mul_nonneg hℓ hr'.le).trans c1) (by positivity)
      _ = L ^ 2 * (r * r') := by ring
  constructor
  · refine le_of_sq_le_sq ?_ (eN_nonneg _)
    rw [mul_pow, s1, s2]
    nlinarith [mul_le_mul_of_nonneg_right p1 e0]
  · refine le_of_sq_le_sq ?_ (mul_nonneg hL (eN_nonneg _))
    rw [mul_pow, s1, s2]
    nlinarith [mul_le_mul_of_nonneg_right p2 e0]

/-- The affine function with values `u` at `s` and `v` at `t`. -/
noncomputable def aff (s t u v ρ : ℝ) : ℝ := u + (v - u) / (t - s) * (ρ - s)

theorem aff_left (s t u v : ℝ) : aff s t u v s = u := by simp [aff]

theorem aff_right {s t : ℝ} (h : s < t) (u v : ℝ) : aff s t u v t = v := by
  have : t - s ≠ 0 := (sub_pos.2 h).ne'
  rw [aff]; field_simp; ring

theorem aff_image {s t u v : ℝ} (hst : s < t) (huv : u < v) :
    aff s t u v '' Icc s t = Icc u v := by
  have h1 : 0 < t - s := sub_pos.2 hst
  have h2 : 0 < v - u := sub_pos.2 huv
  have hm : 0 < (v - u) / (t - s) := div_pos h2 h1
  ext y
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have h3 : (v - u) / (t - s) * (ρ - s) ≤ (v - u) / (t - s) * (t - s) := by
      gcongr; exact hρ.2
    rw [div_mul_cancel₀ _ h1.ne'] at h3
    have h4 : 0 ≤ (v - u) / (t - s) * (ρ - s) := mul_nonneg hm.le (sub_nonneg.2 hρ.1)
    constructor <;> rw [aff] <;> linarith
  · intro hy
    refine ⟨s + (t - s) / (v - u) * (y - u), ⟨?_, ?_⟩, ?_⟩
    · have : 0 ≤ (t - s) / (v - u) * (y - u) := mul_nonneg (div_pos h1 h2).le (sub_nonneg.2 hy.1)
      linarith
    · have h3 : (t - s) / (v - u) * (y - u) ≤ (t - s) / (v - u) * (v - u) := by
        gcongr
        exact hy.2
      rw [div_mul_cancel₀ _ h2.ne'] at h3
      linarith
    · rw [aff]; field_simp; ring

theorem radial_aff_bi {s t u v ℓ L : ℝ} (hs : 0 < s) (hst : s < t) (huv : u < v) (hℓ : 0 ≤ ℓ)
    (h1 : ℓ * (t - s) ≤ v - u) (h2 : v - u ≤ L * (t - s)) (h3 : ℓ * s ≤ u) (h4 : u ≤ L * s) :
    Bi ℓ L (radial (aff s t u v)) {z | eN z ∈ Icc s t} := by
  have hd : 0 < t - s := sub_pos.2 hst
  have m1 : ℓ ≤ (v - u) / (t - s) := by rwa [le_div_iff₀ hd]
  have m2 : (v - u) / (t - s) ≤ L := by rwa [div_le_iff₀ hd]
  have m0 : 0 < (v - u) / (t - s) := div_pos (sub_pos.2 huv) hd
  refine radial_bi (fun ρ hρ => lt_of_lt_of_le hs hρ.1) hℓ (fun ρ _ ρ' _ => ?_) fun ρ hρ => ?_
  · have e : aff s t u v ρ - aff s t u v ρ' = (v - u) / (t - s) * (ρ - ρ') := by
      rw [aff, aff]; ring
    rw [e, abs_mul, abs_of_pos m0]
    exact ⟨by gcongr, by gcongr⟩
  · have h0 : 0 ≤ ρ - s := sub_nonneg.2 hρ.1
    have a1 := mul_le_mul_of_nonneg_right m1 h0
    have a2 := mul_le_mul_of_nonneg_right m2 h0
    constructor <;> rw [aff] <;> nlinarith

/-- The image of an annulus by a radial map with an affine profile. -/
theorem radial_aff_image {s t u v : ℝ} (hs : 0 < s) (hst : s < t) (hu : 0 < u) (huv : u < v) :
    radial (aff s t u v) '' annulus s t = annulus u v := by
  have h1 := radial_image (A := Icc s t) (fun ρ hρ => lt_of_lt_of_le hs hρ.1)
    (g := aff s t u v) fun ρ hρ => by
      have : aff s t u v ρ ∈ Icc u v := by rw [← aff_image hst huv]; exact ⟨ρ, hρ, rfl⟩
      exact lt_of_lt_of_le hu this.1
  rw [aff_image hst huv] at h1
  exact h1

/-! ### Gluing -/

/-- The map equal to `f j` on `F j`, for the smallest possible `j`. -/
noncomputable def glue (F : ℕ → Set (Sp 3)) (f : ℕ → Sp 3 → Sp 3) (x : Sp 3) : Sp 3 := by
  classical
  exact if h : ∃ j, x ∈ F j then f (Nat.find h) x else 0

theorem glue_eq {F : ℕ → Set (Sp 3)} {f : ℕ → Sp 3 → Sp 3}
    (hc : ∀ i j, ∀ x ∈ F i, x ∈ F j → f i x = f j x) {j : ℕ} {x : Sp 3} (hx : x ∈ F j) :
    glue F f x = f j x := by
  classical
  have h : ∃ j, x ∈ F j := ⟨j, hx⟩
  rw [glue, dif_pos h]
  exact hc _ _ x (Nat.find_spec h) hx

/-- A sequence of layers and maps, as described in the header of the file. -/
structure Layers (F : ℕ → Set (Sp 3)) (f : ℕ → Sp 3 → Sp 3) (v ℓ L : ℕ → ℝ) (ρ : ℝ) : Prop where
  v_anti : StrictAnti v
  v_pos : ∀ j, 0 < v j
  v_lim : Tendsto v atTop (𝓝 0)
  closed : ∀ j, IsClosed (F j)
  null : ∀ j, volume (F j \ interior (F j)) = 0
  pos : ∀ j, 0 < ℓ j
  bi : ∀ j, Bi (ℓ j) (L j) (f j) (F j)
  image_zero : f 0 '' F 0 = {z | v 0 ≤ eN z}
  image_succ : ∀ j, f (j + 1) '' F (j + 1) = annulus (v (j + 1)) (v j)
  disj : ∀ i j, i + 2 ≤ j → ∀ x ∈ F i, x ∉ F j
  compat : ∀ j, ∀ x ∈ F j, x ∈ F (j + 1) → f j x = f (j + 1) x
  inner_mem : ∀ j, ∀ x ∈ F j, eN (f j x) = v j → x ∈ F (j + 1)
  cover : ∀ x ∈ ⋃ j, F j, ∃ j, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ F j ∪ F (j + 1)
  far : ∀ x, ρ < eN x → x ∈ F 0 ∧ f 0 x = x

namespace Layers

variable {F : ℕ → Set (Sp 3)} {f : ℕ → Sp 3 → Sp 3} {v ℓ L : ℕ → ℝ} {ρ : ℝ}

theorem compat' (h : Layers F f v ℓ L ρ) (i j : ℕ) (x : Sp 3) (hi : x ∈ F i) (hj : x ∈ F j) :
    f i x = f j x := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rcases Nat.lt_or_ge j (i + 2) with h1 | h1
    · obtain rfl : j = i + 1 := by omega
      exact h.compat i x hi hj
    · exact absurd hj (h.disj i j h1 x hi)
  · rfl
  · rcases Nat.lt_or_ge i (j + 2) with h1 | h1
    · obtain rfl : i = j + 1 := by omega
      exact (h.compat j x hj hi).symm
    · exact absurd hi (h.disj j i h1 x hj)

theorem glue_apply (h : Layers F f v ℓ L ρ) {j : ℕ} {x : Sp 3} (hx : x ∈ F j) :
    glue F f x = f j x := glue_eq h.compat' hx

/-- The values of the map on a layer. -/
theorem lower (h : Layers F f v ℓ L ρ) {j : ℕ} {x : Sp 3} (hx : x ∈ F j) :
    v j ≤ eN (glue F f x) := by
  rw [h.glue_apply hx]
  rcases j with - | j
  · have : f 0 x ∈ {z | v 0 ≤ eN z} := h.image_zero ▸ ⟨x, hx, rfl⟩
    exact this
  · have : f (j + 1) x ∈ annulus (v (j + 1)) (v j) := h.image_succ j ▸ ⟨x, hx, rfl⟩
    exact this.1

theorem upper (h : Layers F f v ℓ L ρ) {j : ℕ} {x : Sp 3} (hx : x ∈ F (j + 1)) :
    eN (glue F f x) ≤ v j := by
  rw [h.glue_apply hx]
  have : f (j + 1) x ∈ annulus (v (j + 1)) (v j) := h.image_succ j ▸ ⟨x, hx, rfl⟩
  exact this.2

theorem injOn_layer {ℓ L : ℝ} (hℓ : 0 < ℓ) {g : Sp 3 → Sp 3} {E : Set (Sp 3)} (h : Bi ℓ L g E) :
    InjOn g E := by
  intro x hx y hy he
  have h1 := (h x hx y hy).1
  rw [he, sub_self, eN_eq_zero.2 rfl] at h1
  have h3 : eN (x - y) = 0 := le_antisymm (by nlinarith [eN_nonneg (x - y)]) (eN_nonneg _)
  exact sub_eq_zero.1 (eN_eq_zero.1 h3)

theorem glue_bi (h : Layers F f v ℓ L ρ) (j : ℕ) : Bi (ℓ j) (L j) (glue F f) (F j) := by
  intro x hx y hy
  rw [h.glue_apply hx, h.glue_apply hy]
  exact h.bi j x hx y hy

theorem glue_far (h : Layers F f v ℓ L ρ) {x : Sp 3} (hx : ρ < eN x) : glue F f x = x := by
  rw [h.glue_apply (h.far x hx).1, (h.far x hx).2]

/-- **The glued map.** -/
theorem pieceMap (h : Layers F f v ℓ L ρ) :
    PieceMap (⋃ j, F j) {z | z ≠ 0} (glue F f) F ℓ L := by
  have hanti := h.v_anti
  have hmem : ∀ i j, i < j → ∀ x ∈ F i, ∀ y ∈ F j, glue F f x = glue F f y → x ∈ F j := by
    intro i j hij x hx y hy he
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h1 := h.lower hx
    have h2 := h.upper hy
    rw [← he] at h2
    have h3 : v k ≤ v i := hanti.antitone (by omega)
    have h4 : v k = v i := le_antisymm h3 (h1.trans h2)
    obtain rfl : k = i := hanti.injective h4
    exact h.inner_mem k x hx (by rw [← h.glue_apply hx]; exact le_antisymm h2 h1)
  refine ⟨?_, isOpen_ne, ?_, ?_, h.closed, h.null, h.pos, h.glue_bi, h.cover, ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨j, V, hV, hxV, hVF⟩ := h.cover x hx
    refine mem_of_superset (hV.mem_nhds hxV) (hVF.trans ?_)
    exact union_subset (subset_iUnion F j) (subset_iUnion F (j + 1))
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact injOn_layer (h.pos j) (h.glue_bi j) (hmem i j hij x hi y hj he) hj he
    · exact injOn_layer (h.pos i) (h.glue_bi i) hi hj he
    · exact injOn_layer (h.pos i) (h.glue_bi i) hi (hmem j i hij y hj x hi he.symm) he
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      have h1 := h.lower hj
      have h2 := h.v_pos j
      intro h0
      rw [h0, eN_eq_zero.2 rfl] at h1
      linarith
    · intro hz
      have hz0 := eN_pos hz
      have hex : ∃ n, v n ≤ eN z := by
        obtain ⟨n, hn⟩ := (h.v_lim.eventually (gt_mem_nhds hz0)).exists
        exact ⟨n, le_of_lt hn⟩
      classical
      rcases hn : Nat.find hex with - | n
      · have h1 := Nat.find_spec hex
        rw [hn] at h1
        obtain ⟨x, hx, hxz⟩ : z ∈ f 0 '' F 0 := by rw [h.image_zero]; exact h1
        exact ⟨x, mem_iUnion.2 ⟨0, hx⟩, by rw [h.glue_apply hx, hxz]⟩
      · have h1 := Nat.find_spec hex
        have h2 := Nat.find_min hex (m := n) (by omega)
        rw [hn] at h1
        obtain ⟨x, hx, hxz⟩ : z ∈ f (n + 1) '' F (n + 1) := by
          rw [h.image_succ]; exact ⟨h1, (not_le.1 h2).le⟩
        exact ⟨x, mem_iUnion.2 ⟨n + 1, hx⟩, by rw [h.glue_apply hx, hxz]⟩
  · intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, empty_subset _, isCompact_empty, fun x _ hx => hx⟩
    obtain ⟨z₁, hz₁, hmin⟩ := hK.exists_isMinOn hne continuous_eN.continuousOn
    obtain ⟨z₂, hz₂, hmax⟩ := hK.exists_isMaxOn hne continuous_eN.continuousOn
    have hm0 : 0 < eN z₁ := eN_pos (hKU hz₁)
    obtain ⟨n, hn⟩ := (h.v_lim.eventually (gt_mem_nhds hm0)).exists
    refine ⟨(⋃ j ∈ Finset.range (n + 1), F j) ∩ {x | eN x ≤ max ρ (eN z₂)}, fun x hx => ?_,
      Metric.isCompact_of_isClosed_isBounded ((isClosed_biUnion_finset fun j _ => h.closed j).inter
        (isClosed_le continuous_eN continuous_const))
        ((isBounded_eN_lt (max ρ (eN z₂) + 1)).subset fun x hx => ?_), fun x hx hxK => ⟨?_, ?_⟩⟩
    · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hx.1
      exact mem_iUnion.2 ⟨j, hj⟩
    · have : eN x ≤ max ρ (eN z₂) := hx.2
      change eN x < _
      linarith
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 ?_, hj⟩
      by_contra hlt
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have h1 := h.upper hj
      have h2 : v k ≤ v n := hanti.antitone (by omega)
      have h3 : eN z₁ ≤ eN (glue F f x) := hmin hxK
      linarith
    · by_contra hgt
      have h1 : max ρ (eN z₂) < eN x := not_le.1 hgt
      have h2 := h.glue_far (lt_of_le_of_lt (le_max_left _ _) h1)
      have h3 : eN (glue F f x) ≤ eN z₂ := hmax hxK
      rw [h2] at h3
      linarith [le_max_right ρ (eN z₂)]

end Layers

end DetCofPos
