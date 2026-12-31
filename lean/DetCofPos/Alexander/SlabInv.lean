import DetCofPos.Alexander.Slab
import DetCofPos.Alexander.Join

/-!
# The inverse of the map of a regular slab

Tools for Step 3 of Section 4 of [Alex]. Let `P` be the map of `slab_lemma`. Its inverse makes each
subcomplex vertical in the slab.

* `slab_inverse`: the inverse map, with its distortion.
* `inverse_sub`: the image of a subcomplex is vertical.
* `inverse_cut`: a vertical plane that does not cut any simplex is preserved, with its two sides.
* `coneBody_off`: a box is a cone body, seen from any interior point.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T L K : SimplicialComplex ℝ (Sp 3)} {R₀ δ a b : ℝ} {s : Finset (Sp 3)}

/-- The part of `L` in the slab. -/
def inSlab (L : SimplicialComplex ℝ (Sp 3)) (a b : ℝ) : Set (Sp 3) :=
  {x | x ∈ L.space ∧ a ≤ x 2 ∧ x 2 ≤ b}

/-- The vertical set over the section of `L` at the height `a`. -/
def overSec (L : SimplicialComplex ℝ (Sp 3)) (a b : ℝ) : Set (Sp 3) :=
  {x | lev a x ∈ L.space ∧ a ≤ x 2 ∧ x 2 ≤ b}

/-- The bound of `slab_lemma`. -/
noncomputable def slabConst (N R₀ δ : ℝ) : ℝ := N * (80 * R₀ ^ 3 / δ) ^ 4

/-- **The inverse of the map of a regular slab.** -/
theorem slab_inverse (h : Regular L R₀ δ a b) (hL : L.faces.Finite) {N : ℝ} (hN1 : 1 ≤ N)
    (hN : (L.faces.ncard : ℝ) ≤ N) : ∃ E : Sp 3 → Sp 3,
      IsDist (slabConst N R₀ δ) E (inSlab L a b) (overSec L a b) ∧
      (∀ y ∈ inSlab L a b, E y 2 = y 2) ∧ (∀ y ∈ inSlab L a b, y 2 = a → E y = y) ∧
      (∀ s ∈ L.faces, ∀ y ∈ inSlab L a b, E y ∈ src a b s ↔ y ∈ tgt a b s) ∧
      ∃ P : Sp 3 → Sp 3, LeftInvOn E P (overSec L a b) ∧
        MapsTo P (overSec L a b) (inSlab L a b) ∧ (∀ x ∈ overSec L a b, P x 2 = x 2) ∧
        ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → RatCx Q k L → Wt Q k a → Wt Q k b →
          IsRatPW Q (slabW k 4) (N * 625) P (overSec L a b) ∧
          IsRatPW Q (slabW k 4) (N * 625) E (inSlab L a b) := by
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := slab_lemma h hL hN1 hN
  obtain ⟨E, e1, e2, e3⟩ := h1.symm
  have ht : ∀ y ∈ inSlab L a b, E y 2 = y 2 := fun y hy => by
    obtain ⟨k1, k2, k3⟩ := e1.mapsTo hy
    rw [← h2 (E y) k1 k2 k3, e3 hy]
  refine ⟨E, e1, ht, fun y hy hya => ?_, fun s hs y hy => ⟨fun k => ?_, fun k => ?_⟩, P, e2,
    h1.mapsTo, fun x hx => h2 x hx.1 hx.2.1 hx.2.2, fun Q k hQ rc wa wb =>
      ⟨(h5 Q k hQ rc wa wb).1, (h5 Q k hQ rc wa wb).2 E e2⟩⟩
  · rw [← h3 (E y) ((ht y hy).trans hya)]; exact e3 hy
  · rw [← e3 hy]; exact h4 s hs ▸ mem_image_of_mem P k
  · obtain ⟨x, hx, rfl⟩ := (h4 s hs).symm.subset k
    rwa [e2 ⟨SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx.1⟩, hx.2⟩]

/-- A point of two subcomplexes is in a common simplex. -/
theorem common_face (hK : K.faces ⊆ T.faces) (hL : L.faces ⊆ T.faces) {x : Sp 3}
    (h : x ∈ K.space) (h' : x ∈ L.space) :
    ∃ s, s ∈ K.faces ∧ s ∈ L.faces ∧ x ∈ convexHull ℝ (s : Set (Sp 3)) := by
  obtain ⟨s, hs, w, p⟩ := exists_carrier h
  obtain ⟨t, ht, w', p'⟩ := exists_carrier h'
  have e : coord K x = coord L x := by
    rw [coord_sub hK hs w.mem, coord_sub hL ht w'.mem]
  have : s = t := by ext v; rw [← p, ← p', e]
  subst this
  exact ⟨s, hs, ht, w.mem⟩

section

variable {E : Sp 3 → Sp 3}
  (hE : ∀ s ∈ L.faces, ∀ y ∈ inSlab L a b, E y ∈ src a b s ↔ y ∈ tgt a b s)
  (hm : MapsTo E (inSlab L a b) (overSec L a b))
include hE hm

/-- The image of a subcomplex is vertical. -/
theorem inverse_sub (hK : K.faces ⊆ T.faces) (hL : L.faces ⊆ T.faces) {y : Sp 3}
    (hy : y ∈ inSlab L a b) : lev a (E y) ∈ K.space ↔ y ∈ K.space := by
  constructor
  · intro h
    obtain ⟨s, hs, hs', k⟩ := common_face hK hL h (hm hy).1
    exact SimplicialComplex.mem_space_iff.2 ⟨s, hs, ((hE s hs' y hy).1 ⟨k, (hm hy).2⟩).1⟩
  · intro h
    obtain ⟨s, hs, hs', k⟩ := common_face hK hL h hy.1
    exact SimplicialComplex.mem_space_iff.2 ⟨s, hs, ((hE s hs' y hy).2 ⟨k, hy.2⟩).1⟩

end

theorem hull_le (φ : Sp 3 →L[ℝ] ℝ) {z : ℝ} (h : ∀ w ∈ s, φ w ≤ z) {x : Sp 3}
    (hx : x ∈ convexHull ℝ (s : Set (Sp 3))) : φ x ≤ z :=
  convexHull_min (t := {x | φ x ≤ z}) h
    ((convex_Iic z).linear_preimage (φ : Sp 3 →ₗ[ℝ] ℝ)) hx

/-- If a linear function is minimal at a point, it is constant on the carrier of this point. -/
theorem carrier_const (φ : Sp 3 →L[ℝ] ℝ) {z : ℝ} (h : ∀ w ∈ s, z ≤ φ w) {x : Sp 3}
    (hx : IsWeight s (coord L x) x) (hp : ∀ v, 0 < coord L x v ↔ v ∈ s) (hz : φ x ≤ z) :
    ∀ w ∈ s, φ w = z := by
  have e : ∑ w ∈ s, coord L x w * (φ w - z) = φ x - z := by
    have h1 : φ x = ∑ w ∈ s, coord L x w * φ w := by
      conv_lhs => rw [← hx.bary]
      rw [map_sum]; exact Finset.sum_congr rfl fun w _ => by rw [map_smul, smul_eq_mul]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hx.sum, one_mul, ← h1]
  have h0 : ∀ w ∈ s, 0 ≤ coord L x w * (φ w - z) := fun w hw =>
    mul_nonneg (hx.nonneg w) (sub_nonneg.2 (h w hw))
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h0).1
    (le_antisymm (by rw [e]; linarith) (Finset.sum_nonneg h0))
  intro w hw
  have := (mul_eq_zero.1 (h2 w hw)).resolve_left ((hp w).2 hw).ne'
  linarith

theorem inverse_cut_le {E : Sp 3 → Sp 3}
    (hE : ∀ s ∈ L.faces, ∀ y ∈ inSlab L a b, E y ∈ src a b s ↔ y ∈ tgt a b s)
    (hm : MapsTo E (inSlab L a b) (overSec L a b)) (φ : Sp 3 →L[ℝ] ℝ)
    (hφ : ∀ x, φ (lev a x) = φ x) {z : ℝ}
    (cut : ∀ s ∈ L.faces, (∀ w ∈ s, φ w ≤ z) ∨ ∀ w ∈ s, z ≤ φ w) {y : Sp 3}
    (hy : y ∈ inSlab L a b) : φ (E y) ≤ z ↔ φ y ≤ z := by
  have key : ∀ {x x' : Sp 3} {s}, s ∈ L.faces → IsWeight s (coord L x) x →
      (∀ v, 0 < coord L x v ↔ v ∈ s) → x' ∈ convexHull ℝ (s : Set (Sp 3)) → φ x ≤ z →
        φ x' ≤ z := by
    intro x x' s hs w p hx' h
    rcases cut s hs with k | k
    · exact hull_le φ k hx'
    · exact hull_le φ (fun u hu => (carrier_const φ k w p h u hu).le) hx'
  constructor
  · intro h
    obtain ⟨s, hs, w, p⟩ := exists_carrier (hm hy).1
    exact key hs w p ((hE s hs y hy).1 ⟨w.mem, (hm hy).2⟩).1 ((hφ _).trans_le h)
  · intro h
    obtain ⟨s, hs, w, p⟩ := exists_carrier hy.1
    rw [← hφ]
    exact key hs w p ((hE s hs y hy).2 ⟨w.mem, hy.2⟩).1 h

/-- **A vertical plane that does not cut any simplex is preserved, with its two sides.** -/
theorem inverse_cut {E : Sp 3 → Sp 3}
    (hE : ∀ s ∈ L.faces, ∀ y ∈ inSlab L a b, E y ∈ src a b s ↔ y ∈ tgt a b s)
    (hm : MapsTo E (inSlab L a b) (overSec L a b)) (φ : Sp 3 →L[ℝ] ℝ)
    (hφ : ∀ x, φ (lev a x) = φ x) {z : ℝ}
    (cut : ∀ s ∈ L.faces, (∀ w ∈ s, φ w ≤ z) ∨ ∀ w ∈ s, z ≤ φ w) {y : Sp 3}
    (hy : y ∈ inSlab L a b) : (φ (E y) ≤ z ↔ φ y ≤ z) ∧ (z ≤ φ (E y) ↔ z ≤ φ y) := by
  refine ⟨inverse_cut_le hE hm φ hφ cut hy, ?_⟩
  have := inverse_cut_le hE hm (-φ) (fun x => congrArg Neg.neg (hφ x)) (z := -z)
    (fun s hs => (cut s hs).symm.imp (fun k w hw => neg_le_neg (k w hw))
      fun k w hw => neg_le_neg (k w hw)) hy
  simpa using this

/-- The horizontal coordinate `i`, with a sign. -/
noncomputable def hc (i : Fin 2) (ε : Bool) : Sp 3 →L[ℝ] ℝ :=
  sg ε • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp hor

theorem hc_apply (i : Fin 2) (ε : Bool) (x : Sp 3) : hc i ε x = sg ε * hor x i := rfl

theorem hc_lev (i : Fin 2) (ε : Bool) (z : ℝ) (x : Sp 3) : hc i ε (lev z x) = hc i ε x := by
  rw [hc_apply, hc_apply, hor_lev]

/-! ### A box seen from an interior point -/

variable {o ρ p : Sp 3} {m Λ Δ : ℝ}

/-- The affine functions that define the faces of a box, equal to zero at `p`. -/
noncomputable def offFam (o ρ p : Sp 3) (i : Fin 3 × Bool) (x : Sp 3) : ℝ :=
  sg i.2 * (x i.1 - p i.1) / (ρ i.1 - sg i.2 * (p i.1 - o i.1))

/-- The functions of a box, seen from a rational point, have rational coefficients. -/
theorem offFam_rat {Q : ℝ} (hQ : 1 ≤ Q) {k : ℕ} (ho : ∀ l, Wt Q k (o l))
    (hρ' : ∀ l, Wt Q k (ρ l)) (hp' : ∀ l, Wt Q k (p l)) (i : Fin 3 × Bool) :
    ∃ c : Fin 4 → ℝ, (∀ l, Wt Q (4 * k + 2) (c l)) ∧
      ∀ x : Sp 3, offFam o ρ p i x = affFn c x := by
  have wd := (hρ' i.1).sub ((Wt.sg hQ i.2).mul ((hp' i.1).sub (ho i.1)))
  obtain ⟨c, hc, e⟩ := exists_affFn_coord hQ (k := 4 * k + 2) i.1
    (α := sg i.2 / (ρ i.1 - sg i.2 * (p i.1 - o i.1)))
    (β := -(sg i.2 * p i.1 / (ρ i.1 - sg i.2 * (p i.1 - o i.1))))
    (((Wt.sg hQ i.2).div wd).mono hQ (by omega))
    ((((Wt.sg hQ i.2).mul (hp' i.1)).div wd).neg.mono hQ (by omega))
  refine ⟨c, hc, fun x => ?_⟩
  rw [← e]
  unfold offFam
  ring

theorem margin_pos (hp : ∀ k, |p k - o k| + m ≤ ρ k) (i : Fin 3 × Bool) :
    m ≤ ρ i.1 - sg i.2 * (p i.1 - o i.1) := by
  have h := abs_le.1 (le_refl |p i.1 - o i.1|)
  have h' := hp i.1
  rcases sg_cases i.2 with e | e <;> rw [e] <;> linarith

theorem face_off (hm : 0 < m) (hp : ∀ k, |p k - o k| + m ≤ ρ k) (i : Fin 3 × Bool) :
    faceOf (box o ρ Finset.univ) (offFam o ρ p) i = side o ρ i.1 i.2 := by
  ext x
  refine and_congr_right fun _ => ?_
  unfold offFam
  rw [div_eq_one_iff_eq (hm.trans_le (margin_pos hp i)).ne']
  rcases sg_cases i.2 with h | h <;> rw [h] <;> constructor <;> intro h <;> linarith

/-- **A box, seen from an interior point.** -/
theorem coneBody_off (hm : 0 < m) (hp : ∀ k, |p k - o k| + m ≤ ρ k) (hΛ : 1 / m ≤ Λ)
    (hΔ : ∀ k, 2 * ρ k ≤ Δ) :
    ConeBody (box o ρ Finset.univ) p (offFam o ρ p) Λ Δ := by
  have w := margin_pos hp
  have w0 := fun i => hm.trans_le (w i)
  have hρ : ∀ k, 0 < ρ k := fun k => by linarith [hp k, abs_nonneg (p k - o k)]
  have le1 : ∀ i, ∀ x ∈ box o ρ Finset.univ, offFam o ρ p i x ≤ 1 := by
    rintro ⟨k, ε⟩ x hx
    have h := abs_le.1 (hx.1 k (Finset.mem_univ k))
    change sg ε * (x k - p k) / (ρ k - sg ε * (p k - o k)) ≤ 1
    rw [div_le_one (w0 (k, ε))]
    rcases sg_cases ε with e | e <;> rw [e] <;> linarith
  refine ⟨isCompact_box _ _ _, convex_box _ _ _, ⟨fun k _ => by linarith [hp k], fun k hk =>
    absurd (Finset.mem_univ k) hk⟩, fun x hx => ?_, fun i => ?_, le1, ?_, ?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by linarith [hρ 0, hΔ 0])]
    intro k
    have h1 := abs_le.1 (hx.1 k (Finset.mem_univ k))
    have h2 := abs_le.1 (by linarith [hp k] : |p k - o k| ≤ ρ k)
    change |x k - p k| ≤ Δ
    have := hΔ k
    rw [abs_le]; constructor <;> linarith
  · unfold offFam; rw [sub_self, mul_zero, zero_div]
  · rintro ⟨k, ε⟩ x _ y _ α β _ _ hαβ
    obtain rfl : β = 1 - α := by linarith
    change sg ε * (α * x k + (1 - α) * y k - p k) / _ =
      α * (sg ε * (x k - p k) / _) + (1 - α) * (sg ε * (y k - p k) / _)
    ring
  · rintro ⟨k, ε⟩ x _ y _
    change |sg ε * (x k - p k) / (ρ k - sg ε * (p k - o k)) -
      sg ε * (y k - p k) / (ρ k - sg ε * (p k - o k))| ≤ _
    have hw := w0 (k, ε)
    have hw' := w (k, ε)
    dsimp only at hw hw'
    set W := ρ k - sg ε * (p k - o k)
    have e : sg ε * (x k - p k) / W - sg ε * (y k - p k) / W = sg ε * (1 / W * (x k - y k)) := by
      ring
    have h1 : |sg ε| = 1 := by rcases sg_cases ε with e | e <;> rw [e] <;> norm_num
    rw [e, abs_mul, h1, one_mul, abs_mul, abs_of_pos (one_div_pos.2 hw)]
    exact mul_le_mul ((one_div_le_one_div_of_le hm hw').trans hΛ) (norm_le_pi_norm (x - y) k)
      (abs_nonneg _) ((one_div_pos.2 hm).le.trans hΛ)
  · intro x hx hxp
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hxp
    obtain ⟨i, -, hi⟩ := (Finset.univ : Finset (Fin 3 × Bool)).exists_max_image
      (fun i => offFam o ρ p i x) Finset.univ_nonempty
    set t := offFam o ρ p i x with ht
    have hi : ∀ l ε, sg ε * (x l - p l) ≤ t * (ρ l - sg ε * (p l - o l)) := fun l ε => by
      have : sg ε * (x l - p l) / (ρ l - sg ε * (p l - o l)) ≤ t := hi (l, ε) (Finset.mem_univ _)
      rwa [div_le_iff₀ (w0 (l, ε))] at this
    have t0 : 0 < t := by
      obtain ⟨ε, hε⟩ : ∃ ε, 0 < sg ε * (x k - p k) := by
        rcases lt_or_gt_of_ne hk with h | h
        · exact ⟨false, by simp only [sg, Bool.false_eq_true, if_false]; linarith⟩
        · exact ⟨true, by simp only [sg, if_true]; linarith⟩
      exact pos_of_mul_pos_left (hε.trans_le (hi k ε)) (w0 (k, ε)).le
    have hy : ∀ l, (p + t⁻¹ • (x - p)) l = p l + t⁻¹ * (x l - p l) := fun l => rfl
    have hy' : ∀ l ε, sg ε * (t⁻¹ * (x l - p l)) ≤ ρ l - sg ε * (p l - o l) := fun l ε => by
      have := (inv_mul_le_iff₀ t0).2 (hi l ε)
      calc _ = t⁻¹ * (sg ε * (x l - p l)) := by ring
        _ ≤ _ := this
    refine ⟨t, t0, le1 i x hx, p + t⁻¹ • (x - p), ⟨fun l _ => ?_, fun l hl =>
      absurd (Finset.mem_univ l) hl⟩, ⟨i, ?_⟩, ?_⟩
    · have h1 := hy' l true
      have h2 := hy' l false
      simp only [sg, if_true, one_mul, Bool.false_eq_true, if_false] at h1 h2
      rw [hy, abs_le]; constructor <;> linarith
    · change sg i.2 * ((p + t⁻¹ • (x - p)) i.1 - p i.1) / (ρ i.1 - sg i.2 * (p i.1 - o i.1)) = 1
      rw [hy, add_sub_cancel_left]
      have e : sg i.2 * (x i.1 - p i.1) / (ρ i.1 - sg i.2 * (p i.1 - o i.1)) = t := rfl
      calc _ = t⁻¹ * (sg i.2 * (x i.1 - p i.1) / (ρ i.1 - sg i.2 * (p i.1 - o i.1))) := by ring
        _ = 1 := by rw [e, inv_mul_cancel₀ t0.ne']
    · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ t0.ne', one_smul, add_sub_cancel]

/-- What is needed on the lateral faces of the box. -/
structure LatMap (o ρ : Sp 3) (D : ℝ) (g : Sp 3 → Sp 3) : Prop where
  one_le : 1 ≤ D
  height : ∀ k ε, k ≠ 2 → ∀ x ∈ side o ρ k ε, g x 2 = x 2
  dist : ∀ k ε, k ≠ 2 → IsDist D g (side o ρ k ε) (side o ρ k ε)
  sides : ∀ k ε, k ≠ 2 → ∀ x ∈ side o ρ k ε, ∀ l ε',
    g x l = o l + sg ε' * ρ l ↔ x l = o l + sg ε' * ρ l
  inj : ∀ k ε k' ε', k ≠ 2 → k' ≠ 2 → ∀ x ∈ side o ρ k ε, ∀ y ∈ side o ρ k' ε', g x = g y → x = y
  bottom : ∀ k ε, k ≠ 2 → ∀ x ∈ side o ρ k ε, x 2 = o 2 + sg false * ρ 2 → g x = x

section

variable {D M : ℝ} {g : Sp 3 → Sp 3} (h : LatMap o ρ D g) (hρ : ∀ k, 0 < ρ k)
  (hΛ : ∀ k, 1 / ρ k ≤ Λ) (hΔ : ∀ k, 2 * ρ k ≤ Δ) (hM : Λ * Δ ≤ M) (hM1 : 1 ≤ M)
include h hρ hΛ hΔ hM hM1

/-- The extension to the upper face, by a cone. -/
theorem LatMap.top : ∃ G : Sp 3 → Sp 3,
    IsDist (6 * M * D) G (side o ρ 2 true) (side o ρ 2 true) ∧
    (∀ k ε, k ≠ 2 → ∀ x ∈ side o ρ 2 true, x k = o k + sg ε * ρ k → G x = g x) ∧
    ∀ (Q : ℝ) (kd kg : ℕ) (n : ℝ), 1 ≤ Q → (∀ l, Wt Q kd (o l)) → (∀ l, Wt Q kd (ρ l)) → 1 ≤ n →
      (∀ k ε, k ≠ 2 → IsRatPW Q kg n g (side o ρ k ε)) →
      IsRatPW Q (5 * kg + 11 * kd + 12) (4 * n) G (side o ρ 2 true) := by
  have hD := h.one_le
  have hΛ0 : 0 ≤ Λ := (one_div_pos.2 (hρ 0)).le.trans (hΛ 0)
  have hΔ0 : 0 ≤ Δ := by linarith [hρ 0, hΔ 0]
  set p := Function.update o 2 (o 2 + sg true * ρ 2) with hp
  have hpl : ∀ l ≠ 2, p l = o l := fun l hl => Function.update_of_ne hl _ _
  have B := coneBody_box (p := p) (I := Finset.univ.erase 2) hρ hΛ
    (fun k => by linarith [hΔ k, hρ k] : ∀ k, ρ k ≤ Δ)
  have F : ∀ i : {l // l ∈ Finset.univ.erase 2} × Bool,
      faceOf (box p ρ (Finset.univ.erase 2)) (boxFam p ρ (Finset.univ.erase 2)) i =
        {x ∈ side o ρ 2 true | x i.1 = o i.1 + sg i.2 * ρ i.1} := fun i => by
    rw [face_box hρ, ← side_eq hρ, hpl _ (Finset.ne_of_mem_erase i.1.2)]
  have shell : ∀ {x}, x ∈ shellOf (box p ρ (Finset.univ.erase 2))
      (boxFam p ρ (Finset.univ.erase 2)) ↔
        x ∈ side o ρ 2 true ∧ ∃ l ≠ 2, ∃ ε', x l = o l + sg ε' * ρ l := by
    intro x
    constructor
    · rintro ⟨hx, i, hi⟩
      obtain ⟨h1, h2⟩ := (F i).subset ⟨hx, hi⟩
      exact ⟨h1, i.1, Finset.ne_of_mem_erase i.1.2, i.2, h2⟩
    · rintro ⟨hx, l, hl, ε', e⟩
      exact face_sub_shell (⟨l, Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩⟩, ε')
        ((F _).symm.subset ⟨hx, e⟩)
  have hg : ∀ i, IsDist D g
      (faceOf (box p ρ (Finset.univ.erase 2)) (boxFam p ρ (Finset.univ.erase 2)) i)
      (faceOf (box p ρ (Finset.univ.erase 2)) (boxFam p ρ (Finset.univ.erase 2)) i) := by
    rintro ⟨⟨l, hl⟩, ε'⟩
    have l2 := Finset.ne_of_mem_erase hl
    rw [F]
    change IsDist D g {x ∈ side o ρ 2 true | x l = o l + sg ε' * ρ l}
      {x ∈ side o ρ 2 true | x l = o l + sg ε' * ρ l}
    have e : {x ∈ side o ρ 2 true | x l = o l + sg ε' * ρ l} =
        side o ρ l ε' ∩ {x | x 2 = o 2 + sg true * ρ 2} := by
      ext x
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
    rw [e]
    refine (h.dist l ε' l2).restrict_closed (isClosed_level 2 _) (convex_level 2 _) ?_
    ext y
    constructor
    · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
      exact ⟨(h.dist l ε' l2).mapsTo hx, (h.height l ε' l2 x hx).trans h2⟩
    · rintro ⟨hy, h2⟩
      obtain ⟨x, hx, rfl⟩ := (h.dist l ε' l2).image.symm.subset hy
      exact ⟨x, ⟨hx, (h.height l ε' l2 x hx).symm.trans h2⟩, rfl⟩
  have ne : (shellOf (box p ρ (Finset.univ.erase 2))
      (boxFam p ρ (Finset.univ.erase 2))).Nonempty := by
    have hq : Function.update p 0 (p 0 + ρ 0) ∈ box p ρ (Finset.univ.erase 2) := by
      refine ⟨fun l _ => ?_, fun l hl => ?_⟩
      · by_cases l2 : l = 0
        · subst l2; rw [Function.update_self, add_sub_cancel_left, abs_of_pos (hρ 0)]
        · rw [Function.update_of_ne l2, sub_self, abs_zero]; exact (hρ l).le
      · refine Function.update_of_ne (fun l2 => hl ?_) _ _
        exact Finset.mem_erase.2 ⟨by rw [l2]; decide, Finset.mem_univ l⟩
    have hq' : Function.update p 0 (p 0 + ρ 0) ≠ p := fun e => by
      have := congrFun e 0
      rw [Function.update_self] at this
      linarith [hρ 0]
    obtain ⟨t, -, -, y, hy, hi, -⟩ := B.exit _ hq hq'
    exact ⟨y, hy, hi⟩
  refine ⟨coneExt (shellOf (box p ρ (Finset.univ.erase 2)) (boxFam p ρ (Finset.univ.erase 2))) p p
    g, ?_, fun k ε hk x hx hx' => B.ext_shell (q := p) g (shell.2 ⟨hx, k, hk, ε, hx'⟩), ?_⟩
  · rw [side_eq hρ]
    refine cone_ext B B hΛ0 hΔ0 hD hg (fun x hx y hy e => ?_) ne ?_ ?_
    · obtain ⟨h1, l, hl, ε, h2⟩ := shell.1 hx
      obtain ⟨h3, l', hl', ε', h4⟩ := shell.1 hy
      exact h.inj l ε l' ε' hl hl' x ⟨h1.1, h2⟩ y ⟨h3.1, h4⟩ e
    · nlinarith [mul_nonneg hΛ0 hΔ0]
    · have h1 : (Fintype.card ({l // l ∈ Finset.univ.erase (2 : Fin 3)} × Bool) : ℝ) = 4 := by
        rw [Fintype.card_prod, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ 2)]
        norm_num
      have h2 : (Fintype.card ({l // l ∈ Finset.univ.erase (2 : Fin 3)} × Bool) : ℝ) * D ≤
          6 * M * D := by rw [h1]; nlinarith
      convert h2
  · intro Q kd kg n hQ wo wρ hn hrat
    have wp : ∀ l, Wt Q (2 * kd + 1) (p l) := by
      intro l
      by_cases e : l = 2
      · subst e
        rw [hp, Function.update_self]
        exact ((wo 2).add ((Wt.sg hQ true).mul (wρ 2))).mono hQ (by omega)
      · rw [hpl l e]; exact (wo l).mono hQ (by omega)
    have hf := fun i => boxFam_rat (I := Finset.univ.erase 2) hQ wp wρ i
    have hgr : ∀ i, IsRatPW Q kg n g
        (faceOf (box p ρ (Finset.univ.erase 2)) (boxFam p ρ (Finset.univ.erase 2)) i) := by
      rintro ⟨⟨l, hl⟩, ε'⟩
      rw [F]
      exact (hrat l ε' (Finset.ne_of_mem_erase hl)).mono hQ le_rfl le_rfl
        fun x hx => ⟨hx.1.1, hx.2⟩
    have r := B.ratPW ne (fun y hy t t0 t1 => B.ext_apply (q := p) g hy t0 t1) hQ
      (fun i => (hf i).imp fun c hc => ⟨hc.1, fun x _ => hc.2 x⟩) wp wp hgr
    have c4 : (Fintype.card ({l // l ∈ Finset.univ.erase (2 : Fin 3)} × Bool) : ℝ) = 4 := by
      rw [Fintype.card_prod, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ 2)]
      norm_num
    have h2 : (Fintype.card ({l // l ∈ Finset.univ.erase (2 : Fin 3)} × Bool) : ℝ) * n ≤
        4 * n := by rw [c4]
    rw [side_eq hρ]
    refine r.mono hQ (by omega) ?_ subset_rfl
    convert h2

/-- **The extension to the box, by a cone with vertex `p`.** -/
theorem LatMap.fill (hm : 0 < m) (hp : ∀ k, |p k - o k| + m ≤ ρ k) (hΛm : 1 / m ≤ Λ) :
    ∃ E : Sp 3 → Sp 3,
      IsDist (36 * M ^ 2 * D) E (box o ρ Finset.univ) (box o ρ Finset.univ) ∧
      (∀ x ∈ box o ρ Finset.univ, E x 2 = x 2) ∧
      (∀ k ε, k ≠ 2 → ∀ x ∈ side o ρ k ε, E x = g x) ∧ (∀ x ∈ side o ρ 2 false, E x = x) ∧
      E p = p ∧ (∀ k ε, ∀ y ∈ side o ρ k ε, E y ∈ side o ρ k ε ∧
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 → E (p + t • (y - p)) = p + t • (E y - p)) ∧
      ∀ (Q : ℝ) (kd kg : ℕ) (n : ℝ), 1 ≤ Q → (∀ l, Wt Q kd (o l)) → (∀ l, Wt Q kd (ρ l)) →
        (∀ l, Wt Q kd (p l)) → 1 ≤ n → (∀ k ε, k ≠ 2 → IsRatPW Q kg n g (side o ρ k ε)) →
        IsRatPW Q (25 * kg + 65 * kd + 70) (24 * n) E (box o ρ Finset.univ) := by
  classical
  obtain ⟨G, G1, G2, G3⟩ := h.top hρ hΛ hΔ hM hM1
  have hD := h.one_le
  have hΛ0 : 0 ≤ Λ := (one_div_pos.2 (hρ 0)).le.trans (hΛ 0)
  have hΔ0 : 0 ≤ Δ := by linarith [hρ 0, hΔ 0]
  have hD' : D ≤ 6 * M * D := by nlinarith
  have tb : o 2 + sg true * ρ 2 ≠ o 2 + sg false * ρ 2 := by
    simp only [sg, if_true, Bool.false_eq_true, if_false]
    intro e; linarith [hρ 2]
  let g' : Sp 3 → Sp 3 := fun x =>
    if x ∈ side o ρ 2 false then x else if x ∈ side o ρ 2 true then G x else g x
  have e0 : ∀ x ∈ side o ρ 2 false, g' x = x := fun x hx => if_pos hx
  have e1 : ∀ x ∈ side o ρ 2 true, g' x = G x := fun x hx => by
    change (if _ then _ else if _ then _ else _) = _
    rw [if_neg fun k => tb (hx.2.symm.trans k.2), if_pos hx]
  have eL : ∀ k ε, k ≠ 2 → ∀ x ∈ side o ρ k ε, g' x = g x := by
    intro k ε hk x hx
    change (if _ then _ else if _ then _ else _) = _
    split_ifs with h1 h2
    · exact (h.bottom k ε hk x hx h1.2).symm
    · exact G2 k ε hk x h2 hx.2
    · rfl
  have B := coneBody_off hm hp hΛm hΔ
  have F := face_off hm hp
  have hg : ∀ i, IsDist (6 * M * D) g' (faceOf (box o ρ Finset.univ) (offFam o ρ p) i)
      (faceOf (box o ρ Finset.univ) (offFam o ρ p) i) := by
    rintro ⟨k, ε⟩
    rw [F]
    change IsDist _ g' (side o ρ k ε) (side o ρ k ε)
    by_cases k2 : k = 2
    · subst k2
      cases ε
      · have cells : IsCells 1 (side o ρ 2 false) := ⟨Unit, inferInstance, fun _ => _, by simp,
          iUnion_const _, fun _ => ⟨(isCompact_box _ _ _).inter_right (isClosed_level 2 _),
            (convex_box _ _ _).inter (convex_level 2 _)⟩⟩
        exact ((cells.id le_rfl).congr fun x hx => (e0 x hx).symm).mono (hD.trans hD')
      · exact G1.congr fun x hx => (e1 x hx).symm
    · exact ((h.dist k ε k2).congr fun x hx => (eL k ε k2 x hx).symm).mono hD'
  have shell : ∀ {x}, x ∈ shellOf (box o ρ Finset.univ) (offFam o ρ p) ↔
      ∃ k ε, x ∈ side o ρ k ε := by
    intro x
    constructor
    · rintro ⟨hx, i, hi⟩; exact ⟨i.1, i.2, (F i).subset ⟨hx, hi⟩⟩
    · rintro ⟨k, ε, hx⟩; exact face_sub_shell (k, ε) ((F (k, ε)).symm.subset hx)
  have height : ∀ x ∈ shellOf (box o ρ Finset.univ) (offFam o ρ p), g' x 2 = x 2 := by
    intro x hx
    obtain ⟨k, ε, hx⟩ := shell.1 hx
    by_cases k2 : k = 2
    · subst k2
      cases ε
      · rw [e0 x hx]
      · rw [e1 x hx, (G1.mapsTo hx).2, hx.2]
    · rw [eL k ε k2 x hx]; exact h.height k ε k2 x hx
  have inj : InjOn g' (shellOf (box o ρ Finset.univ) (offFam o ρ p)) := by
    intro x hx y hy e
    have h2 : x 2 = y 2 := by rw [← height x hx, e, height y hy]
    have base : ∀ {x y}, x 2 = y 2 → y ∈ shellOf (box o ρ Finset.univ) (offFam o ρ p) →
        g' x = g' y → ∀ ε, x ∈ side o ρ 2 ε → x = y := by
      intro x y h2 hy e ε h1
      have h3 : y ∈ side o ρ 2 ε := ⟨hy.1, h2 ▸ h1.2⟩
      cases ε
      · rwa [e0 x h1, e0 y h3] at e
      · rw [e1 x h1, e1 y h3] at e; exact G1.inj h1 h3 e
    obtain ⟨k, ε, h1⟩ := shell.1 hx
    obtain ⟨k', ε', h3⟩ := shell.1 hy
    by_cases k2 : k = 2
    · subst k2; exact base h2 hy e ε h1
    by_cases k2' : k' = 2
    · subst k2'; exact (base h2.symm hx e.symm ε' h3).symm
    rw [eL k ε k2 x h1, eL k' ε' k2' y h3] at e
    exact h.inj k ε k' ε' k2 k2' x h1 y h3 e
  have ne : (shellOf (box o ρ Finset.univ) (offFam o ρ p)).Nonempty := by
    refine ⟨Function.update o 2 (o 2 + sg true * ρ 2), shell.2 ⟨2, true, ?_⟩⟩
    have B' := coneBody_box (p := Function.update o 2 (o 2 + sg true * ρ 2))
      (I := Finset.univ.erase 2) hρ hΛ (fun k => by linarith [hΔ k, hρ k] : ∀ k, ρ k ≤ Δ)
    rw [side_eq hρ]; exact B'.mem
  have ap := fun (y) (hy : y ∈ shellOf (box o ρ Finset.univ) (offFam o ρ p)) =>
    B.ext_shell (q := p) g' hy
  refine ⟨coneExt (shellOf (box o ρ Finset.univ) (offFam o ρ p)) p p g',
    cone_ext B B hΛ0 hΔ0 (hD.trans hD') hg inj ne ?_ ?_, fun x hx =>
    B.ext_height ne (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) rfl height hx,
    fun k ε hk x hx => (ap x (shell.2 ⟨k, ε, hx⟩)).trans (eL k ε hk x hx),
    fun x hx => (ap x (shell.2 ⟨2, false, hx⟩)).trans (e0 x hx), ?_, fun k ε y hy =>
    ⟨?_, fun t t0 t1 => ?_⟩, ?_⟩
  · have e : 36 * M ^ 2 * D = 6 * M * (6 * M * D) := by ring
    rw [e]
    nlinarith [mul_nonneg hΛ0 hΔ0, hD.trans hD']
  · have h1 : (Fintype.card (Fin 3 × Bool) : ℝ) = 6 := by
      rw [Fintype.card_prod]; norm_num
    have e : 36 * M ^ 2 * D = 6 * M * (6 * M * D) := by ring
    rw [h1, e]
    nlinarith [hD.trans hD']
  · obtain ⟨y, hy⟩ := ne
    have := B.ext_apply (q := p) g' hy le_rfl zero_le_one
    rwa [zero_smul, zero_smul, add_zero] at this
  · rw [ap y (shell.2 ⟨k, ε, hy⟩)]
    exact (F (k, ε)).subset ((hg (k, ε)).mapsTo ((F (k, ε)).symm.subset hy))
  · rw [ap y (shell.2 ⟨k, ε, hy⟩)]
    exact B.ext_apply g' (shell.2 ⟨k, ε, hy⟩) t0 t1
  · intro Q kd kg n hQ wo wρ wp hn hrat
    have hf := fun i => offFam_rat hQ wo wρ wp i
    have hgr : ∀ i, IsRatPW Q (5 * kg + 11 * kd + 12) (4 * n) g'
        (faceOf (box o ρ Finset.univ) (offFam o ρ p) i) := by
      rintro ⟨k, ε⟩
      rw [F]
      change IsRatPW _ _ _ g' (side o ρ k ε)
      by_cases k2 : k = 2
      · subst k2
        cases ε
        · exact ((isRatPW_id hQ _).congr fun x hx => e0 x hx).mono hQ (by omega) (by linarith)
            subset_rfl
        · exact (G3 Q kd kg n hQ wo wρ hn hrat).congr fun x hx => e1 x hx
      · exact ((hrat k ε k2).congr fun x hx => eL k ε k2 x hx).mono hQ (by omega) (by linarith)
          subset_rfl
    have r := B.ratPW ne (fun y hy t t0 t1 => B.ext_apply (q := p) g' hy t0 t1) hQ
      (fun i => (hf i).imp fun c hc => ⟨hc.1, fun x _ => hc.2 x⟩) wp wp hgr
    have h2 : (Fintype.card (Fin 3 × Bool) : ℝ) * (4 * n) ≤ 24 * n := by
      rw [Fintype.card_prod]; norm_num; linarith
    refine r.mono hQ (by omega) ?_ subset_rfl
    convert h2

end

end DetCofPos.Alexander
