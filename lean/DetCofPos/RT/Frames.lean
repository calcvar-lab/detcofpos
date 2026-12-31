import DetCofPos.Common.Sobolev
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Families of injective linear maps, and a torus immersed in `ℝ³`

Smooth `ℤ²`-periodic maps `ℝ² → Hom (ℝ², ℝ³)` with injective values, and homotopies between them.
`FHtpy φ ψ G` says that `G` is such a homotopy, constant for `t ≤ 0` and for `t ≥ 1`.

* `qmap q d`: the map `v ↦ d₀ v₀ N₁ (q) + d₁ v₁ N₂ (q)`, where `N₁ (q)` and `N₂ (q)` are two columns
  of the matrix of the rotation of the quaternion `q`, without normalization. It is injective if
  `q ≠ 0` and `d₀, d₁ > 0`.
* `fHtpy_qmap`: two such maps are homotopic if the segments `[q (y), q' (y)]` avoid `0`.
* `tor`: the torus of revolution, run through twice in each direction. Its derivative is a `qmap`,
  because the double cover of the rotations by the unit quaternions can be lifted after doubling.
  This replaces the condition on the frames in the lemma of immersion of [RT].
-/

open Set Function Filter Topology
open scoped ContDiff

namespace DetCofPos

/-- The vector of `ℝ²` with integer coordinates `v`. -/
def iv (v : Fin 2 → ℤ) : Sp 2 := fun i => (v i : ℝ)

/-- `G` is a smooth `ℤ²`-periodic homotopy of injective maps from `φ` to `ψ`. -/
structure FHtpy (φ ψ : Sp 2 → Mat 3 2) (G : ℝ → Sp 2 → Mat 3 2) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry G)
  inj : ∀ t y, Injective (G t y)
  per : ∀ t v y, G t (y + iv v) = G t y
  zero : ∀ t ≤ 0, G t = φ
  one : ∀ t, 1 ≤ t → G t = ψ

namespace FHtpy

variable {φ ψ χ : Sp 2 → Mat 3 2} {G G' : ℝ → Sp 2 → Mat 3 2}

theorem smooth_right (h : FHtpy φ ψ G) : ContDiff ℝ ∞ ψ := by
  have h1 : ContDiff ℝ ∞ fun y : Sp 2 => uncurry G (1, y) :=
    h.smooth.comp (contDiff_const.prodMk contDiff_id)
  have h2 : (fun y : Sp 2 => uncurry G (1, y)) = ψ := h.one 1 le_rfl
  rwa [h2] at h1

theorem smooth_left (h : FHtpy φ ψ G) : ContDiff ℝ ∞ φ := by
  have h1 : ContDiff ℝ ∞ fun y : Sp 2 => uncurry G (0, y) :=
    h.smooth.comp (contDiff_const.prodMk contDiff_id)
  have h2 : (fun y : Sp 2 => uncurry G (0, y)) = φ := h.zero 0 le_rfl
  rwa [h2] at h1

theorem symm (h : FHtpy φ ψ G) : FHtpy ψ φ fun t => G (1 - t) where
  smooth := h.smooth.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  inj t := h.inj _
  per t := h.per _
  zero t ht := h.one _ (by linarith)
  one t ht := h.zero _ (by linarith)

theorem trans (h : FHtpy φ ψ G) (h' : FHtpy ψ χ G') :
    FHtpy φ χ fun t y => G (2 * t) y + G' (2 * t - 1) y - ψ y := by
  have key : ∀ t, (t ≤ 1 / 2 → (fun y => G (2 * t) y + G' (2 * t - 1) y - ψ y) = G (2 * t)) ∧
      (1 / 2 ≤ t → (fun y => G (2 * t) y + G' (2 * t - 1) y - ψ y) = G' (2 * t - 1)) := by
    refine fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · funext y
      rw [h'.zero _ (by linarith)]; simp
    · funext y
      rw [h.one _ (by linarith)]; abel
  refine ⟨?_, fun t y => ?_, fun t v y => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine ((h.smooth.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).add
      (h'.smooth.comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk
        contDiff_snd))).sub (h.smooth_right.comp contDiff_snd)
  · rcases le_total t (1 / 2) with ht | ht
    · have e := congrFun ((key t).1 ht) y
      beta_reduce at e
      rw [e]; exact h.inj _ _
    · have e := congrFun ((key t).2 ht) y
      beta_reduce at e
      rw [e]; exact h'.inj _ _
  · have e1 : ψ (y + iv v) = ψ y := by rw [← h.one 1 le_rfl]; exact h.per _ _ _
    simp only [h.per, h'.per, e1]
  · rw [(key t).1 (by linarith)]; exact h.zero _ (by linarith)
  · rw [(key t).2 (by linarith)]; exact h'.one _ (by linarith)

end FHtpy

/-- If `φ + s χ` is injective for `0 ≤ s ≤ 1`, then `φ + χ` is homotopic to `φ`. -/
theorem fHtpy_add {φ χ : Sp 2 → Mat 3 2} (hφ : ContDiff ℝ ∞ φ) (hχ : ContDiff ℝ ∞ χ)
    (p1 : ∀ v y, φ (y + iv v) = φ y) (p2 : ∀ v y, χ (y + iv v) = χ y)
    (hinj : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1, Injective (φ y + s • χ y)) :
    FHtpy (fun y => φ y + χ y) φ fun t y => φ y + (1 - Real.smoothTransition t) • χ y where
  smooth := (hφ.comp contDiff_snd).add
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).smul
      (hχ.comp contDiff_snd))
  inj t y := hinj y _ ⟨by linarith [Real.smoothTransition.le_one t],
    by linarith [Real.smoothTransition.nonneg t]⟩
  per t v y := by simp only [p1, p2]
  zero t ht := by funext y; simp [Real.smoothTransition.zero_of_nonpos ht]
  one t ht := by funext y; simp [Real.smoothTransition.one_of_one_le ht]

/-! ## Rotations given by quaternions -/

/-- Third column of the matrix of the quaternion `q = q₀ + q₁ i + q₂ j + q₃ k`. -/
def N1 (q : Fin 4 → ℝ) : Tgt 3 :=
  ![2 * (q 1 * q 3 + q 0 * q 2), 2 * (q 2 * q 3 - q 0 * q 1),
    q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2]

/-- Second column of the matrix of the quaternion `q`. -/
def N2 (q : Fin 4 → ℝ) : Tgt 3 :=
  ![2 * (q 1 * q 2 - q 0 * q 3), q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2,
    2 * (q 2 * q 3 + q 0 * q 1)]

/-- The linear map `v ↦ v₀ a + v₁ b`. -/
noncomputable def two (a b : Tgt 3) : Mat 3 2 :=
  (ContinuousLinearMap.proj 0 : Sp 2 →L[ℝ] ℝ).smulRight a +
    (ContinuousLinearMap.proj 1 : Sp 2 →L[ℝ] ℝ).smulRight b

@[simp] theorem two_apply (a b : Tgt 3) (v : Sp 2) : two a b v = v 0 • a + v 1 • b := rfl

theorem two_ext (φ : Mat 3 2) : φ = two (φ (Pi.single 0 1)) (φ (Pi.single 1 1)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    funext i; fin_cases i <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul, two_apply]

theorem contDiff_two {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : X → Tgt 3}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ fun x => two (a x) (b x) :=
  (contDiff_const.smulRight ha).add (contDiff_const.smulRight hb)

/-- `v ↦ d₀ v₀ N₁ (q) + d₁ v₁ N₂ (q)`. -/
noncomputable def qmap (q : Fin 4 → ℝ) (d : Sp 2) : Mat 3 2 := two (d 0 • N1 q) (d 1 • N2 q)

theorem qmap_injective {q : Fin 4 → ℝ} {d : Sp 2} (hq : q ≠ 0) (h0 : 0 < d 0) (h1 : 0 < d 1) :
    Injective (qmap q d) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hn : 0 < q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
    by_contra hcon
    refine hq (funext fun i => ?_)
    have h : ∀ i, 0 ≤ q i ^ 2 := fun i => sq_nonneg _
    have : q i ^ 2 = 0 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [h 0, h 1, h 2, h 3]
    simpa using this
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp only [qmap, Fin.isValue, N1, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, N2,
    two_apply, Pi.add_apply, Matrix.cons_val_zero, Pi.zero_apply] at e0
  simp only [qmap, Fin.isValue, N1, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, N2,
    two_apply, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at e1
  simp only [qmap, Fin.isValue, N1, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, N2,
    two_apply, Pi.add_apply, Matrix.cons_val, Pi.zero_apply] at e2
  set a := v 0 * d 0 with ha
  set b := v 1 * d 1 with hb
  have key : (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 * (a ^ 2 + b ^ 2) = 0 := by
    have f0 : a * (2 * (q 1 * q 3 + q 0 * q 2)) + b * (2 * (q 1 * q 2 - q 0 * q 3)) = 0 := by
      rw [ha, hb]; linarith
    have f1 : a * (2 * (q 2 * q 3 - q 0 * q 1))
        + b * (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2) = 0 := by rw [ha, hb]; linarith
    have f2 : a * (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2)
        + b * (2 * (q 2 * q 3 + q 0 * q 1)) = 0 := by rw [ha, hb]; linarith
    have f : (a * (2 * (q 1 * q 3 + q 0 * q 2)) + b * (2 * (q 1 * q 2 - q 0 * q 3))) ^ 2
        + (a * (2 * (q 2 * q 3 - q 0 * q 1))
          + b * (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2)) ^ 2
        + (a * (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2)
          + b * (2 * (q 2 * q 3 + q 0 * q 1))) ^ 2 = 0 := by rw [f0, f1, f2]; ring
    rw [← f]; ring
  have h2 : a ^ 2 + b ^ 2 = 0 := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h (by positivity)
    · exact h
  have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  funext i
  fin_cases i
  · exact (mul_eq_zero.1 ha0).resolve_right h0.ne'
  · exact (mul_eq_zero.1 hb0).resolve_right h1.ne'

theorem contDiff_qmap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : X → Fin 4 → ℝ}
    {d : X → Sp 2} (hq : ContDiff ℝ ∞ q) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ fun x => qmap (q x) (d x) := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun x => q x i := fun i => contDiff_pi.1 hq i
  have h2 : ∀ i, ContDiff ℝ ∞ fun x => d x i := fun i => contDiff_pi.1 hd i
  refine contDiff_two ((h2 0).smul ?_) ((h2 1).smul ?_)
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul (((h1 1).mul (h1 3)).add ((h1 0).mul (h1 2)))
    · exact contDiff_const.mul (((h1 2).mul (h1 3)).sub ((h1 0).mul (h1 1)))
    · exact ((((h1 0).pow 2).sub ((h1 1).pow 2)).sub ((h1 2).pow 2)).add ((h1 3).pow 2)
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_const.mul (((h1 1).mul (h1 2)).sub ((h1 0).mul (h1 3)))
    · exact ((((h1 0).pow 2).sub ((h1 1).pow 2)).add ((h1 2).pow 2)).sub ((h1 3).pow 2)
    · exact contDiff_const.mul (((h1 2).mul (h1 3)).add ((h1 0).mul (h1 1)))

/-- Two maps `qmap` are homotopic if the segments between the quaternions avoid `0`. -/
theorem fHtpy_qmap {q q' : Sp 2 → Fin 4 → ℝ} {d d' : Sp 2 → Sp 2} (hq : ContDiff ℝ ∞ q)
    (hq' : ContDiff ℝ ∞ q') (hd : ContDiff ℝ ∞ d) (hd' : ContDiff ℝ ∞ d')
    (pq : ∀ v y, q (y + iv v) = q y) (pq' : ∀ v y, q' (y + iv v) = q' y)
    (pd : ∀ v y, d (y + iv v) = d y) (pd' : ∀ v y, d' (y + iv v) = d' y)
    (h0 : ∀ y, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • q y + s • q' y ≠ 0)
    (hpos : ∀ y i, 0 < d y i) (hpos' : ∀ y i, 0 < d' y i) :
    ∃ G, FHtpy (fun y => qmap (q y) (d y)) (fun y => qmap (q' y) (d' y)) G := by
  have hs : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨fun t y => qmap ((1 - Real.smoothTransition t) • q y + Real.smoothTransition t • q' y)
    ((1 - Real.smoothTransition t) • d y + Real.smoothTransition t • d' y), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have hσ : ContDiff ℝ ∞ fun x : ℝ × Sp 2 => Real.smoothTransition x.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact contDiff_qmap
      (((contDiff_const.sub hσ).smul (hq.comp contDiff_snd)).add
        (hσ.smul (hq'.comp contDiff_snd)))
      (((contDiff_const.sub hσ).smul (hd.comp contDiff_snd)).add
        (hσ.smul (hd'.comp contDiff_snd)))
  · intro t y
    have hpp : ∀ i, 0 < ((1 - Real.smoothTransition t) • d y
        + Real.smoothTransition t • d' y) i := by
      intro i
      obtain ⟨a, b⟩ := hs t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le a with ha | ha
      · rw [← ha]; simpa using hpos y i
      · have := mul_pos ha (hpos' y i)
        have := mul_nonneg (sub_nonneg.2 b) (hpos y i).le
        linarith
    exact qmap_injective (h0 y _ (hs t)) (hpp 0) (hpp 1)
  · intro t v y; simp only [pq, pq', pd, pd']
  · intro t ht; funext y; simp [Real.smoothTransition.zero_of_nonpos ht]
  · intro t ht; funext y; simp [Real.smoothTransition.one_of_one_le ht]

end DetCofPos
