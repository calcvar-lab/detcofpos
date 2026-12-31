import DetCofPos.Sel.Cocycle
import DetCofPos.Annulus.Model
import DetCofPos.Spheres

/-!
# Cocycles on a topological sphere, and separation in a square

* `solvable_sphere`: local solutions on an injective continuous image of the sphere `S_ρ` give a
  global solution. The sphere is the union of two embedded squares.
* `eq_of_not_separated`: let `C` and `C'` be disjoint closed subsets of the closed square, and let
  `χ` be locally constant outside `C ∪ C'`. If two points are in a connected set outside `C` and in
  a connected set outside `C'`, then `χ` takes the same value at both. This is the unicoherence of
  the square.
-/

open Set Metric Filter Topology

namespace DetCofPos

variable {ι : Type*}

/-! ### The two halves of the sphere -/

/-- The point of the double pyramid over `(z.1, z.2) ∈ [0, 1]²`, on the side `ε`. -/
noncomputable def pyr (ε : ℝ) (z : ℝ × ℝ) : Sp 3 :=
  ![2 * z.1 - 1, 2 * z.2 - 1, ε * (1 - max |2 * z.1 - 1| |2 * z.2 - 1|)]

/-- The gauge of the double pyramid. -/
noncomputable def pyrG (x : Sp 3) : ℝ := max |x 0| |x 1| + |x 2|

/-- The half of the sphere `S_ρ`. -/
noncomputable def halfS (ρ ε : ℝ) (z : ℝ × ℝ) : Sp 3 := (ρ / eN (pyr ε z)) • pyr ε z

theorem pyrG_smul {c : ℝ} (hc : 0 ≤ c) (x : Sp 3) : pyrG (c • x) = c * pyrG x := by
  simp only [pyrG, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rw [← mul_max_of_nonneg _ _ hc]; ring

theorem max_le_one {z : ℝ × ℝ} (hz : z ∈ rect 0 1 0 1) :
    max |2 * z.1 - 1| |2 * z.2 - 1| ≤ 1 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  exact max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)

theorem pyrG_pyr {ε : ℝ} (hε : |ε| = 1) {z : ℝ × ℝ} (hz : z ∈ rect 0 1 0 1) :
    pyrG (pyr ε z) = 1 := by
  have h := max_le_one hz
  simp only [pyrG, pyr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_mul, hε,
    one_mul]
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - max |2 * z.1 - 1| |2 * z.2 - 1|)]
  exact add_sub_cancel _ _

theorem eN_pos_of_pyrG {x : Sp 3} (h : 0 < pyrG x) : 0 < eN x := by
  by_contra hcon
  have h0 : ∀ i, |x i| ≤ 0 := fun i => (abs_le_eN x i).trans (not_lt.1 hcon)
  have : pyrG x ≤ 0 := by
    rw [pyrG]; linarith [max_le (h0 0) (h0 1), h0 2]
  linarith

theorem continuous_pyr (ε : ℝ) : Continuous (pyr ε) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous fun z : ℝ × ℝ => 2 * z.1 - 1
    fun_prop
  · change Continuous fun z : ℝ × ℝ => 2 * z.2 - 1
    fun_prop
  · change Continuous fun z : ℝ × ℝ => ε * (1 - max |2 * z.1 - 1| |2 * z.2 - 1|)
    fun_prop

theorem continuousOn_halfS {ρ ε : ℝ} (hε : |ε| = 1) : ContinuousOn (halfS ρ ε) (rect 0 1 0 1) := by
  refine (continuousOn_const.div (continuous_eN.comp (continuous_pyr ε)).continuousOn fun z hz =>
    ?_).smul (continuous_pyr ε).continuousOn
  exact (eN_pos_of_pyrG (by rw [pyrG_pyr hε hz]; exact one_pos)).ne'

theorem eN_halfS {ρ ε : ℝ} (hρ : 0 < ρ) (hε : |ε| = 1) {z : ℝ × ℝ} (hz : z ∈ rect 0 1 0 1) :
    eN (halfS ρ ε z) = ρ := by
  have h := eN_pos_of_pyrG (x := pyr ε z) (by rw [pyrG_pyr hε hz]; exact one_pos)
  rw [halfS, eN_smul, abs_of_pos (by positivity), div_mul_cancel₀ _ h.ne']

/-- The point of the double pyramid on the ray of `halfS`. -/
theorem halfS_ray {ρ ε : ℝ} (hρ : 0 < ρ) (hε : |ε| = 1) {z : ℝ × ℝ} (hz : z ∈ rect 0 1 0 1) :
    (pyrG (halfS ρ ε z))⁻¹ • halfS ρ ε z = pyr ε z := by
  have h := eN_pos_of_pyrG (x := pyr ε z) (by rw [pyrG_pyr hε hz]; exact one_pos)
  have h1 : 0 < ρ / eN (pyr ε z) := by positivity
  rw [halfS, pyrG_smul h1.le, pyrG_pyr hε hz, mul_one, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]

theorem pyr_inj {ε : ℝ} {z w : ℝ × ℝ} (h : pyr ε z = pyr ε w) : z = w := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [pyr, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by linarith) (by linarith)

theorem injOn_halfS {ρ ε : ℝ} (hρ : 0 < ρ) (hε : |ε| = 1) :
    InjOn (halfS ρ ε) (rect 0 1 0 1) := fun z hz w hw h => pyr_inj (ε := ε) (by
  rw [← halfS_ray hρ hε hz, ← halfS_ray hρ hε hw, h])

/-- Every point of the sphere is in one of the two halves, given by the sign of the last
coordinate. -/
theorem exists_halfS {ρ ε : ℝ} (hρ : 0 < ρ) (hε : |ε| = 1) {x : Sp 3} (hx : eN x = ρ)
    (h2 : 0 ≤ ε * x 2) : ∃ z ∈ rect 0 1 0 1, halfS ρ ε z = x := by
  have hee : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have hG : 0 < pyrG x := by
    by_contra hcon
    have h3 : ∀ i, |x i| ≤ 0 := by
      have e := not_lt.1 hcon
      rw [pyrG] at e
      have a0 := abs_nonneg (x 0)
      have a2 := abs_nonneg (x 2)
      have b0 := le_max_left |x 0| |x 1|
      have b1 := le_max_right |x 0| |x 1|
      intro i; fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    have := eN_le_two_of_abs h3
    linarith
  set c := (pyrG x)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hG
  have hu : pyrG (c • x) = 1 := by rw [pyrG_smul hc0.le, hc, inv_mul_cancel₀ hG.ne']
  set u := c • x with hudef
  have hu2 : ε * u 2 = |u 2| := by
    have h3 : 0 ≤ ε * u 2 := by
      have : ε * u 2 = c * (ε * x 2) := by simp [hudef]; ring
      rw [this]; positivity
    rw [← abs_of_nonneg h3, abs_mul, hε, one_mul]
  have hm : max |u 0| |u 1| + |u 2| = 1 := hu
  have a2 := abs_nonneg (u 2)
  have h0 := abs_le.1 ((le_max_left |u 0| |u 1|).trans (by linarith : _ ≤ (1 : ℝ)))
  have h1 := abs_le.1 ((le_max_right |u 0| |u 1|).trans (by linarith : _ ≤ (1 : ℝ)))
  have hpu : pyr ε ((u 0 + 1) / 2, (u 1 + 1) / 2) = u := by
    have e0 : 2 * ((u 0 + 1) / 2) - 1 = u 0 := by ring
    have e1 : 2 * ((u 1 + 1) / 2) - 1 = u 1 := by ring
    funext i
    fin_cases i
    · simp only [pyr, Fin.zero_eta, Matrix.cons_val_zero]; exact e0
    · simp only [pyr, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; exact e1
    · simp only [pyr, Fin.reduceFinMk, Matrix.cons_val, e0, e1]
      rw [show 1 - max |u 0| |u 1| = |u 2| by linarith, ← hu2, ← mul_assoc, hee, one_mul]
  refine ⟨((u 0 + 1) / 2, (u 1 + 1) / 2), ⟨⟨by simp only; linarith, by simp only; linarith⟩,
    ⟨by simp only; linarith, by simp only; linarith⟩⟩, ?_⟩
  rw [halfS, hpu, hudef, eN_smul, hx, abs_of_pos hc0, smul_smul,
    show ρ / (c * ρ) * c = 1 by field_simp, one_smul]

theorem halfS_two {ρ ε : ℝ} (hρ : 0 < ρ) (hε : |ε| = 1) {z : ℝ × ℝ} (hz : z ∈ rect 0 1 0 1) :
    0 ≤ ε * halfS ρ ε z 2 := by
  have h := eN_pos_of_pyrG (x := pyr ε z) (by rw [pyrG_pyr hε hz]; exact one_pos)
  have hee : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
  have h1 := max_le_one hz
  have e : ε * halfS ρ ε z 2 = ρ / eN (pyr ε z) * (ε * ε) *
      (1 - max |2 * z.1 - 1| |2 * z.2 - 1|) := by
    simp only [halfS, pyr, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]; ring
  rw [e, hee, mul_one]
  exact mul_nonneg (by positivity) (by linarith)

/-- **Cocycles on a topological sphere are trivial.** -/
theorem solvable_sphere {X : Type*} [TopologicalSpace X] [T2Space X] {A : ι → Set X}
    {g : ι → ι → X → ZMod 2} (hA : Detects A) {ρ : ℝ} (hρ : 0 < ρ) {f : Sp 3 → X}
    (hf : ContinuousOn f (sph ρ)) (hi : InjOn f (sph ρ))
    (hloc : ∀ x ∈ f '' sph ρ, ∃ U ∈ 𝓝 x, Solvable A g (U ∩ f '' sph ρ)) :
    Solvable A g (f '' sph ρ) := by
  have p1 : |(1 : ℝ)| = 1 := abs_one
  have m1 : |(-1 : ℝ)| = 1 := by simp
  have hm : ∀ {ε : ℝ}, |ε| = 1 → MapsTo (halfS ρ ε) (rect 0 1 0 1) (sph ρ) := fun hε z hz =>
    eN_halfS hρ hε hz
  have hsph : sph ρ = halfS ρ 1 '' rect 0 1 0 1 ∪ halfS ρ (-1) '' rect 0 1 0 1 := by
    refine Subset.antisymm (fun x hx => ?_)
      (union_subset (image_subset_iff.2 (hm p1)) (image_subset_iff.2 (hm m1)))
    rcases le_total 0 (x 2) with h | h
    · exact Or.inl (exists_halfS hρ p1 hx (by linarith))
    · exact Or.inr (exists_halfS hρ m1 hx (by linarith))
  have e : f '' sph ρ = (fun z => f (halfS ρ 1 z)) '' rect 0 1 0 1 ∪
      (fun z => f (halfS ρ (-1) z)) '' rect 0 1 0 1 := by
    rw [hsph, image_union, image_image, image_image]
  rw [e] at hloc ⊢
  refine solvable_two_squares hA (hf.comp (continuousOn_halfS p1) (hm p1))
    (hi.comp (injOn_halfS hρ p1) (hm p1)) (hf.comp (continuousOn_halfS m1) (hm m1))
    (hi.comp (injOn_halfS hρ m1) (hm m1)) ?_ hloc
  -- the intersection is the image of a circle
  have ec : (fun z => f (halfS ρ 1 z)) '' rect 0 1 0 1 ∩
      (fun z => f (halfS ρ (-1) z)) '' rect 0 1 0 1 =
      f '' ((fun θ : ℝ => (![ρ * Real.cos θ, ρ * Real.sin θ, 0] : Sp 3)) '' univ) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, w, hw, h⟩
      have h1 := hi (hm m1 hw) (hm p1 hz) h
      have h2 := halfS_two hρ p1 hz
      have h3 := halfS_two hρ m1 hw
      rw [h1] at h3
      have h4 : halfS ρ 1 z 2 = 0 := by linarith
      have h5 := eN_sq (halfS ρ 1 z)
      rw [eN_halfS hρ p1 hz, h4] at h5
      set x := halfS ρ 1 z with hx
      have h6 : (x 0 / ρ) ^ 2 + (x 1 / ρ) ^ 2 = 1 := by
        field_simp; linarith
      refine ⟨x, ⟨Complex.arg ⟨x 0 / ρ, x 1 / ρ⟩, mem_univ _, ?_⟩, rfl⟩
      have hn : ‖(⟨x 0 / ρ, x 1 / ρ⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h6, Real.sqrt_one]
      have hne : (⟨x 0 / ρ, x 1 / ρ⟩ : ℂ) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [Complex.cos_arg hne, hn, div_one]; field_simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [Complex.sin_arg, hn, div_one]; field_simp
      · simp only [Fin.reduceFinMk, Matrix.cons_val]; exact h4.symm
    · rintro ⟨_, ⟨θ, -, rfl⟩, rfl⟩
      have hx : eN (![ρ * Real.cos θ, ρ * Real.sin θ, 0] : Sp 3) = ρ := by
        have h1 := eN_sq (![ρ * Real.cos θ, ρ * Real.sin θ, 0] : Sp 3)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
        have h2 : eN (![ρ * Real.cos θ, ρ * Real.sin θ, 0] : Sp 3) ^ 2 = ρ ^ 2 := by
          rw [h1]; nlinarith [Real.sin_sq_add_cos_sq θ]
        exact (pow_left_inj₀ (eN_nonneg _) hρ.le two_ne_zero).1 h2
      obtain ⟨z, hz, h1⟩ := exists_halfS hρ p1 hx (by simp)
      obtain ⟨w, hw, h2⟩ := exists_halfS hρ m1 hx (by simp)
      exact ⟨⟨z, hz, congrArg f h1⟩, w, hw, congrArg f h2⟩
  rw [ec]
  refine (isPreconnected_univ.image _ ?_).image _ (hf.mono ?_)
  · refine Continuous.continuousOn (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous fun θ : ℝ => ρ * Real.cos θ
      fun_prop
    · change Continuous fun θ : ℝ => ρ * Real.sin θ
      fun_prop
    · exact continuous_const
  · rintro _ ⟨θ, -, rfl⟩
    have h1 := eN_sq (![ρ * Real.cos θ, ρ * Real.sin θ, 0] : Sp 3)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    have h2 : eN (![ρ * Real.cos θ, ρ * Real.sin θ, 0] : Sp 3) ^ 2 = ρ ^ 2 := by
      rw [h1]; nlinarith [Real.sin_sq_add_cos_sq θ]
    exact (pow_left_inj₀ (eN_nonneg _) hρ.le two_ne_zero).1 h2

/-! ### Separation in a square -/

/-- **Unicoherence of the square.** -/
theorem eq_of_not_separated {C C' : Set (ℝ × ℝ)} (hC : IsClosed C) (hC' : IsClosed C')
    (hd : Disjoint C C') {χ : ℝ × ℝ → ZMod 2}
    (hχ : ContinuousOn χ (rect 0 1 0 1 \ (C ∪ C'))) {x y : ℝ × ℝ}
    {P P' : Set (ℝ × ℝ)} (hP : IsPreconnected P) (hP' : IsPreconnected P')
    (h1 : P ⊆ rect 0 1 0 1 \ C) (h1' : P' ⊆ rect 0 1 0 1 \ C') (hxP : x ∈ P) (hyP : y ∈ P)
    (hxP' : x ∈ P') (hyP' : y ∈ P') : χ x = χ y := by
  classical
  set A : Bool → Set (ℝ × ℝ) := fun b => cond b Cᶜ C'ᶜ with hA
  have hAo : ∀ b, IsOpen (A b) := fun b => by
    cases b
    · exact hC'.isOpen_compl
    · exact hC.isOpen_compl
  have hD : Detects A := detects_of_isOpen hAo fun z => by
    by_cases hz : z ∈ C
    · exact ⟨false, fun h => disjoint_left.1 hd hz h⟩
    · exact ⟨true, hz⟩
  have hs : Solvable A (fun b b' z => if b = b' then 0 else χ z) (id '' rect 0 1 0 1) := by
    refine solvable_square hD continuousOn_id (injOn_id _) fun z _ => ?_
    rw [image_id]
    -- near a point outside `C'` the solution is `(χ, 0)`, and near a point of `C'` it is `(0, χ)`
    have main : ∀ (b : Bool), z ∈ A b → ∃ U ∈ 𝓝 z, Solvable A
        (fun b b' z => if b = b' then 0 else χ z) (U ∩ rect 0 1 0 1) := by
      intro b hb
      refine ⟨A b, (hAo b).mem_nhds hb, fun b' w => if b' = b then 0 else χ w, fun b' => ?_,
        fun b₁ b₂ w hw h1 h2 => ?_⟩
      · by_cases h : b' = b
        · simp only [if_pos h]; exact continuousOn_const
        · simp only [if_neg h]
          refine hχ.mono fun w hw => ⟨hw.2.2, ?_⟩
          have h3 : ∀ b, w ∈ A b := fun a => by
            by_cases ha : a = b
            · exact ha ▸ hw.2.1
            · have : a = b' := by revert h ha; cases a <;> cases b <;> cases b' <;> simp
              exact this ▸ hw.1
          rintro (h4 | h4)
          · exact h3 true h4
          · exact h3 false h4
      · by_cases e1 : b₁ = b <;> by_cases e2 : b₂ = b
        · simp [e1, e2]
        · simp [e1, e2, Ne.symm e2]
        · simp [e1, e2]
        · have : b₁ = b₂ := by revert e1 e2; cases b <;> cases b₁ <;> cases b₂ <;> simp
          simp only [if_neg e1, if_neg e2, if_pos this]; exact zmod_two_add_self _
    by_cases hz : z ∈ C
    · exact main false fun h => disjoint_left.1 hd hz h
    · exact main true hz
  rw [image_id] at hs
  obtain ⟨s, s1, s2⟩ := hs
  have k1 : s true x = s true y :=
    hP.constant ((s1 true).mono fun z hz => ⟨(h1 hz).2, (h1 hz).1⟩) hxP hyP
  have k2 : s false x = s false y :=
    hP'.constant ((s1 false).mono fun z hz => ⟨(h1' hz).2, (h1' hz).1⟩) hxP' hyP'
  have k3 := s2 true false x (h1 hxP).1 (h1 hxP).2 (h1' hxP').2
  have k4 := s2 true false y (h1 hyP).1 (h1 hyP).2 (h1' hyP').2
  simp only [Bool.true_eq_false, if_false] at k3 k4
  rw [← k3, ← k4, k1, k2]

end DetCofPos
