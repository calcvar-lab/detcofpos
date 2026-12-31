import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Maps close to an invertible linear map

`NearLin f s C κ lam`: on the set `s`, the map `f` is close to a linear map `L`, with
`|L u| ≤ C lam |u|` and `lam |u| ≤ C |L u|`. The number `lam` is the magnification of `f`. The error
on differences is at most `κ lam |a - b|`.

* `NearLin.comp`, `NearLin.inv`: composition, and inverse maps.
* `NearLin.surj`: the image of a ball contains a ball.
* `uniform_nearLin`: by compactness, a continuous family of `C¹` maps with invertible derivatives,
  periodic up to a compact set, satisfies `NearLin` on all balls of a fixed radius, with a fixed
  constant `C` and with `κ` as small as we like. The constants come from a compactness argument:
  they have no known expression.
-/

open Set Function Filter Topology Metric

namespace DetCofPos

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `f` is close to an invertible linear map on `s`, with magnification `lam`. -/
def NearLin (f : E → F) (s : Set E) (C κ lam : ℝ) : Prop :=
  ∃ L : E →L[ℝ] F, (∀ u, ‖L u‖ ≤ C * lam * ‖u‖) ∧ (∀ u, lam * ‖u‖ ≤ C * ‖L u‖) ∧
    ∀ a ∈ s, ∀ b ∈ s, ‖f a - f b - L (a - b)‖ ≤ κ * lam * ‖a - b‖

namespace NearLin

variable {f f' : E → F} {g : F → G} {s s' : Set E} {t : Set F} {C C' κ κ' lam mu : ℝ}

theorem mono (h : NearLin f s C κ lam) (hs : s' ⊆ s) (hC : C ≤ C') (hκ : κ ≤ κ') (hl : 0 ≤ lam) :
    NearLin f s' C' κ' lam := by
  obtain ⟨L, h1, h2, h3⟩ := h
  refine ⟨L, fun u => (h1 u).trans ?_, fun u => (h2 u).trans ?_, fun a ha b hb =>
    (h3 a (hs ha) b (hs hb)).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hl) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right hC (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ hl) (norm_nonneg _)

theorem congr (h : NearLin f s C κ lam) (he : EqOn f' f s) : NearLin f' s C κ lam := by
  obtain ⟨L, h1, h2, h3⟩ := h
  exact ⟨L, h1, h2, fun a ha b hb => by rw [he ha, he hb]; exact h3 a ha b hb⟩

/-- Upper bound for the differences. -/
theorem upper (h : NearLin f s C κ lam) {a b : E} (ha : a ∈ s) (hb : b ∈ s) :
    ‖f a - f b‖ ≤ (C + κ) * lam * ‖a - b‖ := by
  obtain ⟨L, h1, -, h3⟩ := h
  calc ‖f a - f b‖ = ‖L (a - b) + (f a - f b - L (a - b))‖ := by congr 1; abel
    _ ≤ C * lam * ‖a - b‖ + κ * lam * ‖a - b‖ := (norm_add_le _ _).trans
        (add_le_add (h1 _) (h3 a ha b hb))
    _ = _ := by ring

/-- Lower bound for the differences. -/
theorem lower (h : NearLin f s C κ lam) (hC : 0 ≤ C) (hκ : C * κ ≤ 1 / 2) {a b : E} (ha : a ∈ s)
    (hb : b ∈ s) (hl : 0 ≤ lam) : lam * ‖a - b‖ ≤ 2 * C * ‖f a - f b‖ := by
  obtain ⟨L, -, h2, h3⟩ := h
  have h4 : ‖L (a - b)‖ ≤ ‖f a - f b‖ + κ * lam * ‖a - b‖ := by
    calc ‖L (a - b)‖ = ‖(f a - f b) - (f a - f b - L (a - b))‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl (h3 a ha b hb))
  have h5 := (h2 (a - b)).trans (mul_le_mul_of_nonneg_left h4 hC)
  have h6 : C * κ * (lam * ‖a - b‖) ≤ 1 / 2 * (lam * ‖a - b‖) :=
    mul_le_mul_of_nonneg_right hκ (mul_nonneg hl (norm_nonneg _))
  nlinarith

theorem injOn (h : NearLin f s C κ lam) (hC : 0 ≤ C) (hκ : C * κ ≤ 1 / 2) (hl : 0 < lam) :
    InjOn f s := by
  intro a ha b hb hab
  have h1 := h.lower hC hκ ha hb hl.le
  rw [hab, sub_self, norm_zero, mul_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hl) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h2)

/-- Composition. -/
theorem comp (hf : NearLin f s C κ lam) (hg : NearLin g t C' κ' mu) (hst : MapsTo f s t)
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hκ' : 0 ≤ κ') (_hl : 0 ≤ lam) (hm : 0 ≤ mu) :
    NearLin (g ∘ f) s (C' * C) (κ' * (C + κ) + C' * κ) (mu * lam) := by
  have hu := fun {a b} (ha : a ∈ s) (hb : b ∈ s) => hf.upper ha hb
  obtain ⟨L, h1, h2, h3⟩ := hf
  obtain ⟨L', h1', h2', h3'⟩ := hg
  refine ⟨L'.comp L, fun u => ?_, fun u => ?_, fun a ha b hb => ?_⟩
  · calc ‖L' (L u)‖ ≤ C' * mu * ‖L u‖ := h1' _
      _ ≤ C' * mu * (C * lam * ‖u‖) := mul_le_mul_of_nonneg_left (h1 u) (by positivity)
      _ = _ := by ring
  · calc mu * lam * ‖u‖ = mu * (lam * ‖u‖) := by ring
      _ ≤ mu * (C * ‖L u‖) := mul_le_mul_of_nonneg_left (h2 u) hm
      _ = C * (mu * ‖L u‖) := by ring
      _ ≤ C * (C' * ‖L' (L u)‖) := mul_le_mul_of_nonneg_left (h2' _) hC
      _ = _ := by simp only [ContinuousLinearMap.comp_apply]; ring
  · have e : (g ∘ f) a - (g ∘ f) b - (L'.comp L) (a - b)
        = (g (f a) - g (f b) - L' (f a - f b)) + L' (f a - f b - L (a - b)) := by
      simp only [comp_apply, ContinuousLinearMap.comp_apply, map_sub]; abel
    rw [e]
    calc _ ≤ κ' * mu * ‖f a - f b‖ + C' * mu * ‖f a - f b - L (a - b)‖ :=
          (norm_add_le _ _).trans (add_le_add (h3' _ (hst ha) _ (hst hb)) (h1' _))
      _ ≤ κ' * mu * ((C + κ) * lam * ‖a - b‖) + C' * mu * (κ * lam * ‖a - b‖) := by
          gcongr
          · exact hu ha hb
          · exact h3 a ha b hb
      _ = _ := by ring

/-- A right inverse of a map close to an invertible linear map. -/
theorem inv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) (hf : NearLin f s C κ lam) {i : F → E}
    (hi : MapsTo i t s) (hfi : ∀ b ∈ t, f (i b) = b) (hC : 0 ≤ C) (hκ : C * κ ≤ 1 / 2)
    (hκ0 : 0 ≤ κ) (hl : 0 < lam) : NearLin i t C (2 * C ^ 2 * κ) lam⁻¹ := by
  have hlow := fun {a b} (ha : a ∈ s) (hb : b ∈ s) => hf.lower hC hκ ha hb hl.le
  obtain ⟨L, h1, h2, h3⟩ := hf
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h4 := h2 u
    rw [hu, norm_zero, mul_zero] at h4
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h4 hl) (norm_nonneg _))
  let e : E ≃ₗ[ℝ] F := LinearEquiv.ofInjectiveOfFinrankEq (L : E →ₗ[ℝ] F) hinj hd
  have he : ∀ u, e u = L u := fun u => rfl
  let M : F →L[ℝ] E := LinearMap.toContinuousLinearMap (e.symm : F →ₗ[ℝ] E)
  have hM : ∀ w, L (M w) = w := fun w => by
    rw [← he]; exact e.apply_symm_apply w
  have hM' : ∀ u, M (L u) = u := fun u => by
    change e.symm (L u) = u
    rw [← he]; exact e.symm_apply_apply u
  have hMn : ∀ w, ‖M w‖ ≤ C * lam⁻¹ * ‖w‖ := fun w => by
    have h4 := h2 (M w)
    rw [hM] at h4
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hl]
    linarith
  refine ⟨M, hMn, fun w => ?_, fun a ha b hb => ?_⟩
  · have h4 := h1 (M w)
    rw [hM] at h4
    rw [inv_mul_le_iff₀ hl]
    linarith
  · have h5 := h3 _ (hi ha) _ (hi hb)
    have h6 := hlow (hi ha) (hi hb)
    rw [hfi a ha, hfi b hb] at h5 h6
    have e1 : i a - i b - M (a - b) = -M (a - b - L (i a - i b)) := by
      rw [map_sub M (a - b), hM']; abel
    rw [e1, norm_neg]
    calc ‖M (a - b - L (i a - i b))‖ ≤ C * lam⁻¹ * (κ * lam * ‖i a - i b‖) :=
          (hMn _).trans (mul_le_mul_of_nonneg_left h5 (by positivity))
      _ = C * κ * lam⁻¹ * (lam * ‖i a - i b‖) := by ring
      _ ≤ C * κ * lam⁻¹ * (2 * C * ‖a - b‖) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring

/-- The image of a ball contains a ball. -/
theorem surj [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) {x : E} {r : ℝ}
    (hf : NearLin f (ball x r) C κ lam) (hC : 0 < C) (hκ : C * κ ≤ 1 / 2) (hκ0 : 0 ≤ κ)
    (hl : 0 < lam) (hr : 0 < r) :
    ball (f x) (lam * r / (4 * C)) ⊆ f '' ball x r := by
  obtain ⟨L, h1, h2, h3⟩ := hf
  have hinj : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h4 := h2 u
    rw [hu, norm_zero, mul_zero] at h4
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h4 hl) (norm_nonneg _))
  let e : E ≃ₗ[ℝ] F := LinearEquiv.ofInjectiveOfFinrankEq (L : E →ₗ[ℝ] F) hinj hd
  have he : ∀ u, e u = L u := fun u => rfl
  let M : L.NonlinearRightInverse :=
    { toFun := fun w => e.symm w
      nnnorm := ⟨C * lam⁻¹, by positivity⟩
      bound' := fun w => by
        have h4 := h2 (e.symm w)
        rw [← he, e.apply_symm_apply] at h4
        change ‖e.symm w‖ ≤ C * lam⁻¹ * ‖w‖
        rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hl]
        linarith
      right_inv' := fun w => by rw [← he]; exact e.apply_symm_apply w }
  have h5 : ApproximatesLinearOn f L (ball x r) ⟨κ * lam, by positivity⟩ :=
    fun a ha b hb => h3 a ha b hb
  have h6 := h5.surjOn_closedBall_of_nonlinearRightInverse M (b := x) (ε := r / 2) (by positivity)
    (closedBall_subset_ball (by linarith))
  intro w hw
  have h7 : w ∈ closedBall (f x)
      (((M.nnnorm : ℝ)⁻¹ - ((⟨κ * lam, by positivity⟩ : NNReal) : ℝ)) * (r / 2)) := by
    refine mem_closedBall.2 ((mem_ball.1 hw).le.trans ?_)
    change lam * r / (4 * C) ≤ ((C * lam⁻¹)⁻¹ - κ * lam) * (r / 2)
    have h8 : (C * lam⁻¹)⁻¹ = lam / C := by rw [mul_inv, inv_inv]; field_simp
    have h9 : κ * lam ≤ lam / (2 * C) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    rw [h8]
    calc lam * r / (4 * C) = (lam / C - lam / (2 * C)) * (r / 2) := by field_simp; ring
      _ ≤ _ := by gcongr
  obtain ⟨u, hu, rfl⟩ := h6 h7
  exact ⟨u, closedBall_subset_ball (by linarith) hu, rfl⟩

/-- A dilation. -/
theorem smul {mu : ℝ} (hm : 0 ≤ mu) (s : Set E) : NearLin (fun x : E => mu • x) s 1 0 mu :=
  ⟨mu • ContinuousLinearMap.id ℝ E, fun u => by simp [norm_smul, abs_of_nonneg hm],
    fun u => by simp [norm_smul, abs_of_nonneg hm], fun a _ b _ => by simp [smul_sub]⟩

/-- The derivatives of a map close to an invertible linear map. -/
theorem fderiv_sub {L : E →L[ℝ] F} (h3 : ∀ a ∈ s, ∀ b ∈ s,
    ‖f a - f b - L (a - b)‖ ≤ κ * lam * ‖a - b‖) {a : E} (hs : s ∈ 𝓝 a)
    (hd : DifferentiableAt ℝ f a) (hκ : 0 ≤ κ) (hl : 0 ≤ lam) : ‖fderiv ℝ f a - L‖ ≤ κ * lam := by
  have h1 : HasFDerivAt (fun x => f x - L x) (fderiv ℝ f a - L) a :=
    hd.hasFDerivAt.sub L.hasFDerivAt
  refine h1.le_of_lip' (mul_nonneg hκ hl) ?_
  filter_upwards [hs] with x hx
  have h2 := h3 x hx a (mem_of_mem_nhds hs)
  rwa [show f x - L x - (f a - L a) = f x - f a - L (x - a) by rw [map_sub]; abel]

theorem fderiv_bounds (h : NearLin f s C κ lam) {a : E} (hs : s ∈ 𝓝 a)
    (hd : DifferentiableAt ℝ f a) (hC : 0 ≤ C) (hκ : C * κ ≤ 1 / 2) (hκ0 : 0 ≤ κ) (hl : 0 ≤ lam) :
    (∀ u, ‖fderiv ℝ f a u‖ ≤ (C + κ) * lam * ‖u‖) ∧
      ∀ u, lam * ‖u‖ ≤ 2 * C * ‖fderiv ℝ f a u‖ := by
  obtain ⟨L, h1, h2, h3⟩ := h
  have h4 := fderiv_sub h3 hs hd hκ0 hl
  have h5 : ∀ u, ‖(fderiv ℝ f a - L) u‖ ≤ κ * lam * ‖u‖ := fun u =>
    ((fderiv ℝ f a - L).le_opNorm u).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  constructor
  · intro u
    calc ‖fderiv ℝ f a u‖ = ‖L u + (fderiv ℝ f a - L) u‖ := by
          congr 1; rw [_root_.sub_apply]; abel
      _ ≤ C * lam * ‖u‖ + κ * lam * ‖u‖ := (norm_add_le _ _).trans (add_le_add (h1 u) (h5 u))
      _ = _ := by ring
  · intro u
    have h6 : ‖L u‖ ≤ ‖fderiv ℝ f a u‖ + κ * lam * ‖u‖ := by
      calc ‖L u‖ = ‖fderiv ℝ f a u - (fderiv ℝ f a - L) u‖ := by
            congr 1; rw [_root_.sub_apply]; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl (h5 u))
    have h7 := (h2 u).trans (mul_le_mul_of_nonneg_left h6 hC)
    have h8 : C * κ * (lam * ‖u‖) ≤ 1 / 2 * (lam * ‖u‖) :=
      mul_le_mul_of_nonneg_right hκ (mul_nonneg hl (norm_nonneg _))
    nlinarith

/-- A right inverse of a smooth map close to an invertible linear map is smooth. -/
theorem contDiffOn_inv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) (hf : NearLin f s C κ lam) (hs : IsOpen s)
    (ht : IsOpen t) {n : WithTop ℕ∞} (hn : n ≠ 0) (hfs : ContDiffOn ℝ n f s) {i : F → E}
    (hi : MapsTo i t s) (hfi : ∀ b ∈ t, f (i b) = b) (hC : 0 ≤ C) (hκ : C * κ ≤ 1 / 2)
    (hκ0 : 0 ≤ κ) (hl : 0 < lam) : ContDiffOn ℝ n i t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinj := hf.injOn hC hκ hl
  intro b hb
  have ha : i b ∈ s := hi hb
  have hfa : ContDiffAt ℝ n f (i b) := hfs.contDiffAt (hs.mem_nhds ha)
  have hda : DifferentiableAt ℝ f (i b) := hfa.differentiableAt hn
  have h1 := (hf.fderiv_bounds (hs.mem_nhds ha) hda hC hκ hκ0 hl.le).2
  have h2 : Injective (fderiv ℝ f (i b)) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h4 := h1 u
    rw [hu, norm_zero, mul_zero] at h4
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h4 hl) (norm_nonneg _))
  let e : E ≃L[ℝ] F :=
    (LinearEquiv.ofInjectiveOfFinrankEq
      (fderiv ℝ f (i b) : E →ₗ[ℝ] F) h2 hd).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] F) = fderiv ℝ f (i b) := ContinuousLinearMap.ext fun u => rfl
  have h3 : HasFDerivAt f (e : E →L[ℝ] F) (i b) := by rw [he]; exact hda.hasFDerivAt
  have h4 : HasStrictFDerivAt f (e : E →L[ℝ] F) (i b) := hfa.hasStrictFDerivAt' h3 hn
  have h5 := hfa.to_localInverse h3 hn
  have h6 : ∀ᶠ x in 𝓝 (i b), i (f x) = x := by
    have h7 : ∀ᶠ x in 𝓝 (i b), f x ∈ t :=
      hda.continuousAt.eventually_mem (ht.mem_nhds (by rw [hfi b hb]; exact hb))
    filter_upwards [h7, hs.mem_nhds ha] with x hx hxs
    exact hinj (hi hx) hxs (hfi _ hx)
  have h8 := h4.localInverse_unique h6
  rw [hfi b hb] at h5 h8
  exact (h5.congr_of_eventuallyEq h8).contDiffWithinAt

end NearLin

/-- **Uniform estimates by compactness.** See the header of the file. -/
theorem uniform_nearLin [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] {KX : Set X}
    (hKX : IsCompact KX) {f : X → E → F} (hf : ∀ x, Differentiable ℝ (f x))
    (hD : Continuous fun p : X × E => fderiv ℝ (f p.1) p.2) {S K : Set E} (hK : IsCompact K)
    (hper : ∀ z ∈ S, ∃ w, z + w ∈ K ∧ ∀ x u, fderiv ℝ (f x) (u + w) = fderiv ℝ (f x) u)
    (hinj : ∀ x ∈ KX, ∀ z ∈ K, Injective (fderiv ℝ (f x) z)) :
    ∃ C, 1 ≤ C ∧ ∀ η > 0, ∃ c > 0, ∀ x ∈ KX, ∀ z ∈ S, NearLin (f x) (ball z c) C η 1 := by
  obtain ⟨C₁, hC₁⟩ := (hKX.prod hK).exists_bound_of_continuousOn hD.continuousOn
  have hlow : ∃ c, 0 < c ∧ ∀ p ∈ (KX ×ˢ K) ×ˢ sphere (0 : E) 1,
      c ≤ ‖fderiv ℝ (f p.1.1) p.1.2 p.2‖ := by
    refine ((hKX.prod hK).prod (isCompact_sphere 0 1)).exists_forall_le' ?_ ?_
    · exact ((hD.comp continuous_fst).clm_apply continuous_snd).norm.continuousOn
    · rintro ⟨⟨x, z⟩, u⟩ ⟨⟨hx, hz⟩, hu⟩
      refine norm_pos_iff.2 fun h => ?_
      have h0 : u = 0 := (injective_iff_map_eq_zero _).1 (hinj x hx z hz) u h
      rw [h0, mem_sphere, dist_self] at hu
      exact zero_ne_one hu
  obtain ⟨c₁, hc₁, hlow⟩ := hlow
  refine ⟨max 1 (max C₁ c₁⁻¹), le_max_left _ _, fun η hη => ?_⟩
  have hunif : ∀ᶠ u in 𝓝 (0 : E), ∀ p ∈ KX ×ˢ K,
      ‖fderiv ℝ (f p.1) (p.2 + u) - fderiv ℝ (f p.1) p.2‖ < η := by
    refine (hKX.prod hK).eventually_forall_of_forall_eventually fun p _ => ?_
    have h1 : Continuous fun q : E × (X × E) =>
        ‖fderiv ℝ (f q.2.1) (q.2.2 + q.1) - fderiv ℝ (f q.2.1) q.2.2‖ :=
      ((hD.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).add continuous_fst))).sub
          (hD.comp continuous_snd)).norm
    refine h1.continuousAt.eventually_lt continuousAt_const ?_
    simpa using hη
  obtain ⟨c, hc, hball⟩ := Metric.eventually_nhds_iff.1 hunif
  refine ⟨c, hc, fun x hx z hz => ?_⟩
  obtain ⟨w, hw, hwp⟩ := hper z hz
  have h0 : ∀ u, fderiv ℝ (f x) u = fderiv ℝ (f x) (u + w) := fun u => (hwp x u).symm
  refine ⟨fderiv ℝ (f x) z, fun u => ?_, fun u => ?_, fun a ha b hb => ?_⟩
  · rw [h0]
    refine ((fderiv ℝ (f x) (z + w)).le_opNorm u).trans ?_
    rw [mul_one]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (hC₁ (x, z + w) ⟨hx, hw⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
      have h1 := hlow ((x, z + w), ‖u‖⁻¹ • u) ⟨⟨hx, hw⟩, by
        rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']⟩
      rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hu',
        ← h0] at h1
      have h2 : ‖u‖ ≤ c₁⁻¹ * ‖fderiv ℝ (f x) z u‖ := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc₁]; linarith
      rw [one_mul]
      exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (norm_nonneg _))
  · rw [mul_one]
    refine Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (fun v _ => hf x v)
      (fun v hv => ?_) (convex_ball z c) hb ha
    have h1 := hball (y := v - z) (by rw [dist_zero_right, ← dist_eq_norm]; exact hv) (x, z + w)
      ⟨hx, hw⟩
    rw [show z + w + (v - z) = v + w by abel, ← h0, ← h0] at h1
    exact h1.le

end DetCofPos
