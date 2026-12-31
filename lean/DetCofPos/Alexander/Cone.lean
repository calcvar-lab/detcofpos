import DetCofPos.Alexander.Distortion

/-!
# Extension by a cone

The third rule of calculus of Section 2.1 of [Alex]. A piecewise affine homeomorphism of the unit
sphere of a normed space extends to the unit ball as a cone, and the distortion is multiplied by at
most `3`.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cone of `h`, with vertex `0`. -/
noncomputable def coneMap (h : V → V) (x : V) : V := ‖x‖ • h (‖x‖⁻¹ • x)

theorem coneMap_smul (h : V → V) {y : V} (hy : ‖y‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    coneMap h (r • y) = r • h y := by
  have hn : ‖r • y‖ = r := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hr]
  rw [coneMap, hn]
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The estimate for two radii: `x = r y`, `x' = s y'`. -/
theorem cone_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {R : ℝ} (hR : 1 ≤ R)
    {y y' : V} {w w' : W} (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) (hw' : ‖w'‖ = 1)
    (h : ‖w - w'‖ ≤ R * ‖y - y'‖) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ‖r • w - s • w'‖ ≤ 3 * R * ‖r • y - s • y'‖ := by
  have h1 : |r - s| ≤ ‖r • y - s • y'‖ := by
    have := abs_norm_sub_norm_le (r • y) (s • y')
    rwa [norm_smul, norm_smul, hy, hy', mul_one, mul_one, Real.norm_of_nonneg hr,
      Real.norm_of_nonneg hs] at this
  have h2 : r * ‖y - y'‖ ≤ ‖r • y - s • y'‖ + |r - s| := by
    have e : r • (y - y') = (r • y - s • y') - (r - s) • y' := by module
    calc r * ‖y - y'‖ = ‖r • (y - y')‖ := by rw [norm_smul, Real.norm_of_nonneg hr]
      _ ≤ ‖r • y - s • y'‖ + ‖(r - s) • y'‖ := by rw [e]; exact norm_sub_le _ _
      _ = _ := by rw [norm_smul, hy', mul_one, Real.norm_eq_abs]
  have h3 : ‖r • w - s • w'‖ ≤ r * ‖w - w'‖ + |r - s| := by
    have e : r • w - s • w' = r • (w - w') + (r - s) • w' := by module
    calc ‖r • w - s • w'‖ ≤ ‖r • (w - w')‖ + ‖(r - s) • w'‖ := by rw [e]; exact norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, hw', mul_one, Real.norm_of_nonneg hr, Real.norm_eq_abs]
  have h4 : r * ‖w - w'‖ ≤ R * (r * ‖y - y'‖) := by
    calc r * ‖w - w'‖ ≤ r * (R * ‖y - y'‖) := mul_le_mul_of_nonneg_left h hr
      _ = _ := by ring
  have h5 : R * (r * ‖y - y'‖) ≤ R * (2 * ‖r • y - s • y'‖) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith [norm_nonneg (r • y - s • y')]

/-- The cone over `Q`. -/
def coneSet (Q : Set V) : Set V := (fun p : ℝ × V => p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ Q)

theorem IsPiece.cone {R : ℝ} (hR : 1 ≤ R) {h : V → V} {Q : Set V} (hp : IsPiece R h Q)
    (hQ : Q ⊆ sphere 0 1) (hh : MapsTo h Q (sphere 0 1)) :
    IsPiece (3 * R) (coneMap h) (coneSet Q) := by
  have n1 : ∀ y ∈ Q, ‖y‖ = 1 := fun y hy => mem_sphere_zero_iff_norm.1 (hQ hy)
  have n2 : ∀ y ∈ Q, ‖h y‖ = 1 := fun y hy => mem_sphere_zero_iff_norm.1 (hh hy)
  -- a convex combination of two points of the cone
  have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ Q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Q, ∀ a b : ℝ, 0 ≤ a →
      0 ≤ b → a + b = 1 → ∃ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ Q,
        a • r • y + b • s • y' = t • z ∧ a • r • h y + b • s • h y' = t • h z := by
    rintro r ⟨hr, hr1⟩ y hy s ⟨hs, hs1⟩ y' hy' a b ha hb hab
    have har := mul_nonneg ha hr
    have hbs := mul_nonneg hb hs
    have ht1 : a * r + b * s ≤ 1 := by nlinarith
    rcases (add_nonneg har hbs).eq_or_lt with h0 | h0
    · have e1 : a * r = 0 := by linarith
      have e2 : b * s = 0 := by linarith
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, y, hy, ?_, ?_⟩ <;>
        simp only [smul_smul, e1, e2, zero_smul, add_zero]
    · set t := a * r + b * s with ht
      have ha' : 0 ≤ a * r / t := div_nonneg har h0.le
      have hb' : 0 ≤ b * s / t := div_nonneg hbs h0.le
      have hab' : a * r / t + b * s / t = 1 := by rw [← add_div, ← ht, div_self h0.ne']
      refine ⟨t, ⟨h0.le, ht1⟩, _, hp.convex hy hy' ha' hb' hab', ?_, ?_⟩
      · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ h0.ne',
          mul_div_cancel₀ _ h0.ne']
      · rw [hp.aff y hy y' hy' _ _ ha' hb' hab', smul_add, smul_smul, smul_smul, smul_smul,
          smul_smul, mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (isCompact_Icc.prod hp.compact).image (continuous_fst.smul continuous_snd)
  · rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩ a b ha hb hab
    obtain ⟨t, ht, z, hz, e, -⟩ := key r hr y hy s hs y' hy' a b ha hb hab
    exact ⟨(t, z), ⟨ht, hz⟩, e.symm⟩
  · rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩ a b ha hb hab
    obtain ⟨t, ht, z, hz, e, e'⟩ := key r hr y hy s hs y' hy' a b ha hb hab
    dsimp only at hr hs hy hy' ⊢
    rw [e, coneMap_smul h (n1 z hz) ht.1, coneMap_smul h (n1 y hy) hr.1,
      coneMap_smul h (n1 y' hy') hs.1, e']
  · rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    dsimp only at hr hs hy hy' ⊢
    rw [coneMap_smul h (n1 y hy) hr.1, coneMap_smul h (n1 y' hy') hs.1]
    exact cone_bound hR (n1 y hy) (n1 y' hy') (n2 y' hy') (hp.le y hy y' hy') hr.1 hs.1
  · rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    dsimp only at hr hs hy hy' ⊢
    rw [coneMap_smul h (n1 y hy) hr.1, coneMap_smul h (n1 y' hy') hs.1]
    exact cone_bound hR (n2 y hy) (n2 y' hy') (n1 y' hy') (hp.ge y hy y' hy') hr.1 hs.1

/-- **Extension by a cone.** -/
theorem IsDist.cone [Nontrivial V] {R : ℝ} {h : V → V}
    (hh : IsDist R h (sphere 0 1) (sphere 0 1)) :
    IsDist (3 * R) (coneMap h) (closedBall 0 1) (closedBall 0 1) ∧
      EqOn (coneMap h) h (sphere 0 1) := by
  have hpol : ∀ x ∈ closedBall (0 : V) 1, ∃ r ∈ Icc (0 : ℝ) 1, ∃ y ∈ sphere (0 : V) 1,
      x = r • y := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | h0
    · obtain ⟨y, hy⟩ := NormedSpace.sphere_nonempty (E := V) (x := 0) (r := 1) |>.2 zero_le_one
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, y, hy, by simp⟩
    · have hn := norm_ne_zero_iff.2 h0
      refine ⟨‖x‖, ⟨norm_nonneg x, by simpa using hx⟩, ‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hsm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ sphere (0 : V) 1, r • y ∈ closedBall (0 : V) 1 := by
    intro r hr y hy
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 hy, mul_one,
      Real.norm_of_nonneg hr.1]
    exact hr.2
  have hN : ∀ y ∈ sphere (0 : V) 1, ‖y‖ = 1 := fun y hy => mem_sphere_zero_iff_norm.1 hy
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := hh.pieces
  have hR := hh.one_le
  have hsub : ∀ i, Q i ⊆ sphere 0 1 := fun i => hQ ▸ subset_iUnion Q i
  refine ⟨⟨by linarith, ?_, ?_, ι, i, fun i => coneSet (Q i), by linarith, ?_, fun i =>
    (hp i).cone hR (hsub i) (hh.mapsTo.mono_left (hsub i))⟩, fun y hy => ?_⟩
  · intro x hx x' hx' e
    obtain ⟨r, hr, y, hy, rfl⟩ := hpol x hx
    obtain ⟨s, hs, y', hy', rfl⟩ := hpol x' hx'
    rw [coneMap_smul h (hN y hy) hr.1, coneMap_smul h (hN y' hy') hs.1] at e
    have hrs : r = s := by
      have := congrArg norm e
      rwa [norm_smul, norm_smul, hN _ (hh.mapsTo hy), hN _ (hh.mapsTo hy'), mul_one, mul_one,
        Real.norm_of_nonneg hr.1, Real.norm_of_nonneg hs.1] at this
    subst hrs
    rcases hr.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_smul, zero_smul]
    · rw [hh.inj hy hy' (smul_right_injective V h0.ne' e)]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, y, hy, rfl⟩ := hpol x hx
      rw [coneMap_smul h (hN y hy) hr.1]
      exact hsm r hr _ (hh.mapsTo hy)
    · intro x hx
      obtain ⟨r, hr, y, hy, rfl⟩ := hpol x hx
      obtain ⟨z, hz, rfl⟩ := hh.image.symm ▸ hy
      exact ⟨r • z, hsm r hr z hz, coneMap_smul h (hN z hz) hr.1⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, ⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ := mem_iUnion.1 hx
      exact hsm r hr y (hsub i hy)
    · intro hx
      obtain ⟨r, hr, y, hy, rfl⟩ := hpol x hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ.symm ▸ hy : y ∈ ⋃ i, Q i)
      exact mem_iUnion.2 ⟨i, (r, y), ⟨hr, hi⟩, rfl⟩
  · have := coneMap_smul h (hN y hy) zero_le_one
    rwa [one_smul, one_smul] at this

end DetCofPos.Alexander
