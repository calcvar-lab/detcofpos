import DetCofPos.Weak.SourcePosition
import DetCofPos.Sel.HypGFinal

/-!
# The margin of the spheres in the source

The margin follows from Morrey's inequality for the deformation. Adapted from `Sel.Margin` and
`Sel.FineCover`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

variable {p : ℝ} {sc : CofExp} {q : ℝ}

theorem directLp (hp : 0 < p) {T : ℝ≥0}
    {h : W1p 3 3 (ENNReal.ofReal p) shellC} (hh : h ∈ VClass p sc q T (1 / 1000)) :
    eLpNorm h.grad (ENNReal.ofReal p) (volume.restrict shellC) ≤
      ENNReal.ofReal (9 * (T : ℝ) ^ (1 / p)) := by
  refine eLpNorm_le_of_lintegral_frob hp (le_trans ?_ hh.2.2)
  refine lintegral_mono fun x => ?_
  rw [gradM_eq_mt]
  by_cases hd : 0 < (mt (h.grad x)).det
  · rw [H_of_pos hd, Hr]
    have h0 : 0 ≤ (mt (h.grad x)).det ^ (-q) := by positivity
    have h1 : 0 ≤ cofN (mt (h.grad x)) ^ (sc : ℝ) := Real.rpow_nonneg (cofN_nonneg _) _
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [H_of_nonpos hd]; exact le_top

theorem directHolder (hp : 3 < p) (sc : CofExp) (q : ℝ) (T : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), ∀ (c : Sp 3) (ρ : ℝ), 0 < ρ →
      closedBall c ρ ⊆ shellC → ∀ y ∈ ball c ρ, ∀ z ∈ ball c ρ,
        ‖h.toFun y - h.toFun z‖ ≤ C * ρ ^ (1 - 3 / p) := by
  have hp0 : 0 < p := by linarith
  have hβ0 : 0 < 1 - 3 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  set A : ℝ := 2 / (1 - 3 / p) * 2 ^ (1 - 3 / p) * (9 * (T : ℝ) ^ (1 / p)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + 1, by linarith, fun h hh c ρ hρ hc y hy z hz => ?_⟩
  have m := (VClass.wloc hh).morrey (N := 3) (by exact_mod_cast hp) isOpen_shellC hρ hc 0 hy hz
  simp only [_root_.zero_apply, sub_zero] at m
  have n : eLpNorm h.grad (ENNReal.ofReal p) (volume.restrict (ball c ρ)) ≤
      ENNReal.ofReal (9 * (T : ℝ) ^ (1 / p)) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono (ball_subset_closedBall.trans hc) le_rfl)).trans
      (directLp hp0 hh)
  have hm0 : 0 ≤ morreyC 3 p (2 * ρ) := by
    rw [morreyC]; push_cast; positivity
  have k := m.trans (mul_le_mul_right n _)
  rw [← ENNReal.ofReal_mul hm0, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at k
  refine k.trans ?_
  have e : morreyC 3 p (2 * ρ) * (9 * (T : ℝ) ^ (1 / p)) = A * ρ ^ (1 - 3 / p) := by
    rw [morreyC, hA]; push_cast
    rw [Real.mul_rpow zero_le_two hρ.le]; ring
  rw [e]
  gcongr
  linarith

theorem directMargin (hp : 3 < p) (sc : CofExp) (q : ℝ) (T : ℝ≥0) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 100 ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), ∀ (k : ℕ) (x : Sp 3),
      x ∈ shellC → |eN (h.toFun x) - rr k| ≤ ww k / 3 →
      ball x (c * ww k ^ (1 / (1 - 3 / p))) ⊆ sourceBand h.toFun k := by
  obtain ⟨C,hC,H⟩ := directHolder hp sc q T
  have hp0 : 0 < p := by linarith
  set β := 1 - 3 / p with hβdef
  have hβ : 0 < β := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hs0 : 0 < (1 / (4 * C)) ^ (1 / β) := by positivity
  refine ⟨min (1 / 100) ((1 / (4 * C)) ^ (1 / β)), lt_min (by norm_num) hs0, min_le_left _ _,
    fun h hh k x hxc hx z hz => ?_⟩
  have hw := ww_pos k
  have hw1 := ww_le k
  obtain ⟨r1, r2⟩ := rr_mem k
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  set c := min (1 / 100) ((1 / (4 * C)) ^ (1 / β)) with hc
  have hc0 : 0 < c := lt_min (by norm_num) hs0
  set ρ := c * ww k ^ (1 / β) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hwb : ww k ^ (1 / β) ≤ 1 := Real.rpow_le_one hw.le (by linarith) (by positivity)
  have hρ1 : ρ ≤ 1 / 100 := by
    calc ρ ≤ c * 1 := by rw [hρ]; gcongr
      _ ≤ 1 / 100 := by rw [mul_one]; exact min_le_left _ _
  obtain ⟨n1,n2⟩ := near_id (hh.2.1 x hxc)
  have hc' : closedBall x ρ ⊆ shellC := by
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have e1 : eN (y - x) ≤ 2 * ‖y - x‖ := eN_le_two_of_abs fun i => norm_le_pi_norm (y - x) i
    have e2 := abs_le.1 ((abs_eN_sub_le y x).trans e1)
    constructor <;> linarith [e2.1, e2.2]
  have d := H h hh _ ρ hρ0 hc' _ hz _ (mem_ball_self hρ0)
  -- the power of the radius
  have pw : C * ρ ^ β ≤ ww k / 4 := by
    have h1 : c ^ β ≤ 1 / (4 * C) := by
      calc c ^ β ≤ ((1 / (4 * C)) ^ (1 / β)) ^ β :=
            Real.rpow_le_rpow hc0.le (min_le_right _ _) hβ.le
        _ = _ := by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
    have h2 : (ww k ^ (1 / β)) ^ β = ww k := by
      rw [← Real.rpow_mul hw.le, one_div_mul_cancel hβ.ne', Real.rpow_one]
    rw [hρ, Real.mul_rpow hc0.le (by positivity), h2]
    calc C * (c ^ β * ww k) ≤ C * (1 / (4 * C) * ww k) := by gcongr
      _ = _ := by field_simp
  have e1 : eN (h.toFun z - h.toFun x) ≤ 2 * ‖h.toFun z - h.toFun x‖ :=
    eN_le_two_of_abs fun i => norm_le_pi_norm (h.toFun z - h.toFun x) i
  have e2 := abs_le.1 ((abs_eN_sub_le (h.toFun z) (h.toFun x)).trans e1)
  obtain ⟨f1, f2⟩ := e2
  refine ⟨hc' (ball_subset_closedBall hz),?_⟩
  change |eN (h.toFun z) - rr k| < ww k
  exact abs_lt.2 ⟨by linarith, by linarith⟩


/-- The property of the inverse map on spheres which the selection uses. The coefficient of the
covers may grow like the inverse of the width. -/
def SectionBound (p : ℝ) (sc : CofExp) (q : ℝ) (T : ℝ≥0) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ h ∈ VClass p sc q T (1/1000), ∀ k : ℕ, ∃ (ρ : ℝ) (f : Sp 3 → Sp 3),
    |ρ - rr k| ≤ ww k / 3 ∧ ContinuousOn f (sph ρ) ∧
    (∀ y ∈ sph ρ, f y ∈ shellC ∧ h.toFun (f y) = y) ∧ FineCovers (f '' sph ρ) (A * (ww k)⁻¹)

/-- The property of the grids which the construction of the polyhedral charts uses. -/
def GridBound (p : ℝ) (sc : CofExp) (q : ℝ) (T : ℝ≥0) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ h ∈ VClass p sc q T (1/1000), ∀ k n : ℕ,
    C * ww k ^ (-(1 / (1 - 3 / p))) ≤ n →
      ∃ (g : GridTop n ⌊C * (n : ℝ)^3⌋₊) (ρ : ℝ) (f : Sp 3 → Sp 3),
        0 < ρ ∧ ContinuousOn f (sph ρ) ∧ InjOn f (sph ρ) ∧ g.F = f '' sph ρ ∧
        (0 : Sp 3) ∈ inner g.F ∧ (∀ y ∈ g.F, ball y (2 / (n : ℝ)) ⊆ sourceBand h.toFun k) ∧
        (g.F ∩ latLines n axes).Finite ∧ ((g.F ∩ latLines n axes).ncard : ℝ) ≤ C * (n : ℝ) ^ 3

theorem grid_of_sections (hp : 3 < p) {T : ℝ≥0} (hs : SectionBound p sc q T) :
    GridBound p sc q T := by
  obtain ⟨A,hA,hsect⟩ := hs
  obtain ⟨D,hD,htrans⟩ := exists_translation axes axes_ne
  obtain ⟨c,hc,hc1,hmargin⟩ := directMargin hp sc q T
  have hp0 : 0 < p := by linarith
  let β := 1 - 3 / p
  have hβ : 0 < β := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hβ1 : β ≤ 1 := sub_le_self _ (by positivity)
  let C := max (max 100 (3 / c)) (D * A)
  have hc100 : 100 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc3 : 3 / c ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcD : D * A ≤ C := le_max_right _ _
  have hC : 1 ≤ C := by linarith
  refine ⟨C,hC,fun h hh k n hn => ?_⟩
  have hw := ww_pos k
  have hwle : ww k ≤ 1 := by linarith [ww_le k]
  have hwβ : (ww k)⁻¹ ≤ ww k ^ (-(1 / β)) := by
    rw [Real.rpow_neg hw.le]
    apply (inv_le_inv₀ hw (by positivity)).2
    exact Real.rpow_le_self_of_le_one hw.le hwle ((one_le_div hβ).2 hβ1)
  have hw1 : 1 ≤ (ww k)⁻¹ := (one_le_inv₀ hw).2 hwle
  have hn' : C * ww k ^ (-(1 / β)) ≤ n := hn
  have hCn : C ≤ n := (le_mul_of_one_le_right (by linarith) (hw1.trans hwβ)).trans hn'
  have hn100 : 100 ≤ (n : ℝ) := hc100.trans hCn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hnN : 0 < n := by exact_mod_cast hn0
  have hnn : (1 : ℝ) / n ≤ 1/100 := by gcongr
  have hn3 : 3 / (n : ℝ) ≤ c * ww k ^ (1 / β) := by
    have ht := (mul_le_mul_of_nonneg_right hc3 (by positivity :
      0 ≤ ww k ^ (-(1 / β)))).trans hn'
    rw [Real.rpow_neg hw.le,← div_eq_mul_inv] at ht
    have hu := (div_le_iff₀ (by positivity : 0 < ww k ^ (1 / β))).mp ht
    have ht' := (div_le_iff₀ hc).mp hu
    rw [div_le_iff₀ hn0]
    exact ht'.trans_eq (by ring)
  obtain ⟨ρ,f,hr,hf,hsec,hcov⟩ := hsect h hh k
  have hr0 : 0 < ρ := by linarith [(abs_le.1 hr).1, (rr_mem k).1, ww_le k]
  obtain ⟨u,hu,hv,hfin,hcard⟩ := htrans _ _ hcov n hnN
  have hun : ‖u‖ ≤ 1 / (n : ℝ) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hu i).1]
      exact (hu i).2
  have hcard' : ((((fun y => y + u) '' (f '' sph ρ)) ∩ latLines n axes).ncard : ℝ)
      ≤ C * (n : ℝ) ^ 3 := by
    have hwi : (ww k)⁻¹ ≤ n := hwβ.trans
      ((le_mul_of_one_le_left (by positivity) hC).trans hn')
    refine hcard.trans ?_
    calc D * (n : ℝ) ^ 2 * (A * (ww k)⁻¹)
        = (D * A) * (n : ℝ) ^ 2 * (ww k)⁻¹ := by ring
      _ ≤ C * (n : ℝ) ^ 2 * n := by gcongr
      _ = C * (n : ℝ) ^ 3 := by ring
  have hsp : IsCompact (sph ρ) := (isCompact_annulus ρ ρ).of_isClosed_subset
    (isClosed_eq continuous_eN continuous_const) fun x hx => ⟨le_of_eq (Eq.symm hx), le_of_eq hx⟩
  have hF := (hsp.image_of_continuousOn hf).image (continuous_id.add (continuous_const (y := u)))
  obtain ⟨g,eg⟩ := exists_gridTop (w := ⌊C * (n : ℝ)^3⌋₊) hnN hF
    (by rintro z ⟨y,hy,e⟩; exact hv y hy z e) hfin (Nat.le_floor hcard')
  let F : Sp 3 → Sp 3 := fun x => f x + u
  have eF : g.F = F '' sph ρ := by rw [eg,image_image]; rfl
  have hFc : ContinuousOn F (sph ρ) := hf.add continuousOn_const
  refine ⟨g,ρ,F,hr0,hFc,?_,eF,?_,?_,by rw [eg]; exact hfin,by rw [eg]; exact hcard'⟩
  · intro x hx y hy he
    have he' : f x = f y := add_right_cancel (show f x + u = f y + u from he)
    exact (hsec x hx).2.symm.trans ((congrArg h.toFun he').trans (hsec y hy).2)
  · rw [eF]
    apply mem_inner_image hsp hFc
    · rw [inner_sph hr0]
      show eN 0 < ρ
      rwa [eN_eq_zero.2 rfl]
    intro x hx t ht he
    have hfx := hh.2.1 (f x) (hsec x hx).1
    rw [(hsec x hx).2, eN_sub_comm] at hfx
    have hu' : eN u ≤ 2 * ‖u‖ := eN_le_two_of_abs fun i => norm_le_pi_norm u i
    have hk : eN (F x - x) ≤ 1 / 1000 + 2 / 100 := by
      have hh' := eN_add_le (f x - x) u
      rw [sub_add_eq_add_sub] at hh'
      exact hh'.trans (by linarith)
    have hzero := eN_add_le (x + t • (F x - x)) (-(t • (F x - x)))
    rw [add_neg_cancel_right, he, eN_eq_zero.2 rfl, eN_neg,eN_smul,abs_of_nonneg ht.1] at hzero
    have hh' : eN x = ρ := hx
    linarith [mul_le_of_le_one_left (eN_nonneg (F x - x)) ht.2,
      (abs_le.1 hr).1, (rr_mem k).1, ww_le k]
  · rw [eF]
    rintro _ ⟨x,hx,rfl⟩ z hz
    obtain ⟨hc',hx'⟩ := hsec x hx
    refine hmargin h hh k (f x) hc' (by rw [hx',show eN x = ρ from hx]; exact hr) ?_
    have ht : dist (F x) (f x) = ‖u‖ := by rw [dist_eq_norm]; simp [F]
    refine lt_of_le_of_lt (dist_triangle z (F x) (f x)) ?_
    have hz' : dist z (F x) < 2 / (n : ℝ) := hz
    rw [ht]
    exact (add_lt_add_of_lt_of_le hz' hun).trans_le ((show 2 / (n : ℝ) + 1 / n = 3 / n
      by ring).le.trans hn3)

end DetCofPos.ReverseFilling
