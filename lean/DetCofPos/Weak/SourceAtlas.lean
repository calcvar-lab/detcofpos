import DetCofPos.Weak.SourceGrid
import DetCofPos.Weak.SectionInverse

/-!
# The charts in the source

Adapted from `DetCofPos.Sel.HypGFinal` and `DetCofPos.Sel.ChartSel`. The outer collar is contained in
the preimage of the band.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

variable {p : ℝ} {sc : CofExp} {q : ℝ}

theorem sectionBound_of_two_lt (hp : 3 < p) (hq : 0 < q) (hs : 2 < sigmaC p sc q) (T : ℝ≥0) :
    SectionBound p sc q T := by
  obtain ⟨A,hA,hsect⟩ := exists_section hp hq hs T
  refine ⟨A,hA,fun h hh k => ?_⟩
  obtain ⟨ρ,hr,f,hf,hi,-,hcov⟩ := hsect h hh k
  refine ⟨ρ,f,hr,hf,fun y hy => ⟨(hi y hy).1,(hi y hy).2.1⟩,fun η hη => ?_⟩
  obtain ⟨Idx,fint,y,d,hd,hsu,hsq⟩ := hcov η hη
  refine ⟨Idx,fint,y,d,hd,hsu,hsq.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))⟩
  have hw := ww_pos k
  have hw1 : ww k ≤ 1 := by linarith [ww_le k]
  have hs0 : 0 < sigmaC p sc q := by linarith
  rw [Real.rpow_neg hw.le]
  exact (inv_le_inv₀ (by positivity) hw).2 (Real.self_le_rpow_of_le_one hw.le hw1
    ((div_le_one hs0).2 hs.le))

structure SourceCharts (C : ℝ) (e : ℕ) (h : Sp 3 → Sp 3) where
  S : ℕ → Set (Sp 3)
  G : ℕ → Set (Sp 3)
  f : ℕ → Sp 3 → Sp 3
  placed : ∀ k, Placed h k (S k)
  nested : ∀ k, sourceBand h (k+1) ⊆ inner (S k)
  closed : ∀ k, IsClosed (S k)
  G_subset : ∀ k, G k ⊆ S k ∪ inner (S k) ∪ sourceBand h k
  chart : ∀ k : ℕ, IsBallChart (Real.exp (C * ((k : ℝ) + 1) ^ e)) (S k) (G k) (f k)
  poly : ∀ k, ∃ R : Geometry.SimplicialComplex ℝ (Sp 3), R.faces.Finite ∧ R.space = S k ∧
    ∀ s ∈ R.faces, ∃ t ∈ R.faces, t.card = 3 ∧ s ⊆ t

theorem charts_of_grid (hp : 3 < p) {T : ℝ≥0} (hgrid : GridBound p sc q T) :
    ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧
      ∀ h ∈ VClass p sc q T (1 / 1000), Nonempty (SourceCharts C e h.toFun) := by
  obtain ⟨C₁, hC₁, shell⟩ := hgrid
  obtain ⟨C₂, a, hC₂, chart⟩ := exists_grid_chart_near
  have hp0 : 0 < p := by linarith
  have hβ : 0 < 1 - 3 / p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  set j : ℕ := ⌈1 / (1 - 3 / p)⌉₊ with hj
  set B : ℝ := 2 * (C₁ * 1000 ^ j) with hB
  have h1j : (1 : ℝ) ≤ 1000 ^ j := one_le_pow₀ (by norm_num)
  have hCj : 1 ≤ C₁ * 1000 ^ j := one_le_mul_of_one_le_of_one_le hC₁ h1j
  have hB1 : 1 ≤ B := by linarith
  set D : ℝ := 390 * C₁ * B ^ 4 with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hB1)
  refine ⟨C₂ * D ^ a, 8 * j * a, one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hD1),
    fun h hh => ?_⟩
  -- the steps of the grids
  have step : ∀ k : ℕ, ∃ n : ℕ, 0 < n ∧ C₁ * ww k ^ (-(1 / (1 - 3 / p))) ≤ n ∧
      (n : ℝ) ≤ B * ((k : ℝ) + 1) ^ (2 * j) := by
    intro k
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hb : (1 : ℝ) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : ww k ^ (-(1 / (1 - 3 / p))) ≤ (1000 * ((k : ℝ) + 1) ^ 2) ^ j := by
      rw [Real.rpow_neg (ww_pos k).le, ← Real.inv_rpow (ww_pos k).le]
      calc (ww k)⁻¹ ^ (1 / (1 - 3 / p)) ≤ (1000 * ((k : ℝ) + 1) ^ 2) ^ (1 / (1 - 3 / p)) := by
            refine Real.rpow_le_rpow (inv_nonneg.2 (ww_pos k).le) ?_ (by positivity)
            rw [ww, inv_div]
            exact div_le_self (by positivity) (by norm_num)
        _ ≤ (1000 * ((k : ℝ) + 1) ^ 2) ^ (j : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    have e : C₁ * (1000 * ((k : ℝ) + 1) ^ 2) ^ j = C₁ * 1000 ^ j * ((k : ℝ) + 1) ^ (2 * j) := by
      rw [mul_pow, ← pow_mul]; ring
    have h2 : 1 ≤ C₁ * 1000 ^ j * ((k : ℝ) + 1) ^ (2 * j) :=
      one_le_mul_of_one_le_of_one_le hCj (one_le_pow₀ hk)
    refine ⟨⌈C₁ * 1000 ^ j * ((k : ℝ) + 1) ^ (2 * j)⌉₊, Nat.ceil_pos.2 (by linarith), ?_, ?_⟩
    · refine le_trans ?_ (Nat.le_ceil _)
      rw [← e]; gcongr
    · have := Nat.ceil_lt_add_one (by linarith : 0 ≤ C₁ * 1000 ^ j * ((k : ℝ) + 1) ^ (2 * j))
      rw [hB]; linarith
  have main : ∀ k : ℕ, ∃ (P G : Set (Sp 3)) (f : Sp 3 → Sp 3),
      Placed h.toFun k P ∧ IsClosed P ∧ G ⊆ P ∪ inner P ∪ sourceBand h.toFun k ∧
      IsBallChart (Real.exp (C₂ * D ^ a * ((k : ℝ) + 1) ^ (8 * j * a))) P G f ∧
      ∃ R : Geometry.SimplicialComplex ℝ (Sp 3), R.faces.Finite ∧ R.space = P ∧
        ∀ s ∈ R.faces, ∃ t ∈ R.faces, t.card = 3 ∧ s ⊆ t := by
    intro k
    obtain ⟨n, hn, hn1, hn2⟩ := step k
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨g,ρ,f,hρ,hf,hi,he,hz,hnb,-,-⟩ := shell h hh k n hn1
    have hball : ∀ y ∈ g.F, ball y (2 / (n : ℝ)) ⊆ ball 0 2 := by
      intro y hy x hx
      rw [mem_ball_zero_iff]
      exact (norm_le_eN x).trans_lt ((band_near hh (hnb y hy hx)).2.trans (by norm_num))
    have hsub : (⋃ y ∈ g.F, ball y (2 / (n : ℝ))) ⊆ sourceBand h.toFun k :=
      iUnion₂_subset hnb
    have ez : (fun l => (((0 : Lat) l : ℤ) / (n : ℝ))) = 0 := by funext l; simp
    obtain ⟨P,G,φ,hc,hs,hzero,hG,hch,hpoly,-⟩ :=
      chart g hρ hf hi he hball (v := 0) (by rw [ez]; exact hz)
    rw [ez] at hzero
    refine ⟨P,G,φ,⟨hs.trans hsub,hzero⟩,hc,hG.trans (union_subset_union_right _ hsub),
      IsBallChart.mono (Real.one_le_exp (by positivity)) hch (Real.exp_le_exp.2 ?_), hpoly⟩
    -- the cost
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hfl : (⌊C₁ * (n : ℝ) ^ 3⌋₊ : ℝ) ≤ C₁ * (n : ℝ) ^ 3 := Nat.floor_le (by positivity)
    have hn3 : 1 ≤ C₁ * (n : ℝ) ^ 3 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ n1)
    have hM : ((3 * (115 * ⌊C₁ * (n : ℝ) ^ 3⌋₊ + 15) * n : ℕ) : ℝ) ≤
        D * ((k : ℝ) + 1) ^ (8 * j) := by
      push_cast
      calc 3 * (115 * (⌊C₁ * (n : ℝ) ^ 3⌋₊ : ℝ) + 15) * n ≤ 3 * (130 * (C₁ * (n : ℝ) ^ 3)) * n := by
            gcongr; linarith
        _ = 390 * C₁ * (n : ℝ) ^ 4 := by ring
        _ ≤ 390 * C₁ * (B * ((k : ℝ) + 1) ^ (2 * j)) ^ 4 := by gcongr
        _ = _ := by rw [hD, mul_pow, ← pow_mul]; ring
    calc C₂ * ((3 * (115 * ⌊C₁ * (n : ℝ) ^ 3⌋₊ + 15) * n : ℕ) : ℝ) ^ a
        ≤ C₂ * (D * ((k : ℝ) + 1) ^ (8 * j)) ^ a := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  choose P G f h1 h2 h3 h4 h5 using main
  exact ⟨{
    S := P
    G := G
    f := f
    placed := h1
    nested := fun k => (h1 k).next_band hh hp
    closed := h2
    G_subset := h3
    chart := h4
    poly := h5 }⟩

namespace SourceCharts
variable {C : ℝ} {e : ℕ} {h : Sp 3 → Sp 3} (Z : SourceCharts C e h)

theorem G_succ (k : ℕ) : Z.G (k + 1) ⊆ inner (Z.S k) := by
  have hS := (Z.placed (k + 1)).band.trans (Z.nested k)
  rintro x hx
  rcases Z.G_subset _ hx with (hx | hx) | hx
  · exact hS hx
  · by_contra h2
    by_cases h1 : x ∈ Z.S k
    · -- a point of `S k` is a limit of points on the outer side
      obtain ⟨y, hy, hyx⟩ := IsBallChart.exists_outer (Real.exp_pos _) (Z.chart k) h1
        ((isOpen_inner (Z.closed (k + 1))).mem_nhds hx)
      exact not_mem_inner_of_outer hS hy hyx
    · exact not_mem_inner_of_outer hS (y := x) ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩ hx
  · exact Z.nested k hx

theorem G_zero_lt (hh : ∀ y ∈ sourceBand h 0, eN y < 93/100) :
    ∀ x ∈ Z.G 0, eN x < 93 / 100 := by
  have hS : ∀ y ∈ Z.S 0, eN y < 93 / 100 := fun y hy => hh y ((Z.placed 0).band hy)
  rintro x hx
  rcases Z.G_subset _ hx with (hx | hx) | hx
  · exact hS x hx
  · exact not_le.1 fun h => not_mem_inner_of_far (by norm_num) hS h hx
  · exact hh _ hx

/-- The charts of the regions between the spheres. -/
theorem exists_annulusCharts (hC : 0 ≤ C) (hh : ∀ y ∈ sourceBand h 0, eN y < 93/100) :
    ∃ A : AnnulusCharts Z.S,
      (∀ k : ℕ, Real.log (A.D k) ≤ (Real.log (6 * 10 ^ 12) + 25 * C) * ((k : ℝ) + 2) ^ e) ∧
        Real.log A.Ds ≤ Real.log (6 * 10 ^ 12) + 25 * C := by
  have hl : 0 ≤ Real.log (6 * 10 ^ 12) := Real.log_nonneg (by norm_num)
  have one : ∀ m : ℕ, 1 ≤ Real.exp (C * ((m : ℝ) + 1) ^ e) := fun m =>
    Real.one_le_exp (by positivity)
  -- the logarithm of a cost
  have cost : ∀ {c : ℝ} (m : ℕ), 0 < c → c ≤ 6 * 10 ^ 12 →
      Real.log (c * Real.exp (C * ((m : ℝ) + 1) ^ e) ^ 25) ≤
        (Real.log (6 * 10 ^ 12) + 25 * C) * ((m : ℝ) + 1) ^ e := by
    intro c m hc0 hc
    rw [Real.log_mul hc0.ne' (by positivity), Real.log_pow, Real.log_exp]
    have h1 := Real.log_le_log hc0 hc
    have h2 := mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ (m : ℝ) + 1) (n := e)) hl
    push_cast
    linarith
  have key : ∀ k : ℕ, ∃ φ, BiLip (2 * 10 ^ 12 * Real.exp (C * (((k + 1 : ℕ) : ℝ) + 1) ^ e) ^ 25) φ
      (gap (Z.S k) (Z.S (k + 1))) ∧ φ '' gap (Z.S k) (Z.S (k + 1)) = annulus 1 2 ∧
      φ '' Z.S (k + 1) = sph 1 ∧ φ '' Z.S k = sph 2 := fun k =>
    exists_gapChart_ball (one (k + 1)) (IsBallChart.mono (one k) (Z.chart k) (by
      push_cast; gcongr; linarith)) (Z.chart (k + 1)) (Z.G_succ k)
  choose φ h1 h2 h3 h4 using key
  obtain ⟨φs, k1, k2, k3, k4⟩ :=
    exists_exteriorChart_ball (one 0) (Z.chart 0) (Z.G_zero_lt hh)
  refine ⟨{
      φ := φ
      φs := φs
      D := fun k : ℕ => 2 * 10 ^ 12 * Real.exp (C * (((k + 1 : ℕ) : ℝ) + 1) ^ e) ^ 25
      Ds := 6 * 10 ^ 12 * Real.exp (C * (((0 : ℕ) : ℝ) + 1) ^ e) ^ 25
      D_one := fun k => one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one (k + 1)))
      φ_lip := h1
      φ_image := h2
      φ_in := h3
      φ_out := h4
      Ds_one := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one 0))
      φs_lip := k1
      φs_image := k2
      φs_in := k3
      φs_out := k4 }, fun k => ?_, ?_⟩
  · refine (cost (k + 1) (by norm_num) (by norm_num)).trans_eq ?_
    push_cast; ring_nf
  · refine (cost 0 (by norm_num) le_rfl).trans_eq ?_
    simp

theorem S_subset_gap (k : ℕ) : Z.S k ⊆ gap (Z.S k) (Z.S (k + 1)) := fun _ hx =>
  ⟨Or.inr hx, fun hi => (Z.G_succ k ((Z.chart (k + 1)).sub (Or.inr hi))).1 hx⟩

theorem S_succ_subset_gap (k : ℕ) : Z.S (k + 1) ⊆ gap (Z.S k) (Z.S (k + 1)) := fun _ hx =>
  ⟨Or.inl (Z.nested k ((Z.placed _).band hx)), fun hi => hi.1 hx⟩

end SourceCharts

end DetCofPos.ReverseFilling
