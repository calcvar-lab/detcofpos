import DetCofPos.CT.InverseMap
import DetCofPos.Sel.NetSurf
import DetCofPos.Sel.Stable

/-!
# Systems of spheres in the regime `3/s + 2/q < 1`

* `exists_chartSel`: for every `h ∈ V(T)`, there are shells, polyhedral spheres in these shells, and
  charts of the balls bounded by the spheres, with outer collars. The cost of the chart number `k`
  is at most `exp (C (k+1) ^ e)`. The constants depend only on `p, q, T`.
* `hypG_of_regime`: the geometric property `(G)`, the existence of systems of spheres in the
  target.

The approximation theorem of Bing is not used. The constants are not computed.
-/

open MeasureTheory Set Metric Topology
open scoped ENNReal NNReal

namespace DetCofPos

/-- A shell has a vertex of the grid in the closure of its bounded side. -/
theorem IsShell.exists_vertex {n : ℕ} {K : Set (Sp 3)} (hn : 0 < n) (hK : IsShell n K) :
    ∃ v : Lat, (fun l => (v l : ℝ) / n) ∈ closure (inner K) := by
  obtain ⟨Z, hZ⟩ := hK.grid
  obtain ⟨x, hx⟩ := hK.inner_conn.nonempty
  obtain ⟨z, hz⟩ := exists_mem_gridCube hn x
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : z ∉ Z := fun h => hx.1 (by rw [hZ]; exact mem_biUnion h hz)
  have h2 : ∀ y ∈ openCube n z, y ∉ K := by
    intro y hy hyK
    rw [hZ] at hyK
    obtain ⟨z', hz', hy'⟩ := mem_iUnion₂.1 hyK
    exact h1 (eq_of_mem_openCube hn hy hy' ▸ hz')
  have h3 : IsPreconnected (openCube n z) := by
    rw [openCube_eq]; exact (convex_pi fun _ _ => convex_Ioo _ _).isPreconnected
  have h4 : openCube n z ⊆ inner K := fun y hy =>
    (same_side h3 h2 (gridCube_subset_closure hn z hz) hx.1 hy).2 hx
  refine ⟨z, closure_mono h4 (gridCube_subset_closure hn z fun l => ⟨le_rfl, ?_⟩)⟩
  gcongr; linarith

/-- The three directions of the axes. -/
def axes : Finset (Fin 3 → ℤ) := Finset.univ.image fun i => Pi.single i 1

theorem axes_ne : ∀ v ∈ axes, v ≠ 0 := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  intro h
  have := congrFun h i
  simp at this

/-- A compact set with few points on the lines of the grid is in general position. -/
theorem exists_gridTop {n w : ℕ} (hn : 0 < n) {F : Set (Sp 3)} (hF : IsCompact F)
    (hv : ∀ z : Lat, (fun l => (z l : ℝ) / n) ∉ F) (hfin : (F ∩ latLines n axes).Finite)
    (hcard : (F ∩ latLines n axes).ncard ≤ w) : ∃ 𝓣 : GridTop n w, 𝓣.F = F := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have maps : ∀ (z : Lat) (i : Fin 3), ∀ t ∈ {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧
      (fun l => ((z l : ℝ) + if l = i then t else 0) / n) ∈ F},
      (fun l => ((z l : ℝ) + if l = i then t else 0) / n) ∈ F ∩ latLines n axes := by
    rintro z i t ⟨-, ht⟩
    refine ⟨ht, Pi.single i 1, Finset.mem_image_of_mem _ (Finset.mem_univ i), z, t / n, fun l => ?_⟩
    by_cases h : l = i
    · subst h; simp [add_div]
    · simp [h]
  have inj : ∀ (z : Lat) (i : Fin 3), InjOn (fun (t : ℝ) (l : Fin 3) =>
      ((z l : ℝ) + if l = i then t else 0) / n) {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧
      (fun l => ((z l : ℝ) + if l = i then t else 0) / n) ∈ F} := by
    intro z i s _ t _ h
    have := congrFun h i
    simp only [if_true] at this
    have := (div_left_inj' n0.ne').1 this
    linarith
  exact ⟨⟨F, hn, hF, hv, fun z i => Set.Finite.of_injOn (maps z i) (inj z i) hfin, fun z i =>
    (ncard_le_ncard_of_injOn _ (maps z i) (inj z i) hfin).trans hcard⟩, rfl⟩

variable {p : ℝ} {sc : CofExp} {q : ℝ}

theorem exists_chartSel (hpq : Regime p sc q) (T : ℝ≥0) : ∃ (C : ℝ) (e : ℕ), 1 ≤ C ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), Nonempty (ChartSel C e h.toFun) := by
  obtain ⟨C₁, hC₁, shell⟩ := exists_shell_weight hpq T axes axes_ne
  obtain ⟨C₂, a, hC₂, chart⟩ := exists_grid_chart
  have hβ := hpq.beta_pos
  set j : ℕ := ⌈1 / betaR p sc q⌉₊ with hj
  set B : ℝ := 2 * (C₁ * 1000 ^ j) with hB
  have h1j : (1 : ℝ) ≤ 1000 ^ j := one_le_pow₀ (by norm_num)
  have hCj : 1 ≤ C₁ * 1000 ^ j := one_le_mul_of_one_le_of_one_le hC₁ h1j
  have hB1 : 1 ≤ B := by linarith
  set D : ℝ := 390 * C₁ * B ^ 4 with hD
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hB1)
  refine ⟨C₂ * D ^ a, 8 * j * a, one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hD1),
    fun h hh => ?_⟩
  -- the steps of the grids
  have step : ∀ k : ℕ, ∃ n : ℕ, 0 < n ∧ C₁ * ww k ^ (-(1 / betaR p sc q)) ≤ n ∧
      (n : ℝ) ≤ B * ((k : ℝ) + 1) ^ (2 * j) := by
    intro k
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hb : (1 : ℝ) ≤ 1000 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    have h1 : ww k ^ (-(1 / betaR p sc q)) ≤ (1000 * ((k : ℝ) + 1) ^ 2) ^ j := by
      rw [Real.rpow_neg (ww_pos k).le, ← Real.inv_rpow (ww_pos k).le]
      calc (ww k)⁻¹ ^ (1 / betaR p sc q) ≤ (1000 * ((k : ℝ) + 1) ^ 2) ^ (1 / betaR p sc q) := by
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
  obtain ⟨v₀, -, hinj, -, hcont, -, -, hO, -⟩ := VClass.lemma_inverse hpq ENNReal.coe_lt_top hh
  -- one step of the construction
  have main : ∀ k : ℕ, ∃ (K P G : Set (Sp 3)) (f : Sp 3 → Sp 3),
      K ⊆ h.toFun '' band (rr k) (ww k) ∧ h.toFun '' sph (4 / 5) ⊆ inner K ∧
      h.toFun '' band (rr (k + 1)) (ww (k + 1)) ⊆ inner K ∧ IsClosed P ∧ P ⊆ K ∧
      inner K ⊆ inner P ∧ G ⊆ P ∪ inner P ∪ K ∧
      IsBallChart (Real.exp (C₂ * D ^ a * ((k : ℝ) + 1) ^ (8 * j * a))) P G f ∧
      ∃ R : Geometry.SimplicialComplex ℝ (Sp 3), R.faces.Finite ∧ R.space = P ∧
        ∀ s ∈ R.faces, ∃ t ∈ R.faces, t.card = 3 ∧ s ⊆ t := by
    intro k
    obtain ⟨n, hn, hn1, hn2⟩ := step k
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨K, ρ, u, K1, K2, K3, K4, hρ, u1, K5, K6, K7, K8, u2, u3, u4⟩ := shell h hh k n hn1
    have hw := ww_pos k
    have hw1 := ww_le k
    obtain ⟨r1, r2⟩ := rr_mem k
    obtain ⟨p1, p2⟩ := abs_le.1 hρ
    have hρ0 : 0 < ρ := by linarith
    have hsub : sph ρ ⊆ shellO h.toFun := fun x hx => hO (by
      have hx' : eN x = ρ := hx
      constructor <;> rw [hx'] <;> linarith)
    have hc : ContinuousOn h.toFun (sph ρ) := hh.1.1.mono (hsub.trans inter_subset_left)
    have hF0 : IsCompact (h.toFun '' sph ρ) := ((isCompact_annulus ρ ρ).of_isClosed_subset
      (isClosed_eq continuous_eN continuous_const) fun x hx =>
        ⟨le_of_eq (Eq.symm hx), le_of_eq hx⟩).image_of_continuousOn hc
    have hF : IsCompact ((fun y => y + u) '' (h.toFun '' sph ρ)) :=
      hF0.image (continuous_id.add continuous_const)
    obtain ⟨-, sep, -⟩ := moved_separates hn hF0 u1 K5 K6 K7 (ψ := id) continuousOn_id
      (injOn_id _) (fun x _ => by simp [n0])
    rw [image_id] at sep
    obtain ⟨𝓣, e𝓣⟩ := exists_gridTop (w := ⌊C₁ * (n : ℝ) ^ 3⌋₊) hn hF
      (by rintro z ⟨y, hy, e⟩; exact u2 y hy z e) u3 (Nat.le_floor u4)
    obtain ⟨v, hv⟩ := K1.exists_vertex hn
    have hKb : K ⊆ ball 0 2 := by
      have := K1.subset
      rwa [bigCube_eq, interior_closedBall _ two_ne_zero] at this
    obtain ⟨P, G, f, g1, g2, g3, g4, g5, g6, -⟩ := chart 𝓣 hρ0 (f := fun x => h.toFun x + u)
      (hc.add continuousOn_const) (fun x hx y hy e => hinj (hsub hx) (hsub hy) (add_right_cancel e))
      (by rw [e𝓣, image_image]) hKb (by
        rw [e𝓣]; rintro _ ⟨y, hy, rfl⟩; exact K8 y hy) K1.inner_conn.isPreconnected
      (by rw [e𝓣]; exact sep) hv
    refine ⟨K, P, G, f, K2, K3, K4, g1, g2.trans interior_subset, g3, g4,
      IsBallChart.mono (Real.one_le_exp (by positivity)) g5 (Real.exp_le_exp.2 ?_), g6⟩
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
  choose K P G f h1 h2 h3 h4 h5 h6 h7 h8 h9 using main
  exact ⟨{
    K := K
    S := P
    G := G
    f := f
    K_subset := h1
    nested := fun k => union_subset (h2 k) ((h1 (k + 1)).trans (h3 k))
    closed := h4
    S_subset := h5
    separates := h6
    G_subset := h7
    chart := h8
    poly := h9 }⟩

/-- **The hypothesis `(G)` of [CT] holds for `3/s + 2/q < 1`.** -/
theorem hypG_of_regime (hpq : Regime p sc q) : HypG p sc q :=
  hypG_of_chartSel hpq fun T _ => exists_chartSel hpq T

end DetCofPos

