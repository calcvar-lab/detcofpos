import DetCofPos.Sel.GridSep
import DetCofPos.Sel.Solid
import DetCofPos.Sel.ScaledSurf

/-!
# The surface near a compact set in general position

`exists_grid_chart`: let `F` be a topological sphere in general position with respect to the grid of
step `1/n` (`GridTop`). Suppose that the points at a distance less than `2/n` of `F` are in
`K₀ ⊆ ]-2, 2[³`, that `inner K₀` is connected, on the bounded side of `F`, and that a vertex of the
grid is in its closure. Then a polyhedral sphere `P` in the interior of `K₀` separates `inner K₀`
from infinity, is at a distance less than `2/n` of `F`, and the ball bounded by `P`, with an outer
collar in `K₀`, has a chart of cost at most `exp (C (mm w · n) ^ a)`.

This replaces the approximation theorem of Bing in step (B6).
-/

open Set Metric Geometry Topology

namespace DetCofPos

open Alexander (boxCx latPt)

open Classical in
/-- The side of `F` is constant near each point outside `F`. -/
theorem continuousOn_side {F : Set (Sp 3)} (hF : IsClosed F) :
    ContinuousOn (fun x => if x ∈ inner F then (1 : ZMod 2) else 0) Fᶜ := by
  intro x hx
  have h1 : connectedComponentIn Fᶜ x ∈ 𝓝 x :=
    (hF.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hx)
  refine ContinuousAt.continuousWithinAt (continuousAt_const.congr
    (Filter.eventually_of_mem h1 fun y hy => ?_) (f := fun _ => if x ∈ inner F then (1 : ZMod 2)
      else 0))
  have e : x ∈ inner F ↔ y ∈ inner F := by
    have hy' := connectedComponentIn_subset _ _ hy
    have := connectedComponentIn_eq hy
    exact ⟨fun h => ⟨hy', this ▸ h.2⟩, fun h => ⟨hx, this.symm ▸ h.2⟩⟩
  simp only [e]

/-- A point in the closure of a connected set is on the same side. -/
theorem same_side {F U : Set (Sp 3)} (hU : IsPreconnected U) (hUF : ∀ x ∈ U, x ∉ F) {v x : Sp 3}
    (hv : v ∈ closure U) (hvF : v ∉ F) (hx : x ∈ U) : x ∈ inner F ↔ v ∈ inner F := by
  have h1 : IsPreconnected (insert v U) := hU.subset_closure (subset_insert v U)
    (insert_subset hv subset_closure)
  have h2 : insert v U ⊆ Fᶜ := insert_subset hvF hUF
  have e := connectedComponentIn_eq (h1.subset_connectedComponentIn (mem_insert_of_mem v hx) h2
    (mem_insert v U))
  exact ⟨fun h => ⟨hvF, e ▸ h.2⟩, fun h => ⟨hUF x hx, e.symm ▸ h.2⟩⟩

/-- **The polyhedral sphere near `F`**, for a vertex `v / n` on the bounded side of `F`. -/
theorem exists_grid_chart_near : ∃ (C : ℝ) (a : ℕ), 1 ≤ C ∧ ∀ {n w : ℕ} (𝓣 : GridTop n w)
    {ρ : ℝ} (_ : 0 < ρ) {f : Sp 3 → Sp 3} (_ : ContinuousOn f (sph ρ)) (_ : InjOn f (sph ρ))
    (_ : 𝓣.F = f '' sph ρ) (_ : ∀ y ∈ 𝓣.F, ball y (2 / n) ⊆ ball 0 2)
    {v : Lat} (_ : (fun l => (v l : ℝ) / n) ∈ inner 𝓣.F),
    ∃ (P G : Set (Sp 3)) (f : Sp 3 → Sp 3), IsClosed P ∧ P ⊆ (⋃ y ∈ 𝓣.F, ball y (2 / (n : ℝ))) ∧
      (fun l => (v l : ℝ) / n) ∈ inner P ∧
      G ⊆ P ∪ inner P ∪ (⋃ y ∈ 𝓣.F, ball y (2 / (n : ℝ))) ∧
      IsBallChart (Real.exp (C * ((3 * (115 * w + 15) * n : ℕ) : ℝ) ^ a)) P G f ∧
      (∃ S : SimplicialComplex ℝ (Sp 3), S.faces.Finite ∧ S.space = P ∧
        ∀ s ∈ S.faces, ∃ t ∈ S.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∃ I : Finset (Set (Sp 3)),
        (I.card : ℝ) ≤ Real.exp (C * ((3 * (115 * w + 15) * n : ℕ) : ℝ) ^ a) ∧
        (∀ C ∈ I, IsCompact C ∧ Convex ℝ C) ∧ ⋃ C ∈ I, C = P ∪ inner P ∧
        ∀ C ∈ I, ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn f A C) := by
  classical
  obtain ⟨C, a, hC, chart⟩ := exists_scaled_chart
  refine ⟨C, a, hC, fun {n w} 𝓣 ρ hρ f hf hi hF hb v hvi => ?_⟩
  have hn := 𝓣.hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hFc := 𝓣.hF.isClosed
  set m : ℕ := 115 * w + 15 with hm
  have em : mm w = (m : ℤ) := by rw [mm, hm]; push_cast; ring
  have m15 : 15 ≤ m := by omega
  have m0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set M : ℕ := 3 * m * n with hM
  have hM0 : 0 < M := by positivity
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM0
  have eM : (M : ℝ) = 3 * m * n := by rw [hM]; push_cast; ring
  obtain ⟨N, χ, hN, hχ, hver, hNF⟩ := 𝓣.exists_net hρ hf hi hF (continuousOn_side hFc)
  rw [em] at hver hNF
  -- the points of `F` are far from the boundary of the cube
  have far : ∀ y ∈ 𝓣.F, ∀ i, |n * y i| ≤ 2 * n - 2 := by
    intro y hy i
    have hsub := closure_mono (hb y hy)
    rw [closure_ball _ (by positivity), closure_ball _ two_ne_zero] at hsub
    have key : ∀ ε : ℝ, |ε| = 1 → |y i + ε * (2 / n)| ≤ 2 := by
      intro ε hε
      have h1 : y + Pi.single i (ε * (2 / n)) ∈ closedBall y (2 / n) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
          abs_mul, hε, one_mul, abs_of_pos (by positivity)]
      have h2 := (norm_le_pi_norm _ i).trans (mem_closedBall_zero_iff.1 (hsub h1))
      simpa using h2
    have k1 := (abs_le.1 (key 1 (by norm_num))).2
    have k2 := (abs_le.1 (key (-1) (by norm_num))).1
    have e : (n : ℝ) * (2 / n) = 2 := by field_simp
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left k2 n0.le; nlinarith
    · have := mul_le_mul_of_nonneg_left k1 n0.le; nlinarith
  -- the net is bounded
  have n1 : 1 ≤ n := hn
  let r : ℕ := m * (2 * n - 1)
  have er : (r : ℤ) = m * (2 * n - 1) := by
    simp only [r]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hr : ∀ x ∈ N, ∀ i, |x i| ≤ r := by
    intro x hx i
    obtain ⟨z, hz, y, hy, hyz⟩ := hNF x hx
    have h1 := (mem_gridCube' hn).1 hyz i
    have h2 := abs_le.1 (far y hy i)
    have k1 : z i ≤ 2 * n - 2 := by
      have : (z i : ℝ) ≤ ((2 * n - 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have k2 : -(2 * n - 1 : ℤ) ≤ z i := by
      have : ((-(2 * n - 1) : ℤ) : ℝ) ≤ z i := by push_cast; linarith
      exact_mod_cast this
    have m0' : (0 : ℤ) ≤ m := by positivity
    have k3 := mul_le_mul_of_nonneg_left (by omega : z i + 1 ≤ 2 * n - 1) m0'
    have k4 := mul_le_mul_of_nonneg_left k2 m0'
    rw [abs_le, er]
    constructor
    · linarith [(hz i).1]
    · linarith [(hz i).2]
  have hNf : N.Finite := (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(r : ℤ)) r).finite_toSet
    |>.subset fun x hx => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i =>
      Finset.mem_Icc.2 (abs_le.1 (hr x hx i)))
  obtain ⟨N, rfl⟩ := hNf.exists_finset_coe
  -- a vertex far away
  let o : Lat := fun _ => 3 * n
  have ho : (fun l => (o l : ℝ) / n) ∉ inner 𝓣.F := by
    have hY : IsPreconnected (closedBall (0 : Sp 3) 2)ᶜ := (Alexander.isSides_cube two_pos).outer
    refine fun h => not_mem_inner_of_unbounded hY (fun y hy hyF => hy ?_) (fun hB => ?_) ?_ h
    · exact ball_subset_closedBall (hb y hyF (mem_ball_self (by positivity)))
    · have := (isBounded_closedBall (x := (0 : Sp 3)) (r := 2)).union hB
      rw [union_compl_self] at this
      exact NormedSpace.unbounded_univ ℝ (Sp 3) this
    · intro h'
      have := (norm_le_pi_norm _ (0 : Fin 3)).trans (mem_closedBall_zero_iff.1 h')
      simp only [o] at this
      push_cast at this
      rw [mul_div_assoc, div_self n0.ne', mul_one, Real.norm_of_nonneg (by norm_num)] at this
      norm_num at this
  obtain ⟨A, hA, hAr, hA1, hA2, hA3, hA4⟩ := exists_solid_king hN hχ hr (hver v).1
    (o := fun l => m * o l) ⟨0, by
      simp only [o]; rw [er, abs_of_nonneg (by positivity)]
      have : (0 : ℤ) < m := by omega
      have : (0 : ℤ) < n := by omega
      nlinarith⟩ (by
      rw [(hver v).2, (hver o).2, if_pos hvi, if_neg ho]; exact one_ne_zero)
  have hbox : BoxNbd A (2 * M) := by
    intro x hx y hxy i
    have h1 := abs_le.1 (hAr x hx i)
    have h2 : y i ≤ x i + 1 ∧ x i ≤ y i + 1 := by
      rcases hxy with h | h <;> have := h i <;> omega
    have h3 : ((2 * M : ℕ) : ℤ) = 3 * r + 3 * m := by rw [er, hM]; push_cast; ring
    rw [h3, abs_le]; constructor <;> omega
  obtain ⟨P, G, g, p1, p2, p3, p4, p5, p6, p7⟩ := chart M A
    (interior (⋃ y ∈ 𝓣.F, ball y (2 / n))) hM0 hbox ⟨_, hA⟩ hA1 hA2 hA3
    (interior_subset.trans (iUnion₂_subset hb))
    fun s hs ⟨p, hp, hps⟩ ⟨q, hq, hqs⟩ x hx => by
      have ho : IsOpen (⋃ y ∈ 𝓣.F, ball y (2 / (n : ℝ))) :=
        isOpen_biUnion fun _ _ => isOpen_ball
      rw [ho.interior_eq, ho.interior_eq]
      obtain ⟨c, c1, c2, c3, rfl⟩ := Alexander.mem_boxCx.1 hs
      obtain ⟨p', hp', e⟩ := Finset.mem_map.1 hps
      obtain rfl : p' = p := Alexander.latPt_inj e
      obtain ⟨q', hq', e⟩ := Finset.mem_map.1 hqs
      obtain rfl : q' = q := Alexander.latPt_inj e
      obtain ⟨u, hu, hpu⟩ := hA4 _ hp _ hq (c2 _ hp' _ hq')
      obtain ⟨z, hz, y, hy, hyz⟩ := hNF u hu
      refine mem_iUnion₂.2 ⟨y, hy, ?_⟩
      -- the distance in each coordinate
      have hc : ∀ i, |M * x i - p' i| ≤ 1 := by
        intro i
        have hconv : Convex ℝ {x : Sp 3 | |x i - p' i| ≤ 1} := by
          have e : {x : Sp 3 | |x i - p' i| ≤ 1} =
              (fun x : Sp 3 => x i) ⁻¹' closedBall (p' i : ℝ) 1 := by
            ext x; simp [Real.dist_eq]
          rw [e]
          exact (convex_closedBall _ _).is_linear_preimage
            ⟨fun _ _ => rfl, fun _ _ => rfl⟩
        refine convexHull_min ?_ hconv hx
        intro a ha
        obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 ha
        have h2 : |b i - p' i| ≤ 1 := by
          rcases c2 _ hb' _ hp' with h | h <;> have := h i <;> rw [abs_le] <;> omega
        change |((b i : ℤ) : ℝ) - p' i| ≤ 1
        exact_mod_cast h2
      have hd : ∀ i, |x i - y i| ≤ (3 * m + 3) / M := by
        intro i
        have h1 := abs_le.1 (hc i)
        have h2 := abs_le.1 (hpu i)
        have h3 := (mem_gridCube' hn).1 hyz i
        have h4 := hz i
        have a1 : (m : ℝ) * z i ≤ u i := by exact_mod_cast h4.1
        have a2 : (u i : ℝ) ≤ m * (z i + 1) := by exact_mod_cast h4.2
        have a3 : (-2 : ℝ) ≤ p' i - 3 * u i := by exact_mod_cast h2.1
        have a4 : (p' i : ℝ) - 3 * u i ≤ 2 := by exact_mod_cast h2.2
        have a5 := mul_le_mul_of_nonneg_left h3.1 m0.le
        have a6 := mul_le_mul_of_nonneg_left h3.2 m0.le
        have e : (M : ℝ) * (x i - y i) = M * x i - 3 * (m * (n * y i)) := by rw [eM]; ring
        have e' : |x i - y i| * M = |(M : ℝ) * (x i - y i)| := by
          rw [abs_mul, abs_of_pos M0, mul_comm]
        rw [le_div_iff₀ M0, e', e, abs_le]
        constructor <;> nlinarith
      rw [mem_ball, dist_eq_norm, pi_norm_lt_iff (by positivity)]
      intro i
      refine (hd i).trans_lt ?_
      have : (15 : ℝ) ≤ m := by exact_mod_cast m15
      rw [eM, div_lt_div_iff₀ (by positivity) n0]
      nlinarith [mul_pos m0 n0]
  have ho : IsOpen (⋃ y ∈ 𝓣.F, ball y (2 / (n : ℝ))) := isOpen_biUnion fun _ _ => isOpen_ball
  rw [ho.interior_eq] at p2 p4
  rw [ho.interior_eq] at p2
  have hvP' : (fun l => (v l : ℝ) / n) ∈ inner P := by
    have := p3 _ hA
    convert this using 1
    funext l
    change (v l : ℝ) / n = (M : ℝ)⁻¹ * ((3 * (m * v l) : ℤ) : ℝ)
    rw [eM]; push_cast; field_simp
  exact ⟨P, G, g, p1, p2, hvP', p4, p5, p6, p7⟩

theorem exists_grid_chart : ∃ (C : ℝ) (a : ℕ), 1 ≤ C ∧ ∀ {n w : ℕ} (𝓣 : GridTop n w)
    {ρ : ℝ} (_ : 0 < ρ) {f : Sp 3 → Sp 3} (_ : ContinuousOn f (sph ρ)) (_ : InjOn f (sph ρ))
    (_ : 𝓣.F = f '' sph ρ) {K₀ : Set (Sp 3)} (_ : K₀ ⊆ ball 0 2)
    (_ : ∀ y ∈ 𝓣.F, ball y (2 / n) ⊆ K₀) (_ : IsPreconnected (inner K₀))
    (_ : inner K₀ ⊆ inner 𝓣.F) {v : Lat} (_ : (fun l => (v l : ℝ) / n) ∈ closure (inner K₀)),
    ∃ (P G : Set (Sp 3)) (f : Sp 3 → Sp 3), IsClosed P ∧ P ⊆ interior K₀ ∧
      inner K₀ ⊆ inner P ∧ G ⊆ P ∪ inner P ∪ K₀ ∧
      IsBallChart (Real.exp (C * ((3 * (115 * w + 15) * n : ℕ) : ℝ) ^ a)) P G f ∧
      (∃ S : SimplicialComplex ℝ (Sp 3), S.faces.Finite ∧ S.space = P ∧
        ∀ s ∈ S.faces, ∃ t ∈ S.faces, t.card = 3 ∧ s ⊆ t) ∧
      ∀ x ∈ P, ∃ y ∈ 𝓣.F, dist x y < 2 / n := by
  obtain ⟨C, a, hC, chart⟩ := exists_grid_chart_near
  refine ⟨C, a, hC, fun {n w} 𝓣 ρ hρ f hf hi hF K₀ hK₀ hb hcon hin v hv => ?_⟩
  have hUF : ∀ x ∈ inner K₀, x ∉ 𝓣.F := fun x hx => (hin hx).1
  obtain ⟨x₀, hx₀⟩ : (inner K₀).Nonempty := closure_nonempty_iff.1 ⟨_, hv⟩
  have hvi : (fun l => (v l : ℝ) / n) ∈ inner 𝓣.F :=
    (same_side hcon hUF hv (𝓣.vert v) hx₀).1 (hin hx₀)
  obtain ⟨P, G, g, p1, p2, hvP', p4, p5, p6, -⟩ := chart 𝓣 hρ hf hi hF
    (fun y hy => (hb y hy).trans hK₀) hvi
  have ho : IsOpen (⋃ y ∈ 𝓣.F, ball y (2 / (n : ℝ))) := isOpen_biUnion fun _ _ => isOpen_ball
  have hsub : (⋃ y ∈ 𝓣.F, ball y (2 / (n : ℝ))) ⊆ interior K₀ :=
    ho.subset_interior_iff.2 (iUnion₂_subset hb)
  have hPK := p2.trans hsub
  have hvP := hvP'.1
  exact ⟨P, G, g, p1, hPK, fun x hx => (same_side hcon (fun y hy h => hy.1
    (interior_subset (hPK h))) hv hvP hx).2 hvP',
    p4.trans (union_subset_union_right _ (hsub.trans interior_subset)), p5, p6,
    fun x hx => by
      obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (p2 hx)
      exact ⟨y, hy, mem_ball.1 h⟩⟩

end DetCofPos
