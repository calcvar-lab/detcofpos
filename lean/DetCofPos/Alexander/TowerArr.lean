import DetCofPos.Alexander.TowerBuild
import DetCofPos.Alexander.TransCx
import DetCofPos.Alexander.ArrangeAt
import DetCofPos.Alexander.TowerSurface
import DetCofPos.Alexander.CellPlanes

/-!
# Steps 3 and 4 for a sphere in an arrangement in general position

Steps 3 and 4 of Section 4 of [Alex], without assumptions on the stack of windows. Let `P` be a
triangulated sphere in the interior of the box `X = [-r, r]² × [-Z, Z]`, and let `A` be an
arrangement of planes with integral coefficients, such that `X` and each simplex of `P` are unions
of closed cells. Assume that the vertices of the arrangement in `X`, of height in `]-Z, Z[`, are
in the interior of `X`, and that their heights are pairwise distinct. Then the stack of windows of
`exists_tower` satisfies the assumptions of `IsTower.remove_vertices_rat`:

* the data are rational (`IsRat.wt`);
* the vertex `v` of a window is in the closed cell of each point of its box (`fc_of_near`). So
  the box is disjoint from `P` if `v` is not in `P.space`. If `v` is in `P.space`, the
  triangulation of the arrangement whose apex is `v` (`exists_arrangement_at`) gives a subdivision
  of `P` in which `v` is a vertex, and each simplex that meets the box contains `v`;
* the inequalities between the constants hold if `Q` is large.

The two assumptions on the vertices of the arrangement are the general position of Steps 1 and 2
of [Alex]. They are not proved here.

* `interior_wall_lt`: the heights of the interior of a wall.
* `TowerRemoved`: the conclusion of Steps 3 and 4.
* `exists_tower_remove`: the statement above.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

theorem interior_wall_lt {Γ : Set (Sp 2)} {a b : ℝ} {x : Sp 3} (hx : x ∈ interior (wall Γ a b)) :
    a < x 2 ∧ x 2 < b := by
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have key : ∀ t : ℝ, |t| < ε → a ≤ x 2 + t ∧ x 2 + t ≤ b := fun t ht => by
    have hy : Function.update x 2 (x 2 + t) ∈ ball x ε := by
      rw [mem_ball, dist_pi_lt_iff ε0]
      intro k
      by_cases hk : k = 2
      · subst hk
        rw [Function.update_self, Real.dist_eq, add_sub_cancel_left]
        exact ht
      · rw [Function.update_of_ne hk, dist_self]
        exact ε0
    have h2 := (hε hy).2
    rwa [Function.update_self] at h2
  have h1 := key (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have h2 := key (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The coordinates of a rational point have weight one. -/
theorem IsRat.wt {D Q₀ : ℝ} {w : Sp 3} (h : IsRat D w) (hD : D ≤ Q₀) (l : Fin 3) :
    Wt Q₀ 1 (w l) := by
  obtain ⟨q, q0, qD, p, hp⟩ := h.pos
  exact Wt.of_ratio (p l) q q0 (qD.trans hD) ((hp l).1.trans hD) (hp l).2

/-- **The conclusion of Steps 3 and 4 of Section 4 of [Alex].** There is a stack of `n + 1`
windows for `P` in the box `[-r, r]² × [-Z, Z]`, with constants given by `M` and `m`. The windows
of `I` are the windows whose vertex is in `P.space`. This vertex is a vertex of the arrangement,
and it need not be a vertex of `P`. The boxes of the other windows are disjoint from `P.space`.
The map `H` makes the sphere vertical between the windows, and `S'` is the image `S₁` of `P` with
a disc of the boundary of the box in place of the cone, for each window of `I`. A bound for `S'`
gives a bound for `S₁`. The sphere `P` is in general position with respect
to the square of each window, at the lower and upper heights of the window. The map `H` has the
properties `IsWinMap` in each window, and `inside S₁.space` is the side of `S₁` (`IsSides`). The
surface `S₁` is vertical on `[α i, a i]` and on `[b i, β i]`, and the surface without the box of
the window `i` has floors at the heights `a i` and `b i` (`HasFloors`), for each window. On
`[α i, β i]`, the surface `S'` is the surface `removed` of `Floor.lean` if the window is in `I`,
and it is vertical otherwise. On `[β i, α (i + 1)]`, it is `S₁`. The space of `T₁` is the whole
box, and its vertices are rational. The first height `α 0` is `-Z`, the last height `β n` is `Z`,
and the vertices `v i` are rational. -/
def TowerRemoved (P : SimplicialComplex ℝ (Sp 3)) (M m r Z : ℕ) (Q : ℝ) : Prop :=
  ∃ (n : ℕ) (T : ℕ → SimplicialComplex ℝ (Sp 3)) (T' : SimplicialComplex ℝ (Sp 3))
    (v : ℕ → Sp 3) (q : ℕ → Sp 2) (a b : ℕ → ℝ) (I : Finset ℕ),
    n + 1 ≤ m ^ 3 ∧
    (∀ i, a i = v i 2 - 1 / winG M m) ∧
    (∀ i, b i = v i 2 + 1 / winG M m) ∧
    (∀ i ≤ n, -(Z : ℝ) < a i ∧ b i < Z) ∧
    (∀ i ≤ n, ∀ l, Wt (winG M m : ℝ) 1 (v i l)) ∧
    IsTower P.space T (fun _ => T') (winN m) (winR M m)
      (1 / winG M m) 0 r v q (fun _ => 1 / winA M) a b n ∧
    (∀ i, i ∈ I ↔ i ≤ n ∧ v i ∈ P.space) ∧ (∀ w, {w} ∈ P.faces → ∃ i ∈ I, w = v i) ∧
    (∀ i ≤ n, i ∉ I → Disjoint P.space (wall (closedBall (q i) (1 / winA M)) (a i) (b i))) ∧
    (∀ i ≤ n, IsTrans P (q i) (1 / winA M) (a i) ∧ IsTrans P (q i) (1 / winA M) (b i)) ∧
    ∃ (H : Sp 3 → Sp 3) (T₁ S₁ S' : SimplicialComplex ℝ (Sp 3)),
      IsDist (towR (winN m) (winR M m)
          (1 / winG M m) n) H
        (wall (closedBall (0 : Sp 2) r) (-Z) Z) (wall (closedBall (0 : Sp 2) r) (-Z) Z) ∧
      (∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, H x 2 = x 2) ∧
      (∀ i ≤ n, IsWinMap (T i) 0 r (v i) (q i) (1 / winA M) (a i) (b i) H ∧
        IsDist (winConst (winN m) (winR M m) (1 / winG M m)) H
          (wall (closedBall (0 : Sp 2) r) (a i) (b i))
          (wall (closedBall (0 : Sp 2) r) (a i) (b i))) ∧
      (∀ i < n, IsBand (closedBall (0 : Sp 2) r)
        (H '' (P.space ∩ wall (closedBall (0 : Sp 2) r) (b i) (a (i + 1)))) (b i) (a (i + 1))
        ((a (i + 1) - b i) / 4)
        (bandC' (winN m) (winR M m)
          (1 / winG M m))) ∧
      Good T₁
        (imgN Q (towR (winN m) (winR M m)
          (1 / winG M m) n))
        (towR (winN m) (winR M m)
          (1 / winG M m) n * (96 * (48 * Q ^ 6) ^ 5)) ∧
      T₁.space = wall (closedBall (0 : Sp 2) r) (-Z) Z ∧
      (∀ s ∈ T₁.faces, ∀ w ∈ s, IsRat (192 * Q ^ 7) w) ∧
      IsSphCx T₁ S₁ ∧ S₁.space = H '' P.space ∧ S₁.space ⊆ interior T₁.space ∧
      IsSides S₁.space (inside S₁.space) ∧
      (∀ x ∈ S₁.space, a 0 < x 2 ∧ x 2 < b n) ∧
      (∃ α β : ℕ → ℝ, (∀ i ≤ n, α i < a i ∧ b i < β i) ∧ (∀ i < n, β i < α (i + 1)) ∧
        (∀ i < n, β i = b i + (a (i + 1) - b i) / 4 ∧
          α (i + 1) = a (i + 1) - (a (i + 1) - b i) / 4) ∧
        α 0 = -(Z : ℝ) ∧ β n = Z ∧
        (∀ i ≤ n, ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ a i →
          (x ∈ S₁.space ↔ hor x ∈ sect S₁.space (a i))) ∧
        (∀ i ≤ n, ∀ x : Sp 3, b i ≤ x 2 → x 2 ≤ β i →
          (x ∈ S₁.space ↔ hor x ∈ sect S₁.space (b i))) ∧
        (∀ i ≤ n, HasFloors S₁.space (inside S₁.space) (closedBall (q i) (1 / winA M))
          (α i) (a i) (b i) (β i)) ∧
        (∀ i ∈ I, ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ β i →
          (x ∈ S'.space ↔ x ∈ removed S₁.space (inside S₁.space)
            (closedBall (q i) (1 / winA M)) (a i) (b i))) ∧
        (∀ i ≤ n, i ∉ I → ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ β i →
          (x ∈ S'.space ↔ hor x ∈ sect S₁.space (a i))) ∧
        (∀ i < n, ∀ x : Sp 3, β i ≤ x 2 → x 2 ≤ α (i + 1) →
          (x ∈ S'.space ↔ x ∈ S₁.space)) ∧
        ∀ x ∈ S'.space, a 0 ≤ x 2 ∧ x 2 ≤ b n) ∧
      IsSphCx T₁ S' ∧ S'.space ⊆ interior T₁.space ∧
      S'.space = (S₁.space \ ⋃ i ∈ I,
          box (boxO (q i) (a i) (b i)) (boxR (1 / winA M) (a i) (b i)) Finset.univ) ∪
        (inside S₁.space ∩ ⋃ i ∈ I,
          boxBd (boxO (q i) (a i) (b i)) (boxR (1 / winA M) (a i) (b i))) ∧
      ∀ L : ℝ, Filled (Dbl ℝ)
          (bdConst (imgN Q (towR (winN m) (winR M m)
            (1 / winG M m) n))) L (inside S'.space) S'.space →
        Filled (Dbl ℝ)
          (bdConst (imgN Q (towR (winN m) (winR M m)
            (1 / winG M m) n)))
          (Real.exp (40000200 * imgN Q (towR (winN m)
            (winR M m) (1 / winG M m) n) ^ 2 * I.card) * L)
          (inside S₁.space) S₁.space

set_option maxHeartbeats 1000000 in
-- The proof is long, but each step is short.
/-- **Steps 3 and 4 of Section 4 of [Alex], for an arrangement in general position.** -/
theorem exists_tower_remove {ι : Type} [Fintype ι] {A : ι → Fin 4 → ℤ} {M : ℕ} (hM : 1 ≤ M)
    (hA : ∀ i k, |(A i k : ℝ)| ≤ M) {r Z : ℕ} (hr : r ≤ M) (hZ : Z ≤ M)
    (hX : ∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, ∀ y, Fc (lin A) (con A) y x →
      y ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z)
    (hW : ∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, IsVx (lin A) (con A) u → |u 2| < Z →
      |u 0| ≤ r - 1 ∧ |u 1| ≤ r - 1)
    (hH : ∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
      ∀ u' ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, IsVx (lin A) (con A) u →
      IsVx (lin A) (con A) u' → |u 2| < Z → u 2 = u' 2 → u = u')
    {P T₀ : SimplicialComplex ℝ (Sp 3)} (hT₀ : T₀.faces.Finite) (sph : IsSphCx T₀ P)
    (hP : P.space ⊆ interior (wall (closedBall (0 : Sp 2) r) (-Z) Z))
    (cP : ∀ s ∈ P.faces, ∀ x ∈ convexHull ℝ (s : Set (Sp 3)), ∀ y, Fc (lin A) (con A) y x →
      y ∈ convexHull ℝ (s : Set (Sp 3)))
    {Q : ℝ}
    (hQ : towQ (winG M (Fintype.card ι)) (coordW 2) (winN (Fintype.card ι))
      (Fintype.card ι ^ 3) ≤ Q)
    (hQn : 8 * (P.faces.ncard : ℝ) + 6 * ((Fintype.card ι : ℝ) ^ 3 + 2) ≤ Q)
    (hQR : (winR M (Fintype.card ι) : ℝ) ≤ Q) :
    TowerRemoved P M (Fintype.card ι) r Z Q := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m := ⟨_, rfl⟩
  rw [hm] at hQ hQn hQR ⊢
  have PX : P.space ⊆ wall (closedBall (0 : Sp 2) r) (-Z) Z := hP.trans interior_subset
  have cS : ∀ x ∈ P.space, ∀ y, Fc (lin A) (con A) y x → y ∈ P.space := fun x hx y hy => by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact P.convexHull_subset_space hs (cP s hs x hxs y hy)
  -- the vertices of the sphere are vertices of the arrangement
  have vxP : ∀ w, {w} ∈ P.faces → IsVx (lin A) (con A) w ∧
      w ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z ∧ |w 2| < Z := fun w hw => by
    have h1 : w ∈ P.space := P.convexHull_subset_space hw (by simp)
    refine ⟨fun y hy => ?_, PX h1, ?_⟩
    · have := cP {w} hw w (by simp) y hy
      simpa using this
    · have := interior_wall_lt (hP h1)
      rw [abs_lt]
      exact ⟨this.1, this.2⟩
  have hne : ∃ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, IsVx (lin A) (con A) u ∧
      |u 2| < Z := by
    obtain ⟨x, hx⟩ := sph.nonempty hT₀
    obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨w, hw⟩ := P.nonempty_of_mem_faces hs
    have hw' : {w} ∈ P.faces :=
      P.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
    exact ⟨w, (vxP w hw').2.1, (vxP w hw').1, (vxP w hw').2.2⟩
  obtain ⟨n, T, T', v, q, tow, hv, surj, ratT, ratT', ratq, hn, sd, cn⟩ :=
    exists_tower hM hA hr hZ hX hW hH hne PX cS
  simp only [hm] at tow hv ratT ratT' ratq hn sd cn
  -- the constants
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := win_chain hM m
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have M4 : (1 : ℝ) ≤ (M : ℝ) ^ 4 := one_le_pow₀ M1
  have eA : (winA M : ℝ) = 40 * (M : ℝ) ^ 4 := by simp [winA]
  have A1 : (1 : ℝ) ≤ winA M := by exact_mod_cast c1
  have AW : (winA M : ℝ) ≤ winM M m := by exact_mod_cast c2
  have WD : (winM M m : ℝ) ≤ winD M m := by exact_mod_cast c3
  have MD : 6 * (M : ℝ) ^ 3 ≤ winD M m := by exact_mod_cast c4
  have DG : (winD M m : ℝ) ≤ winG M m := by exact_mod_cast c5
  have GR : (winG M m : ℝ) ≤ winR M m := by exact_mod_cast c6
  have rM : (r : ℝ) ≤ M := by exact_mod_cast hr
  have ZM : (Z : ℝ) ≤ M := by exact_mod_cast hZ
  have MM3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := le_self_pow₀ M1 (by norm_num)
  have w0 := tow.win 0 (Nat.zero_le n)
  have N1 : (1 : ℝ) ≤ winN m := w0.one_le
  have hQ₀ : (1 : ℝ) ≤ winG M m := by linarith
  have G0 : (0 : ℝ) < winG M m := by linarith
  have A0 : (0 : ℝ) < winA M := by linarith
  -- the weights
  have k12 : 1 ≤ 2 := by norm_num
  have hT : ∀ i ≤ n, ∀ s ∈ (T i).faces, ∀ w ∈ s, ∀ l, Wt (winG M m : ℝ) 2 (w l) :=
    fun i hi s hs w hw l => ((ratT i hi s hs w hw).wt DG l).mono hQ₀ k12
  have hT' : ∀ i < n, ∀ s ∈ T'.faces, ∀ w ∈ s, ∀ l, Wt (winG M m : ℝ) 2 (w l) :=
    fun i _ s hs w hw l => ((ratT' s hs w hw).wt DG l).mono hQ₀ k12
  have wP : ∀ s ∈ P.faces, ∀ w ∈ s, ∀ l, Wt (winG M m : ℝ) 2 (w l) := fun s hs w hw l => by
    have hw' : {w} ∈ P.faces :=
      P.down_closed hs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
    exact ((((vxP w hw').1.isRat hA).wt (MD.trans DG) l)).mono hQ₀ k12
  have wc : ∀ i, Wt (winG M m : ℝ) 2 ((0 : Sp 2) i) := fun i => (Wt.zero hQ₀).mono hQ₀ k12
  have wnat : ∀ j : ℕ, j ≤ M → Wt (winG M m : ℝ) 2 (j : ℝ) := fun j hj => by
    have h := Wt.of_int hQ₀ (n := (j : ℤ)) (by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      have : (j : ℝ) ≤ M := by exact_mod_cast hj
      linarith)
    rw [Int.cast_natCast] at h
    exact h.mono hQ₀ k12
  have wv : ∀ i ≤ n, ∀ l, Wt (winG M m : ℝ) 1 (v i l) := fun i hi l =>
    ((hv i hi).2.1.isRat hA).wt (MD.trans DG) l
  have wq : ∀ i ≤ n, ∀ j, Wt (winG M m : ℝ) 2 (q i j) := fun i hi j => by
    obtain ⟨a, b, b0, bW, aW, e⟩ := ratq i hi j
    exact (Wt.of_ratio a b b0 (by linarith) (by linarith) e).mono hQ₀ k12
  have wr' : Wt (winG M m : ℝ) 2 (1 / (winA M : ℝ)) := by
    refine (Wt.of_ratio 1 (winA M : ℤ) (by exact_mod_cast c1) ?_ ?_ ?_).mono hQ₀ k12
    · rw [Int.cast_natCast]; linarith
    · rw [Int.cast_one, abs_one]; exact hQ₀
    · rw [Int.cast_natCast, Int.cast_one]; field_simp
  have wδ : Wt (winG M m : ℝ) 1 (1 / (winG M m : ℝ)) := by
    refine Wt.of_ratio 1 (winG M m : ℤ) (by exact_mod_cast G0) ?_ ?_ ?_
    · rw [Int.cast_natCast]
    · rw [Int.cast_one, abs_one]; exact hQ₀
    · rw [Int.cast_natCast, Int.cast_one]; field_simp
  -- the windows of the vertices of the sphere
  set I : Finset ℕ := (Finset.range (n + 1)).filter (fun i => v i ∈ P.space) with hI
  have memI : ∀ i, i ∈ I ↔ i ≤ n ∧ v i ∈ P.space := fun i => by
    rw [hI, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  -- the box of a window is in the closed cells that contain the vertex
  have near : ∀ i ≤ n, ∀ x ∈ wall (closedBall (q i) (1 / (winA M : ℝ))) (v i 2 - 1 / winG M m)
      (v i 2 + 1 / winG M m), Fc (lin A) (con A) (v i) x := by
    intro i hin x hxw
    have w := tow.win i hin
    have hx1 : ‖hor x - q i‖ ≤ 1 / (winA M : ℝ) := by
      have := hxw.1
      rwa [mem_closedBall, dist_eq_norm] at this
    have nx : ‖x - v i‖ ≤ 2 * (1 / (winA M : ℝ)) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro k
      rw [Pi.sub_apply, Real.norm_eq_abs]
      refine Fin.lastCases ?_ (fun j => ?_) k
      · have h1 := hxw.2.1
        have h2 := hxw.2.2
        have h3 := w.near 0
        have h4 := abs_nonneg (hor (v i) 0 - q i 0)
        rw [abs_le]
        constructor
        · change -(2 * (1 / (winA M : ℝ))) ≤ x 2 - v i 2
          linarith
        · change x 2 - v i 2 ≤ 2 * (1 / (winA M : ℝ))
          linarith
      · have h1 := (norm_le_pi_norm (hor x - q i) j).trans hx1
        rw [Pi.sub_apply, Real.norm_eq_abs, hor_castSucc] at h1
        have h2 := w.near j
        rw [hor_castSucc] at h2
        have h3 : x j.castSucc - v i j.castSucc =
            (x j.castSucc - q i j) - (v i j.castSucc - q i j) := by ring
        rw [h3]
        have h4 := abs_sub (x j.castSucc - q i j) (v i j.castSucc - q i j)
        linarith [w.pos]
    have lt : 3 * (M : ℝ) * (6 * (M : ℝ) ^ 3) * ‖x - v i‖ < 1 := by
      have e : 3 * (M : ℝ) * (6 * (M : ℝ) ^ 3) * (2 * (1 / (winA M : ℝ))) = 9 / 10 := by
        rw [eA]
        field_simp
        ring
      have := mul_le_mul_of_nonneg_left nx
        (by positivity : (0 : ℝ) ≤ 3 * (M : ℝ) * (6 * (M : ℝ) ^ 3))
      linarith
    exact fc_of_near hA ((hv i hin).2.1.isRat hA) lt
  have dis : ∀ i ≤ n, i ∉ I → Disjoint P.space
      (wall (closedBall (q i) (1 / (winA M : ℝ))) (v i 2 - 1 / winG M m)
        (v i 2 + 1 / winG M m)) := by
    intro i hin hi
    rw [Set.disjoint_left]
    intro x hx hxw
    exact hi ((memI i).2 ⟨hin, cS x hx (v i) (near i hin x hxw)⟩)
  -- a subdivision of the sphere, for each window whose vertex is on the sphere
  have kX : IsCompact (wall (closedBall (0 : Sp 2) r) (-Z) Z) :=
    isCompact_wall (isCompact_closedBall _ _) _ _
  have vX : Convex ℝ (wall (closedBall (0 : Sp 2) r) (-Z) Z) :=
    convex_wall (convex_closedBall _ _) _ _
  have loc : ∀ i ∈ I, ∃ T₀' P' : SimplicialComplex ℝ (Sp 3), T₀'.faces.Finite ∧
      IsSphCx T₀' P' ∧ P'.space = P.space ∧ {v i} ∈ P'.faces ∧
      ∀ s ∈ P'.faces, (convexHull ℝ (s : Set (Sp 3)) ∩
        wall (closedBall (q i) (1 / (winA M : ℝ))) (v i 2 - 1 / winG M m)
          (v i 2 + 1 / winG M m)).Nonempty → v i ∈ s := by
    intro i hi
    obtain ⟨hin, hvi⟩ := (memI i).1 hi
    have vxi := (hv i hin).2.1
    obtain ⟨Tv, -, t2, -, -, -, -, t7, t8⟩ := exists_arrangement_at M1 hA kX vX hX vxi
    obtain ⟨P', p1, p2⟩ := sph.image hT₀ t2 (H := id) (G := id) continuousOn_id continuousOn_id
      (fun x _ => rfl) fun K hK => by
        obtain ⟨K', k1, k2⟩ := t7 K.space ((space_mono hK).trans PX)
          (CellClosed.space (C := A) fun s hs => cP s (hK hs))
        exact ⟨K', fun s hs => ((k1 s).1 hs).1, by rw [k2, image_id]⟩
    rw [image_id] at p2
    have vT : {v i} ∈ Tv.faces := by
      obtain ⟨K', k1, k2⟩ := t7 {v i} (singleton_subset_iff.2 (hv i hin).1) (fun x hx y hy => by
        rw [mem_singleton_iff] at hx ⊢
        subst hx
        exact vxi y hy)
      have hk : v i ∈ K'.space := by rw [k2]; rfl
      obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 hk
      obtain ⟨hsT, hsub⟩ := (k1 s).1 hs
      have es : s = {v i} := by
        refine Finset.eq_singleton_iff_unique_mem.2
          ⟨?_, fun w hw => hsub (subset_convexHull ℝ _ hw)⟩
        obtain ⟨w, hw⟩ := Tv.nonempty_of_mem_faces hsT
        have e : w = v i := hsub (subset_convexHull ℝ _ hw)
        rw [← e]; exact hw
      rw [← es]; exact hsT
    have vP : {v i} ∈ P'.faces := by
      refine mem_of_bar p1.sub vT ?_
      have e : bar ({v i} : Finset (Sp 3)) = v i := by simp [bar]
      rw [e, p2]; exact hvi
    exact ⟨Tv, P', t2, p1, p2, vP, fun s hs ⟨x, hxs, hxw⟩ =>
      t8 s (p1.sub hs) x hxs (near i hin x hxw)⟩
  -- the inequalities between the constants
  have hnm : (n : ℝ) + 1 ≤ (m : ℝ) ^ 3 := by exact_mod_cast hn
  have hQ' : towQ (winG M m) (coordW 2) (winN m) n ≤ Q := by
    refine le_trans (max_le_max ?_ le_rfl) hQ
    have := mul_le_mul_of_nonneg_right
      (by push_cast; linarith : (n : ℝ) + 1 ≤ ((m ^ 3 : ℕ) : ℝ) + 1) (towN_nonneg N1)
    linarith
  have hQn' : 8 * (P.faces.ncard : ℝ) + 6 * (n + 2) ≤ Q := by linarith
  have R1 : (1 : ℝ) ≤ winR M m := w0.one_le'
  have Q1 : 1 ≤ Q := R1.trans hQR
  have tR : 0 ≤ towR (winN m) (winR M m) (1 / winG M m) n := by
    unfold towR bandC' bandC winConst slabConst
    positivity
  have hIm : Q ≤ imgN Q (towR (winN m) (winR M m) (1 / winG M m) n) := by
    unfold imgN
    have h1 : Q ≤ Q ^ 6 := le_self_pow₀ Q1 (by norm_num)
    have h2 : 65 * Q ^ 6 ≤ (65 * Q ^ 6) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (0 : ℝ) ≤ 96 * (48 * Q ^ 6) ^ 5 := by positivity
    linarith
  have hex := Real.add_one_le_exp (imgN Q (towR (winN m) (winR M m) (1 / winG M m) n))
  have hR₀ : (winR M m : ℝ) ≤
      Real.exp (imgN Q (towR (winN m) (winR M m) (1 / winG M m) n)) := by linarith
  have hδ : Real.exp (-imgN Q (towR (winN m) (winR M m) (1 / winG M m) n)) ≤
      1 / (winG M m : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le G0 (by linarith)
  -- the sphere is transverse to the squares
  have trP : ∀ i ≤ n, IsTrans P (q i) (1 / winA M) (v i 2 - 1 / winG M m) ∧
      IsTrans P (q i) (1 / winA M) (v i 2 + 1 / winG M m) := fun i hi => by
    have h3 : ∀ s ∈ P.faces, s.card ≤ 3 := fun s hs => sph.card_le hs
    have A1 : (1 : ℝ) ≤ winA M := by exact_mod_cast (win_chain hM m).1
    have wA : (0 : ℝ) < 1 / winA M := one_div_pos.2 (by linarith)
    exact ⟨isTrans_of_cells (hT₀.subset sph.sub) h3 PX cP wA
        (fun x hx xz p xp => sd i hi x hx (Or.inl xz) p xp)
        (fun x hx xz ε ε' x0 x1 => cn i hi x hx (Or.inl xz) ε ε' x0 x1),
      isTrans_of_cells (hT₀.subset sph.sub) h3 PX cP wA
        (fun x hx xz p xp => sd i hi x hx (Or.inr xz) p xp)
        (fun x hx xz ε ε' x0 x1 => cn i hi x hx (Or.inr xz) ε ε' x0 x1)⟩
  unfold TowerRemoved
  refine ⟨n, T, T', v, q, fun i => v i 2 - 1 / winG M m, fun i => v i 2 + 1 / winG M m, I, hn,
    fun _ => rfl, fun _ => rfl, fun i hi => ⟨(hv i hi).2.2.1, (hv i hi).2.2.2⟩, wv, tow, memI,
    fun w hw => ?_, dis, trP, ?_⟩
  · obtain ⟨i, hi, e⟩ := surj w (vxP w hw).2.1 (vxP w hw).1 (vxP w hw).2.2
    have h1 : w ∈ P.space := P.convexHull_subset_space hw (by simp)
    exact ⟨i, (memI i).2 ⟨hi, e ▸ h1⟩, e⟩
  · obtain ⟨H, T₁, S₁, S', H1, H2, H4, H5, g, t3, tr, s1, s2, s2a, sides, rest⟩ :=
      IsTower.remove_vertices_rat tow (hv 0 (Nat.zero_le n)).2.2.1 (hv n le_rfl).2.2.2 I
      (fun i hi => ((memI i).1 hi).1) hQ₀ hT hT' wP wc (wnat r hr) (wnat Z hZ).neg (wnat Z hZ)
      (fun i hi l => (wv i hi l).mono hQ₀ k12) wq (fun _ _ => wr')
      (fun i hi => (wv i hi 2).sub wδ) (fun i hi => (wv i hi 2).add wδ) hQ' hQn' hT₀ sph hP
      loc hδ hR₀
    -- the heights of the windows
    set a : ℕ → ℝ := fun i => v i 2 - 1 / winG M m with ha
    set b : ℕ → ℝ := fun i => v i 2 + 1 / winG M m with hb
    have tow' : IsTower P.space T (fun _ => T') (winN m) (winR M m) (1 / winG M m) 0 r v q
        (fun _ => 1 / winA M) a b n := tow
    have H4' : ∀ i ≤ n, IsWinMap (T i) 0 r (v i) (q i) (1 / winA M) (a i) (b i) H ∧
        IsDist (winConst (winN m) (winR M m) (1 / winG M m)) H
          (wall (closedBall (0 : Sp 2) r) (a i) (b i))
          (wall (closedBall (0 : Sp 2) r) (a i) (b i)) := H4
    have H5' : ∀ i < n, IsBand (closedBall (0 : Sp 2) r)
        (H '' (P.space ∩ wall (closedBall (0 : Sp 2) r) (b i) (a (i + 1)))) (b i) (a (i + 1))
        ((a (i + 1) - b i) / 4) (bandC' (winN m) (winR M m) (1 / winG M m)) := H5
    have ea : ∀ i, a i = v i 2 - 1 / winG M m := fun i => rfl
    have eb : ∀ i, b i = v i 2 + 1 / winG M m := fun i => rfl
    have δ0 : (0 : ℝ) < 1 / winG M m := (tow.win 0 (Nat.zero_le n)).pos
    have lo0 := (hv 0 (Nat.zero_le n)).2.2.1
    have hin := (hv n le_rfl).2.2.2
    have sub : wall (closedBall (0 : Sp 2) r) (a 0) (b n) ⊆
        wall (closedBall (0 : Sp 2) r) (-Z) Z := fun x hx =>
      ⟨hx.1, by linarith [hx.2.1, ea 0], by linarith [hx.2.2, eb n]⟩
    -- the heights of the sphere
    have hP2 : P.space ⊆ wall (closedBall (0 : Sp 2) r) (v 0 2) (v n 2) := by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
      refine convexHull_min (fun w hw => ?_) (convex_wall (convex_closedBall _ _) _ _) hxt
      have hw' : {w} ∈ P.faces := P.down_closed ht (Finset.singleton_subset_iff.2 hw)
        (Finset.singleton_nonempty w)
      obtain ⟨j, hj, e⟩ := surj w (vxP w hw').2.1 (vxP w hw').1 (vxP w hw').2.2
      have b1 : v 0 2 - 1 / winG M m ≤ v j 2 - 1 / winG M m := tow.bottom_le j hj
      have b2 : v j 2 + 1 / winG M m ≤ v n 2 + 1 / winG M m := tow.le_top n le_rfl j hj
      refine ⟨(vxP w hw').2.1.1, ?_, ?_⟩
      · rw [e]; linarith
      · rw [e]; linarith
    have hS' : P.space ⊆ wall (closedBall (0 : Sp 2) r) (a 0) (b n) := fun x hx =>
      ⟨(hP2 hx).1, by linarith [(hP2 hx).2.1, ea 0], by linarith [(hP2 hx).2.2, eb n]⟩
    have hh : ∀ x ∈ wall (closedBall (0 : Sp 2) r) (a 0) (b n), H x 2 = x 2 :=
      fun x hx => H2 x (sub hx)
    have hgt : ∀ x ∈ S₁.space, a 0 < x 2 ∧ x 2 < b n := by
      intro x hx
      rw [s2] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hh y (hS' hy)]
      exact ⟨by linarith [(hP2 hy).2.1, ea 0], by linarith [(hP2 hy).2.2, eb n]⟩
    have gap : ∀ i < n, b i < a (i + 1) := fun i hi => (tow'.reg i hi).lt
    -- the heights between which the surface is vertical
    obtain ⟨α, hα0, hαs⟩ : ∃ α : ℕ → ℝ, α 0 = -(Z : ℝ) ∧
        ∀ k, α (k + 1) = a (k + 1) - (a (k + 1) - b k) / 4 :=
      ⟨fun i => if i = 0 then -(Z : ℝ) else a i - (a i - b (i - 1)) / 4, by simp,
        fun k => by simp⟩
    obtain ⟨β, hβn, hβl⟩ : ∃ β : ℕ → ℝ, β n = Z ∧
        ∀ i < n, β i = b i + (a (i + 1) - b i) / 4 :=
      ⟨fun i => if i = n then (Z : ℝ) else b i + (a (i + 1) - b i) / 4, by simp,
        fun i hi => by simp [hi.ne]⟩
    have lt : ∀ i ≤ n, α i < a i ∧ b i < β i := by
      intro i hi
      constructor
      · cases i with
        | zero => rw [hα0]; linarith [lo0, ea 0]
        | succ k => rw [hαs k]; linarith [gap k (by omega)]
      · rcases Nat.lt_or_ge i n with k | k
        · rw [hβl i k]; linarith [gap i k]
        · obtain rfl : i = n := le_antisymm hi k
          rw [hβn]; linarith [hin, eb i]
    have va : ∀ i ≤ n, ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ a i →
        (x ∈ S₁.space ↔ hor x ∈ sect S₁.space (a i)) := by
      intro i hi x h1 h2
      cases i with
      | zero =>
        constructor
        · intro hx
          linarith [(hgt x hx).1]
        · intro hx
          have := (hgt _ hx).1
          rw [lifted_two] at this
          exact absurd this (lt_irrefl _)
      | succ k =>
        have g := gap k (by omega)
        rw [hαs k] at h1
        exact vert_of_image hS' hh s2 (lo := b k) (hi := a (k + 1))
          (l := a (k + 1) - (a (k + 1) - b k) / 4) (u := a (k + 1)) (by linarith) le_rfl
          (H5' k (by omega)).high (s := a (k + 1)) ⟨by linarith, le_rfl⟩ x h1 h2
    have vb : ∀ i ≤ n, ∀ x : Sp 3, b i ≤ x 2 → x 2 ≤ β i →
        (x ∈ S₁.space ↔ hor x ∈ sect S₁.space (b i)) := by
      intro i hi x h1 h2
      rcases Nat.lt_or_ge i n with k | k
      · have g := gap i k
        rw [hβl i k] at h2
        exact vert_of_image hS' hh s2 (lo := b i) (hi := a (i + 1)) (l := b i)
          (u := b i + (a (i + 1) - b i) / 4) le_rfl (by linarith) (H5' i k).low
          (s := b i) ⟨le_rfl, by linarith⟩ x h1 h2
      · obtain rfl : i = n := le_antisymm hi k
        constructor
        · intro hx
          linarith [(hgt x hx).2]
        · intro hx
          have := (hgt _ hx).2
          rw [lifted_two] at this
          exact absurd this (lt_irrefl _)
    -- the surface `S'`, slab by slab
    obtain ⟨r1, r2, r3, r4⟩ := rest
    have nx : ∀ i < n, β i < α (i + 1) := fun i hi => by
      rw [hβl i hi, hαs i]; linarith [gap i hi]
    have ab : ∀ i ≤ n, a i < b i := fun i hi => (tow'.win i hi).lt
    have hord : ∀ i ≤ n, ∀ j < i, β j < α i := by
      intro i
      induction i with
      | zero => intro _ j hj; omega
      | succ k ih =>
        intro hk j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        · have h0 := ih (by omega) j h
          have l := lt k (by omega)
          linarith [nx k (by omega), ab k (by omega)]
        · exact nx j (by omega)
    have αmono : ∀ j ≤ n, ∀ k ≤ j, α k ≤ α j := by
      intro j hj k hk
      rcases hk.eq_or_lt with rfl | hk
      · exact le_rfl
      · linarith [hord j hj k hk, (lt k (by omega)).1, (lt k (by omega)).2, ab k (by omega)]
    have βmono : ∀ j ≤ n, ∀ k ≤ j, β k ≤ β j := by
      intro j hj k hk
      rcases hk.eq_or_lt with rfl | hk
      · exact le_rfl
      · linarith [hord j hj k hk, (lt j hj).1, (lt j hj).2, ab j hj]
    have rpos : (0 : ℝ) < 1 / winA M := one_div_pos.2 A0
    have far : ∀ i ≤ n, ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ β i → ∀ j ∈ I, j ≠ i →
        x 2 < a j ∨ b j < x 2 := by
      intro i hin x h1 h2 j hj hji
      have hjn := ((memI j).1 hj).1
      rcases Nat.lt_or_gt_of_ne hji with k | k
      · right; linarith [hord i hin j k, (lt j hjn).2]
      · left; linarith [hord j hjn i k, (lt j hjn).1]
    have A1 : ∀ i ∈ I, ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ β i →
        (x ∈ S'.space ↔ x ∈ removed S₁.space (inside S₁.space)
          (closedBall (q i) (1 / winA M)) (a i) (b i)) := by
      intro i hi x h1 h2
      rw [r3]
      exact mem_removed_one (S := S₁.space) (V := inside S₁.space) (q := q)
        (r' := fun _ => 1 / (winA M : ℝ)) (a := a) (b := b) (fun _ _ => rpos) hi
        (far i ((memI i).1 hi).1 x h1 h2)
    have idle : ∀ i ≤ n, i ∉ I → ∀ x : Sp 3, a i ≤ x 2 → x 2 ≤ b i →
        (x ∈ S₁.space ↔ hor x ∈ sect S₁.space (a i)) := by
      intro i hin hi x h1 h2
      obtain ⟨K, hK, hKS⟩ := tow'.winS i hin
      exact (H4' i hin).1.idle (tow'.win i hin) (H4' i hin).2 hK hKS
        (fun y k1 k2 => image_slab hS' hh s2 (a i) (b i) k1 k2) (dis i hin hi)
        ⟨le_rfl, (ab i hin).le⟩ h1 h2
    have A2 : ∀ i ≤ n, i ∉ I → ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ β i →
        (x ∈ S'.space ↔ hor x ∈ sect S₁.space (a i)) := by
      intro i hin hi x h1 h2
      have e : x ∈ S'.space ↔ x ∈ S₁.space := by
        rw [r3]
        exact mem_removed_all (S := S₁.space) (V := inside S₁.space) (q := q)
          (r' := fun _ => 1 / (winA M : ℝ)) (a := a) (b := b) (fun _ _ => rpos.le)
          fun j hj => far i hin x h1 h2 j hj (fun e => hi (e ▸ hj))
      rw [e]
      rcases le_total (x 2) (a i) with k | k
      · exact va i hin x h1 k
      rcases le_total (x 2) (b i) with k' | k'
      · exact idle i hin hi x k k'
      · rw [vb i hin x k' h2]
        have h0 := idle i hin hi (lifted (b i) (hor x)) (by rw [lifted_two]; exact (ab i hin).le)
          (by rw [lifted_two])
        rw [hor_lifted] at h0
        exact h0
    have A3 : ∀ i < n, ∀ x : Sp 3, β i ≤ x 2 → x 2 ≤ α (i + 1) →
        (x ∈ S'.space ↔ x ∈ S₁.space) := by
      intro i hi x h1 h2
      rw [r3]
      refine mem_removed_all (S := S₁.space) (V := inside S₁.space) (q := q)
        (r' := fun _ => 1 / (winA M : ℝ)) (a := a) (b := b) (fun _ _ => rpos.le) fun j hj => ?_
      have hjn := ((memI j).1 hj).1
      rcases Nat.lt_or_ge i j with k | k
      · left; linarith [αmono j hjn (i + 1) k, (lt j hjn).1]
      · right; linarith [βmono i hi.le j k, (lt j hjn).2]
    have rng : ∀ x ∈ S'.space, a 0 ≤ x 2 ∧ x 2 ≤ b n := by
      intro x hx
      rw [r3] at hx
      rcases hx with ⟨hx, -⟩ | ⟨-, hx⟩
      · exact ⟨(hgt x hx).1.le, (hgt x hx).2.le⟩
      · simp only [mem_iUnion, exists_prop] at hx
        obtain ⟨j, hj, hxj⟩ := hx
        have hjn := ((memI j).1 hj).1
        have hw := ((mem_boxBd_iff rpos.le).1 hxj).1
        have b1 : a 0 ≤ a j := tow'.bottom_le j hjn
        have b2 : b j ≤ b n := tow'.le_top n le_rfl j hjn
        exact ⟨b1.trans hw.2.1, hw.2.2.trans b2⟩
    refine ⟨H, T₁, S₁, S', H1, H2, H4, H5, g, t3, tr, s1, s2, s2a, sides, hgt,
      ⟨α, β, lt, nx, fun i hi => ⟨hβl i hi, hαs i⟩, hα0, hβn, va, vb, fun i hi => ?_, A1, A2, A3,
        rng⟩,
      r1, r2, r3, r4⟩
    · exact tow'.floors_of_vert hS' hh H4' g.fin s1 s2 sides rfl (fun t ht => sph.card_le ht) hi
        (trP i hi).1 (trP i hi).2 (lt i hi).1 (lt i hi).2 (va i hi) (vb i hi)

end DetCofPos.Alexander
