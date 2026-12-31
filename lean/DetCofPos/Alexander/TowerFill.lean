import DetCofPos.Alexander.ChainFill
import DetCofPos.Alexander.TowerChain

/-!
# The end of Step 5 of Section 4 of [Alex]

`TowerRemoved.filled`: under the conclusion `TowerRemoved` of Steps 3 and 4, the sheared sphere
`S₁ = H(P)` has an explicit bound for `B`. The surface `S'`, which is `S₁` without the cones of the
windows, is a chain of cores after a vertical homeomorphism `L` (`exists_tower_chain`), so
`HasCores.filled` gives a bound for `S'`, and the last clause of `TowerRemoved` gives the bound
for `S₁`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- The natural number that bounds the rational data of the tower. -/
noncomputable def twQ (M m r Z : ℕ) (Q : ℝ) (n : ℕ) : ℕ :=
  ⌈192 * Q ^ 7 + imgN Q (towR (winN m) (winR M m) (1 / winG M m) n) + 1 + winG M m + Z + r + 4⌉₊

/-- The bound for the surface without the cones of the windows. -/
noncomputable def towerConst (M m r Z : ℕ) (Q : ℝ) (n : ℕ) : ℝ :=
  coresConst (twQ M m r Z Q n)
    (1 + ((2 * (n + 1) : ℕ) : ℝ) * (5 * imgN Q (towR (winN m) (winR M m) (1 / winG M m) n) + 1))
    (imgN Q (towR (winN m) (winR M m) (1 / winG M m) n))
    (1 + ((2 * (n + 1) : ℕ) : ℝ) * (5 * imgN Q (towR (winN m) (winR M m) (1 / winG M m) n) *
      (towR (winN m) (winR M m) (1 / winG M m) n * (96 * (48 * Q ^ 6) ^ 5))))
    (bandC' (winN m) (winR M m) (1 / winG M m))
    (18 * coordW 1 + 5) (10 * 10 + 21) (4 * 10 + 7) ((n + 1) * (2 * twQ M m r Z Q n + 1))

/-- **The end of Step 5 of Section 4 of [Alex].** Under `TowerRemoved`, the sheared sphere
`S₁ = H(P)` is filled with an explicit constant. The number `n + 1` of windows is at most `m ^ 3`,
and `c` is the number of windows with a cone. -/
theorem TowerRemoved.filled {P : SimplicialComplex ℝ (Sp 3)} {M m r Z : ℕ} {Q : ℝ}
    (h : TowerRemoved P M m r Z Q) (r0 : 0 < r) (hQ : 0 ≤ Q)
    (hP : P.space ⊆ wall (closedBall (0 : Sp 2) r) (-Z) Z) :
    ∃ (n c : ℕ) (H : Sp 3 → Sp 3) (T₁ S₁ : SimplicialComplex ℝ (Sp 3)),
      n + 1 ≤ m ^ 3 ∧ c ≤ n + 1 ∧
      IsDist (towR (winN m) (winR M m) (1 / winG M m) n) H
        (wall (closedBall (0 : Sp 2) r) (-Z) Z) (wall (closedBall (0 : Sp 2) r) (-Z) Z) ∧
      (∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, H x 2 = x 2) ∧
      Good T₁ (imgN Q (towR (winN m) (winR M m) (1 / winG M m) n))
        (towR (winN m) (winR M m) (1 / winG M m) n * (96 * (48 * Q ^ 6) ^ 5)) ∧
      T₁.space = wall (closedBall (0 : Sp 2) r) (-Z) Z ∧
      IsSphCx T₁ S₁ ∧ S₁.space = H '' P.space ∧ S₁.space ⊆ interior T₁.space ∧
      Filled (Dbl ℝ) (bdConst (imgN Q (towR (winN m) (winR M m) (1 / winG M m) n)))
        (Real.exp (40000200 * imgN Q (towR (winN m) (winR M m) (1 / winG M m) n) ^ 2 * c) *
          towerConst M m r Z Q n)
        (inside S₁.space) S₁.space := by
  classical
  obtain ⟨n, T, T', v, q, a, b, I, h1, ha, hb, -, wv, tower, hI, -, -, -, H, T₁, S₁, S', dH, hH2,
    -, bands, g₁, t1, rat, σ₁, s1, s1i, sides, -, ⟨α, β, o1, o2, o3, α0, βn, -, -, fl, rem, ina,
    mid, -⟩, σ', s'i, -, last⟩ := h
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = towR (winN m) (winR M m) (1 / winG M m) n := ⟨_, rfl⟩
  rw [← hR₁] at dH g₁ last
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℝ, N₁ = imgN Q R₁ := ⟨_, rfl⟩
  rw [← hN₁] at g₁ last
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = bandC' (winN m) (winR M m) (1 / winG M m) := ⟨_, rfl⟩
  rw [← hKb] at bands
  have r0' : (0 : ℝ) < r := by exact_mod_cast r0
  have cC := isCompact_closedBall (0 : Sp 2) (r : ℝ)
  have vC := convex_closedBall (0 : Sp 2) (r : ℝ)
  have hC : closedBall (0 : Sp 2) (r : ℝ) ⊆ closure (interior (closedBall (0 : Sp 2) (r : ℝ))) := by
    rw [interior_closedBall _ r0'.ne', closure_ball _ r0'.ne']
  have N₁1 := g₁.one_le
  have N₁0 : 0 ≤ N₁ := by linarith
  -- the natural number `q₀`
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℕ, q₀ = twQ M m r Z Q n := ⟨_, rfl⟩
  have Q₀e : 192 * Q ^ 7 + N₁ + 1 + winG M m + Z + r + 4 ≤ (q₀ : ℝ) := by
    rw [hq₀, hN₁, hR₁]
    exact Nat.le_ceil _
  have p7 : 0 ≤ 192 * Q ^ 7 := by positivity
  have pG : (0 : ℝ) ≤ winG M m := Nat.cast_nonneg _
  have pZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  have pr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have a1 : 192 * Q ^ 7 ≤ (q₀ : ℝ) := by linarith
  have a2 : N₁ + 1 ≤ (q₀ : ℝ) := by linarith
  have a3 : (winG M m : ℝ) ≤ q₀ := by linarith
  have a4 : (Z : ℝ) ≤ q₀ := by linarith
  have a5 : (r : ℝ) ≤ q₀ := by linarith
  have a6 : (4 : ℝ) ≤ q₀ := by linarith
  have q1 : (1 : ℝ) ≤ q₀ := by linarith
  have hq : 1 ≤ q₀ := by exact_mod_cast q1
  -- the weights
  have wnat : ∀ k : ℕ, (k : ℝ) ≤ q₀ → Wt (q₀ : ℝ) 1 (k : ℝ) := fun k hk => by
    have h := Wt.of_int q1 (n := (k : ℤ)) (by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
      exact hk)
    rwa [Int.cast_natCast] at h
  have wT : ∀ s ∈ T₁.faces, ∀ w ∈ s, ∀ l, Wt (q₀ : ℝ) 1 (w l) := fun s hs w hw l =>
    IsRat.wt (rat s hs w hw) a1 l
  have rc := ratCx_of_vertices q1 wT
  have hI' : ∀ i ∈ I, i ≤ n := fun i hi => ((hI i).1 hi).1
  have δ0 : 0 < 1 / (winG M m : ℝ) := (tower.win 0 (Nat.zero_le n)).pos
  have ord : ∀ i ≤ n, α i < a i ∧ a i < b i ∧ b i < β i := fun i hi =>
    ⟨(o1 i hi).1, by rw [ha i, hb i]; linarith, (o1 i hi).2⟩
  have hlo : ∀ i ≤ n, -(Z : ℝ) ≤ α i := by
    intro i
    induction i with
    | zero => intro _; exact α0.ge
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := ord i (by omega)
      have h3 := o2 i (by omega)
      have h4 := ord (i + 1) hi
      linarith
  have hhi' : ∀ j ≤ n, β (n - j) ≤ (Z : ℝ) := by
    intro j
    induction j with
    | zero => intro _; simpa using βn.le
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := ord (n - j) (by omega)
      have h3 := o2 (n - (j + 1)) (by omega)
      have e : n - (j + 1) + 1 = n - j := by omega
      rw [e] at h3
      linarith
  have hhi : ∀ i ≤ n, β i ≤ (Z : ℝ) := fun i hi => by
    have h := hhi' (n - i) (by omega)
    rwa [show n - (n - i) = i by omega] at h
  have wδ : Wt (q₀ : ℝ) 2 (1 / (winG M m : ℝ)) := (Wt.one q1).div (wnat _ a3)
  have wv' : ∀ i ≤ n, Wt (q₀ : ℝ) 1 (v i 2) := fun i hi => (wv i hi 2).base pG a3
  have wa : ∀ i ≤ n, Wt (q₀ : ℝ) 3 (a i) := fun i hi => by
    rw [ha i]; exact (wv' i hi).sub wδ
  have wb : ∀ i ≤ n, Wt (q₀ : ℝ) 3 (b i) := fun i hi => by
    rw [hb i]; exact (wv' i hi).add wδ
  have w4 : Wt (q₀ : ℝ) 1 4 := by
    have h := wnat 4 (by push_cast; exact a6)
    push_cast at h
    exact h
  have wZ : Wt (q₀ : ℝ) 1 (Z : ℝ) := wnat Z a4
  have wβ : ∀ i ≤ n, Wt (q₀ : ℝ) 10 (β i) := fun i hi => by
    rcases Nat.lt_or_ge i n with hlt | hge
    · rw [(o3 i hlt).1]
      exact ((wb i hi).add (((wa (i + 1) hlt).sub (wb i hi)).div w4)).mono q1 (by norm_num)
    · obtain rfl : i = n := by omega
      rw [βn]
      exact wZ.mono q1 (by norm_num)
  have wα : ∀ i ≤ n, Wt (q₀ : ℝ) 10 (α i) := fun i hi => by
    cases i with
    | zero =>
      rw [α0]
      exact wZ.neg.mono q1 (by norm_num)
    | succ i =>
      rw [(o3 i hi).2]
      exact ((wa (i + 1) hi).sub (((wa (i + 1) hi).sub (wb i (by omega))).div w4)).mono q1
        (by norm_num)
  -- the bands are displacements
  have Kb0 : 0 ≤ Kb := by
    have key : ∀ x y : ℝ, 0 ≤ y → 0 ≤ x * y * x := fun x y hy => by
      nlinarith [mul_nonneg hy (sq_nonneg x)]
    rw [hKb]
    unfold bandC' bandC
    exact key _ _ (by positivity)
  have hKb' : Kb ≤ Real.exp (Kb ^ 2) := by
    have := Real.add_one_le_exp (Kb ^ 2)
    nlinarith [sq_nonneg (Kb - 1), sq_nonneg Kb]
  have bands' : ∀ i < n, ∃ Γ : Set (Sp 2), Γ ⊆ closedBall (0 : Sp 2) (r : ℝ) ∧ interior Γ = ∅ ∧
      IsMove Kb (closedBall (0 : Sp 2) (r : ℝ)) Γ S'.space (β i) (α (i + 1)) := by
    intro i hi
    have bd := bands i hi
    have oi := ord i hi.le
    have oi' := ord (i + 1) hi
    have η0 : 0 < (a (i + 1) - b i) / 4 := by
      have := o2 i hi
      linarith
    have XS : H '' (P.space ∩ wall (closedBall (0 : Sp 2) (r : ℝ)) (b i) (a (i + 1))) ⊆
        S₁.space := by
      rw [s1]; exact image_mono inter_subset_left
    have hY : ∀ x : Sp 3, b i + (a (i + 1) - b i) / 4 ≤ x 2 →
        x 2 ≤ a (i + 1) - (a (i + 1) - b i) / 4 → (x ∈ S'.space ↔
          x ∈ H '' (P.space ∩ wall (closedBall (0 : Sp 2) (r : ℝ)) (b i) (a (i + 1)))) := by
      intro x h1 h2
      rw [← (o3 i hi).1] at h1
      rw [← (o3 i hi).2] at h2
      rw [mid i hi x h1 h2]
      constructor
      · intro hx
        rw [s1] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        have e := hH2 p (hP hp)
        exact ⟨p, ⟨hp, (hP hp).1, by rw [← e]; linarith, by rw [← e]; linarith⟩, rfl⟩
      · exact fun hx => XS hx
    have mv := bd.isMove hKb' hY
    rw [← (o3 i hi).1, ← (o3 i hi).2] at mv
    refine ⟨_, fun p hp => ?_, bd.interior_curve η0 ?_, mv⟩
    · obtain ⟨p', hp', e⟩ := hp
      have h := (dH.mapsTo (hP hp'.1)).1
      rw [e, hor_emb] at h
      exact h
    · have h := interior_mono XS
      rw [sides.interior_eq_empty] at h
      exact subset_empty_iff.1 h
  -- the chain of cores
  obtain ⟨L, dL, rL, -, hc⟩ := exists_tower_chain (k₀ := 10) g₁ q1 rc σ'.sub
    (by linarith [g₁.card]) (by unfold coordW; norm_num) cC vC hC t1 hI' ord o2 hlo hhi
    (fun i hi => fl i (hI' i hi)) rem
    (fun i hi => ⟨wα i hi, (wa i hi).mono q1 (by norm_num), (wb i hi).mono q1 (by norm_num),
      wβ i hi⟩)
    (fun i hi hiI => ⟨sect S₁.space (a i), ina i hi hiI⟩) bands'
  rw [α0, βn, Nat.floor_natCast] at hc
  -- the bound for `S'`, then for `S₁`
  have fill := HasCores.filled (nB := 1 + ((2 * (n + 1) : ℕ) : ℝ) * (5 * N₁ + 1)) g₁ σ' s'i t1 r0'
    hq (fun s hs => wT s (σ'.sub hs)) (fun _ => Wt.zero q1) (wnat r a5) wZ.neg wZ dL rL
    (by gcongr; exact g₁.card) (by positivity) Kb0 hc
  have fin := last _ fill
  have cI : I.card ≤ n + 1 := by
    have hsub : I ⊆ Finset.range (n + 1) := fun i hi =>
      Finset.mem_range.2 (by have := hI' i hi; omega)
    simpa using Finset.card_le_card hsub
  subst hKb hq₀ hN₁ hR₁
  exact ⟨n, I.card, H, T₁, S₁, h1, cI, dH, hH2, g₁, t1, σ₁, s1, s1i, fin⟩

/-- **Steps 3, 4 and 5 of Section 4 of [Alex], for an arrangement in general position.** The
sheared sphere `S₁ = H(P)` is filled with an explicit constant, which depends on `M`, on the
number `m` of planes, on the box and on `Q`. -/
theorem exists_tower_filled {ι : Type} [Fintype ι] {A : ι → Fin 4 → ℤ} {M : ℕ} (hM : 1 ≤ M)
    (hA : ∀ i k, |(A i k : ℝ)| ≤ M) {r Z : ℕ} (hr : r ≤ M) (hZ : Z ≤ M) (r0 : 0 < r)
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
    ∃ (n c : ℕ) (H : Sp 3 → Sp 3) (T₁ S₁ : SimplicialComplex ℝ (Sp 3)),
      n + 1 ≤ Fintype.card ι ^ 3 ∧ c ≤ n + 1 ∧
      IsDist (towR (winN (Fintype.card ι)) (winR M (Fintype.card ι))
          (1 / winG M (Fintype.card ι)) n) H
        (wall (closedBall (0 : Sp 2) r) (-Z) Z) (wall (closedBall (0 : Sp 2) r) (-Z) Z) ∧
      (∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, H x 2 = x 2) ∧
      Good T₁ (imgN Q (towR (winN (Fintype.card ι)) (winR M (Fintype.card ι))
          (1 / winG M (Fintype.card ι)) n))
        (towR (winN (Fintype.card ι)) (winR M (Fintype.card ι))
          (1 / winG M (Fintype.card ι)) n * (96 * (48 * Q ^ 6) ^ 5)) ∧
      T₁.space = wall (closedBall (0 : Sp 2) r) (-Z) Z ∧
      IsSphCx T₁ S₁ ∧ S₁.space = H '' P.space ∧ S₁.space ⊆ interior T₁.space ∧
      Filled (Dbl ℝ) (bdConst (imgN Q (towR (winN (Fintype.card ι)) (winR M (Fintype.card ι))
          (1 / winG M (Fintype.card ι)) n)))
        (Real.exp (40000200 * imgN Q (towR (winN (Fintype.card ι)) (winR M (Fintype.card ι))
          (1 / winG M (Fintype.card ι)) n) ^ 2 * c) * towerConst M (Fintype.card ι) r Z Q n)
        (inside S₁.space) S₁.space :=
  (exists_tower_remove hM hA hr hZ hX hW hH hT₀ sph hP cP hQ hQn hQR).filled r0
    ((Nat.cast_nonneg _).trans hQR) (hP.trans interior_subset)

end DetCofPos.Alexander
