import DetCofPos.Alexander.WinBuild
import DetCofPos.Alexander.Straighten

/-!
# Construction of the stack of windows

Step 3 of Section 4 of [Alex]: the stack of windows and bands. Let `A` be an arrangement of planes
with integral coefficients, and let `X` be the box `[-r, r]² × [-Z, Z]`, a union of closed cells.
Assume that the vertices of the arrangement in `X`, of height in `]-Z, Z[`, are in the interior
of `X`, and that their heights are pairwise distinct. There is one window for each of these
vertices (`exists_window_at`). The bands between two consecutive windows are triangulated by the
triangulation of the arrangement, which has no vertex in a band. The assumptions `IsTower` hold
for each union of closed cells `S`.

The two assumptions on the vertices are not proved here. They are the general position of Steps 1
and 2 of [Alex].

* `winD_ge`, `win_chain`: inequalities between the constants.
* `exists_tower`: the statement above.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

theorem winD_ge_nat {M : ℕ} (hM : 1 ≤ M) (m : ℕ) : 72 * M ^ 3 ≤ winD M m := by
  have E0 : 0 < winE M m := by
    unfold winE winA
    have : 0 < M ^ 4 := Nat.pow_pos (by omega)
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) this))
      (Nat.succ_pos _)
  have h1 : 12 * M ^ 3 ≤ winM M m := Nat.le_mul_of_pos_right _ E0
  have h2 : winM M m ≤ winM M m ^ 3 := Nat.le_self_pow (by norm_num) _
  unfold winD
  omega

theorem winD_ge {M : ℕ} (hM : 1 ≤ M) (m : ℕ) : 72 * (M : ℝ) ^ 3 ≤ winD M m := by
  exact_mod_cast winD_ge_nat hM m

/-- The constants of a window are increasing. -/
theorem win_chain {M : ℕ} (hM : 1 ≤ M) (m : ℕ) :
    1 ≤ winA M ∧ winA M ≤ winM M m ∧ winM M m ≤ winD M m ∧ 6 * M ^ 3 ≤ winD M m ∧
      winD M m ≤ winG M m ∧ winG M m ≤ winR M m := by
  have M3 : 0 < M ^ 3 := Nat.pow_pos (by omega)
  have M4 : 0 < M ^ 4 := Nat.pow_pos (by omega)
  have h0 := winD_ge_nat hM m
  have h1 : 1 ≤ winA M := by unfold winA; omega
  have h2 : winA M ≤ winE M m := by
    unfold winE
    calc winA M ≤ 2 * winA M := by omega
      _ ≤ 2 * winA M * (winJ m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : winE M m ≤ winM M m := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : winM M m ≤ winD M m := by
    have := Nat.le_self_pow (n := 3) (by norm_num) (winM M m)
    unfold winD
    omega
  have h5 : winD M m ≤ winG M m := by
    have : winD M m ≤ winD M m * (6 * M ^ 3) := Nat.le_mul_of_pos_right _ (by omega)
    unfold winG
    omega
  have h6 : winG M m ≤ winR M m := by
    have D1 : 1 ≤ winD M m := by omega
    have e : winG M m = winD M m * (24 * M ^ 3) := by unfold winG; ring
    have t1 : winD M m * (24 * M ^ 3) ≤ winD M m * winD M m := Nat.mul_le_mul_left _ (by omega)
    have t2 : winD M m * winD M m = winD M m ^ 2 := (pow_two _).symm
    have t3 : winD M m ^ 2 ≤ winD M m ^ 5 := Nat.pow_le_pow_right D1 (by norm_num)
    unfold winR
    omega
  exact ⟨h1, h2.trans (h3), h4, by omega, h5, h6⟩

/-- **The stack of windows.** The last two conclusions are the general position of the square of
each window, as in `exists_window_at`. -/
theorem exists_tower {ι : Type} [Fintype ι] {A : ι → Fin 4 → ℤ} {M : ℕ} (hM : 1 ≤ M)
    (hA : ∀ i k, |(A i k : ℝ)| ≤ M) {r Z : ℕ} (hr : r ≤ M) (hZ : Z ≤ M)
    (hX : ∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, ∀ y, Fc (lin A) (con A) y x →
      y ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z)
    (hW : ∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, IsVx (lin A) (con A) u → |u 2| < Z →
      |u 0| ≤ r - 1 ∧ |u 1| ≤ r - 1)
    (hH : ∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
      ∀ u' ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, IsVx (lin A) (con A) u →
      IsVx (lin A) (con A) u' → |u 2| < Z → u 2 = u' 2 → u = u')
    (hne : ∃ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, IsVx (lin A) (con A) u ∧ |u 2| < Z)
    {S : Set (Sp 3)} (hS : S ⊆ wall (closedBall (0 : Sp 2) r) (-Z) Z)
    (cS : ∀ x ∈ S, ∀ y, Fc (lin A) (con A) y x → y ∈ S) :
    ∃ (n : ℕ) (T : ℕ → SimplicialComplex ℝ (Sp 3)) (T' : SimplicialComplex ℝ (Sp 3))
      (v : ℕ → Sp 3) (q : ℕ → Sp 2),
      IsTower S T (fun _ => T') (winN (Fintype.card ι)) (winR M (Fintype.card ι))
        (1 / winG M (Fintype.card ι)) 0 r v q (fun _ => 1 / winA M)
        (fun i => v i 2 - 1 / winG M (Fintype.card ι))
        (fun i => v i 2 + 1 / winG M (Fintype.card ι)) n ∧
      (∀ i ≤ n, v i ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z ∧ IsVx (lin A) (con A) (v i) ∧
        -Z < v i 2 - 1 / winG M (Fintype.card ι) ∧ v i 2 + 1 / winG M (Fintype.card ι) < Z) ∧
      (∀ u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z, IsVx (lin A) (con A) u → |u 2| < Z →
        ∃ i ≤ n, u = v i) ∧
      (∀ i ≤ n, ∀ s ∈ (T i).faces, ∀ w ∈ s, IsRat (winD M (Fintype.card ι)) w) ∧
      (∀ s ∈ T'.faces, ∀ w ∈ s, IsRat (winD M (Fintype.card ι)) w) ∧
      (∀ i ≤ n, ∀ j, ∃ a b : ℤ, 0 < b ∧ (b : ℝ) ≤ winM M (Fintype.card ι) ∧
        |(a : ℝ)| ≤ winM M (Fintype.card ι) ∧ (b : ℝ) * q i j = a) ∧
      n + 1 ≤ Fintype.card ι ^ 3 ∧
      (∀ i ≤ n, ∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
        (x 2 = v i 2 - 1 / winG M (Fintype.card ι) ∨
          x 2 = v i 2 + 1 / winG M (Fintype.card ι)) →
        ∀ p : Fin 2 × Bool, x p.1.castSucc = q i p.1 + sg p.2 * (1 / winA M) →
        ∃ d d' : Sp 3, Fc (lin A) (con A) (x + d) x ∧ Fc (lin A) (con A) (x + d') x ∧
          (d 1 * d' 2 - d 2 * d' 1 ≠ 0 ∨ d 2 * d' 0 - d 0 * d' 2 ≠ 0 ∨
            d 0 * d' 1 - d 1 * d' 0 ≠ 0)) ∧
      ∀ i ≤ n, ∀ x ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z,
        (x 2 = v i 2 - 1 / winG M (Fintype.card ι) ∨
          x 2 = v i 2 + 1 / winG M (Fintype.card ι)) →
        ∀ ε ε' : Bool, x 0 = q i 0 + sg ε * (1 / winA M) →
        x 1 = q i 1 + sg ε' * (1 / winA M) →
        ∃ ρ > 0, ∀ y, dist y x < ρ → Fc (lin A) (con A) y x := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m := ⟨_, rfl⟩
  rw [hm]
  have kX : IsCompact (wall (closedBall (0 : Sp 2) r) (-Z) Z) :=
    isCompact_wall (isCompact_closedBall _ _) _ _
  have cX : Convex ℝ (wall (closedBall (0 : Sp 2) r) (-Z) Z) :=
    convex_wall (convex_closedBall _ _) _ _
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have M3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ M1
  have MM3 : (M : ℝ) ≤ (M : ℝ) ^ 3 := le_self_pow₀ M1 (by norm_num)
  have ZM : (Z : ℝ) ≤ M := by exact_mod_cast hZ
  -- the constants
  have DM := winD_ge hM m
  have eG : (winG M m : ℝ) = 4 * (winD M m * (6 * (M : ℝ) ^ 3)) := by simp [winG]
  have eR : (winR M m : ℝ) = 96 * (winD M m : ℝ) ^ 5 := by simp [winR]
  generalize hDe : (winD M m : ℝ) = D' at DM eG eR
  generalize hGe : (winG M m : ℝ) = G at eG
  generalize hRe : (winR M m : ℝ) = R₀ at eR
  have D1 : 1 ≤ D' := by linarith
  have G0 : 0 < G := by rw [eG]; positivity
  have GM : 108 * ((M : ℝ) ^ 3 * (M : ℝ) ^ 3) ≤ G := by
    rw [eG]
    nlinarith [mul_le_mul_of_nonneg_right DM (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 3)]
  have RM : (M : ℝ) ≤ R₀ := by
    rw [eR]
    have := le_self_pow₀ D1 (n := 5) (by norm_num)
    linarith
  set δ : ℝ := 1 / G with hδ
  have δ0 : 0 < δ := by positivity
  have δG : G * δ = 1 := by rw [hδ]; field_simp
  have δM : 6 * (M : ℝ) ^ 3 * (6 * (M : ℝ) ^ 3) * (3 * δ) ≤ 1 := by
    rw [← δG]
    nlinarith [mul_le_mul_of_nonneg_right GM δ0.le]
  have δM' : 6 * (M : ℝ) ^ 3 * (2 * δ) ≤ 1 := by
    have : (0 : ℝ) ≤ 6 * (M : ℝ) ^ 3 * δ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right M3 this]
  -- the vertices, ordered by height
  have finV : {u | IsVx (lin A) (con A) u}.Finite := (card_vx (A := A)).1
  set Wf : Finset (Sp 3) := finV.toFinset.filter
    (fun u => u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z ∧ |u 2| < Z) with hWf
  have memW : ∀ u, u ∈ Wf ↔ IsVx (lin A) (con A) u ∧
      u ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z ∧ |u 2| < Z := fun u => by
    rw [hWf, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  have injW : ∀ u ∈ Wf, ∀ u' ∈ Wf, u 2 = u' 2 → u = u' := fun u hu u' hu' e =>
    hH u ((memW u).1 hu).2.1 u' ((memW u').1 hu').2.1 ((memW u).1 hu).1 ((memW u').1 hu').1
      ((memW u).1 hu).2.2 e
  set Hs : Finset ℝ := Wf.image (fun u => u 2) with hHs
  have Hs_ne : Hs.Nonempty := by
    obtain ⟨u, hu, vu, zu⟩ := hne
    exact ⟨u 2, Finset.mem_image.2 ⟨u, (memW u).2 ⟨vu, hu, zu⟩, rfl⟩⟩
  obtain ⟨n, hn⟩ : ∃ n, Hs.card = n + 1 := ⟨Hs.card - 1, by have := Hs_ne.card_pos; omega⟩
  have ex : ∀ k : Fin (n + 1), ∃ u, u ∈ Wf ∧ u 2 = Hs.orderEmbOfFin hn k := fun k => by
    obtain ⟨u, hu, e'⟩ := Finset.mem_image.1 (Hs.orderEmbOfFin_mem hn k)
    exact ⟨u, hu, e'⟩
  have hcard : n + 1 ≤ m ^ 3 :=
    calc n + 1 = Hs.card := hn.symm
      _ ≤ Wf.card := Finset.card_image_le
      _ ≤ finV.toFinset.card := Finset.card_filter_le _ _
      _ = {u | IsVx (lin A) (con A) u}.ncard := (Set.ncard_eq_toFinset_card _ finV).symm
      _ ≤ Fintype.card ι ^ 3 := (card_vx (A := A)).2
      _ = m ^ 3 := by rw [hm]
  choose vf hvf using ex
  set v : ℕ → Sp 3 := fun i => vf ⟨min i n, by omega⟩ with hvdef
  have vW : ∀ i, v i ∈ Wf := fun i => (hvf _).1
  have vlt : ∀ i j, i < j → j ≤ n → v i 2 < v j 2 := fun i j hij hj => by
    rw [hvdef]
    simp only
    rw [(hvf _).2, (hvf _).2]
    exact (Hs.orderEmbOfFin hn).strictMono (Fin.mk_lt_mk.2 (by omega))
  have vle : ∀ i j, i ≤ j → j ≤ n → v i 2 ≤ v j 2 := fun i j hij hj => by
    rcases Nat.lt_or_ge i j with k | k
    · exact (vlt i j k hj).le
    · rw [le_antisymm hij k]
  have surj : ∀ u ∈ Wf, ∃ i ≤ n, u = v i := fun u hu => by
    have hx : u 2 ∈ Set.range (Hs.orderEmbOfFin hn) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.2 ⟨u, hu, rfl⟩
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, Nat.lt_succ_iff.1 k.2, injW u hu _ (vW k) ?_⟩
    have e : (⟨min (k : ℕ) n, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by
      have := k.2
      simp only
      omega)
    rw [hvdef]
    simp only
    rw [e, (hvf k).2, hk]
  have vX : ∀ i, v i ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z := fun i => ((memW _).1 (vW i)).2.1
  have vV : ∀ i, IsVx (lin A) (con A) (v i) := fun i => ((memW _).1 (vW i)).1
  have vZ : ∀ i, |v i 2| < Z := fun i => ((memW _).1 (vW i)).2.2
  have rat : ∀ i, IsRat (6 * (M : ℝ) ^ 3) (v i) := fun i => (vV i).isRat hA
  -- the windows
  have win := fun i => exists_window_at hM hA hr hX (vV i) (hW _ (vX i) (vV i) (vZ i)).1
    (hW _ (vX i) (vV i) (vZ i)).2 (vZ i) fun u hu vu e =>
      hH u hu (v i) (vX i) vu (vV i) (by rw [e]; exact vZ i) e
  choose q T hq using win
  simp only [hm, hDe, hGe, hRe] at hq
  -- the triangulation of the bands
  obtain ⟨T', Ts', Tf', Tc', -, -, Tvx', Tsub'⟩ := exists_arrangement (A := A) M1 hA kX cX hX
  have TX' : ∀ t ∈ T'.faces, ∀ w ∈ t, w ∈ wall (closedBall (0 : Sp 2) r) (-Z) Z :=
    fun t ht w hw => Ts' ▸ T'.convexHull_subset_space ht (subset_convexHull ℝ _ hw)
  have ratT' : ∀ t ∈ T'.faces, ∀ w ∈ t, IsRat D' w := fun t ht w hw =>
    ((Tvx' t ht w hw).isRat hA).mono (by linarith)
  have w0 := (hq 0).1
  -- the heights
  have top : ∀ i, v i 2 + δ < Z := fun i => by
    have g := (rat i).gap_int (k := 2) (z := (Z : ℤ)) (by
      rw [Int.cast_natCast]; exact ne_of_lt (abs_lt.1 (vZ i)).2)
    rw [Int.cast_natCast, abs_sub_comm, abs_of_pos (by linarith [(abs_lt.1 (vZ i)).2])] at g
    have : 6 * (M : ℝ) ^ 3 * (2 * δ) ≤ 6 * (M : ℝ) ^ 3 * (Z - v i 2) := δM'.trans g
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  have bot : ∀ i, -(Z : ℝ) < v i 2 - δ := fun i => by
    have g := (rat i).gap_int (k := 2) (z := -(Z : ℤ)) (by
      rw [Int.cast_neg, Int.cast_natCast]; exact ne_of_gt (abs_lt.1 (vZ i)).1)
    rw [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add,
      abs_of_pos (by linarith [(abs_lt.1 (vZ i)).1])] at g
    have : 6 * (M : ℝ) ^ 3 * (2 * δ) ≤ 6 * (M : ℝ) ^ 3 * (v i 2 + Z) := δM'.trans g
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  have gap : ∀ i, i < n → 3 * δ ≤ v (i + 1) 2 - v i 2 := fun i hi => by
    have lt := vlt i (i + 1) (Nat.lt_succ_self i) hi
    have g := IsRat.gap (rat (i + 1)) (rat i) (k := 2) (ne_of_gt lt)
    rw [abs_of_pos (by linarith)] at g
    exact le_of_mul_le_mul_left (δM.trans g) (by positivity)
  refine ⟨n, T, T', v, q, ⟨fun i _ => (hq i).1, fun i _ => ?_, fun i _ => Tf', fun i _ => ?_,
    fun i hi => ⟨fun t ht => ?_, w0.one_le', δ0, w0.le_one, ?_, fun t ht w hw => ?_⟩,
    fun i hi x hx => ?_, fun i _ t ht w hw => (TX' t ht w hw).1, fun i hi => ?_, fun i _ => ?_⟩,
    fun i _ => ⟨vX i, vV i, bot i, top i⟩, fun u hu vu zu => surj u ((memW u).2 ⟨vu, hu, zu⟩),
    fun i _ => (hq i).2.2.1, ratT', fun i _ => (hq i).2.2.2.2.1, hcard,
    fun i _ => (hq i).2.2.2.2.2.1, fun i _ => (hq i).2.2.2.2.2.2⟩
  · -- the set `S` in a window
    obtain ⟨K, K1, K2⟩ := (hq i).2.2.2.1 S hS cS
    exact ⟨K, K1, fun x _ => by rw [K2]⟩
  · -- the number of simplices of a band
    have e : (Fintype.card ι ^ 3 + 1) ^ 4 ≤ winN m := by
      rw [hm]
      unfold winN
      exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) 3) 1) 4
    exact_mod_cast Tc'.trans e
  · rw [eR]
    exact ctrl_of_rat ht D1 (ratT' t ht)
  · -- the thickness of a band
    have := gap i hi
    linarith
  · -- no vertex in a band
    by_cases hz : |w 2| < Z
    · obtain ⟨k, hk, rfl⟩ := surj w ((memW w).2 ⟨Tvx' t ht w hw, TX' t ht w hw, hz⟩)
      rcases Nat.lt_or_ge i k with c | c
      · right
        have := vle (i + 1) k c hk
        linarith
      · left
        have := vle k i c hi.le
        linarith
    · have wX := TX' t ht w hw
      rcases le_or_gt 0 (w 2) with c | c
      · right
        rw [abs_of_nonneg c] at hz
        linarith [top (i + 1)]
      · left
        rw [abs_of_neg c] at hz
        linarith [bot i]
  · -- a band is covered
    rw [Ts']
    have h1 := hx.2.1
    have h2 := hx.2.2
    beta_reduce at h1 h2
    exact ⟨hx.1, by linarith [bot i], by linarith [top (i + 1)]⟩
  · linarith [bot i, top (i + 1)]
  · -- the set `S` in a band
    obtain ⟨K, K1, K2⟩ := Tsub' S hS cS
    exact ⟨K, fun t ht => ((K1 t).1 ht).1, fun x _ => by rw [K2]⟩

end DetCofPos.Alexander
