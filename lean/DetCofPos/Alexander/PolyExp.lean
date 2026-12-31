import DetCofPos.Alexander.ShearFill

/-!
# Polynomial and exponential bounds

Step 6 of Section 4 of [Alex]: the logarithm of the distortion is polynomial.

* `PolyB s f`: `|f| ≤ C s ^ a` for a constant `C` and an exponent `a`. The size `s` is at least `1`.
* `ExpB s f`: `|f| ≤ exp (C s ^ a)`.
* `exists_shearBound_le`: `shearBound M B p ≤ exp (C X ^ a)` if `M`, `B` and `p` are at most `X`,
  with absolute constants `C` and `a`.

The exponents are not computed.
-/

open Set

namespace DetCofPos.Alexander

variable {ι : Type*} {s f g : ι → ℝ}

/-- `f` is bounded by a polynomial in the size `s`. -/
def PolyB (s f : ι → ℝ) : Prop := ∃ (C : ℝ) (a : ℕ), 0 ≤ C ∧ ∀ i, |f i| ≤ C * s i ^ a

/-- `f` is bounded by the exponential of a polynomial in the size `s`. -/
def ExpB (s f : ι → ℝ) : Prop := ∃ (C : ℝ) (a : ℕ), 0 ≤ C ∧ ∀ i, |f i| ≤ Real.exp (C * s i ^ a)

namespace PolyB

theorem const (c : ℝ) : PolyB s fun _ => c :=
  ⟨|c|, 0, abs_nonneg c, fun i => by simp⟩

theorem of_le (h : PolyB s g) (hf : ∀ i, |f i| ≤ |g i|) : PolyB s f := by
  obtain ⟨C, a, hC, h⟩ := h
  exact ⟨C, a, hC, fun i => (hf i).trans (h i)⟩

theorem size (hf : ∀ i, |f i| ≤ s i) : PolyB s f :=
  ⟨1, 1, zero_le_one, fun i => by simpa using hf i⟩

theorem mul (hf : PolyB s f) (hg : PolyB s g) : PolyB s fun i => f i * g i := by
  obtain ⟨C, a, hC, hf⟩ := hf
  obtain ⟨D, b, hD, hg⟩ := hg
  refine ⟨C * D, a + b, mul_nonneg hC hD, fun i => ?_⟩
  rw [abs_mul, pow_add]
  calc _ ≤ (C * s i ^ a) * (D * s i ^ b) :=
        mul_le_mul (hf i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))
    _ = _ := by ring

theorem add (hs : ∀ i, 1 ≤ s i) (hf : PolyB s f) (hg : PolyB s g) :
    PolyB s fun i => f i + g i := by
  obtain ⟨C, a, hC, hf⟩ := hf
  obtain ⟨D, b, hD, hg⟩ := hg
  refine ⟨C + D, a + b, add_nonneg hC hD, fun i => ?_⟩
  have h1 : s i ^ a ≤ s i ^ (a + b) := pow_le_pow_right₀ (hs i) (by omega)
  have h2 : s i ^ b ≤ s i ^ (a + b) := pow_le_pow_right₀ (hs i) (by omega)
  calc _ ≤ |f i| + |g i| := abs_add_le _ _
    _ ≤ C * s i ^ a + D * s i ^ b := add_le_add (hf i) (hg i)
    _ ≤ C * s i ^ (a + b) + D * s i ^ (a + b) := by gcongr
    _ = _ := by ring

theorem pow (hf : PolyB s f) (k : ℕ) : PolyB s fun i => f i ^ k := by
  obtain ⟨C, a, hC, hf⟩ := hf
  refine ⟨C ^ k, a * k, pow_nonneg hC k, fun i => ?_⟩
  rw [abs_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf i) k

theorem max (hs : ∀ i, 1 ≤ s i) (hf : PolyB s f) (hg : PolyB s g) :
    PolyB s fun i => Max.max (f i) (g i) := by
  have h1 : PolyB s fun i => |f i| := hf.of_le fun i => (abs_abs _).le
  have h2 : PolyB s fun i => |g i| := hg.of_le fun i => (abs_abs _).le
  refine (h1.add hs h2).of_le fun i => ?_
  have a1 := abs_nonneg (f i)
  have a2 := abs_nonneg (g i)
  rw [abs_of_nonneg (add_nonneg a1 a2)]
  exact abs_max_le_max_abs_abs.trans (max_le (by linarith) (by linarith))

theorem ceil (hs : ∀ i, 1 ≤ s i) (hf : PolyB s f) : PolyB s fun i => ((⌈f i⌉₊ : ℕ) : ℝ) := by
  have h1 : PolyB s fun i => |f i| := hf.of_le fun i => (abs_abs _).le
  refine (h1.add hs (const 1)).of_le fun i => ?_
  have a1 := abs_nonneg (f i)
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by linarith)]
  exact (Nat.cast_le.2 (Nat.ceil_mono (le_abs_self _))).trans (Nat.ceil_lt_add_one a1).le

theorem expB (hf : PolyB s f) : ExpB s f := by
  obtain ⟨C, a, hC, h⟩ := hf
  exact ⟨C, a, hC, fun i => (h i).trans ((by linarith : _ ≤ C * s i ^ a + 1).trans
    (Real.add_one_le_exp _))⟩

theorem exp (hf : PolyB s f) : ExpB s fun i => Real.exp (f i) := by
  obtain ⟨C, a, hC, h⟩ := hf
  exact ⟨C, a, hC, fun i => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (h i))⟩

end PolyB

theorem ExpB.mul (hs : ∀ i, 1 ≤ s i) (hf : ExpB s f) (hg : ExpB s g) :
    ExpB s fun i => f i * g i := by
  obtain ⟨C, a, hC, hf⟩ := hf
  obtain ⟨D, b, hD, hg⟩ := hg
  refine ⟨C + D, a + b, add_nonneg hC hD, fun i => ?_⟩
  have h1 : s i ^ a ≤ s i ^ (a + b) := pow_le_pow_right₀ (hs i) (by omega)
  have h2 : s i ^ b ≤ s i ^ (a + b) := pow_le_pow_right₀ (hs i) (by omega)
  rw [abs_mul]
  calc _ ≤ Real.exp (C * s i ^ a) * Real.exp (D * s i ^ b) :=
        mul_le_mul (hf i) (hg i) (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (C * s i ^ a + D * s i ^ b) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by
      calc _ ≤ C * s i ^ (a + b) + D * s i ^ (a + b) := by gcongr
        _ = _ := by ring)

/-- Bounds for expressions built with sums, products, powers and maxima. -/
local macro "poly" hs:term : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible exact PolyB.const _
    | with_reducible refine PolyB.add $hs ?_ ?_
    | with_reducible refine PolyB.mul ?_ ?_
    | with_reducible refine PolyB.pow ?_ _
    | with_reducible refine PolyB.max $hs ?_ ?_
    | with_reducible refine PolyB.ceil $hs ?_)

section Constants

variable (hs : ∀ i, 1 ≤ s i)

include hs

section Windows

variable {N R₀ G : ι → ℝ} (hN : PolyB s N) (hR : PolyB s R₀) (hG : PolyB s G)

include hN hR hG

omit hs in
theorem polyB_slabConst : PolyB s fun i => slabConst (N i) (R₀ i) (1 / G i) := by
  simp only [slabConst, one_div, div_inv_eq_mul]
  exact hN.mul ((((PolyB.const _).mul (hR.pow 3)).mul hG).pow 4)

theorem polyB_winConst : PolyB s fun i => winConst (N i) (R₀ i) (1 / G i) := by
  have h := polyB_slabConst hN hR hG
  simp only [winConst]
  have h2 : PolyB s fun i => 2 * R₀ i / (1 / G i) := by
    simp only [one_div, div_inv_eq_mul]; poly hs
  poly hs

theorem polyB_bandC' : PolyB s fun i => bandC' (N i) (R₀ i) (1 / G i) := by
  have h := polyB_slabConst hN hR hG
  have h' := polyB_winConst hs hN hR hG
  simp only [bandC', bandC]
  have h2 : PolyB s fun i => 4 * R₀ i / (1 / G i) := by
    simp only [one_div, div_inv_eq_mul]; poly hs
  poly hs

theorem polyB_towR {n : ι → ℕ} (hn : PolyB s fun i => (n i : ℝ)) :
    PolyB s fun i => towR (N i) (R₀ i) (1 / G i) (n i) := by
  have h := polyB_winConst hs hN hR hG
  have h' := polyB_bandC' hs hN hR hG
  simp only [towR]
  poly hs

end Windows

theorem polyB_imgN {Q R : ι → ℝ} (hQ : PolyB s Q) (hR : PolyB s R) :
    PolyB s fun i => imgN (Q i) (R i) := by
  simp only [imgN]
  poly hs

theorem polyB_towQ {Q N : ι → ℝ} (k : ℕ) {n : ι → ℕ} (hQ : PolyB s Q) (hN : PolyB s N)
    (hn : PolyB s fun i => (n i : ℝ)) : PolyB s fun i => towQ (Q i) k (N i) (n i) := by
  simp only [towQ, towN, bandN, div_eq_mul_inv]
  poly hs

section Chain

variable {q nL N R N' : ι → ℝ} (kL : ℕ) (hq : PolyB s q) (hnL : PolyB s nL) (hN : PolyB s N)
  (hR : PolyB s R) (hN' : PolyB s N')

include hq hnL hN

theorem polyB_chQ₁ : PolyB s fun i => chQ₁ (q i) (nL i) (N i) kL := by
  simp only [chQ₁, div_eq_mul_inv]
  poly hs

include hR

theorem polyB_chQ₂ : PolyB s fun i => chQ₂ (q i) (nL i) (N i) (R i) kL := by
  have h := polyB_chQ₁ hs kL hq hnL hN
  have h' := polyB_imgN hs h hR
  simp only [chQ₂]
  poly hs

include hN'

theorem polyB_chN₃ (κ j : ℕ) {M' : ι → ℕ} (hM' : PolyB s fun i => (M' i : ℝ)) :
    PolyB s fun i => chN₃ (q i) (nL i) (N i) (R i) (N' i) kL κ j (M' i) := by
  have h := polyB_chQ₁ hs kL hq hnL hN
  have h' := polyB_imgN hs h hR
  have h2 := polyB_chQ₂ hs kL hq hnL hN hR
  simp only [chN₃]
  refine polyB_imgN hs ?_ (PolyB.const 1)
  simp only [chQ₃, div_eq_mul_inv]
  poly hs

theorem expB_coresConst (κ j : ℕ) {M' : ι → ℕ} (hM' : PolyB s fun i => (M' i : ℝ)) :
    ExpB s fun i => coresConst (q i) (nL i) (N i) (R i) (N' i) kL κ j (M' i) := by
  have h := polyB_chN₃ hs kL hq hnL hN hR hN' κ j hM'
  have e1 : ExpB s fun i => bdConst (N i) := by
    simp only [bdConst]
    exact ((PolyB.const _).expB).mul hs (PolyB.exp (by poly hs))
  have e2 : ExpB s fun i =>
      Real.exp (160001800 * chN₃ (q i) (nL i) (N i) (R i) (N' i) kL κ j (M' i) ^ 3) :=
    PolyB.exp (by poly hs)
  have e3 : ExpB s fun i => R i * chN₃ (q i) (nL i) (N i) (R i) (N' i) kL κ j (M' i) :=
    (hR.mul h).expB
  simp only [coresConst]
  have c : ∀ x : ℝ, ExpB s fun _ => x := fun x => (PolyB.const x).expB
  exact ((c _).mul hs (e1.mul hs ((e2.mul hs e3).mul hs (c _)))).mul hs (e2.mul hs e3)

end Chain

section Sphere

variable {M m : ι → ℕ} (hM : PolyB s fun i => (M i : ℝ)) (hm : PolyB s fun i => (m i : ℝ))

omit hs in
theorem PolyB.natCast {f g : ι → ℕ} (h : PolyB s fun i => (g i : ℝ)) (e : ∀ i, f i = g i) :
    PolyB s fun i => (f i : ℝ) := by
  have : f = g := funext e
  rwa [this]

include hM hm

theorem polyB_winD : PolyB s fun i => (winD (M i) (m i) : ℝ) := by
  simp only [winD, winM, winE, winA, winJ]
  push_cast
  poly hs

theorem polyB_winG : PolyB s fun i => (winG (M i) (m i) : ℝ) := by
  have h := polyB_winD hs hM hm
  simp only [winG]
  push_cast
  poly hs

theorem polyB_winR : PolyB s fun i => (winR (M i) (m i) : ℝ) := by
  have h := polyB_winD hs hM hm
  simp only [winR]
  push_cast
  poly hs

omit hM in
theorem polyB_winN : PolyB s fun i => (winN (m i) : ℝ) := by
  simp only [winN]
  push_cast
  poly hs

theorem polyB_towR_win {n : ι → ℕ} (hn : PolyB s fun i => (n i : ℝ)) :
    PolyB s fun i => towR (winN (m i)) (winR (M i) (m i)) (1 / winG (M i) (m i)) (n i) :=
  polyB_towR hs (polyB_winN hs hm) (polyB_winR hs hM hm) (polyB_winG hs hM hm) hn

theorem expB_towerConst {r Z n : ι → ℕ} {Q : ι → ℝ} (hr : PolyB s fun i => (r i : ℝ))
    (hZ : PolyB s fun i => (Z i : ℝ)) (hn : PolyB s fun i => (n i : ℝ)) (hQ : PolyB s Q) :
    ExpB s fun i => towerConst (M i) (m i) (r i) (Z i) (Q i) (n i) := by
  have h1 := polyB_towR_win hs hM hm hn
  have h2 := polyB_imgN hs hQ h1
  have h3 := polyB_winG hs hM hm
  have h4 := polyB_bandC' hs (polyB_winN hs hm) (polyB_winR hs hM hm) h3
  have h5 : PolyB s fun i => (twQ (M i) (m i) (r i) (Z i) (Q i) (n i) : ℝ) := by
    simp only [twQ]
    poly hs
  simp only [towerConst]
  refine expB_coresConst hs _ h5 ?_ h2 ?_ h4 _ _ ?_
  · push_cast
    poly hs
  · push_cast
    poly hs
  · push_cast
    poly hs

end Sphere

section Shear

variable {M B p : ι → ℕ} (hM : PolyB s fun i => (M i : ℝ)) (hB : PolyB s fun i => (B i : ℝ))
  (hp : PolyB s fun i => (p i : ℝ))

include hp

theorem polyB_shJ : PolyB s fun i => (shJ (8 * p i) : ℝ) := by
  simp only [shJ]
  push_cast
  poly hs

include hB

theorem polyB_shZ : PolyB s fun i => (shZ (8 * p i) (B i) : ℝ) := by
  have h := polyB_shJ hs hp
  simp only [shZ]
  push_cast
  poly hs

include hM

theorem polyB_shR : PolyB s fun i => (shR (M i) (8 * p i) (B i) : ℝ) := by
  have h := polyB_shJ hs hp
  have h' := polyB_shZ hs hB hp
  simp only [shR]
  push_cast
  poly hs

theorem expB_shearConst {n c : ι → ℕ} (hn : PolyB s fun i => (n i : ℝ))
    (hc : PolyB s fun i => (c i : ℝ)) :
    ExpB s fun i => shearConst (M i) (B i) (p i) (n i) (c i) := by
  have h1 := polyB_shJ hs hp
  have h2 := polyB_shZ hs hB hp
  have h3 := polyB_shR hs hM hB hp
  have hm : PolyB s fun i => ((8 * p i + 2 + 6 : ℕ) : ℝ) := by
    push_cast
    poly hs
  have g := polyB_winG hs h3 hm
  have r := polyB_winR hs h3 hm
  have t := polyB_towR_win hs h3 hm hn
  have hQ : PolyB s fun i => shQ (M i) (B i) (p i) := by
    simp only [shQ]
    have k : PolyB s fun i => (((8 * p i + 2 + 6) ^ 3 : ℕ) : ℝ) := by
      push_cast
      poly hs
    refine PolyB.max hs (PolyB.max hs
      (polyB_towQ hs _ g (polyB_winN hs hm) k) ?_) r
    poly hs
  have h := polyB_imgN hs hQ t
  simp only [shearConst]
  exact ((PolyB.exp (by poly hs)).mul hs (expB_towerConst hs h3 hm h3 h2 hn hQ)).mul hs
    (PolyB.expB (by poly hs))

end Shear

end Constants

/-- **The constant of `shear_filled` is the exponential of a polynomial.** The constants `C` and
`a` are absolute. -/
theorem exists_shearBound_le : ∃ (C : ℝ) (a : ℕ), 0 ≤ C ∧ ∀ (M B p : ℕ) (X : ℝ), 1 ≤ X →
    (M : ℝ) ≤ X → (B : ℝ) ≤ X → (p : ℝ) ≤ X → shearBound M B p ≤ Real.exp (C * X ^ a) := by
  let ι := {x : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℝ // 1 ≤ x.2 ∧ (x.1.1 : ℝ) ≤ x.2 ∧ (x.1.2.1 : ℝ) ≤ x.2 ∧
    (x.1.2.2.1 : ℝ) ≤ x.2 ∧ x.1.2.2.2.1 ≤ (8 * x.1.2.2.1 + 2 + 6) ^ 3 ∧
    x.1.2.2.2.2 ≤ (8 * x.1.2.2.1 + 2 + 6) ^ 3}
  let s : ι → ℝ := fun x => x.1.2
  have hs : ∀ i, 1 ≤ s i := fun i => i.2.1
  have nat : ∀ {f : ι → ℕ}, (∀ i, (f i : ℝ) ≤ s i) → PolyB s fun i => (f i : ℝ) := fun h =>
    PolyB.size fun i => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact h i
  have hM : PolyB s fun i => (i.1.1.1 : ℝ) := nat fun i => i.2.2.1
  have hB : PolyB s fun i => (i.1.1.2.1 : ℝ) := nat fun i => i.2.2.2.1
  have hp : PolyB s fun i => (i.1.1.2.2.1 : ℝ) := nat fun i => i.2.2.2.2.1
  have hm : PolyB s fun i => ((8 * (i.1.1.2.2.1 : ℝ) + 2 + 6) ^ 3) := by poly hs
  have le : ∀ {f : ι → ℕ}, (∀ i, f i ≤ (8 * i.1.1.2.2.1 + 2 + 6) ^ 3) →
      PolyB s fun i => (f i : ℝ) := fun h => hm.of_le fun i => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
    exact_mod_cast h i
  have hn : PolyB s fun i => (i.1.1.2.2.2.1 : ℝ) := le fun i => i.2.2.2.2.2.1
  have hc : PolyB s fun i => (i.1.1.2.2.2.2 : ℝ) := le fun i => i.2.2.2.2.2.2
  have h1 := expB_shearConst hs hM hB hp hn hc
  have h2 : ExpB s fun i => (8 * (i.1.1.2.2.1 : ℝ) + 2 + 6) ^ 3 *
      ((8 * (i.1.1.2.2.1 : ℝ) + 2 + 6) ^ 3 + 1) := PolyB.expB (by poly hs)
  obtain ⟨C, a, hC, h⟩ := h2.mul hs h1
  refine ⟨C, a, hC, fun M B p X hX h3 h4 h5 => ?_⟩
  obtain ⟨m, hmd⟩ : ∃ m : ℕ, m = (8 * p + 2 + 6) ^ 3 := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hmd]; positivity
  have key : ∀ n ∈ Finset.range m, ∀ c ∈ Finset.range (m + 1),
      |shearConst M B p n c| ≤ Real.exp (C * X ^ a) / (m * (m + 1)) := by
    intro n hn c hc
    have := h ⟨((M, B, p, n, c), X), hX, h3, h4, h5, hmd ▸ (Finset.mem_range.1 hn).le,
      hmd ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)⟩
    have e : (8 * (p : ℝ) + 2 + 6) ^ 3 = m := by rw [hmd]; push_cast; ring
    simp only [e, s] at this
    have m1 : (0 : ℝ) < m * (m + 1) := by positivity
    rw [le_div_iff₀ m1, mul_comm]
    rwa [abs_mul, abs_of_pos m1] at this
  rw [shearBound, ← hmd]
  calc _ ≤ ∑ n ∈ Finset.range m, ∑ c ∈ Finset.range (m + 1),
        Real.exp (C * X ^ a) / (m * (m + 1)) :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun c hc => key n hn c hc
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp

end DetCofPos.Alexander
