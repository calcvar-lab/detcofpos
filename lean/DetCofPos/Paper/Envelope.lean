import DetCofPos.Paper.Laminate
import Mathlib.Analysis.Convex.Continuous

/-!
# Properties of the cell value

This file is `co:envelope`. Under the growth condition, `p > 3` and `2/s + 1/q < 1`:

* `relB_eq_cellZ`: `B W = Z_p W` on `GL⁺(3)`;
* `cellZ_locLip`: `Z_p W` is locally Lipschitz on `GL⁺(3)`;
* `cellZ_lsc`: `Z_p W` is lower semicontinuous on all matrices;
* `le_cellZ`: every function below `W` which satisfies the quasiconvexity inequality is below
  `Z_p W`.

`envelope` collects the three parts of the statement. `cellZ_eq_add` writes `Z_p W (F)` with the
integrals of `W (F + ∇ζ)`.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞}

/-! ## The two cell values -/

/-- **Part (i) of `co:envelope`.** -/
theorem relB_eq_cellZ (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) {F : M3} (hF : 0 < F.det) :
    relB p W F = cellZ p W F := by
  have hp1 : 1 < p := by linarith [hreg.three_lt]
  rw [← cellB_eq_relB hp1 W hF.ne']
  have h := relaxed_eq hreg hW isOpen_unitQ isBounded_unitQ (linW hp1 F)
  rw [energy_linW] at h
  exact h

/-! ## The largest function below `W` -/

theorem exists_isW1p0_mul (hp : 3 < p) (F : M3) {Z : W1p 3 3 (ENNReal.ofReal p) unitQ}
    (hZ : IsW1p0 Z) : ∃ Z' : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 Z' ∧
      ∀ x ∈ unitQ, gradM Z' x = F * gradM Z x := by
  obtain ⟨ζ, hζ, -⟩ := exists_zeroMap hp isOpen_unitQ.measurableSet hZ
  have h := hζ.comp_clm (by linarith) (toL F)
  refine ⟨h.toW1p isBounded_unitQ unitQ, h.isW1p0 hp isBounded_unitQ Subset.rfl isOpen_unitQ
    isBounded_unitQ, fun x hx => ?_⟩
  rw [gradM_eq_mt]
  change mt ((toL F).comp (unitQ.indicator Z.grad x)) = _
  rw [indicator_of_mem hx, mt_comp', mt_toL, gradM_eq_mt]

/-- The cell value, with the integrals of `W (F + ∇ζ)`. -/
theorem cellZ_eq_add (hp : 3 < p) (W : M3 → ℝ≥0∞) {F : M3} (hF : 0 < F.det) :
    cellZ p W F = ⨅ (Z : W1p 3 3 (ENNReal.ofReal p) unitQ) (_ : IsW1p0 Z),
      ∫⁻ x in unitQ, W (F + gradM Z x) := by
  refine le_antisymm (le_iInf₂ fun Z hZ => ?_) (le_iInf₂ fun Z hZ => ?_)
  · obtain ⟨Z', h1, h2⟩ := exists_isW1p0_mul hp F⁻¹ hZ
    refine (iInf₂_le Z' h1).trans (le_of_eq ?_)
    refine setLIntegral_congr_fun isOpen_unitQ.measurableSet fun x hx => ?_
    rw [h2 x hx, Matrix.mul_add, mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hF.ne'.isUnit, Matrix.one_mul]
  · obtain ⟨Z', h1, h2⟩ := exists_isW1p0_mul hp F hZ
    refine (iInf₂_le Z' h1).trans (le_of_eq ?_)
    refine setLIntegral_congr_fun isOpen_unitQ.measurableSet fun x hx => ?_
    rw [h2 x hx, Matrix.mul_add, mul_one]

/-- **Part (iii) of `co:envelope`.** -/
theorem le_cellZ (hp : 3 < p) (hW : Bounds p sc q W) {g : M3 → ℝ≥0∞} (hgW : ∀ A, g A ≤ W A)
    (hg : ∀ F : M3, 0 < F.det → ∀ Z : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 Z →
      g F ≤ ∫⁻ x in unitQ, g (F + gradM Z x)) (F : M3) : g F ≤ cellZ p W F := by
  by_cases hF : 0 < F.det
  · rw [cellZ_eq_add hp W hF]
    exact le_iInf₂ fun Z hZ => (hg F hF Z hZ).trans (lintegral_mono fun x => hgW _)
  · obtain ⟨hWm, c₀, C₀, hc, h⟩ := hW
    rw [cellZ_of_nonpos hp hc h hWm hF]; exact le_top

/-! ## The Lipschitz estimate -/

/-- The matrix with the entry `1` at `(i,k)` and `0` elsewhere. -/
def unitE (i k : Fin 3) : M3 := colM (Pi.single i 1) k

theorem unitE_apply (i k i' k' : Fin 3) : unitE i k i' k' = if i' = i ∧ k' = k then 1 else 0 := by
  simp only [unitE, colM, Matrix.of_apply, Pi.single_apply]
  by_cases h1 : k' = k <;> by_cases h2 : i' = i <;> simp [h1, h2]

/-- `Z_p W` is bounded near a matrix of `GL⁺(3)`. -/
theorem exists_local_bound (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) {F : M3} (hF : 0 < F.det) :
    ∃ r > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ A : M3, (∀ i k, |A i k - F i k| < 2 * r) →
      0 < A.det ∧ cellZ p W A ≤ ENNReal.ofReal M := by
  have hp0 : 0 ≤ p := by linarith [hreg.three_lt]
  obtain ⟨-, c₀, C₀, -, h⟩ := bounds_cellZ hreg.three_lt hreg.2.1 hW
  have ho : IsOpen {A : M3 | 0 < A.det} := isOpen_lt continuous_const continuous_id.matrix_det
  have hev : ∀ᶠ A in 𝓝 F, 0 < A.det ∧ H p sc q A ≤ H p sc q F + 1 :=
    (show ∀ᶠ A in 𝓝 F, 0 < A.det from ho.mem_nhds hF).and (H_near hp0 hF)
  have hev' : {A : Fin 3 → Fin 3 → ℝ | 0 < Matrix.det (Matrix.of A) ∧
      H p sc q (Matrix.of A) ≤ H p sc q F + 1} ∈ 𝓝 (fun i k => F i k) := hev
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hev'
  have hT : (C₀ : ℝ≥0∞) * (1 + (H p sc q F + 1)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.add_ne_top.2 ⟨?_, ENNReal.one_ne_top⟩⟩)
    rw [H_of_pos hF]; exact ENNReal.ofReal_ne_top
  refine ⟨ε / 2, half_pos hε, ((C₀ : ℝ≥0∞) * (1 + (H p sc q F + 1))).toReal, ENNReal.toReal_nonneg,
    fun A hA => ?_⟩
  have hA' : (fun i k => A i k) ∈ ball (fun i k => F i k) ε := by
    rw [mem_ball, dist_pi_lt_iff hε]
    refine fun i => (dist_pi_lt_iff hε).2 fun k => ?_
    rw [Real.dist_eq]; linarith [hA i k]
  obtain ⟨h1, h2⟩ := hb hA'
  refine ⟨h1, ?_⟩
  rw [ENNReal.ofReal_toReal hT]
  refine le_trans le_add_self ((h A).2.trans ?_)
  gcongr
  exact h2

/-- The Lipschitz estimate in one entry. -/
theorem lip_entry (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) {F : M3} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ A : M3, (∀ i k, |A i k - F i k| < 2 * r) →
      0 < A.det ∧ cellZ p W A ≤ ENNReal.ofReal M) (hM0 : 0 ≤ M) {A : M3}
    (hA : ∀ i k, |A i k - F i k| < r / 4) (i k : Fin 3) {t : ℝ} (ht : |t| < r / 2) :
    |(cellZ p W (A + t • unitE i k)).toReal - (cellZ p W A).toReal| ≤ 4 * M / r * |t| := by
  set f : ℝ → ℝ := fun s => (cellZ p W (A + s • unitE i k)).toReal with hf
  have hnear : ∀ s, |s| < r → ∀ i' k', |(A + s • unitE i k) i' k' - F i' k'| < 2 * r := by
    intro s hs i' k'
    rw [Matrix.add_apply, Matrix.smul_apply, unitE_apply, smul_eq_mul]
    have h1 := abs_lt.1 (hA i' k')
    have h2 := abs_lt.1 hs
    rw [abs_lt]
    split_ifs <;> constructor <;> linarith
  have hfin : ∀ s, |s| < r → cellZ p W (A + s • unitE i k) ≠ ⊤ := fun s hs =>
    ((hM _ (hnear s hs)).2.trans_lt ENNReal.ofReal_lt_top).ne
  have hball : ∀ {s : ℝ}, s ∈ ball (0 : ℝ) r ↔ |s| < r := by
    intro s; rw [mem_ball_zero_iff, Real.norm_eq_abs]
  have hconv : ConvexOn ℝ (ball (0 : ℝ) r) f := by
    refine convexOn_iff_forall_pos.2 ⟨convex_ball _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have hz : a • x + b • y ∈ ball (0 : ℝ) r := convex_ball _ _ hx hy ha.le hb.le hab
    have e : ∀ s : ℝ, colM ((y - x) • Pi.single i 1) k = (y - x) • unitE i k := fun _ => by
      ext i' k'
      simp only [colM, unitE, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    have h := cellZ_convex_col hreg hW (hM _ (hnear _ (hball.1 hz))).1 ((y - x) • Pi.single i 1) k
      ha (show a < 1 by linarith)
    have hb' : 1 - a = b := by linarith
    have e1 : A + (a • x + b • y) • unitE i k + (a - 1) • colM ((y - x) • Pi.single i 1) k =
        A + x • unitE i k := by
      rw [e 0, smul_smul, add_assoc, ← add_smul]; congr 2
      simp only [smul_eq_mul]; rw [← hb']; ring
    have e2 : A + (a • x + b • y) • unitE i k + a • colM ((y - x) • Pi.single i 1) k =
        A + y • unitE i k := by
      rw [e 0, smul_smul, add_assoc, ← add_smul]; congr 2
      simp only [smul_eq_mul]; rw [← hb']; ring
    rw [e1, e2, hb'] at h
    have hx' := hfin x (hball.1 hx)
    have hy' := hfin y (hball.1 hy)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx',
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy'⟩) h
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx')
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy'), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le] at h2
  have hlip := hconv.lipschitzOnWith_of_abs_le (half_pos hr) (M := M) fun s hs => by
    rw [Real.dist_eq, sub_zero] at hs
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal hM0 (hM _ (hnear s hs)).2
  have h1 := hlip.dist_le_mul t (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith) 0
    (by rw [mem_ball_zero_iff, norm_zero]; linarith)
  rw [Real.dist_eq, Real.dist_eq, sub_zero, Real.coe_toNNReal _ (by positivity)] at h1
  have e0 : f 0 = (cellZ p W A).toReal := by simp [hf]
  rw [e0] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp; ring

/-- **`Z_p W` is locally Lipschitz on `GL⁺(3)`.** The norm is the Frobenius norm. -/
theorem cellZ_locLip (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) {F : M3} (hF : 0 < F.det) :
    ∃ r > 0, ∃ L : ℝ, ∀ A B : M3, frob (A - F) < r → frob (B - F) < r →
      0 < A.det ∧ 0 < B.det ∧ cellZ p W A ≠ ⊤ ∧ cellZ p W B ≠ ⊤ ∧
        |(cellZ p W A).toReal - (cellZ p W B).toReal| ≤ L * frob (A - B) := by
  classical
  obtain ⟨r, hr, M, hM0, hM⟩ := exists_local_bound hreg hW hF
  refine ⟨r / 4, by positivity, 9 * (4 * M / r), fun A B hA hB => ?_⟩
  have near : ∀ {A : M3}, frob (A - F) < r / 4 → ∀ i k, |A i k - F i k| < r / 4 := fun h i k =>
    (abs_le_frob _ i k).trans_lt h
  have hA' := near hA
  have hB' := near hB
  have a1 := hM A fun i k => (hA' i k).trans (by linarith)
  have b1 := hM B fun i k => (hB' i k).trans (by linarith)
  refine ⟨a1.1, b1.1, (a1.2.trans_lt ENNReal.ofReal_lt_top).ne,
    (b1.2.trans_lt ENNReal.ofReal_lt_top).ne, ?_⟩
  -- the entries are changed one after the other
  set K := 4 * M / r with hK
  have hK0 : 0 ≤ K := by positivity
  set G : Finset (Fin 3 × Fin 3) → M3 := fun s =>
    Matrix.of fun i k => if (i, k) ∈ s then A i k else B i k with hG
  have key : ∀ s : Finset (Fin 3 × Fin 3),
      |(cellZ p W (G s)).toReal - (cellZ p W B).toReal| ≤ s.card * (K * frob (A - B)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : G ∅ = B := by ext i k; simp [hG]
      simp [this]
    | insert z s hz ih =>
      have hGs : ∀ i k, |G s i k - F i k| < r / 4 := fun i k => by
        simp only [hG, Matrix.of_apply]; split_ifs; exacts [hA' i k, hB' i k]
      have e : G (insert z s) = G s + (A z.1 z.2 - B z.1 z.2) • unitE z.1 z.2 := by
        ext i k
        rw [Matrix.add_apply, Matrix.smul_apply, unitE_apply, smul_eq_mul]
        simp only [hG, Matrix.of_apply, Finset.mem_insert]
        by_cases h : (i, k) = z
        · subst h; simp [hz]
        · have h' : ¬(i = z.1 ∧ k = z.2) := fun h2 => h (Prod.ext h2.1 h2.2)
          simp [h, h']
      have ht : |A z.1 z.2 - B z.1 z.2| < r / 2 := by
        have h1 := abs_lt.1 (hA' z.1 z.2)
        have h2 := abs_lt.1 (hB' z.1 z.2)
        rw [abs_lt]; constructor <;> linarith
      have h1 := lip_entry hreg hW hr hM hM0 hGs z.1 z.2 ht
      rw [← e] at h1
      have h2 : |A z.1 z.2 - B z.1 z.2| ≤ frob (A - B) := abs_le_frob (A - B) z.1 z.2
      have h3 := mul_le_mul_of_nonneg_left h2 hK0
      rw [Finset.card_insert_of_notMem hz]
      push_cast
      have h4 := abs_sub_le (cellZ p W (G (insert z s))).toReal (cellZ p W (G s)).toReal
        (cellZ p W B).toReal
      linarith
  have h := key Finset.univ
  have e : G Finset.univ = A := by ext i k; simp [hG]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  push_cast; ring

/-! ## Lower semicontinuity -/

/-- `H` tends to infinity at the matrices with nonpositive determinant. -/
theorem H_far (hq : 0 < q) {F : M3} (hF : ¬ 0 < F.det) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ A in 𝓝 F, ENNReal.ofReal t < H p sc q A := by
  set δ : ℝ := (t + 1) ^ (-(1 / q)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by linarith) _
  have hd : Continuous fun A : M3 => A.det := continuous_id.matrix_det
  filter_upwards [hd.continuousAt.eventually_lt_const (show F.det < δ by linarith)] with A hA
  by_cases hA' : 0 < A.det
  · rw [H_of_pos hA']
    have h1 : δ ^ (-q) < A.det ^ (-q) := Real.rpow_lt_rpow_of_neg hA' hA (by linarith)
    have h2 : δ ^ (-q) = t + 1 := by
      rw [hδ, ← Real.rpow_mul (by linarith), show -(1 / q) * -q = 1 by field_simp, Real.rpow_one]
    have h3 := Real.rpow_nonneg (frob_nonneg A) p
    have h4 := Real.rpow_nonneg (cofN_nonneg A) (sc : ℝ)
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).2 ?_
    rw [Hr]; linarith
  · rw [H_of_nonpos hA']; exact ENNReal.ofReal_lt_top

/-- **`Z_p W` is lower semicontinuous** on the space of all matrices. -/
theorem cellZ_lsc (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) : LowerSemicontinuous (cellZ p W) := by
  intro F t ht
  by_cases hF : 0 < F.det
  · obtain ⟨r, hr, L, hL⟩ := cellZ_locLip hreg hW hF
    have hfr : Continuous fun A : M3 => frob (A - F) :=
      continuous_frob.comp (continuous_id.sub continuous_const)
    have hz : frob (0 : M3) = 0 := by simp [frob]
    have hf0 : frob (F - F) = 0 := by rw [sub_self, hz]
    have hFt : cellZ p W F ≠ ⊤ := (hL F F (by rwa [hf0]) (by rwa [hf0])).2.2.1
    have htt : t ≠ ⊤ := (ht.trans_le le_top).ne
    have hgap : 0 < (cellZ p W F).toReal - t.toReal :=
      sub_pos.2 (ENNReal.toReal_strict_mono hFt ht)
    have h1 : ∀ᶠ A in 𝓝 F, frob (A - F) < r :=
      hfr.continuousAt.eventually_lt_const (by beta_reduce; rw [hf0]; exact hr)
    have h2 : ∀ᶠ A in 𝓝 F, L * frob (A - F) < (cellZ p W F).toReal - t.toReal :=
      (hfr.const_mul L).continuousAt.eventually_lt_const
        (by beta_reduce; rw [hf0, mul_zero]; exact hgap)
    filter_upwards [h1, h2] with A a1 a2
    obtain ⟨-, -, a3, -, a4⟩ := hL A F a1 (by rwa [hf0])
    refine (ENNReal.toReal_lt_toReal htt a3).1 ?_
    have := (abs_le.1 a4).1
    linarith
  · obtain ⟨-, c₀, C₀, hc, h⟩ := bounds_cellZ hreg.three_lt hreg.2.1 hW
    have hc' : (0 : ℝ) < c₀ := hc
    have htt : t ≠ ⊤ := (ht.trans_le le_top).ne
    set T : ℝ := (1 + t.toReal) / c₀ with hT
    have hT0 : 0 ≤ T := by positivity
    filter_upwards [H_far (p := p) hreg.2.1 hF hT0] with A hA
    by_contra! hle
    have h1 : (c₀ : ℝ≥0∞) * ENNReal.ofReal T < c₀ * (1 + H p sc q A) := by
      refine (ENNReal.mul_lt_mul_iff_right (ENNReal.coe_ne_zero.2 hc.ne') ENNReal.coe_ne_top).2 ?_
      exact hA.trans_le le_add_self
    have h2 : (c₀ : ℝ≥0∞) * ENNReal.ofReal T = 1 + t := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c₀.coe_nonneg, hT,
        mul_div_cancel₀ _ hc'.ne', ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal htt]
    rw [h2] at h1
    exact absurd ((h1.trans_le (h A).1).trans_le (add_le_add le_rfl hle)) (lt_irrefl _)

/-- **`co:envelope`.** Parts (i), (ii) and (iii). In part (iii) the function `g` need not be
measurable. -/
theorem envelope (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) :
    (∀ F : M3, 0 < F.det → relB p W F = cellZ p W F) ∧
    ((∀ F : M3, 0 < F.det → ∃ r > 0, ∃ L : ℝ, ∀ A B : M3, frob (A - F) < r → frob (B - F) < r →
        0 < A.det ∧ 0 < B.det ∧ cellZ p W A ≠ ⊤ ∧ cellZ p W B ≠ ⊤ ∧
          |(cellZ p W A).toReal - (cellZ p W B).toReal| ≤ L * frob (A - B)) ∧
      LowerSemicontinuous (cellZ p W)) ∧
    ∀ g : M3 → ℝ≥0∞, (∀ A, g A ≤ W A) →
      (∀ F : M3, 0 < F.det → ∀ Z : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 Z →
        g F ≤ ∫⁻ x in unitQ, g (F + gradM Z x)) → ∀ F, g F ≤ cellZ p W F :=
  ⟨fun _ hF => relB_eq_cellZ hreg hW hF, ⟨fun _ hF => cellZ_locLip hreg hW hF,
    cellZ_lsc hreg hW⟩, fun _ h1 h2 => le_cellZ hreg.three_lt hW h1 h2⟩

end DetCofPos.Paper
