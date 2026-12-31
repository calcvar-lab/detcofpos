import DetCofPos.Selection

/-!
# Three intermediate statements

Each `…Statement` below is a proposition. Each one is proved in this project.

* `RTFillingStatement`: the reduction to the extension estimate (`th:rt` in the article), proved in
  `DetCofPos/RT/Theorem.lean`.
* `CTFillingStatement`: the contraction estimate, proved in `DetCofPos/CT/Theorem.lean`.
* `AnnulusStatement`: charts of the regions between nested spheres, proved in
  `DetCofPos/Annulus/Statement.lean`. The final theorems use the variant of
  `DetCofPos/Sel/ChartSel.lean`.

In every statement the constant is quantified before the map `h`. This is the uniformity on which
the final argument rests.
-/

open MeasureTheory Set Geometry
open scoped ENNReal NNReal

namespace DetCofPos

/-- **Theorem 1.1 of [RT].** This is the statement; the proof is `rtFilling`, in
`DetCofPos/RT/Theorem.lean`. There is `C_* ≥ 1`, depending only on `p` and `q`, such that, if `W`
satisfies (1) with constant `C_F` and (2), and if `Φ_N (C_* C_F (2 + b), δ) < ∞` for some `N ≥ 1`
and some `δ ∈ ]0, 1[`, with `b = B W (F)`, then `B W (F) = W (F)`. -/
def RTFillingStatement : Prop :=
  ∀ (p : ℝ) (sc : CofExp) (q : ℝ), 3 < p → 0 < q → ∃ Cs : ℝ≥0, 1 ≤ Cs ∧
    ∀ (W : M3 → ℝ≥0∞) (F : M3) (CF : ℝ≥0), Measurable[borel M3] W → 0 < F.det → 1 ≤ CF →
      (∀ G, 1 + H p sc q G ≤ CF * (1 + W (F * G)) ∧ 1 + W (F * G) ≤ CF * (1 + H p sc q G)) →
      (∀ ζ : W1p 3 3 (ENNReal.ofReal p) unitQ, IsW1p0 ζ → W F ≤ cellEnergy W F ζ) →
      (∃ N : ℕ, 1 ≤ N ∧ ∃ δ ∈ Ioo (0 : ℝ) 1, PhiN p sc q N (Cs * CF * (2 + relB p W F)) δ < ⊤) →
      relB p W F = W F

/-- **Theorem 1.2 of [CT].** This is the statement; the proof is `ctFilling`, in
`DetCofPos/CT/Theorem.lean`. For `b ∈ ]1, b_*[` and `M ≥ 1` there is `C ≥ 1`, depending only on
`p, q, b, M`, such that `J (h) ≤ C T` for every `T > 0` and every `h ∈ V(T)` that has a system of
spheres of type `(b, M)`. -/
def CTFillingStatement : Prop :=
  ∀ (p : ℝ) (sc : CofExp) (q : ℝ), Regime p sc q → ∀ b ∈ Ioo 1 (bStar p sc q), ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ≥0, 1 ≤ C ∧
    ∀ T : ℝ≥0, 0 < T → ∀ h ∈ VClass p sc q T (1 / 1000), Nonempty (SphereSystem h.toFun b M) →
      fillJ p sc q h ≤ C * T

/-- **Proposition 5.1 of [v2]**, proved in `DetCofPos/Annulus/Statement.lean`. If the inner balls of
the spheres of Theorem 2.1, with the unit metric, have charts of cost at most `exp (C₂ N_k²)`, then
the regions between the spheres have charts with `log D'_k ≤ C₃ (1 + N_k + N_{k+1})²` and
`log D'_* ≤ C₃ (1 + N_0)²`. The constant `C₃` depends on `p, q, T` and on the constants `C₁, C₂` of
the two hypotheses, not on `h`. The proof gives a constant that depends only on `C₁` and `C₂`. -/
def AnnulusStatement : Prop :=
  ∀ (p : ℝ) (sc : CofExp) (q : ℝ), Regime p sc q → ∀ T : ℝ≥0, 1 ≤ T → ∀ C₁ C₂ : ℝ, 1 ≤ C₁ → 1 ≤ C₂ → ∃ C₃ : ℝ, 1 ≤ C₃ ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), ∀ Z : Selection p sc q C₁ h.toFun,
      (∀ k, HasUnitChart (Z.ball k) (Real.exp (C₂ * Z.N k ^ 2))) →
      ∃ A : AnnulusCharts Z.S, (∀ k, Real.log (A.D k) ≤ C₃ * (1 + Z.N k + Z.N (k + 1)) ^ 2) ∧
        Real.log A.Ds ≤ C₃ * (1 + Z.N 0) ^ 2

end DetCofPos
