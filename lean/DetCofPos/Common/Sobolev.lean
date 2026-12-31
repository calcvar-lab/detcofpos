import Mathlib

/-!
# Sobolev maps and weak convergence (copied definitions)

Definitions copied unchanged, up to the namespace, from two Lean projects of the authors:

* `Sp`, `Tgt`, `Mat`, `cube`, `HasWeakGrad`, `W1p`: `Homogenization/Basic.lean` of the
  formalization of *Homogenization of nonconvex unbounded integrals beyond convex growth*
  (Apache License 2.0, see `NOTICE`);
* `WeakLpTendsto`, `WeakW1pTendsto`: `BenBelgacemBennequin/IntroStatement.lean` of the public
  repository `calcvar-lab/membrane-det-positive`.
-/

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal

namespace DetCofPos

/-- The physical space `ℝᴺ`. -/
abbrev Sp (N : ℕ) := Fin N → ℝ
/-- The target space `ℝᵐ`. -/
abbrev Tgt (m : ℕ) := Fin m → ℝ
/-- The space of `m × N` matrices, realized as linear maps `ℝᴺ → ℝᵐ`. -/
abbrev Mat (m N : ℕ) := Sp N →L[ℝ] Tgt m

variable {N m : ℕ}

/-- The open cube `Q_ρ(x) = x + ρ Y`, `Y = ]-1/2,1/2[ᴺ`. -/
def cube (ρ : ℝ) (x : Sp N) : Set (Sp N) :=
  Set.pi univ fun i => Ioo (x i - ρ / 2) (x i + ρ / 2)

/-- `g` is a weak gradient of `φ` on the open set `U`:
`∫ φ ∂ᵥψ = -∫ ψ (g·v)` for all `ψ ∈ C_c^∞(U)` and all directions `v`. -/
def HasWeakGrad (U : Set (Sp N)) (φ : Sp N → Tgt m) (g : Sp N → Mat m N) : Prop :=
  ∀ ψ : Sp N → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    ∀ v : Sp N, ∫ y, fderiv ℝ ψ y v • φ y = -∫ y, ψ y • g y v

/-- An element of `W^{1,p}(Ω;ℝᵐ)`: a function with a weak gradient, both in `Lᵖ(Ω)`. -/
structure W1p (N m : ℕ) (p : ℝ≥0∞) (Ω : Set (Sp N)) where
  toFun : Sp N → Tgt m
  grad : Sp N → Mat m N
  memLp : MemLp toFun p (volume.restrict Ω)
  memLp_grad : MemLp grad p (volume.restrict Ω)
  weak : HasWeakGrad Ω toFun grad

/-- Weak convergence in `Lᵖ(Ω;E)`, `1 < p < ∞`: testing against `L^{p'}(Ω;E*)`. -/
def WeakLpTendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞)
    (Ω : Set (Sp N)) (f : ℕ → Sp N → E) (g : Sp N → E) : Prop :=
  ∀ (q : ℝ≥0∞) (ℓ : Sp N → (E →L[ℝ] ℝ)), p⁻¹ + q⁻¹ = 1 → MemLp ℓ q (volume.restrict Ω) →
    Tendsto (fun n => ∫ x in Ω, ℓ x (f n x)) atTop (𝓝 (∫ x in Ω, ℓ x (g x)))

/-- Weak convergence `uₙ ⇀ u` in `W^{1,p}(Ω;ℝᵐ)`. -/
def WeakW1pTendsto (p : ℝ≥0∞) (Ω : Set (Sp N)) (u : ℕ → W1p N m p Ω) (v : W1p N m p Ω) : Prop :=
  WeakLpTendsto p Ω (fun n => (u n).toFun) v.toFun ∧
    WeakLpTendsto p Ω (fun n => (u n).grad) v.grad

end DetCofPos
