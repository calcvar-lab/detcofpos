import DetCofPos.Density

/-!
# Filling a ball: the class `V(T, δ)`, the value `J` and the bound `Φ_N`

Definitions of Section `sec:extensions` of the article. The shell `{3/4 < |x| < 1}` is `Σ`.

Since `p > 3`, the article uses the continuous representative. Here an element of `W1p` is a
function, so continuity on the open set is part of the definition of *oriented*.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DetCofPos

/-- The open shell `{3/4 < |x| < 1}`. -/
def shellC : Set (Sp 3) := {x | 3 / 4 < eN x ∧ eN x < 1}

/-- The open unit ball. -/
def unitBall : Set (Sp 3) := {x | eN x < 1}

/-- `u` is *oriented* on `Ω`: `u` is the continuous representative and `det ∇u > 0` almost
everywhere in `Ω`. -/
def Oriented {p : ℝ≥0∞} {Ω : Set (Sp 3)} (u : W1p 3 3 p Ω) : Prop :=
  ContinuousOn u.toFun Ω ∧ ∀ᵐ x ∂volume.restrict Ω, 0 < (gradM u x).det

/-- The class `V(T, δ)`: oriented maps `h ∈ W^{1,p}` of the shell with `sup |h - id| ≤ δ` and
`∫ H (∇h) ≤ T`. -/
def VClass (p : ℝ) (sc : CofExp) (q : ℝ) (T : ℝ≥0∞) (δ : ℝ) : Set (W1p 3 3 (ENNReal.ofReal p) shellC) :=
  {h | Oriented h ∧ (∀ x ∈ shellC, eN (h.toFun x - x) ≤ δ) ∧
    ∫⁻ x in shellC, H p sc q (gradM h x) ≤ T}

/-- `g` fills `h`: `g ∈ W^{1,p}(B₁)` is oriented and `g = h` on `{s < |x| < 1}` for some
`s ∈ ]3/4, 1[`. -/
def Fills {p : ℝ≥0∞} (g : W1p 3 3 p unitBall) (h : W1p 3 3 p shellC) : Prop :=
  Oriented g ∧ ∃ s ∈ Ioo (3 / 4 : ℝ) 1, ∀ x, s < eN x → eN x < 1 → g.toFun x = h.toFun x

/-- `J (h)`: the infimum of `∫_{B₁} H (∇g)` over the fillings `g` of `h`, equal to `∞` if there is
no filling. -/
noncomputable def fillJ (p : ℝ) (sc : CofExp) (q : ℝ) (h : W1p 3 3 (ENNReal.ofReal p) shellC) : ℝ≥0∞ :=
  ⨅ (g : W1p 3 3 (ENNReal.ofReal p) unitBall) (_ : Fills g h), ∫⁻ x in unitBall, H p sc q (gradM g x)

/-- An open cube of side `ℓ`, in any position and any orientation. -/
def IsCube (ℓ : ℝ) (D : Set (Sp 3)) : Prop :=
  ∃ (c : Sp 3) (R : M3), R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
    D = (fun y => c + ℓ • R.mulVec y) '' unitQ

/-- The class `V_N(T, δ)`: the energy on every cube of side `1/N` is at most `T N⁻³`. -/
def VNClass (p : ℝ) (sc : CofExp) (q : ℝ) (N : ℕ) (T : ℝ≥0∞) (δ : ℝ) : Set (W1p 3 3 (ENNReal.ofReal p) shellC) :=
  {h ∈ VClass p sc q T δ | ∀ D, IsCube (1 / N) D →
    ∫⁻ x in D ∩ shellC, H p sc q (gradM h x) ≤ T / (N : ℝ≥0∞) ^ 3}

/-- `Φ_N(T, δ)`: the supremum of `J` over `V_N(T, δ)`. -/
noncomputable def PhiN (p : ℝ) (sc : CofExp) (q : ℝ) (N : ℕ) (T : ℝ≥0∞) (δ : ℝ) : ℝ≥0∞ :=
  ⨆ h ∈ VNClass p sc q N T δ, fillJ p sc q h

/-- For `N = 1` the condition on the cubes is contained in `∫ H (∇h) ≤ T`. -/
theorem VNClass_one (p : ℝ) (sc : CofExp) (q : ℝ) (T : ℝ≥0∞) (δ : ℝ) : VNClass p sc q 1 T δ = VClass p sc q T δ := by
  ext h
  refine ⟨fun hh => hh.1, fun hh => ⟨hh, fun D _ => ?_⟩⟩
  simp only [Nat.cast_one, one_pow, div_one]
  exact (lintegral_mono_set inter_subset_right).trans hh.2.2

/-- `Φ_N ≤ Φ₁`. -/
theorem PhiN_le_PhiN_one (p : ℝ) (sc : CofExp) (q : ℝ) (N : ℕ) (T : ℝ≥0∞) (δ : ℝ) :
    PhiN p sc q N T δ ≤ PhiN p sc q 1 T δ := by
  rw [PhiN, PhiN, VNClass_one]
  exact biSup_mono fun h hh => hh.1

/-- `V(T, δ)` increases with `T`. -/
theorem VClass_mono {p : ℝ} {sc : CofExp} {q : ℝ} {T T' : ℝ≥0∞} (hT : T ≤ T') (δ : ℝ) :
    VClass p sc q T δ ⊆ VClass p sc q T' δ := fun _ hh => ⟨hh.1, hh.2.1, hh.2.2.trans hT⟩

end DetCofPos
