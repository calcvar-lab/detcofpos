import DetCofPos.PL
import DetCofPos.Filling

/-!
# The data of Theorem 2.1 and of Proposition 5.1 of [v2]

`Selection p sc q C h` is the conclusion of Theorem 2.1 of [v2] for one map `h`, with a single constant
`C` in all the bounds. It contains everything that the proof of Proposition 5.1 uses. Three parts of
the theorem are not in the structure, because nothing below uses them: the spheres are normal with
the stated weight, they have `O (N_k)` triangles, and `Σ_k` depends only on `K_k`. The triangulation
is recorded on the cube `[-2, 2]³`, without the exterior cone of [v2].

`AnnulusCharts` is the conclusion of Proposition 5.1. The equality `φ_*(S_{0.93}) = S_{0.93}` is
part of the description of these charts in Section 1 of [v2]. It is needed for Proposition 5.3 of
[CT], where it is implicit.
-/

open Set Geometry

namespace DetCofPos

/-- `σ = s (q + 1) / (s + q)`. -/
noncomputable def sigmaR (p : ℝ) (sc : CofExp) (q : ℝ) : ℝ :=
  (sc : ℝ) * (q + 1) / ((sc : ℝ) + q)

/-- `β = 1 - 3 / σ`. -/
noncomputable def betaR (p : ℝ) (sc : CofExp) (q : ℝ) : ℝ := 1 - 3 / sigmaR p sc q

/-- `r_k = 4/5 + 3 / (40 (k + 1))`. -/
noncomputable def rr (k : ℕ) : ℝ := 4 / 5 + 3 / (40 * (k + 1))

/-- `w_k = 6 / (1000 (k + 1)²)`. -/
noncomputable def ww (k : ℕ) : ℝ := 6 / (1000 * (k + 1) ^ 2)

/-- The cube `[-2, 2]³`. -/
def bigCube : Set (Sp 3) := {x | ∀ i, |x i| ≤ 2}

/-- A closed cube of the grid of step `1/n`. -/
def gridCube (n : ℕ) (z : Fin 3 → ℤ) : Set (Sp 3) :=
  {x | ∀ i, (z i : ℝ) / n ≤ x i ∧ x i ≤ ((z i : ℝ) + 1) / n}

/-- A shell of step `1/n`: a finite union of closed cubes of the grid, inside `]-2, 2[³`, whose
complement has exactly two components, one of them bounded. -/
structure IsShell (n : ℕ) (K : Set (Sp 3)) : Prop where
  grid : ∃ Z : Finset (Fin 3 → ℤ), K = ⋃ z ∈ Z, gridCube n z
  subset : K ⊆ interior bigCube
  inner_conn : IsConnected (inner K)
  outer_conn : IsConnected (outer K)

/-- The affine map from the regular simplex of side one onto the simplex of vertices `s` is
`Λ`-bi-Lipschitz. -/
def UnitComparable (s : Finset (Sp 3)) (Λ : ℝ) : Prop :=
  ∀ (w w' : Sp 3 → ℝ) (x x' : Sp 3), IsBary s w x → IsBary s w' x' →
    Λ⁻¹ * simplexDist s w w' ≤ eN (x - x') ∧ eN (x - x') ≤ Λ * simplexDist s w w'

/-- `J` is a PL bicollar of `S` in the interior of `K`, on the outer side for positive parameters,
with bi-Lipschitz constant and number of affine pieces at most `Λ`. -/
structure IsBicollar (S K : Set (Sp 3)) (J : Sp 3 × ℝ → Sp 3) (Λ : ℝ) : Prop where
  zero : ∀ x ∈ S, J (x, 0) = x
  mem : ∀ x ∈ S, ∀ s ∈ Icc (-1 : ℝ) 1, J (x, s) ∈ interior K
  pos : ∀ x ∈ S, ∀ s ∈ Ioc (0 : ℝ) 1, J (x, s) ∈ outer S
  neg : ∀ x ∈ S, ∀ s ∈ Ico (-1 : ℝ) 0, J (x, s) ∈ inner S
  lip : ∀ x ∈ S, ∀ y ∈ S, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    Λ⁻¹ * (eN (x - y) + |s - t|) ≤ eN (J (x, s) - J (y, t)) ∧
      eN (J (x, s) - J (y, t)) ≤ Λ * (eN (x - y) + |s - t|)
  pieces : ∃ 𝒬 : Finset (Finset (Sp 3 × ℝ)), (𝒬.card : ℝ) ≤ Λ ∧
    S ×ˢ Icc (-1 : ℝ) 1 = ⋃ s ∈ 𝒬, convexHull ℝ (s : Set (Sp 3 × ℝ)) ∧
    ∀ s ∈ 𝒬, ∃ A : Sp 3 × ℝ →ᵃ[ℝ] Sp 3, EqOn J A (convexHull ℝ (s : Set (Sp 3 × ℝ)))

/-- **The conclusion of Theorem 2.1 of [v2]** for the map `h`, with constant `C`. -/
structure Selection (p : ℝ) (sc : CofExp) (q C : ℝ) (h : Sp 3 → Sp 3) where
  /-- the inverse steps `n_k` of the grids -/
  n : ℕ → ℕ
  /-- the shells `K_k` -/
  K : ℕ → Set (Sp 3)
  /-- the polyhedral spheres `Σ_k` -/
  S : ℕ → Set (Sp 3)
  /-- the triangulations of the cube adapted to `Σ_k` and to its bicollar -/
  tri : ℕ → SimplicialComplex ℝ (Sp 3)
  /-- the bicollars -/
  J : ℕ → Sp 3 × ℝ → Sp 3
  dyadic : ∀ k, ∃ j : ℕ, n k = 2 ^ j
  n_lower : ∀ k, C⁻¹ * ww k ^ (-(1 / betaR p sc q)) ≤ n k
  n_upper : ∀ k, (n k : ℝ) ≤ C * ww k ^ (-(1 / betaR p sc q))
  shell : ∀ k, IsShell (n k) (K k)
  K_subset : ∀ k, K k ⊆ h '' band (rr k) (ww k)
  nested : ∀ k, h '' sph (4 / 5) ∪ K (k + 1) ⊆ inner (K k)
  sphere : ∀ k, IsPLSphere (S k)
  S_subset : ∀ k, S k ⊆ interior (K k)
  separates : ∀ k, inner (K k) ⊆ inner (S k)
  bicollar : ∀ k, IsBicollar (S k) (K k) (J k) (C * ((4 * n k : ℝ) ^ 3) ^ 14)
  tri_finite : ∀ k, (tri k).faces.Finite
  tri_space : ∀ k, (tri k).space = bigCube
  tri_card : ∀ k, (numTetra (tri k) : ℝ) ≤ C * (4 * n k : ℝ) ^ 3
  tri_metric : ∀ k, ∀ s ∈ (tri k).faces, UnitComparable s (C * ((4 * n k : ℝ) ^ 3) ^ 14)
  tri_ball : ∀ k, IsUnionOfFaces (tri k) (S k ∪ inner (S k))
  tri_sphere : ∀ k, IsUnionOfFaces (tri k) (S k)
  tri_pos : ∀ k, IsUnionOfFaces (tri k) (J k '' (S k ×ˢ Icc 0 1))
  tri_neg : ∀ k, IsUnionOfFaces (tri k) (J k '' (S k ×ˢ Icc (-1) 0))

namespace Selection

variable {p : ℝ} {sc : CofExp} {q C : ℝ} {h : Sp 3 → Sp 3}

/-- `N_k = (4 n_k)³`. -/
noncomputable def N (Z : Selection p sc q C h) (k : ℕ) : ℝ := (4 * Z.n k : ℝ) ^ 3

/-- The triangulated closed inner ball of `Σ_k`. -/
noncomputable def ball (Z : Selection p sc q C h) (k : ℕ) : SimplicialComplex ℝ (Sp 3) :=
  restrict (Z.tri k) (Z.S k ∪ inner (Z.S k))

end Selection

/-- **The conclusion of Proposition 5.1 of [v2]**: charts of the regions between the spheres `S k`,
with `log D'_k ≤ C (1 + N_k + N_{k+1})²` and `log D'_* ≤ C (1 + N_0)²`. -/
structure AnnulusCharts (S : ℕ → Set (Sp 3)) where
  /-- the charts `φ_k` -/
  φ : ℕ → Sp 3 → Sp 3
  /-- the exterior chart `φ_*` -/
  φs : Sp 3 → Sp 3
  /-- the bi-Lipschitz constants `D'_k` -/
  D : ℕ → ℝ
  /-- the bi-Lipschitz constant `D'_*` -/
  Ds : ℝ
  D_one : ∀ k, 1 ≤ D k
  φ_lip : ∀ k, BiLip (D k) (φ k) (gap (S k) (S (k + 1)))
  φ_image : ∀ k, φ k '' gap (S k) (S (k + 1)) = annulus 1 2
  φ_in : ∀ k, φ k '' S (k + 1) = sph 1
  φ_out : ∀ k, φ k '' S k = sph 2
  Ds_one : 1 ≤ Ds
  φs_lip : BiLip Ds φs ({y | eN y ≤ 93 / 100} \ inner (S 0))
  φs_image : φs '' ({y | eN y ≤ 93 / 100} \ inner (S 0)) = annulus (1 / 2) (93 / 100)
  φs_in : φs '' S 0 = sph (1 / 2)
  φs_out : φs '' sph (93 / 100) = sph (93 / 100)

end DetCofPos
