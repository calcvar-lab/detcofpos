import DetCofPos.Spheres

/-!
# Polyhedral balls, constructible complexes and charts for the unit metric

Definitions of Sections 3 and 4 of [v2]. A triangulated polyhedron is a finite
`Geometry.SimplicialComplex` in a real vector space. Every abstract finite complex has such a
realization, so the restriction is only a matter of presentation.

* `PLHomeo f P Q`: `f` is a piecewise affine homeomorphism of the compact polyhedron `P` onto `Q`.
* `IsPLBall K`: `K` is a simplicial PL ball of dimension three.
* `unitEDist K`: the intrinsic distance for which every simplex of `K` is regular of side one.
* `HasUnitChart K Λ`: `K` has a PL chart on the fixed regular tetrahedron, of *cost* at most `Λ`.
* `Constructible`: constructible complexes. The index is the number of vertices of the facets,
  hence the dimension plus one.
* `CondC B M`: the condition `(𝒞)` of [v2, 4.1] with at most `M` tetrahedra.
-/

open Set Geometry
open scoped ENNReal

namespace DetCofPos

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- `P` is a finite union of convex polytopes on each of which `f` is affine. -/
def PLOn (f : E → F) (P : Set E) : Prop :=
  ∃ 𝒬 : Finset (Finset E), P = ⋃ s ∈ 𝒬, convexHull ℝ (s : Set E) ∧
    ∀ s ∈ 𝒬, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))

/-- `f` is a PL homeomorphism of the compact polyhedron `P` onto `Q`. -/
def PLHomeo (f : E → F) (P : Set E) (Q : Set F) : Prop :=
  PLOn f P ∧ InjOn f P ∧ f '' P = Q

/-- The fixed regular tetrahedron `D`, with vertices `0`, `(1,1,0)`, `(1,0,1)`, `(0,1,1)`. -/
def tetD : Set (Sp 3) :=
  convexHull ℝ {(0 : Sp 3), ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]}

/-- A simplicial PL ball of dimension three. -/
def IsPLBall (K : SimplicialComplex ℝ E) : Prop :=
  K.faces.Finite ∧ ∃ f : E → Sp 3, PLHomeo f K.space tetD

/-- A polyhedral sphere in `ℝ³`. -/
def IsPLSphere (S : Set (Sp 3)) : Prop := ∃ f : Sp 3 → Sp 3, PLHomeo f S (frontier tetD)

/-! ## Counting -/

/-- The number `t` of tetrahedra. -/
noncomputable def numTetra (K : SimplicialComplex ℝ E) : ℕ := {s ∈ K.faces | s.card = 4}.ncard

/-- The boundary triangles: the triangles contained in exactly one tetrahedron. -/
def bdryTri (K : SimplicialComplex ℝ E) : Set (Finset E) :=
  {s ∈ K.faces | s.card = 3 ∧ {t ∈ K.faces | t.card = 4 ∧ s ⊆ t}.ncard = 1}

/-- The faces of the boundary complex `∂K`. -/
def bdryFaces (K : SimplicialComplex ℝ E) : Set (Finset E) :=
  {t | t.Nonempty ∧ ∃ s ∈ bdryTri K, t ⊆ s}

/-- The number `s` of tetrahedra of `K ∪ (v * ∂K)`: the tetrahedra of `K` and one for each boundary
triangle. -/
noncomputable def numSphere (K : SimplicialComplex ℝ E) : ℕ := numTetra K + (bdryTri K).ncard

/-- `s ≤ 5 t`. -/
theorem numSphere_le (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    numSphere K ≤ 5 * numTetra K := by
  classical
  have hT : {s ∈ K.faces | s.card = 4}.Finite := hK.subset fun _ h => h.1
  have hsub : bdryTri K ⊆ ↑(hT.toFinset.biUnion fun t => t.powersetCard 3) := by
    intro s hs
    obtain ⟨t, ht⟩ := Set.ncard_eq_one.1 hs.2.2
    have htm : t ∈ {t ∈ K.faces | t.card = 4 ∧ s ⊆ t} := by rw [ht]; rfl
    simp only [Finset.coe_biUnion, mem_iUnion, Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨t, hT.mem_toFinset.2 ⟨htm.1, htm.2.1⟩, htm.2.2, hs.2.1⟩
  have h1 : (bdryTri K).ncard ≤ numTetra K * 4 := by
    refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset, numTetra, Set.ncard_eq_toFinset_card _ hT]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun t ht => ?_
    rw [Finset.card_powersetCard, ((hT.mem_toFinset.1 ht).2 : t.card = 4)]
    decide
  rw [numSphere]; omega

/-! ## Subcomplexes -/

/-- `A` is a union of closed simplices of `K`. -/
def IsUnionOfFaces (K : SimplicialComplex ℝ E) (A : Set E) : Prop :=
  ∀ x ∈ A, ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧ convexHull ℝ (s : Set E) ⊆ A

/-- The subcomplex of the simplices of `K` contained in `A`. -/
def restrict (K : SimplicialComplex ℝ E) (A : Set E) : SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | convexHull ℝ (s : Set E) ⊆ A}
  isRelLowerSet_faces := fun _ hs => ⟨K.nonempty_of_mem_faces hs.1, fun _ hts ht =>
    ⟨K.down_closed hs.1 hts ht, (convexHull_mono (Finset.coe_subset.2 hts)).trans hs.2⟩⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

theorem restrict_space {K : SimplicialComplex ℝ E} {A : Set E} (hA : IsUnionOfFaces K A) :
    (restrict K A).space = A := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩; exact hs.2 hx
  · intro hx
    obtain ⟨s, hs, hxs, hsA⟩ := hA x hx
    exact ⟨s, ⟨hs, hsA⟩, hxs⟩

theorem restrict_finite {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (A : Set E) :
    (restrict K A).faces.Finite := hK.subset fun _ hs => hs.1

theorem numTetra_restrict_le {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (A : Set E) :
    numTetra (restrict K A) ≤ numTetra K :=
  Set.ncard_le_ncard (fun _ hs => ⟨hs.1.1, hs.2⟩) (hK.subset fun _ hs => hs.1)

/-! ## The unit metric and the charts -/

/-- `w` are barycentric coordinates of `x` in the simplex with vertices `s`. -/
def IsBary (s : Finset E) (w : E → ℝ) (x : E) : Prop :=
  (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x

/-- The distance, in the regular simplex of side one, of two points given by their barycentric
coordinates. -/
noncomputable def simplexDist (s : Finset E) (w w' : E → ℝ) : ℝ :=
  √(1 / 2 * ∑ v ∈ s, (w v - w' v) ^ 2)

/-- `L` is the length of a chain from `x` to `y` whose consecutive points lie in a common simplex
of `K`, each simplex being regular of side one. -/
inductive UnitChain (K : SimplicialComplex ℝ E) : E → E → ℝ → Prop
  | nil {x : E} (hx : x ∈ K.space) : UnitChain K x x 0
  | cons {x y z : E} {L : ℝ} {s : Finset E} {w w' : E → ℝ} (h : UnitChain K x y L)
      (hs : s ∈ K.faces) (hy : IsBary s w y) (hz : IsBary s w' z) :
      UnitChain K x z (L + simplexDist s w w')

/-- The intrinsic distance of `K` for which every simplex is regular of side one. -/
noncomputable def unitEDist (K : SimplicialComplex ℝ E) (x y : E) : ℝ≥0∞ :=
  ⨅ (L : ℝ) (_ : UnitChain K x y L), ENNReal.ofReal L

/-- `K` has a PL chart on the regular tetrahedron `tetD` of cost at most `Λ`: a homeomorphism
affine on at most `Λ` convex polytopes, each contained in a simplex of `K`, and with both Lipschitz
constants at most `Λ` for the unit metric of `K` and the Euclidean distance of `tetD`. -/
def HasUnitChart (K : SimplicialComplex ℝ E) (Λ : ℝ) : Prop :=
  ∃ (g : E → Sp 3) (𝒬 : Finset (Finset E)),
    (𝒬.card : ℝ) ≤ Λ ∧ K.space = ⋃ s ∈ 𝒬, convexHull ℝ (s : Set E) ∧
    (∀ s ∈ 𝒬, (∃ σ ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E)) ∧
      ∃ A : E →ᵃ[ℝ] Sp 3, EqOn g A (convexHull ℝ (s : Set E))) ∧
    InjOn g K.space ∧ g '' K.space = tetD ∧
    ∀ x ∈ K.space, ∀ y ∈ K.space,
      ENNReal.ofReal (eN (g x - g y)) ≤ ENNReal.ofReal Λ * unitEDist K x y ∧
      unitEDist K x y ≤ ENNReal.ofReal Λ * ENNReal.ofReal (eN (g x - g y))

theorem HasUnitChart.mono {K : SimplicialComplex ℝ E} {Λ Λ' : ℝ} (h : HasUnitChart K Λ)
    (hΛ : Λ ≤ Λ') : HasUnitChart K Λ' := by
  obtain ⟨g, 𝒬, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨g, 𝒬, h1.trans hΛ, h2, h3, h4, h5, fun x hx y hy => ?_⟩
  have := ENNReal.ofReal_le_ofReal hΛ
  exact ⟨(h6 x hx y hy).1.trans (by gcongr), (h6 x hx y hy).2.trans (by gcongr)⟩

/-! ## Constructible complexes and the condition `(𝒞)` -/

/-- `Constructible n K`: the set of faces `K` is a constructible complex whose facets have `n`
vertices. A simplex is constructible, and so is the union of two constructible complexes with
`n + 1` vertices in each facet, if their intersection is constructible with `n` vertices in each
facet. In dimension zero (`n = 1`) these are the nonempty finite sets of points. -/
inductive Constructible {V : Type*} : ℕ → Set (Finset V) → Prop
  | simplex (s : Finset V) : Constructible s.card {t | t ⊆ s ∧ t.Nonempty}
  | union {n : ℕ} {K L : Set (Finset V)} (hK : Constructible (n + 1) K)
      (hL : Constructible (n + 1) L) (hKL : Constructible n (K ∩ L)) : Constructible (n + 1) (K ∪ L)

/-- A simplex of `B`, in `E × {0}`. -/
def cellB (s : Finset E) : Set (E × ℝ) := {z | z.1 ∈ convexHull ℝ (s : Set E) ∧ z.2 = 0}

/-- The truncated cone `{λ_v ≤ 1/2}` over a simplex of `∂B`, with apex `v = (0, 1)`. -/
def cellC (s : Finset E) : Set (E × ℝ) :=
  (fun y : E × ℝ => ((1 - y.2) • y.1, y.2)) '' (convexHull ℝ (s : Set E) ×ˢ Icc 0 (1 / 2))

/-- The face `{λ_v = 1/2}` of the truncated cone. -/
def cellT (s : Finset E) : Set (E × ℝ) :=
  (fun x : E => ((1 / 2 : ℝ) • x, (1 / 2 : ℝ))) '' convexHull ℝ (s : Set E)

/-- The ball `X = (B ∪ v * ∂B) \ {λ_v > 1/2}`. -/
def ballX (B : SimplicialComplex ℝ E) : Set (E × ℝ) :=
  (⋃ s ∈ B.faces, cellB s) ∪ ⋃ s ∈ bdryFaces B, cellC s

/-- The initial cells of `X`, of every dimension. -/
def initialCells (B : SimplicialComplex ℝ E) : Set (Set (E × ℝ)) :=
  {c | (∃ s ∈ B.faces, c = cellB s) ∨ ∃ s ∈ bdryFaces B, c = cellC s ∨ c = cellT s}

/-- The initial cells of dimension three: the tetrahedra of `B` and the truncated tetrahedra. -/
def initialCells3 (B : SimplicialComplex ℝ E) : Set (Set (E × ℝ)) :=
  {c | (∃ s ∈ B.faces, s.card = 4 ∧ c = cellB s) ∨ ∃ s ∈ bdryTri B, c = cellC s}

/-- **The condition `(𝒞)` of [v2, 4.1]**: `X` has a simplicial PL subdivision `𝒮` with at most `M`
tetrahedra, constructible on `X` and on each initial cell of dimension three. As in the note, a
subdivision is allowed to use a PL identification `θ` of `𝒮` with `X` that respects the initial
cells. -/
def CondC (B : SimplicialComplex ℝ E) (M : ℝ) : Prop :=
  ∃ (d : ℕ) (𝒮 : SimplicialComplex ℝ (Fin d → ℝ)) (θ : (Fin d → ℝ) → E × ℝ),
    𝒮.faces.Finite ∧ PLHomeo θ 𝒮.space (ballX B) ∧
    (∀ c ∈ initialCells B, IsUnionOfFaces 𝒮 (𝒮.space ∩ θ ⁻¹' c)) ∧
    Constructible 4 𝒮.faces ∧
    (∀ c ∈ initialCells3 B,
      Constructible 4 {s ∈ 𝒮.faces | θ '' convexHull ℝ (s : Set (Fin d → ℝ)) ⊆ c}) ∧
    (numTetra 𝒮 : ℝ) ≤ M

end DetCofPos
