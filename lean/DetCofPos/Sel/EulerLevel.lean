import DetCofPos.Sel.Lattice

/-!
# The Euler characteristic of a level surface in the Kuhn triangulation

The simplices of the Kuhn triangulation of `ℤ³` are the translates of 7 edges, 12 triangles and 6
tetrahedra with first vertex `0`. A simplex is mixed for `A` if it has vertices in `A` and outside
`A`. The mixed edges, triangles and tetrahedra are the vertices, the edges and the polygons of a
closed surface `S`. We prove `χ(S) = 2 χ(A)` for every finite set `A`, by counting: `euler_level`.

This is a part of step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

/-- The corner number `i` of the unit cube: the coordinates are the binary digits. -/
def cor (i : Fin 8) : Lat := fun k => if i.1.testBit k.1 then 1 else 0

/-- The second vertices of the edges. -/
def eT : Fin 7 → Fin 8 := ![1, 2, 3, 4, 5, 6, 7]

/-- The second vertices of the triangles. -/
def tT₁ : Fin 12 → Fin 8 := ![1, 1, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6]

/-- The third vertices of the triangles. -/
def tT₂ : Fin 12 → Fin 8 := ![3, 5, 7, 3, 6, 7, 7, 5, 6, 7, 7, 7]

/-- The second vertices of the tetrahedra. -/
def qT₁ : Fin 6 → Fin 8 := ![1, 1, 2, 2, 4, 4]

/-- The third vertices of the tetrahedra. The last vertex is always the corner `7`. -/
def qT₂ : Fin 6 → Fin 8 := ![3, 5, 3, 6, 5, 6]

/-- A function with finite support and its translate have the same sum. -/
theorem finsum_sub_translate {ι : Type*} [Fintype ι] (g : ι → Lat → ℤ) (u : ι → Lat)
    (hg : ∀ i, (Function.support (g i)).Finite) :
    ∑ᶠ x, ∑ i, (g i (x + u i) - g i x) = 0 := by
  have h1 : ∀ i, (Function.support fun x => g i (x + u i)).Finite := fun i =>
    (hg i).preimage (add_left_injective (u i)).injOn
  rw [finsum_sum_comm _ _ fun i _ => ((h1 i).union (hg i)).subset fun x hx => by
    by_contra hcon
    simp only [mem_union, Function.mem_support, not_or, not_not] at hcon
    exact hx (by simp only [hcon.1, hcon.2, sub_zero])]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [finsum_sub_distrib (h1 i) (hg i), sub_eq_zero]
  exact finsum_comp_equiv (Equiv.addRight (u i)) (f := g i)

/-- The indicator of the mixed pairs. -/
def mx₂ (a b : ℤ) : ℤ := 1 - a * b - (1 - a) * (1 - b)

/-- The indicator of the mixed triples. -/
def mx₃ (a b c : ℤ) : ℤ := 1 - a * b * c - (1 - a) * (1 - b) * (1 - c)

/-- The indicator of the mixed quadruples. -/
def mx₄ (a b c d : ℤ) : ℤ := 1 - a * b * c * d - (1 - a) * (1 - b) * (1 - c) * (1 - d)

/-- The contribution of the simplices with first vertex `x` to the Euler characteristic of `A`,
where `b i` is the value of the indicator at the corner `i`. -/
def chiA (b : Fin 8 → ℤ) : ℤ :=
  b 0 - ∑ i, b 0 * b (eT i) + ∑ i, b 0 * b (tT₁ i) * b (tT₂ i) -
    ∑ i, b 0 * b (qT₁ i) * b (qT₂ i) * b 7

/-- The contribution of the simplices with first vertex `x` to the Euler characteristic of `S`. -/
def chiS (b : Fin 8 → ℤ) : ℤ :=
  ∑ i, mx₂ (b 0) (b (eT i)) - ∑ i, mx₃ (b 0) (b (tT₁ i)) (b (tT₂ i)) +
    ∑ i, mx₄ (b 0) (b (qT₁ i)) (b (qT₂ i)) (b 7)

/-- The coefficients of the translations. -/
def cf₁ : Fin 7 → ℤ := ![0, 0, 0, 0, 0, 0, -1]

/-- The coefficients of the translations. -/
def cf₂ : Fin 12 → ℤ := ![0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1]

/-- The coefficients of the translations. -/
def cf₃ : Fin 6 → ℤ := ![-1, -1, -1, -1, -1, -1]

/-- The corner `t - s` for the triangle `(0, s, t)`. -/
def dT : Fin 12 → Fin 8 := ![2, 4, 6, 1, 4, 5, 4, 1, 2, 3, 2, 1]

/-- The corners `b - a` and `c - a` for the tetrahedron `(0, a, b, c)`. -/
def dQ₁ : Fin 6 → Fin 8 := ![2, 4, 1, 4, 1, 2]

/-- The corners `b - a` and `c - a` for the tetrahedron `(0, a, b, c)`. -/
def dQ₂ : Fin 6 → Fin 8 := ![6, 6, 5, 5, 3, 3]

theorem chi_telescope (b : Fin 8 → ℤ) : 2 * chiA b - chiS b =
    (∑ i, cf₁ i * (b (eT i) - b 0) + ∑ i, cf₂ i * (b (tT₁ i) * b (tT₂ i) - b 0 * b (dT i))) +
      ∑ i, cf₃ i * (b (qT₁ i) * b (qT₂ i) * b 7 - b 0 * b (dQ₁ i) * b (dQ₂ i)) := by
  simp only [chiA, chiS, mx₂, mx₃, mx₄, Fin.sum_univ_succ, Fin.sum_univ_zero, eT, tT₁, tT₂, qT₁,
    qT₂, cf₁, cf₂, cf₃, dT, dQ₁, dQ₂, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

/-- **`χ(S) = 2 χ(A)`.** -/
theorem euler_level (a : Lat → ℤ) (ha : (Function.support a).Finite) :
    ∑ᶠ x, chiS (fun i => a (x + cor i)) = 2 * ∑ᶠ x, chiA (fun i => a (x + cor i)) := by
  have c0 : ∀ x : Lat, x + cor 0 = x := fun x => by
    have : cor 0 = 0 := by decide
    rw [this, add_zero]
  have s1 := finsum_sub_translate (fun i x => cf₁ i * a x) (fun i => cor (eT i)) fun i =>
    ha.subset fun x hx => right_ne_zero_of_mul hx
  have s2 := finsum_sub_translate (fun i x => cf₂ i * (a x * a (x + cor (dT i))))
    (fun i => cor (tT₁ i)) fun i =>
      ha.subset fun x hx => left_ne_zero_of_mul (right_ne_zero_of_mul hx)
  have s3 := finsum_sub_translate
    (fun i x => cf₃ i * (a x * a (x + cor (dQ₁ i)) * a (x + cor (dQ₂ i))))
    (fun i => cor (qT₁ i)) fun i => ha.subset fun x hx =>
      left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hx))
  have e2 : ∀ i, cor (tT₁ i) + cor (dT i) = cor (tT₂ i) := by decide
  have e3 : ∀ i, cor (qT₁ i) + cor (dQ₁ i) = cor (qT₂ i) := by decide
  have e4 : ∀ i, cor (qT₁ i) + cor (dQ₂ i) = cor 7 := by decide
  simp only [add_assoc, e2, e3, e4, ← mul_sub] at s1 s2 s3
  -- the supports
  have fin : ∀ g : (Fin 8 → ℤ) → ℤ, g 0 = 0 →
      (Function.support fun x => g fun i => a (x + cor i)).Finite := fun g hg => by
    refine (Set.finite_iUnion fun i : Fin 8 =>
      ha.preimage (add_left_injective (cor i)).injOn).subset fun x hx => ?_
    by_contra hcon
    simp only [mem_iUnion, mem_preimage, Function.mem_support, not_exists, not_not] at hcon
    refine hx ?_
    have : (fun i => a (x + cor i)) = 0 := funext hcon
    simp only [this, hg]
  have f1 := fin (fun b => ∑ i, cf₁ i * (b (eT i) - b 0)) (by simp)
  have f2 := fin (fun b => ∑ i, cf₂ i * (b (tT₁ i) * b (tT₂ i) - b 0 * b (dT i))) (by simp)
  have f3 := fin (fun b => ∑ i, cf₃ i * (b (qT₁ i) * b (qT₂ i) * b 7 -
    b 0 * b (dQ₁ i) * b (dQ₂ i))) (by simp)
  have f12 := fin (fun b => ∑ i, cf₁ i * (b (eT i) - b 0) +
    ∑ i, cf₂ i * (b (tT₁ i) * b (tT₂ i) - b 0 * b (dT i))) (by simp)
  have fA := fin (fun b => 2 * chiA b) (by simp [chiA])
  have fS := fin chiS (by simp [chiS, mx₂, mx₃, mx₄])
  have h := finsum_congr fun x => chi_telescope fun i => a (x + cor i)
  rw [finsum_sub_distrib fA fS, finsum_add_distrib f12 f3, finsum_add_distrib f1 f2] at h
  simp only [c0] at h s1 s2 s3 ⊢
  have hm : ∑ᶠ x, 2 * chiA (fun i => a (x + cor i)) = 2 * ∑ᶠ x, chiA (fun i => a (x + cor i)) :=
    (mul_finsum (fun x => chiA fun i => a (x + cor i)) 2).symm
  rw [s1, s2, s3, hm] at h
  linarith

end DetCofPos
