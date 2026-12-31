import DetCofPos.Statements

/-!
# Checks on the polyhedral definitions: one tetrahedron

The complex of all the faces of the regular tetrahedron `tetD` is a PL ball with `t = 1` and
`s = 5`, and its set of faces is constructible. This checks the counts of `numTetra`, `bdryTri` and
`numSphere`, which are those of the bound `s ≤ 5 t` of [v2, 4.1]. Nothing here is used in the
assembled theorem.
-/

open Set Geometry

namespace DetCofPos

/-- The four vertices of `tetD`. -/
def tetP : Fin 4 → Sp 3 := ![0, ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]

theorem affineIndependent_tetP : AffineIndependent ℝ tetP := by
  rw [affineIndependent_iff]
  intro s w hw hs i hi
  -- extend the weights by zero
  set W : Fin 4 → ℝ := fun i => if i ∈ s then w i else 0 with hW
  have h1 : ∑ i, W i = 0 := by
    rw [← hw]; simp [hW, Finset.sum_ite_mem]
  have h2 : ∑ i, W i • tetP i = 0 := by
    rw [← hs]; simp [hW, ite_smul, Finset.sum_ite_mem]
  have e0 := congrFun h2 0
  have e1 := congrFun h2 1
  have e2 := congrFun h2 2
  simp [Fin.sum_univ_four, tetP] at e0 e1 e2
  rw [Fin.sum_univ_four] at h1
  have hWi : W i = 0 := by fin_cases i <;> simp <;> linarith
  simpa [hW, hi] using hWi

open Classical in
/-- The set of the four vertices. -/
noncomputable def tetV : Finset (Sp 3) := Finset.univ.image tetP

theorem card_tetV : tetV.card = 4 := by
  classical
  rw [tetV, Finset.card_image_of_injective _ affineIndependent_tetP.injective]; rfl

theorem coe_tetV : (tetV : Set (Sp 3)) = range tetP := by
  classical
  simp [tetV]

/-- The complex of all the faces of the tetrahedron. -/
noncomputable def tetK : SimplicialComplex ℝ (Sp 3) := by
  classical
  exact SimplicialComplex.ofAffineIndependent
    { faces := {t | t ⊆ tetV ∧ t.Nonempty}
      isRelLowerSet_faces := fun _ hs => ⟨hs.2, fun _ hts ht => ⟨hts.trans hs.1, ht⟩⟩ }
    (affineIndependent_tetP.range.mono (by
      rw [← coe_tetV]
      exact iUnion₂_subset fun t ht => Finset.coe_subset.2 ht.1))

theorem mem_tetK {t : Finset (Sp 3)} : t ∈ tetK.faces ↔ t ⊆ tetV ∧ t.Nonempty := Iff.rfl

theorem tetV_mem : tetV ∈ tetK.faces :=
  ⟨subset_rfl, Finset.card_pos.1 (by rw [card_tetV]; norm_num)⟩

theorem tetK_space : tetK.space = tetD := by
  have h : convexHull ℝ (tetV : Set (Sp 3)) = tetD := by
    rw [coe_tetV, tetD]
    congr 1
    ext x
    simp only [tetP, Matrix.range_cons, Matrix.range_empty, union_empty, mem_union,
      mem_singleton_iff, mem_insert_iff]
  refine subset_antisymm (iUnion₂_subset fun t ht => ?_) ?_
  · rw [← h]; exact convexHull_mono (Finset.coe_subset.2 ht.1)
  · rw [← h]; exact SimplicialComplex.convexHull_subset_space tetV_mem

/-- One tetrahedron is a PL ball. -/
theorem isPLBall_tetK : IsPLBall tetK := by
  refine ⟨(Finset.finite_toSet tetV.powerset).subset fun t ht =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 ht.1), id, ⟨{tetV}, ?_, fun s _ =>
    ⟨AffineMap.id ℝ (Sp 3), fun _ _ => rfl⟩⟩, injOn_id _, by rw [image_id, tetK_space]⟩
  refine subset_antisymm (iUnion₂_subset fun t ht => ?_) ?_
  · simpa using convexHull_mono (Finset.coe_subset.2 ht.1)
  · simpa using SimplicialComplex.convexHull_subset_space tetV_mem

/-- Its set of faces is constructible. -/
theorem constructible_tetK : Constructible 4 tetK.faces := by
  have := Constructible.simplex tetV
  rwa [card_tetV] at this

theorem tetra_tetK {s : Finset (Sp 3)} (hs : s ⊆ tetV) :
    {t ∈ tetK.faces | t.card = 4 ∧ s ⊆ t} = {tetV} := by
  ext t
  constructor
  · rintro ⟨h1, h2, -⟩
    exact Finset.eq_of_subset_of_card_le h1.1 (by rw [card_tetV, h2])
  · rintro rfl
    exact ⟨tetV_mem, card_tetV, hs⟩

/-- `t = 1`. -/
theorem numTetra_tetK : numTetra tetK = 1 := by
  have h := tetra_tetK (Finset.empty_subset tetV)
  simp only [Finset.empty_subset, and_true] at h
  rw [numTetra, h, ncard_singleton]

/-- `s = 5`: one tetrahedron and its four boundary triangles. -/
theorem numSphere_tetK : numSphere tetK = 5 := by
  have h : bdryTri tetK = ↑(tetV.powersetCard 3) := by
    ext s
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1.1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, Finset.card_pos.1 (by omega)⟩, h2, by rw [tetra_tetK h1, ncard_singleton]⟩
  rw [numSphere, numTetra_tetK, h, ncard_coe_finset, Finset.card_powersetCard, card_tetV]
  decide

end DetCofPos
