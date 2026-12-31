import DetCofPos.Alexander.LocalWall
import DetCofPos.Alexander.DiscUnique
import DetCofPos.Alexander.CellSets
import DetCofPos.Alexander.Staged
import DetCofPos.Alexander.BoxSphere

/-!
# Discs and cylinders in a triangulation adapted to horizontal planes

`IsLevelArr T S₀ 𝒞 C lo hi ℋ`: the triangulation `T` of the box `C × [lo, hi]` is adapted to the
planes `𝒞`. The simplices of the complex `S₀`, whose space is the surface, and the horizontal
half-spaces at the heights of `ℋ` are unions of closed cells, and each union of closed cells is a
subcomplex of `T`. For each height `s` of `ℋ`, a sphere of `T` has the horizontal face `C × {s}`.

* `IsLevelArr.flat_discs`: if the curve `Γ × {s}` is a union of closed cells in the surface, and
  `Γ` has two arms at each point, then `Γ` is the union of the boundaries of plane discs, and each
  disc at the height `s` is a subcomplex of `T` (`HasDisc`).
* `IsLevelArr.hasDisc`: the same conclusion for a given family of discs, by uniqueness.
* `IsLevelArr.flat_column`: the case of a height where the surface is vertical.
* `IsLevelArr.exists_cyl`: the cylinder over a disc between two heights of a column is a subcomplex.
* `IsLevelArr.event_discs`: the discs of the curves below and above an event, at the height of the
  event.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

/-- A level of a curve with two arms at each point is a graph whose vertices are in two edges. This
is `isTwoCx_level`, without the assumption that the surface is vertical around the level. -/
theorem isTwoCx_flat {Λ : SimplicialComplex ℝ (Sp 3)} (hfin : Λ.faces.Finite) {Γ : Set (Sp 2)}
    {s : ℝ} (hΛ : Λ.space = flat Γ s) (arm : ∀ p ∈ Γ, ∃ d d', TwoArm Γ p d d') : IsTwoCx Λ := by
  classical
  have mem : ∀ q, lifted s q ∈ Λ.space ↔ q ∈ Γ := fun q => by
    rw [hΛ]
    exact ⟨fun k => by have := k.1; rwa [hor_lifted] at this, fun k => ⟨by rwa [hor_lifted], rfl⟩⟩
  have ht : ∀ y ∈ Λ.space, y 2 = s := fun y hy => by rw [hΛ] at hy; exact hy.2
  have arm' : ∀ x ∈ Λ.space, ∃ d d', TwoArm Λ.space x d d' := by
    intro x hx
    have hxs := ht x hx
    have hp : hor x ∈ Γ := by rw [hΛ] at hx; exact hx.1
    obtain ⟨d, d', h⟩ := arm (hor x) hp
    have lin : ∀ (r : ℝ) (e : Sp 2), lifted s (hor x + r • e) = x + r • lifted 0 e := by
      intro r e
      refine sp3_ext ?_ ?_
      · rw [hor_lifted, map_add, map_smul, hor_lifted]
      · change s = x 2 + r * 0; rw [mul_zero, add_zero, hxs]
    have nz : ∀ e : Sp 2, e ≠ 0 → lifted 0 e ≠ 0 := fun e he k => he (by
      rw [← hor_lifted (s := 0) e, k, map_zero])
    refine ⟨lifted 0 d, lifted 0 d', nz _ h.ne, nz _ h.ne', fun r hr k => h.dir r hr ?_, ?_, ?_, ?_⟩
    · rw [← hor_lifted (s := 0) d', k, map_smul, hor_lifted]
    · filter_upwards [h.arm] with r hr
      rw [← lin]; exact (mem _).2 hr
    · filter_upwards [h.arm'] with r hr
      rw [← lin]; exact (mem _).2 hr
    · filter_upwards [(hor.continuous.tendsto x).eventually h.near] with y hy hyΛ
      have hys := ht y hyΛ
      obtain ⟨r, hr, k⟩ := hy ((mem _).1 (by rw [lifted_hor hys]; exact hyΛ))
      refine ⟨r, hr, k.imp (fun k => ?_) fun k => ?_⟩ <;>
        rw [← lin, ← k, lifted_hor hys]
  refine ⟨fun f hf => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hxf⟩ := Λ.nonempty_of_mem_faces hf
    obtain ⟨d, d', h⟩ := arm' x (Λ.subset_space hf hxf)
    have hx := singleton_mem_faces hf hxf
    have h0 := Finset.card_pos.2 ⟨x, hxf⟩
    have h1 := h.card_le hf hxf
    by_cases h2 : f.card = 2
    · exact ⟨f, hf, h2, subset_rfl⟩
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (by omega : f.card = 1)
      obtain rfl := Finset.mem_singleton.1 hxf
      obtain ⟨w, w1, w2, -⟩ := h.exists_edge hfin hx
      exact ⟨_, w2, Finset.card_pair w1.symm, by simp⟩
  · obtain ⟨d, d', h⟩ := arm' x (Λ.subset_space hx (by simp))
    exact h.degree hfin hx

/-- The union of the boundaries of finitely many sets is closed. -/
theorem isClosed_curves (𝒟 : Finset (Set (Sp 2))) : IsClosed {p | ∃ P ∈ 𝒟, p ∈ frontier P} := by
  have e : {p | ∃ P ∈ 𝒟, p ∈ frontier P} = ⋃ P ∈ 𝒟, frontier P := by
    ext p
    exact ⟨fun ⟨P, hP, hp⟩ => mem_iUnion₂.2 ⟨P, hP, hp⟩, fun hp => by
      obtain ⟨P, hP, hp⟩ := mem_iUnion₂.1 hp
      exact ⟨P, hP, hp⟩⟩
  rw [e]
  exact isClosed_biUnion_finset fun P _ => isClosed_frontier

/-- The triangulation `T` of the box `C × [lo, hi]` is adapted to the planes `𝒞`, to the surface
`S₀.space` and to the horizontal planes at the heights of `ℋ`. -/
structure IsLevelArr (T S₀ : SimplicialComplex ℝ (Sp 3)) {σ : Type} (𝒞 : σ → Fin 4 → ℤ)
    (C : Set (Sp 2)) (lo hi : ℝ) (ℋ : Set ℝ) : Prop where
  fin : S₀.faces.Finite
  cell : ∀ t ∈ S₀.faces, CellClosed 𝒞 (convexHull ℝ (t : Set (Sp 3)))
  space : T.space = wall C lo hi
  sub : ∀ Z ⊆ wall C lo hi, CellClosed 𝒞 Z →
    ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = Z
  mem : ∀ s ∈ ℋ, lo < s ∧ s < hi
  le : ∀ s ∈ ℋ, CellClosed 𝒞 {x : Sp 3 | x 2 ≤ s}
  ge : ∀ s ∈ ℋ, CellClosed 𝒞 {x : Sp 3 | s ≤ x 2}
  face : ∀ s ∈ ℋ, ∃ Q : SimplicialComplex ℝ (Sp 3), IsSphCx T Q ∧ IsFace Q.space C s

namespace IsLevelArr

variable {T S S₀ : SimplicialComplex ℝ (Sp 3)} {σ : Type} {𝒞 : σ → Fin 4 → ℤ} {C : Set (Sp 2)}
  {lo hi : ℝ} {ℋ : Set ℝ} {Γ Γ' : Set (Sp 2)} {𝒟 𝒟' : Finset (Set (Sp 2))}

theorem cell_space (h : IsLevelArr T S₀ 𝒞 C lo hi ℋ) (hS : S.space = S₀.space) :
    CellClosed 𝒞 S.space := hS ▸ CellClosed.space h.cell

theorem slab (h : IsLevelArr T S₀ 𝒞 C lo hi ℋ) {a b : ℝ} (ha : a ∈ ℋ) (hb : b ∈ ℋ) :
    CellClosed 𝒞 {x : Sp 3 | a ≤ x 2 ∧ x 2 ≤ b} := (h.ge a ha).inter (h.le b hb)

/-- A union of closed cells in the surface is a subcomplex of the sphere. -/
theorem exists_cx (h : IsLevelArr T S₀ 𝒞 C lo hi ℋ) (σS : IsSphCx T S) {Z : Set (Sp 3)}
    (hZ : CellClosed 𝒞 Z) (hZS : Z ⊆ S.space) :
    ∃ Λ : SimplicialComplex ℝ (Sp 3), Λ.faces ⊆ S.faces ∧ Λ.space = Z := by
  obtain ⟨K, k1, k2⟩ := h.sub Z (hZS.trans (h.space ▸ space_mono σS.sub)) hZ
  exact ⟨K, faces_sub_of_space k1 σS.sub (k2 ▸ hZS), k2⟩

/-- **The discs of a curve at a height of `ℋ`.** -/
theorem flat_discs (h : IsLevelArr T S₀ 𝒞 C lo hi ℋ) (hT : T.faces.Finite) (σS : IsSphCx T S)
    {s : ℝ} (hs : s ∈ ℋ) (hZ : CellClosed 𝒞 (flat Γ s)) (hZS : flat Γ s ⊆ S.space)
    (arm : ∀ p ∈ Γ, ∃ d d', TwoArm Γ p d d') (hΓC : Γ ⊆ interior C) :
    ∃ F : Finset (Set (Sp 2)), (∀ P ∈ F, IsPlaneDisc P ∧ P ⊆ interior C ∧ HasDisc T P s) ∧
      (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (frontier P) (frontier Q)) ∧
      Γ = {p | ∃ P ∈ F, p ∈ frontier P} := by
  obtain ⟨Λ, l1, l2⟩ := h.exists_cx σS hZ hZS
  obtain ⟨Q, σQ, fQ⟩ := h.face s hs
  have two := isTwoCx_flat (hT.subset (l1.trans σS.sub)) l2 arm
  have sub : Λ.space ⊆ flat (interior C) s := by
    rw [l2]; exact fun x hx => ⟨hΓC hx.1, hx.2⟩
  have sub' : flat (interior C) s ⊆ flat C s := fun x hx => ⟨interior_subset hx.1, hx.2⟩
  have lQ : Λ.faces ⊆ Q.faces :=
    faces_sub_of_space (l1.trans σS.sub) σQ.sub (sub.trans (sub'.trans fQ.sub))
  obtain ⟨F, F1, F2, F3⟩ := level_discs hT σQ fQ two lQ sub
  refine ⟨F, F1, F2, ?_⟩
  ext p
  have key : lifted s p ∈ flat Γ s ↔ lifted s p ∈ flat {p | ∃ P ∈ F, p ∈ frontier P} s := by
    rw [← l2, F3]
  constructor
  · intro k
    have := (key.1 ⟨by rwa [hor_lifted], rfl⟩).1
    rwa [hor_lifted] at this
  · intro k
    have := (key.2 ⟨by rwa [hor_lifted], rfl⟩).1
    rwa [hor_lifted] at this

/-- **The discs of a given family at a height of `ℋ`.** -/
theorem hasDisc (h : IsLevelArr T S₀ 𝒞 C lo hi ℋ) (hT : T.faces.Finite) (σS : IsSphCx T S)
    {s : ℝ} (hs : s ∈ ℋ) (hZ : CellClosed 𝒞 (flat Γ s)) (hZS : flat Γ s ⊆ S.space)
    (arm : ∀ p ∈ Γ, ∃ d d', TwoArm Γ p d d') (hΓC : Γ ⊆ interior C)
    (hd : ∀ P ∈ 𝒟, IsPlaneDisc P)
    (hdj : ∀ P ∈ 𝒟, ∀ Q ∈ 𝒟, P ≠ Q → Disjoint (frontier P) (frontier Q))
    (hΓ : Γ = {p | ∃ P ∈ 𝒟, p ∈ frontier P}) : ∀ P ∈ 𝒟, P ⊆ interior C ∧ HasDisc T P s := by
  obtain ⟨F, F1, F2, F3⟩ := h.flat_discs hT σS hs hZ hZS arm hΓC
  have e : F = 𝒟 := discs_unique (fun P hP => (F1 P hP).1) hd F2 hdj (F3.symm.trans hΓ)
  intro P hP
  rw [← e] at hP
  exact (F1 P hP).2

/-- A level of a vertical part of the surface. -/
theorem flat_column (h : IsLevelArr T S₀ 𝒞 C lo hi ℋ) (hS : S.space = S₀.space) {a b s : ℝ}
    (hw : ∀ z : Sp 3, a < z 2 → z 2 < b → (z ∈ S.space ↔ hor z ∈ Γ)) (hs : s ∈ ℋ) (h1 : a < s)
    (h2 : s < b) : CellClosed 𝒞 (flat Γ s) ∧ flat Γ s ⊆ S.space := by
  have e : flat Γ s = S.space ∩ ({x : Sp 3 | s ≤ x 2} ∩ {x : Sp 3 | x 2 ≤ s}) := by
    ext x
    constructor
    · rintro ⟨k1, k2⟩
      exact ⟨(hw x (k2 ▸ h1) (k2 ▸ h2)).2 k1, k2.ge, k2.le⟩
    · rintro ⟨k1, k2, k3⟩
      have k4 : x 2 = s := le_antisymm k3 k2
      exact ⟨(hw x (k4 ▸ h1) (k4 ▸ h2)).1 k1, k4⟩
  rw [e]
  exact ⟨(h.cell_space hS).inter ((h.ge s hs).inter (h.le s hs)), inter_subset_left⟩

/-- **The cylinder over a disc of a column is a subcomplex.** -/
theorem exists_cyl (h : IsLevelArr T S₀ 𝒞 C lo hi ℋ) (hS : S.space = S₀.space) {a b s₁ s₂ : ℝ}
    (hw : ∀ z : Sp 3, a < z 2 → z 2 < b → (z ∈ S.space ↔ hor z ∈ Γ)) (hs₁ : s₁ ∈ ℋ)
    (hs₂ : s₂ ∈ ℋ) (h1 : a < s₁) (h2 : s₂ < b) (hd : ∀ P ∈ 𝒟, IsPlaneDisc P)
    (hdj : ∀ P ∈ 𝒟, ∀ Q ∈ 𝒟, P ≠ Q → Disjoint (frontier P) (frontier Q))
    (hΓ : Γ = {p | ∃ P ∈ 𝒟, p ∈ frontier P}) {P : Set (Sp 2)} (hP : P ∈ 𝒟) (hPC : P ⊆ C) :
    ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = wall P s₁ s₂ := by
  classical
  have eW : wall Γ s₁ s₂ = S.space ∩ {x : Sp 3 | s₁ ≤ x 2 ∧ x 2 ≤ s₂} := by
    ext x
    constructor
    · rintro ⟨k1, k2, k3⟩
      exact ⟨(hw x (h1.trans_le k2) (k3.trans_lt h2)).2 k1, k2, k3⟩
    · rintro ⟨k1, k2, k3⟩
      exact ⟨(hw x (h1.trans_le k2) (k3.trans_lt h2)).1 k1, k2, k3⟩
  have cW : CellClosed 𝒞 (wall Γ s₁ s₂) := eW ▸ (h.cell_space hS).inter (h.slab hs₁ hs₂)
  have eΓ : Γ = frontier P ∪ {p | ∃ Q ∈ 𝒟.erase P, p ∈ frontier Q} := by
    rw [hΓ]
    ext p
    constructor
    · rintro ⟨Q, hQ, hp⟩
      by_cases e : Q = P
      · exact Or.inl (e ▸ hp)
      · exact Or.inr ⟨Q, Finset.mem_erase.2 ⟨e, hQ⟩, hp⟩
    · rintro (hp | ⟨Q, hQ, hp⟩)
      · exact ⟨P, hP, hp⟩
      · exact ⟨Q, Finset.mem_of_mem_erase hQ, hp⟩
  have dj : Disjoint (frontier P) {p | ∃ Q ∈ 𝒟.erase P, p ∈ frontier Q} := by
    refine Set.disjoint_left.2 fun p hp => ?_
    rintro ⟨Q, hQ, hpQ⟩
    exact Set.disjoint_left.1 (hdj P hP Q (Finset.mem_of_mem_erase hQ)
      (Finset.ne_of_mem_erase hQ).symm) hp hpQ
  have cL := cellClosed_wall_part cW eΓ isClosed_frontier (isClosed_curves _) dj
  have cC := cellClosed_cyl (hd P hP).isCompact.isClosed (h.slab hs₁ hs₂) cL
  exact h.sub _ (fun x hx => ⟨hPC hx.1, (h.mem s₁ hs₁).1.le.trans hx.2.1,
    hx.2.2.trans (h.mem s₂ hs₂).2.le⟩) cC

/-- **The discs at the height of an event.** -/
theorem event_discs (h : IsLevelArr T S₀ 𝒞 C lo hi ℋ) (hT : T.faces.Finite) (σS : IsSphCx T S)
    (hS : S.space = S₀.space) {α β s : ℝ} {Q : Set (Sp 2)}
    (e : IsEventAt Γ Γ' S.space α β s Q) (hα : α ∈ ℋ) (hs : s ∈ ℋ) (hβ : β ∈ ℋ)
    (arm : ∀ p ∈ Γ, ∃ d d', TwoArm Γ p d d') (arm' : ∀ p ∈ Γ', ∃ d d', TwoArm Γ' p d d')
    (hΓC : Γ ⊆ interior C) (hΓC' : Γ' ⊆ interior C)
    (hd : ∀ P ∈ 𝒟, IsPlaneDisc P)
    (hdj : ∀ P ∈ 𝒟, ∀ Q ∈ 𝒟, P ≠ Q → Disjoint (frontier P) (frontier Q))
    (hΓ : Γ = {p | ∃ P ∈ 𝒟, p ∈ frontier P})
    (hd' : ∀ P ∈ 𝒟', IsPlaneDisc P)
    (hdj' : ∀ P ∈ 𝒟', ∀ Q ∈ 𝒟', P ≠ Q → Disjoint (frontier P) (frontier Q))
    (hΓ' : Γ' = {p | ∃ P ∈ 𝒟', p ∈ frontier P}) :
    (∀ P ∈ 𝒟, HasDisc T P s) ∧ ∀ P ∈ 𝒟', HasDisc T P s := by
  obtain ⟨hsI, -, eq, -, -⟩ := e
  have mem : ∀ x : Sp 3, x ∈ wall Γ α s ∪ {x | hor x ∈ Q ∧ x 2 = s} ∪ wall Γ' s β →
      x ∈ S.space := fun x hx => by
    rw [← eq] at hx; exact hx.1
  have mem' : ∀ x : Sp 3, x ∈ S.space → α ≤ x 2 → x 2 ≤ β →
      x ∈ wall Γ α s ∪ {x | hor x ∈ Q ∧ x 2 = s} ∪ wall Γ' s β := fun x hx h1 h2 => by
    rw [← eq]; exact ⟨hx, h1, h2⟩
  constructor
  · have hY : ∀ x : Sp 3, α ≤ x 2 → x 2 < s → (x ∈ S₀.space ↔ hor x ∈ Γ) := by
      intro x h1 h2
      rw [← hS]
      constructor
      · intro hx
        rcases mem' x hx h1 (h2.le.trans hsI.2.le) with (k | k) | k
        · exact k.1
        · exact absurd k.2 h2.ne
        · exact absurd k.2.1 (not_le.2 h2)
      · exact fun hx => mem x (Or.inl (Or.inl ⟨hx, h1, h2.le⟩))
    have cB := cellClosed_wall_below h.fin h.cell hsI.1 (h.slab hα hs)
      (hΓ ▸ isClosed_curves 𝒟) hY
    have ef : flat Γ s = wall Γ α s ∩ {x : Sp 3 | s ≤ x 2} := by
      ext x
      constructor
      · rintro ⟨k1, k2⟩
        exact ⟨⟨k1, k2 ▸ hsI.1.le, k2.le⟩, k2.ge⟩
      · rintro ⟨⟨k1, -, k3⟩, k4⟩
        exact ⟨k1, le_antisymm k3 k4⟩
    have cF : CellClosed 𝒞 (flat Γ s) := ef ▸ cB.inter (h.ge s hs)
    have sub : flat Γ s ⊆ S.space := fun x hx =>
      mem x (Or.inl (Or.inl ⟨hx.1, hx.2 ▸ hsI.1.le, hx.2.le⟩))
    exact fun P hP => (h.hasDisc hT σS hs cF sub arm hΓC hd hdj hΓ P hP).2
  · have hY : ∀ x : Sp 3, s < x 2 → x 2 ≤ β → (x ∈ S₀.space ↔ hor x ∈ Γ') := by
      intro x h1 h2
      rw [← hS]
      constructor
      · intro hx
        rcases mem' x hx (hsI.1.le.trans h1.le) h2 with (k | k) | k
        · exact absurd k.2.2 (not_le.2 h1)
        · exact absurd k.2 h1.ne'
        · exact k.1
      · exact fun hx => mem x (Or.inr ⟨hx, h1.le, h2⟩)
    have cB := cellClosed_wall_above h.fin h.cell hsI.2 (h.slab hs hβ)
      (hΓ' ▸ isClosed_curves 𝒟') hY
    have ef : flat Γ' s = wall Γ' s β ∩ {x : Sp 3 | x 2 ≤ s} := by
      ext x
      constructor
      · rintro ⟨k1, k2⟩
        exact ⟨⟨k1, k2.ge, k2 ▸ hsI.2.le⟩, k2.le⟩
      · rintro ⟨⟨k1, k3, -⟩, k4⟩
        exact ⟨k1, le_antisymm k4 k3⟩
    have cF : CellClosed 𝒞 (flat Γ' s) := ef ▸ cB.inter (h.le s hs)
    have sub : flat Γ' s ⊆ S.space := fun x hx =>
      mem x (Or.inr ⟨hx.1, hx.2.ge, hx.2 ▸ hsI.2.le⟩)
    exact fun P hP => (h.hasDisc hT σS hs cF sub arm' hΓC' hd' hdj' hΓ' P hP).2

end IsLevelArr

end DetCofPos.Alexander
