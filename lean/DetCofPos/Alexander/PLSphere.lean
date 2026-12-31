import DetCofPos.Alexander.SphereSpace
import DetCofPos.ChecksPL
import DetCofPos.Annulus.Model
import DetCofPos.Alexander.BoxSphere
import DetCofPos.Topology

/-!
# Polyhedral spheres are triangulated spheres

* `tetra_discs`: the boundary of the regular tetrahedron `tetD` is the union of two triangulated
  discs with the same boundary: a face, and the union of the three other faces.
* `exists_preimage_cx`: a triangulation adapted to the preimages by a piecewise affine map.
* `IsPLSphere.exists_sphCx`: a polyhedral sphere (`IsPLSphere`) is the space of a triangulated
  sphere.
* `IsPLSphere.isSphCx`: a subcomplex of a finite complex is a triangulated sphere if its space is a
  polyhedral sphere.
-/

open Set Metric Geometry Function

namespace DetCofPos.Alexander

/-! ### The faces of the tetrahedron -/

/-- The barycentric coordinates of the regular tetrahedron. -/
noncomputable def tetL (i : Fin 4) (x : Sp 3) : ℝ :=
  ![1 - (x 0 + x 1 + x 2) / 2, (x 0 + x 1 - x 2) / 2, (x 0 + x 2 - x 1) / 2,
    (x 1 + x 2 - x 0) / 2] i

theorem continuous_tetL (i : Fin 4) : Continuous (tetL i) := by
  have h : ∀ k : Fin 3, Continuous fun x : Sp 3 => x k := fun k => continuous_apply k
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  fin_cases i
  · change Continuous fun x : Sp 3 => 1 - (x 0 + x 1 + x 2) / 2; fun_prop
  · change Continuous fun x : Sp 3 => (x 0 + x 1 - x 2) / 2; fun_prop
  · change Continuous fun x : Sp 3 => (x 0 + x 2 - x 1) / 2; fun_prop
  · change Continuous fun x : Sp 3 => (x 1 + x 2 - x 0) / 2; fun_prop

theorem sum_tetL (x : Sp 3) : ∑ i, tetL i x = 1 := by
  simp [Fin.sum_univ_four, tetL]; ring

theorem sum_tetL_smul (x : Sp 3) : ∑ i, tetL i x • tetP i = x := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_four, tetL, tetP] <;> ring

theorem tetL_tetP (i j : Fin 4) : tetL i (tetP j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [tetL, tetP]

theorem tetL_combo (i : Fin 4) (x y : Sp 3) {a b : ℝ} (h : a + b = 1) :
    tetL i (a • x + b • y) = a * tetL i x + b * tetL i y := by
  obtain rfl : b = 1 - a := by linarith
  fin_cases i <;> simp [tetL] <;> ring

theorem mem_tetD_iff_tetL {x : Sp 3} : x ∈ tetD ↔ ∀ i, 0 ≤ tetL i x := by
  rw [mem_tetD_iff, tetN_le_iff]
  simp only [Pi.sub_apply, tetC]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ i
    fin_cases i <;> simp [tetL] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp [tetL] at h0 h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem mem_frontier_tetD_iff {x : Sp 3} :
    x ∈ frontier tetD ↔ x ∈ tetD ∧ ∃ i, tetL i x = 0 := by
  have e : tetD = (Homeomorph.addRight (-tetC)) ⁻¹' {y | tetN y ≤ 1} := by
    ext y; rw [mem_tetD_iff, sub_eq_add_neg]; rfl
  have h1 : x ∈ frontier tetD ↔ tetN (x - tetC) = 1 := by
    rw [e, ← Homeomorph.preimage_frontier, isGauge_tetN.frontier_le one_pos, sub_eq_add_neg]; rfl
  rw [h1]
  constructor
  · intro h
    have hx : x ∈ tetD := mem_tetD_iff.2 h.le
    refine ⟨hx, ?_⟩
    by_contra! k
    have p : ∀ i, 0 < tetL i x := fun i => lt_of_le_of_ne (mem_tetD_iff_tetL.1 hx i) (k i).symm
    have p0 := p 0
    have p1 := p 1
    have p2 := p 2
    have p3 := p 3
    simp [tetL] at p0 p1 p2 p3
    refine absurd h (ne_of_lt ?_)
    rw [tetN]
    simp only [Pi.sub_apply, tetC]
    have : max (max (x 0 - 1 / 2 + (x 1 - 1 / 2) + (x 2 - 1 / 2))
        (x 0 - 1 / 2 - (x 1 - 1 / 2) - (x 2 - 1 / 2)))
        (max (-(x 0 - 1 / 2) + (x 1 - 1 / 2) - (x 2 - 1 / 2))
          (-(x 0 - 1 / 2) - (x 1 - 1 / 2) + (x 2 - 1 / 2))) < 1 / 2 := by
      refine max_lt (max_lt ?_ ?_) (max_lt ?_ ?_) <;> linarith
    linarith
  · rintro ⟨hx, i, hi⟩
    refine le_antisymm (mem_tetD_iff.1 hx) ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := tetN_le_iff.1 (le_refl (tetN (x - tetC)))
    simp only [Pi.sub_apply, tetC] at h1 h2 h3 h4
    change 1 ≤ tetN (x - tetC)
    have e : tetN (x - tetC) = tetN fun k => x k - 1 / 2 := rfl
    fin_cases i <;> simp [tetL] at hi <;> linarith

/-- The face opposite to the vertex `i`. -/
noncomputable def tetF (i : Fin 4) : Finset (Sp 3) := by
  classical exact (Finset.univ.erase i).image tetP

theorem card_tetF (i : Fin 4) : (tetF i).card = 3 := by
  classical
  rw [tetF, Finset.card_image_of_injective _ affineIndependent_tetP.injective,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  rfl

theorem indep_tetF (i : Fin 4) : AffineIndependent ℝ ((↑) : tetF i → Sp 3) := by
  classical
  refine tetK.indep (mem_tetK.2 ⟨Finset.image_subset_image (Finset.erase_subset _ _), ?_⟩)
  exact Finset.card_pos.1 (by rw [card_tetF]; norm_num)

theorem hull_tetF (i : Fin 4) :
    convexHull ℝ (tetF i : Set (Sp 3)) = {x | x ∈ tetD ∧ tetL i x = 0} := by
  classical
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    have hj := Finset.ne_of_mem_erase hj
    refine ⟨mem_tetD_iff_tetL.2 fun k => ?_, ?_⟩
    · rw [tetL_tetP]; split_ifs <;> norm_num
    · rw [tetL_tetP, if_neg hj.symm]
  · rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ a b ha hb hab
    exact ⟨convex_convexHull ℝ _ hx hy ha hb hab, by rw [tetL_combo _ _ _ hab, hx0, hy0]; ring⟩
  · rintro x ⟨hx, h0⟩
    have h1 := sum_tetL x
    have h2 := sum_tetL_smul x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1 h2
    rw [h0, zero_add] at h1
    rw [h0, zero_smul, zero_add] at h2
    rw [← h2]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => mem_tetD_iff_tetL.1 hx j) h1 fun j hj =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj))

/-- The union of the three faces that contain the vertex `0`. -/
def tetRest : Set (Sp 3) := {x | x ∈ tetD ∧ ∃ i, i ≠ 0 ∧ tetL i x = 0}

theorem isCompact_tetD : IsCompact tetD := by
  rw [← tetK_space]
  exact isCompact_space ((Finset.finite_toSet tetV.powerset).subset fun s hs =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 (mem_tetK.1 hs).1))

theorem isCompact_tetRest : IsCompact tetRest := by
  have e : tetRest = tetD ∩ ⋃ i ∈ {i : Fin 4 | i ≠ 0}, {x | tetL i x = 0} := by
    ext x; simp [tetRest]
  rw [e]
  exact isCompact_tetD.inter_right ((toFinite _).isClosed_biUnion fun i _ =>
    isClosed_eq (continuous_tetL i) continuous_const)

theorem frontier_eq : convexHull ℝ (tetF 0 : Set (Sp 3)) ∪ tetRest = frontier tetD := by
  ext x
  rw [mem_frontier_tetD_iff, hull_tetF]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, i, -, h2⟩)
    exacts [⟨h1, 0, h2⟩, ⟨h1, i, h2⟩]
  · rintro ⟨h1, i, h2⟩
    by_cases h : i = 0
    · exact Or.inl ⟨h1, h ▸ h2⟩
    · exact Or.inr ⟨h1, i, h, h2⟩

/-- The projection of the union of three faces onto the fourth face. -/
noncomputable def restPr (x : Sp 3) : ℝ × ℝ := (tetL 1 x + tetL 0 x / 3, tetL 2 x + tetL 0 x / 3)

theorem continuous_restPr : Continuous restPr := by
  have h0 := continuous_tetL 0
  have h1 := continuous_tetL 1
  have h2 := continuous_tetL 2
  unfold restPr; fun_prop

/-- The union of three faces is projected onto the fourth face. -/
theorem restPr_tetRest : InjOn restPr tetRest ∧ restPr '' tetRest = stdTri := by
  constructor
  · rintro x ⟨hx, i, hi, hix⟩ y ⟨hy, j, hj, hjy⟩ e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [restPr] at e1 e2
    have sx := sum_tetL x
    have sy := sum_tetL y
    rw [Fin.sum_univ_four] at sx sy
    have px := mem_tetD_iff_tetL.1 hx
    have py := mem_tetD_iff_tetL.1 hy
    have x1 := px 1
    have x2 := px 2
    have x3 := px 3
    have y1 := py 1
    have y2 := py 2
    have y3 := py 3
    have h0 : tetL 0 x = tetL 0 y := by
      apply le_antisymm
      · fin_cases j <;> simp at hj hjy <;> linarith
      · fin_cases i <;> simp at hi hix <;> linarith
    rw [← sum_tetL_smul x, ← sum_tetL_smul y]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    fin_cases k <;> simp <;> linarith
  · ext ⟨u, v⟩
    constructor
    · rintro ⟨x, ⟨hx, -⟩, e⟩
      have px := mem_tetD_iff_tetL.1 hx
      have x0 := px 0
      have x1 := px 1
      have x2 := px 2
      have x3 := px 3
      have sx := sum_tetL x
      rw [Fin.sum_univ_four] at sx
      rw [← e]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [restPr] <;> linarith
    · rintro ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      obtain ⟨m, hm⟩ : ∃ m, m = min (min u v) (1 - u - v) := ⟨_, rfl⟩
      have m1 : m ≤ u := hm ▸ (min_le_left _ _).trans (min_le_left _ _)
      have m2 : m ≤ v := hm ▸ (min_le_left _ _).trans (min_le_right _ _)
      have m3 : m ≤ 1 - u - v := hm ▸ min_le_right _ _
      have m0 : 0 ≤ m := hm ▸ le_min (le_min h1 h2) (by linarith)
      -- the point with coordinates `3 m, u - m, v - m, 1 - u - v - m`
      let x : Sp 3 := ![(u - m) + (v - m), (u - m) + (1 - u - v - m), (v - m) + (1 - u - v - m)]
      have l0 : tetL 0 x = 3 * m := by simp [tetL, x]; ring
      have l1 : tetL 1 x = u - m := by simp [tetL, x]; ring
      have l2 : tetL 2 x = v - m := by simp [tetL, x]; ring
      have l3 : tetL 3 x = 1 - u - v - m := by simp [tetL, x]; ring
      refine ⟨x, ⟨mem_tetD_iff_tetL.2 fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i
        · exact l0 ▸ by linarith
        · exact l1 ▸ by linarith
        · exact l2 ▸ by linarith
        · exact l3 ▸ by linarith
      · rcases min_choice (min u v) (1 - u - v) with h | h
        · rcases min_choice u v with h' | h'
          · exact ⟨1, by decide, by rw [l1, hm, h, h', sub_self]⟩
          · exact ⟨2, by decide, by rw [l2, hm, h, h', sub_self]⟩
        · exact ⟨3, by decide, by rw [l3, hm, h, sub_self]⟩
      · rw [restPr]
        rw [l0, l1, l2]
        ext <;> dsimp only <;> ring

/-- The coordinates of a face. -/
noncomputable def facePr (x : Sp 3) : ℝ × ℝ := (tetL 1 x, tetL 2 x)

theorem continuous_facePr : Continuous facePr := (continuous_tetL 1).prodMk (continuous_tetL 2)

theorem facePr_tetF : InjOn facePr (convexHull ℝ (tetF 0 : Set (Sp 3))) ∧
    facePr '' convexHull ℝ (tetF 0 : Set (Sp 3)) = stdTri := by
  rw [hull_tetF]
  constructor
  · rintro x ⟨-, hx⟩ y ⟨-, hy⟩ e
    have e1 : tetL 1 x = tetL 1 y := congrArg Prod.fst e
    have e2 : tetL 2 x = tetL 2 y := congrArg Prod.snd e
    have sx := sum_tetL x
    have sy := sum_tetL y
    rw [Fin.sum_univ_four] at sx sy
    rw [← sum_tetL_smul x, ← sum_tetL_smul y]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    fin_cases k <;> simp <;> linarith
  · ext ⟨u, v⟩
    constructor
    · rintro ⟨x, ⟨hx, h0⟩, e⟩
      have px := mem_tetD_iff_tetL.1 hx
      have x1 := px 1
      have x2 := px 2
      have x3 := px 3
      have sx := sum_tetL x
      rw [Fin.sum_univ_four] at sx
      rw [← e]
      refine ⟨?_, ?_, ?_⟩ <;> simp only [facePr] <;> linarith
    · rintro ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      let x : Sp 3 := ![u + v, u + (1 - u - v), v + (1 - u - v)]
      have l0 : tetL 0 x = 0 := by simp [tetL, x]; ring
      have l1 : tetL 1 x = u := by simp [tetL, x]; ring
      have l2 : tetL 2 x = v := by simp [tetL, x]; ring
      have l3 : tetL 3 x = 1 - u - v := by simp [tetL, x]; ring
      refine ⟨x, ⟨mem_tetD_iff_tetL.2 fun i => ?_, l0⟩, ?_⟩
      · fin_cases i
        · exact l0.symm.le
        · exact l1 ▸ h1
        · exact l2 ▸ h2
        · exact l3 ▸ by linarith
      · rw [facePr, l1, l2]

/-! ### The boundary of a disc, in a chart on the triangle -/

/-- The standard triangle onto the unit disc of `Dbl ℝ`. -/
noncomputable def triD (p : ℝ × ℝ) : Dbl ℝ :=
  sqd (2 * (p.1 + min p.1 p.2) - 1) (2 * (p.2 + min p.1 p.2) - 1)

theorem norm_triD {p : ℝ × ℝ} (h : p ∈ stdTri) :
    ‖triD p‖ ≤ 1 ∧ (‖triD p‖ = 1 ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1) := by
  obtain ⟨u, v⟩ := p
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3 ⊢
  rw [triD, norm_sqd]
  dsimp only
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → max |2 * a - 1| |2 * b - 1| ≤ 1 ∧
      (max |2 * a - 1| |2 * b - 1| = 1 ↔ a = 0 ∨ b = 1) := by
    intro a b ha hab hb
    refine ⟨max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩),
      fun h => ?_, ?_⟩
    · rcases max_choice |2 * a - 1| |2 * b - 1| with k | k <;> rw [k] at h <;>
        rcases (abs_eq zero_le_one).1 h with k | k
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl)
      · refine le_antisymm (max_le (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩))
          (le_max_of_le_left (by norm_num))
      · refine le_antisymm (max_le (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num))
          (le_max_of_le_right (by norm_num))
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    obtain ⟨k1, k2⟩ := key (u + u) (v + u) (by linarith) (by linarith) (by linarith)
    refine ⟨k1, k2.trans ⟨?_, ?_⟩⟩
    · rintro (k | k)
      exacts [Or.inl (by linarith), Or.inr (Or.inr (by linarith))]
    · rintro (k | k | k)
      exacts [Or.inl (by linarith), Or.inl (by linarith), Or.inr (by linarith)]
  · rw [min_eq_right h, max_comm]
    obtain ⟨k1, k2⟩ := key (v + v) (u + v) (by linarith) (by linarith) (by linarith)
    refine ⟨k1, k2.trans ⟨?_, ?_⟩⟩
    · rintro (k | k)
      exacts [Or.inr (Or.inl (by linarith)), Or.inr (Or.inr (by linarith))]
    · rintro (k | k | k)
      exacts [Or.inl (by linarith), Or.inl (by linarith), Or.inr (by linarith)]

theorem triD_stdTri : Continuous triD ∧ InjOn triD stdTri ∧ triD '' stdTri = closedBall 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ContinuousOn (fun p : ℝ × ℝ => pt
        (((2 * (p.1 + min p.1 p.2) - 1) + (2 * (p.2 + min p.1 p.2) - 1)) / 2)
        (((2 * (p.1 + min p.1 p.2) - 1) - (2 * (p.2 + min p.1 p.2) - 1)) / 2)) univ :=
      continuous_pt.comp_continuousOn (f := fun p : ℝ × ℝ =>
        (((2 * (p.1 + min p.1 p.2) - 1) + (2 * (p.2 + min p.1 p.2) - 1)) / 2,
        ((2 * (p.1 + min p.1 p.2) - 1) - (2 * (p.2 + min p.1 p.2) - 1)) / 2)) (by fun_prop)
    exact continuousOn_univ.1 h
  · rintro ⟨u, v⟩ - ⟨u', v'⟩ - e
    obtain ⟨e1, e2⟩ := sqd_inj e
    dsimp only at e1 e2
    rcases min_cases u v with ⟨k, h⟩ | ⟨k, h⟩ <;>
      rcases min_cases u' v' with ⟨k', h'⟩ | ⟨k', h'⟩ <;>
      rw [k, k'] at e1 e2 <;> ext <;> dsimp only <;> linarith
  · refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_closedBall_zero_iff.2 (norm_triD hp).1
    · rw [mem_closedBall_zero_iff, ← sqd_surj w, norm_sqd] at hw
      obtain ⟨a, ha⟩ : ∃ a, a = w.fst + w.snd := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = w.fst - w.snd := ⟨_, rfl⟩
      rw [← ha, ← hb] at hw
      obtain ⟨a1, a2⟩ := abs_le.1 ((le_max_left _ _).trans hw)
      obtain ⟨b1, b2⟩ := abs_le.1 ((le_max_right _ _).trans hw)
      rcases le_total a b with h | h
      · refine ⟨((a + 1) / 4, (b + 1) / 2 - (a + 1) / 4), ⟨?_, ?_, ?_⟩, ?_⟩
        · dsimp only; linarith
        · dsimp only; linarith
        · dsimp only; linarith
        · rw [← sqd_surj w, ← ha, ← hb, triD]
          dsimp only
          rw [min_eq_left (by linarith)]
          congr 1 <;> ring
      · refine ⟨((a + 1) / 2 - (b + 1) / 4, (b + 1) / 4), ⟨?_, ?_, ?_⟩, ?_⟩
        · dsimp only; linarith
        · dsimp only; linarith
        · dsimp only; linarith
        · rw [← sqd_surj w, ← ha, ← hb, triD]
          dsimp only
          rw [min_eq_right (by linarith)]
          congr 1 <;> ring

variable {T T' S S' D : SimplicialComplex ℝ (Sp 3)}

/-- A subcomplex with a chart on the standard triangle is a disc, and the chart gives its
boundary. -/
theorem isDiscCx_of_tri (hT : T.faces.Finite) (hD : D.faces ⊆ T.faces) {φ : Sp 3 → ℝ × ℝ}
    (hc : Continuous φ) (hi : InjOn φ D.space) (hs : φ '' D.space = stdTri) :
    IsDiscCx T D (bdryCx D) ∧ ∀ x ∈ D.space, (x ∈ (bdryCx D).space ↔
      (φ x).1 = 0 ∨ (φ x).2 = 0 ∨ (φ x).1 + (φ x).2 = 1) := by
  obtain ⟨C⟩ := nonempty_sqChart_stdTri
  obtain ⟨t1, t2, t3⟩ := triD_stdTri
  have m : MapsTo φ D.space stdTri := fun x hx => hs.subset (mem_image_of_mem φ hx)
  have d := isDiscCx_bdryCx hD (C.pull (isCompact_space (hT.subset hD)) hc.continuousOn hi hs)
  refine ⟨d, fun x hx => ?_⟩
  rw [d.mem_bdry_iff hT (α := triD ∘ φ) (t1.comp hc).continuousOn (t2.comp hi m)
    (by rw [image_comp, hs, t3]) hx]
  exact (norm_triD (m hx)).2

/-- **The boundary of the tetrahedron is a triangulated sphere**, in each finite complex in which
the faces are subcomplexes. -/
theorem tetra_discs (hT : T.faces.Finite) {F D : SimplicialComplex ℝ (Sp 3)}
    (hF : F.faces ⊆ T.faces) (hD : D.faces ⊆ T.faces)
    (eF : F.space = convexHull ℝ (tetF 0 : Set (Sp 3))) (eD : D.space = tetRest) :
    ∃ B, IsDiscCx T F B ∧ IsDiscCx T D B ∧ ∀ s ∈ F.faces, s ∈ D.faces → s ∈ B.faces := by
  obtain ⟨f1, f2⟩ := facePr_tetF
  obtain ⟨r1, r2⟩ := restPr_tetRest
  obtain ⟨dF, bF⟩ := isDiscCx_of_tri hT hF continuous_facePr (eF ▸ f1) (eF ▸ f2)
  obtain ⟨dD, bD⟩ := isDiscCx_of_tri hT hD continuous_restPr (eD ▸ r1) (eD ▸ r2)
  -- the two boundaries are the union of the edges of the first face
  let R : Set (Sp 3) := {x | x ∈ tetD ∧ tetL 0 x = 0 ∧ ∃ i, i ≠ 0 ∧ tetL i x = 0}
  have hF' : ∀ x, x ∈ (bdryCx F).space ↔ x ∈ R := by
    intro x
    constructor
    · intro hx
      have hxF := space_mono dF.bdSub hx
      have h := (bF x hxF).1 hx
      rw [eF, hull_tetF] at hxF
      have sx := sum_tetL x
      rw [Fin.sum_univ_four, hxF.2] at sx
      refine ⟨hxF.1, hxF.2, ?_⟩
      simp only [facePr] at h
      rcases h with h | h | h
      exacts [⟨1, by decide, h⟩, ⟨2, by decide, h⟩, ⟨3, by decide, by linarith⟩]
    · rintro ⟨h1, h2, i, hi, h3⟩
      refine (bF x (by rw [eF, hull_tetF]; exact ⟨h1, h2⟩)).2 ?_
      have sx := sum_tetL x
      rw [Fin.sum_univ_four, h2] at sx
      simp only [facePr]
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
      · right; right; simp at h3; linarith
  have hD' : ∀ x, x ∈ (bdryCx D).space ↔ x ∈ R := by
    intro x
    constructor
    · intro hx
      have hxD := space_mono dD.bdSub hx
      have h := (bD x hxD).1 hx
      rw [eD] at hxD
      have px := mem_tetD_iff_tetL.1 hxD.1
      have x0 := px 0
      have x1 := px 1
      have x2 := px 2
      have x3 := px 3
      have sx := sum_tetL x
      rw [Fin.sum_univ_four] at sx
      refine ⟨hxD.1, ?_, hxD.2⟩
      simp only [restPr] at h
      rcases h with h | h | h <;> linarith
    · rintro ⟨h1, h2, i, hi, h3⟩
      refine (bD x (by rw [eD]; exact ⟨h1, i, hi, h3⟩)).2 ?_
      have sx := sum_tetL x
      rw [Fin.sum_univ_four, h2] at sx
      simp only [restPr, h2, zero_div, add_zero]
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl h3
      · exact Or.inr (Or.inl h3)
      · right; right; simp at h3; linarith
  have a1 := dF.bdSub.trans dF.sub
  have a2 := dD.bdSub.trans dD.sub
  have same : bdryCx F = bdryCx D := SimplicialComplex.ext (Subset.antisymm
    (fun s hs => mem_of_bar a2 (a1 hs) ((hD' _).2 ((hF' _).1 (bar_mem_space hs))))
    fun s hs => mem_of_bar a1 (a2 hs) ((hF' _).2 ((hD' _).1 (bar_mem_space hs))))
  rw [← same] at dD
  refine ⟨bdryCx F, dF, dD, fun s hs hs' => mem_of_bar a1 (hF hs) ((hF' _).2 ?_)⟩
  have h1 := bar_mem_space hs
  have h2 := bar_mem_space hs'
  rw [eF, hull_tetF] at h1
  rw [eD] at h2
  exact ⟨h1.1, h1.2, h2.2⟩

/-! ### Triangulations adapted to a piecewise affine map -/

/-- **A triangulation adapted to the preimages by a piecewise affine map.** -/
theorem exists_preimage_cx {f : Sp 3 → Sp 3} {P : Set (Sp 3)} (hf : PLOn f P)
    {𝒯 : Set (Finset (Sp 3))} (h𝒯 : 𝒯.Finite)
    (ind : ∀ s ∈ 𝒯, AffineIndependent ℝ ((↑) : s → Sp 3)) :
    ∃ T : SimplicialComplex ℝ (Sp 3), T.faces.Finite ∧
      ∀ Z, (∀ y ∈ Z, ∃ s ∈ 𝒯, y ∈ convexHull ℝ (s : Set (Sp 3)) ∧
          convexHull ℝ (s : Set (Sp 3)) ⊆ Z) →
        ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = P ∩ f ⁻¹' Z := by
  classical
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall (0 : Sp 3)
  have hr' : P ⊆ closedBall 0 |r| := hr.trans (closedBall_subset_closedBall (le_abs_self r))
  obtain ⟨𝒬, rfl, hA⟩ := hf
  choose! A hA using hA
  -- the simplices with their vertices in one of the pieces
  let 𝒮 : Set (Finset (Sp 3)) :=
    {t | (∃ s ∈ 𝒬, t ⊆ s) ∧ AffineIndependent ℝ ((↑) : t → Sp 3)}
  have f𝒮 : 𝒮.Finite := (𝒬.biUnion Finset.powerset).finite_toSet.subset fun t ht => by
    obtain ⟨⟨s, hs, hts⟩, -⟩ := ht
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_powerset.2 hts⟩)
  choose! Ψ fΨ hΨ using fun s (hs : s ∈ 𝒮) => exists_halfspaces hs.2
  choose! Ω fΩ hΩ using fun s (hs : s ∈ 𝒯) => exists_halfspaces (ind s hs)
  -- the inequalities of a simplex of the image, pulled back by an affine map
  let pb : Finset (Sp 3) → (Sp 3 →L[ℝ] ℝ) × ℝ → (Sp 3 →L[ℝ] ℝ) × ℝ := fun s φ =>
    (φ.1.comp (LinearMap.toContinuousLinearMap (A s).linear), φ.1 (A s 0) + φ.2)
  have hpb : ∀ s φ x, affEv (pb s φ) x = affEv φ (A s x) := by
    intro s φ x
    have h : A s x = (A s).linear x + A s 0 := by
      have := (A s).map_vadd 0 x
      rwa [vadd_eq_add, add_zero, vadd_eq_add] at this
    rw [h]
    simp only [affEv, pb, map_add, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
    ring
  obtain ⟨T, t1, -, t3⟩ := exists_common_ineq r (Θ := (⋃ s ∈ 𝒮, Ψ s) ∪
    ⋃ s ∈ (𝒬 : Set (Finset (Sp 3))), ⋃ u ∈ 𝒯, pb s '' Ω u)
    ((f𝒮.biUnion fΨ).union (𝒬.finite_toSet.biUnion fun s _ =>
      h𝒯.biUnion fun u hu => (fΩ u hu).image _))
  refine ⟨T, t1, fun Z hZ => t3 _ (inter_subset_left.trans hr') fun x hx => ?_⟩
  obtain ⟨hxP, hxZ⟩ := hx
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hxP
  obtain ⟨u, hu, hxu, huZ⟩ := hZ _ hxZ
  rw [convexHull_eq_union] at hxs
  obtain ⟨t, hts, ht, hxt⟩ : ∃ t : Finset (Sp 3), (t : Set (Sp 3)) ⊆ s ∧
      AffineIndependent ℝ ((↑) : t → Sp 3) ∧ x ∈ convexHull ℝ (t : Set (Sp 3)) := by
    simpa only [mem_iUnion, exists_prop] using hxs
  have ht𝒮 : t ∈ 𝒮 := ⟨⟨s, hs, Finset.coe_subset.1 hts⟩, ht⟩
  have ev : ∀ y ∈ convexHull ℝ (t : Set (Sp 3)), f y = A s y := fun y hy =>
    hA s hs (convexHull_mono hts hy)
  refine ⟨Ψ t ∪ pb s '' Ω u, union_subset_union (subset_biUnion_of_mem ht𝒮)
    ((subset_biUnion_of_mem (u := fun u => pb s '' Ω u) hu).trans
      (subset_biUnion_of_mem (u := fun s => ⋃ u ∈ 𝒯, pb s '' Ω u) (Finset.mem_coe.2 hs))), ?_, ?_⟩
  · rintro φ (hφ | ⟨φ, hφ, rfl⟩)
    · exact (hΨ t ht𝒮).subset hxt φ hφ
    · rw [hpb, ← ev x hxt]; exact (hΩ u hu).subset hxu φ hφ
  · intro y hy
    have hyt : y ∈ convexHull ℝ (t : Set (Sp 3)) :=
      (hΨ t ht𝒮).symm.subset fun φ hφ => hy φ (Or.inl hφ)
    refine ⟨mem_iUnion₂.2 ⟨s, hs, convexHull_mono hts hyt⟩, huZ ((hΩ u hu).symm.subset
      fun φ hφ => ?_)⟩
    rw [ev y hyt, ← hpb]
    exact hy _ (Or.inr (mem_image_of_mem _ hφ))

/-! ### Polyhedral spheres -/

/-- **A polyhedral sphere is the space of a triangulated sphere.** -/
theorem _root_.DetCofPos.IsPLSphere.exists_sphCx {P : Set (Sp 3)} (hP : IsPLSphere P) :
    ∃ T S : SimplicialComplex ℝ (Sp 3), T.faces.Finite ∧ IsSphCx T S ∧ S.space = P := by
  obtain ⟨f, hf, inj, img⟩ := hP
  have kP := hf.isCompact
  -- the model
  have cF : ∀ y ∈ convexHull ℝ (tetF 0 : Set (Sp 3)), ∃ s ∈ range tetF,
      y ∈ convexHull ℝ (s : Set (Sp 3)) ∧ convexHull ℝ (s : Set (Sp 3)) ⊆
        convexHull ℝ (tetF 0 : Set (Sp 3)) := fun y hy => ⟨_, ⟨0, rfl⟩, hy, subset_rfl⟩
  have cR : ∀ y ∈ tetRest, ∃ s ∈ range tetF, y ∈ convexHull ℝ (s : Set (Sp 3)) ∧
      convexHull ℝ (s : Set (Sp 3)) ⊆ tetRest := by
    rintro y ⟨hy, i, hi, h⟩
    refine ⟨_, ⟨i, rfl⟩, ?_, ?_⟩
    · rw [hull_tetF]; exact ⟨hy, h⟩
    · rw [hull_tetF]; exact fun z hz => ⟨hz.1, i, hi, hz.2⟩
  have ind : ∀ s ∈ range tetF, AffineIndependent ℝ ((↑) : s → Sp 3) := by
    rintro _ ⟨i, rfl⟩; exact indep_tetF i
  have bdd : ∀ s ∈ range tetF, convexHull ℝ (s : Set (Sp 3)) ⊆ tetD := by
    rintro _ ⟨i, rfl⟩; rw [hull_tetF]; exact fun x hx => hx.1
  obtain ⟨r, hr⟩ := isCompact_tetD.isBounded.subset_closedBall (0 : Sp 3)
  obtain ⟨T, t1, -, t2⟩ := exists_common r (finite_range tetF) ind fun s hs =>
    ((bdd s hs).trans hr).trans (closedBall_subset_closedBall (le_abs_self r))
  obtain ⟨F, f1, f2⟩ := t2 _ cF
  obtain ⟨D, d1, d2⟩ := t2 _ cR
  obtain ⟨B, dF, dD, hB⟩ := tetra_discs t1 f1 d1 f2 d2
  have e : F.space ∪ D.space = f '' P := by rw [f2, d2, frontier_eq, img]
  -- its image by the inverse map
  obtain ⟨T', t1', t2'⟩ := exists_preimage_cx hf (finite_range tetF) ind
  obtain ⟨F', f1', f2'⟩ := t2' _ cF
  obtain ⟨D', d1', d2'⟩ := t2' _ cR
  have inv : ∀ x ∈ P, invFunOn f P (f x) = x := fun x hx => inj.leftInvOn_invFunOn hx
  have im : ∀ Z ⊆ f '' P, P ∩ f ⁻¹' Z = invFunOn f P '' Z := by
    intro Z hZ
    ext x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨f x, h2, inv x h1⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hZ hy
      rw [inv x hx]; exact ⟨hx, hy⟩
  obtain ⟨σ, hσ⟩ := sphere_of_discs t1 t1' dF dD hB (H := invFunOn f P)
    (e ▸ continuousOn_of_leftInv kP hf.continuousOn inv)
    (by
      rw [e]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [inv x hx, inv y hy] at h; rw [h])
    f1' d1' (by rw [f2', im _ (f2 ▸ e ▸ subset_union_left), f2])
    (by rw [d2', im _ (d2 ▸ e ▸ subset_union_right), d2])
  refine ⟨T', _, t1', σ, hσ.trans ?_⟩
  rw [e, ← im _ subset_rfl, inter_eq_left.2 (subset_preimage_image f P)]

/-- **A subcomplex whose space is a polyhedral sphere is a triangulated sphere.** -/
theorem _root_.DetCofPos.IsPLSphere.isSphCx (hS : IsPLSphere S.space) (hT : T.faces.Finite)
    (h : S.faces ⊆ T.faces) : IsSphCx T S := by
  obtain ⟨T₀, S₀, h1, h2, h3⟩ := hS.exists_sphCx
  exact h2.of_space h1 hT h h3.symm

end DetCofPos.Alexander
