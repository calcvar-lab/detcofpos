import DetCofPos.Alexander.Window
import DetCofPos.Alexander.Test3D

/-!
# Test of the window of a vertex

The Kuhn triangulation of the cube `[-1, 3]³` is sheared, so that its vertices have different
heights. The slab of half-height `1 / 50` around the image of the vertex `(1, 1, 1)` contains no
other vertex.

* `mapCx`: the image of a complex by a linear isomorphism.
* `window_test`: this complex satisfies all the assumptions `IsWin`, and `window` applies to it.

The assumptions `IsTower` of the global statement are not tested with two windows.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hull_map (A : E ≃ₗ[ℝ] E) (s : Finset E) (x : E) :
    A x ∈ convexHull ℝ ((s.map A.toEquiv.toEmbedding : Finset E) : Set E) ↔
      x ∈ convexHull ℝ (s : Set E) := by
  have e : ((s.map A.toEquiv.toEmbedding : Finset E) : Set E) = (A : E →ₗ[ℝ] E) '' s := by
    rw [Finset.coe_map]; rfl
  rw [e, ← LinearMap.image_convexHull]
  exact A.injective.mem_set_image

/-- The complex whose image by `A` is `K`. -/
def mapCx (A : E ≃ₗ[ℝ] E) (K : SimplicialComplex ℝ E) : SimplicialComplex ℝ E where
  faces := {s | s.map A.toEquiv.toEmbedding ∈ K.faces}
  isRelLowerSet_faces := fun _ hs => ⟨Finset.map_nonempty.1 (K.nonempty_of_mem_faces hs),
    fun _ hts ht => K.down_closed hs (Finset.map_subset_map.2 hts) (Finset.map_nonempty.2 ht)⟩
  indep := fun {s} hs => by
    have h := K.indep hs
    let g : s ↪ (s.map A.toEquiv.toEmbedding : Finset E) :=
      ⟨fun x => ⟨A x, Finset.mem_map_of_mem A.toEquiv.toEmbedding x.2⟩, fun x y e =>
        Subtype.ext (A.injective (congrArg Subtype.val e))⟩
    exact (h.comp_embedding g).of_comp (A : E →ₗ[ℝ] E).toAffineMap
  inter_subset_convexHull := fun {s t} hs ht x hx => by
    classical
    have h := K.inter_subset_convexHull hs ht ⟨(hull_map A s x).2 hx.1, (hull_map A t x).2 hx.2⟩
    rw [← Finset.coe_inter, ← Finset.map_inter, hull_map, Finset.coe_inter] at h
    exact h

theorem mapCx_space (A : E ≃ₗ[ℝ] E) (K : SimplicialComplex ℝ E) (x : E) :
    x ∈ (mapCx A K).space ↔ A x ∈ K.space := by
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 h
    exact SimplicialComplex.mem_space_iff.2 ⟨_, hs, (hull_map A s x).2 hx⟩
  · intro h
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 h
    have e : (s.map A.symm.toEquiv.toEmbedding).map A.toEquiv.toEmbedding = s := by
      ext y; simp
    refine SimplicialComplex.mem_space_iff.2 ⟨s.map A.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · change Finset.map _ _ ∈ K.faces
      rwa [e]
    · rw [← hull_map A, e]; exact hx

theorem mapCx_finite (A : E ≃ₗ[ℝ] E) {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    (mapCx A K).faces.Finite :=
  hK.preimage (Finset.map_injective _).injOn

end

/-- The inverse of the shear: the height decreases by `x 0 / 5 + x 1 / 25`. -/
noncomputable def unshear : Sp 3 ≃ₗ[ℝ] Sp 3 where
  toFun x := ![x 0, x 1, x 2 - x 0 / 5 - x 1 / 25]
  invFun x := ![x 0, x 1, x 2 + x 0 / 5 + x 1 / 25]
  map_add' x y := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change (x 2 + y 2) - (x 0 + y 0) / 5 - (x 1 + y 1) / 25 =
        (x 2 - x 0 / 5 - x 1 / 25) + (y 2 - y 0 / 5 - y 1 / 25)
      ring
  map_smul' t x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change t * x 2 - t * x 0 / 5 - t * x 1 / 25 = t * (x 2 - x 0 / 5 - x 1 / 25)
      ring
  left_inv x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change x 2 - x 0 / 5 - x 1 / 25 + x 0 / 5 + x 1 / 25 = x 2
      ring
  right_inv x := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change x 2 + x 0 / 5 + x 1 / 25 - x 0 / 5 - x 1 / 25 = x 2
      ring

/-- The vertex of the window. -/
noncomputable def vtx : Sp 3 := ![1, 1, 31 / 25]

/-- **The test of the window.** -/
theorem window_test : ∃ N R₀ : ℝ,
    IsWin (mapCx unshear kuhn) N R₀ (1 / 50) (fun _ => 1) 2 vtx (fun _ => 1) 1
      (61 / 50) (63 / 50) ∧
    ∃ E : Sp 3 → Sp 3,
      IsDist (winConst N R₀ (1 / 50)) E (wall (closedBall (fun _ => 1) 2) (61 / 50) (63 / 50))
        (wall (closedBall (fun _ => 1) 2) (61 / 50) (63 / 50)) ∧
      IsWinMap (mapCx unshear kuhn) (fun _ => 1) 2 vtx (fun _ => 1) 1 (61 / 50) (63 / 50) E := by
  have fin := mapCx_finite unshear kuhn_finite
  obtain ⟨R, hR, hc⟩ := exists_ctrl fin
  have hN : (0 : ℝ) ≤ (mapCx unshear kuhn).faces.ncard := Nat.cast_nonneg _
  -- the vertices are images of integer points
  have lat : ∀ s ∈ (mapCx unshear kuhn).faces, ∀ w ∈ s, IsLat (unshear w) := fun s hs w hw =>
    hs.2.1 _ (Finset.mem_map_of_mem unshear.toEquiv.toEmbedding hw)
  have adj : ∀ s ∈ (mapCx unshear kuhn).faces, ∀ w ∈ s, ∀ w' ∈ s,
      Adj (unshear w) (unshear w') ∨ Adj (unshear w') (unshear w) := fun s hs w hw w' hw' =>
    hs.2.2 _ (Finset.mem_map_of_mem unshear.toEquiv.toEmbedding hw) _
      (Finset.mem_map_of_mem unshear.toEquiv.toEmbedding hw')
  have hh : ∀ (w : Sp 3) (i : Fin 2), hor w i = unshear w (Fin.castSucc i) := fun w i => by
    fin_cases i <;> rfl
  have h2 : ∀ w : Sp 3, w 2 = unshear w 2 + unshear w 0 / 5 + unshear w 1 / 25 := fun w => by
    change w 2 = w 2 - w 0 / 5 - w 1 / 25 + w 0 / 5 + w 1 / 25
    ring
  have memC : ∀ p : Sp 2, p ∈ closedBall (fun _ => (1 : ℝ)) 2 ↔ ∀ i, -1 ≤ p i ∧ p i ≤ 3 := by
    intro p
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg zero_le_two]
    refine forall_congr' fun i => ?_
    change |p i - 1| ≤ 2 ↔ _
    rw [abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have W : IsWin (mapCx unshear kuhn) ((mapCx unshear kuhn).faces.ncard + 1) (R + 2) (1 / 50)
      (fun _ => 1) 2 vtx (fun _ => 1) 1 (61 / 50) (63 / 50) := by
    refine ⟨fin, by linarith, by linarith, fun s hs x hx y hy => ?_, by linarith, by norm_num,
      by norm_num, fun x h1 h3 hx => ?_, fun s hs w hw => ?_, fun s hs i ε => ?_,
      fun s hs w hw hwv => ?_, fun i => ?_, by change (61 / 50 + 1 / 50 : ℝ) ≤ 31 / 25; norm_num,
      by change (31 / 25 + 1 / 50 : ℝ) ≤ 63 / 50; norm_num, fun i => by norm_num, by linarith,
      by linarith⟩
    · obtain ⟨k1, k2⟩ := hc s hs x hx y hy
      exact ⟨k1.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
        k2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩
    · rw [mapCx_space, kuhn_space]
      have hx := (memC _).1 hx
      obtain ⟨a0, b0⟩ : -1 ≤ x 0 ∧ x 0 ≤ 3 := hx 0
      obtain ⟨a1, b1⟩ : -1 ≤ x 1 ∧ x 1 ≤ 3 := hx 1
      refine ⟨fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · exact a0
        · exact a1
        · change -1 ≤ x 2 - x 0 / 5 - x 1 / 25; linarith
      · fin_cases i
        · exact b0
        · exact b1
        · change x 2 - x 0 / 5 - x 1 / 25 ≤ 3; linarith
    · obtain ⟨z, z1, z2⟩ := lat s hs w hw
      refine (memC _).2 fun i => ?_
      rw [hh, z1]
      exact ⟨by exact_mod_cast (z2 _).1, by exact_mod_cast (z2 _).2⟩
    · -- two integers at distance at most one are on the same side of an integer
      have key : ∀ m : ℤ, (∀ w ∈ s, hor w i ≤ m) ∨ ∀ w ∈ s, (m : ℝ) ≤ hor w i := by
        intro m
        by_contra! k
        obtain ⟨⟨w, hw, k1⟩, w', hw', k2⟩ := k
        obtain ⟨z, z1, -⟩ := lat s hs w hw
        obtain ⟨z', z1', -⟩ := lat s hs w' hw'
        rw [hh, z1] at k1
        rw [hh, z1'] at k2
        have k1 : m < z (Fin.castSucc i) := by exact_mod_cast k1
        have k2 : z' (Fin.castSucc i) < m := by exact_mod_cast k2
        have k3 : (z' (Fin.castSucc i) : ℝ) + 2 ≤ z (Fin.castSucc i) := by
          exact_mod_cast (by omega : z' (Fin.castSucc i) + 2 ≤ z (Fin.castSucc i))
        rcases adj s hs w hw w' hw' with h | h
        · have := h (Fin.castSucc i); rw [z1, z1'] at this; linarith [this.1, this.2]
        · have := h (Fin.castSucc i); rw [z1, z1'] at this; linarith [this.1, this.2]
      simp only [hc_apply]
      cases ε
      · simp only [sg, Bool.false_eq_true, if_false]
        refine (key 0).symm.imp (fun k w hw => ?_) fun k w hw => ?_
        all_goals have := k w hw; push_cast at this; linarith
      · simp only [sg, if_true]
        refine (key 2).imp (fun k w hw => ?_) fun k w hw => ?_
        all_goals have := k w hw; push_cast at this; linarith
    · obtain ⟨z, z1, z2⟩ := lat s hs w hw
      have e : w 2 = ((25 * z 2 + 5 * z 0 + z 1 : ℤ) : ℝ) / 25 := by
        rw [h2 w, z1, z1, z1]; push_cast; ring
      have b0 := z2 0
      have b1 := z2 1
      have b2 := z2 2
      have ne : 25 * z 2 + 5 * z 0 + z 1 ≠ 31 := by
        intro h
        have e0 : z 0 = 1 := by omega
        have e1 : z 1 = 1 := by omega
        refine hwv (funext fun i => ?_)
        have w0 : w 0 = z 0 := z1 0
        have w1 : w 1 = z 1 := z1 1
        fin_cases i
        · change w 0 = 1; rw [w0, e0]; norm_num
        · change w 1 = 1; rw [w1, e1]; norm_num
        · change w 2 = 31 / 25; rw [e, h]; norm_num
      rw [e]
      rcases lt_or_gt_of_ne ne with h | h
      · have : ((25 * z 2 + 5 * z 0 + z 1 : ℤ) : ℝ) ≤ 30 := by
          exact_mod_cast (by omega : 25 * z 2 + 5 * z 0 + z 1 ≤ 30)
        left; linarith
      · have : (32 : ℝ) ≤ ((25 * z 2 + 5 * z 0 + z 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : 32 ≤ 25 * z 2 + 5 * z 0 + z 1)
        right; linarith
    · have : hor vtx i = 1 := by fin_cases i <;> rfl
      rw [this]; norm_num
  obtain ⟨E, e1, e2, -⟩ := window W
  exact ⟨_, _, W, E, e1, e2⟩

end DetCofPos.Alexander
