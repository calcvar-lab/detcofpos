import DetCofPos.Alexander.ImageCx
import DetCofPos.Alexander.WindowFloor

/-!
# Steps 3 and 5 for a triangulated sphere

End of the link between Step 3 and Step 5 in Section 4 of [Alex]. The triangulation of the image
surface was an assumption of `IsTower.floors`. Here it is constructed, with `exists_image_sphere`.

* `wallIneq`: the six affine inequalities that define `C × [a, b]`, for a square `C`.
* `HasFloors`: the conclusion of `IsTower.floors` for one window.
* `IsTower.straighten_floors`: a triangulated sphere in the interior of the slab has an image that
  is vertical between the vertices, that is a triangulated sphere, and that has floors at the two
  ends of each window placed between two bands.

Assumptions: the cut complexes (`IsTower`), and the general position `IsTrans` of the initial sphere
at the two ends of the window. The number of simplices of the new triangulation is not bounded, and
the triangulation does not contain the boxes. So Step 4 cannot be applied yet.
-/

open Set Metric Filter Topology Geometry

namespace DetCofPos.Alexander

/-- The six affine inequalities that define `C × [a, b]`. -/
noncomputable def wallIneq (c : Sp 2) (r a b : ℝ) : Set ((Sp 3 →L[ℝ] ℝ) × ℝ) :=
  range (fun p : Fin 2 × Bool => (-hc p.1 p.2, r + sg p.2 * c p.1)) ∪
    {(ContinuousLinearMap.proj 2, -a), (-ContinuousLinearMap.proj 2, b)}

theorem wall_eq_ineq {c : Sp 2} {r a b : ℝ} (hr : 0 ≤ r) :
    wall (closedBall c r) a b = {x | ∀ φ ∈ wallIneq c r a b, 0 ≤ affEv φ x} := by
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩ φ (⟨⟨i, ε⟩, rfl⟩ | rfl | rfl)
    · have := (mem_sq hr).1 h1 i ε
      change 0 ≤ -hc i ε x + (r + sg ε * c i); linarith
    · change 0 ≤ x 2 + -a; linarith
    · change 0 ≤ -x 2 + b; linarith
  · intro h
    have h1 : 0 ≤ x 2 + -a := h _ (Or.inr (Or.inl rfl))
    have h2 : 0 ≤ -x 2 + b := h _ (Or.inr (Or.inr rfl))
    refine ⟨(mem_sq hr).2 fun i ε => ?_, by linarith, by linarith⟩
    have h3 : 0 ≤ -hc i ε x + (r + sg ε * c i) := h _ (Or.inl (mem_range_self (i, ε)))
    linarith

/-- The surface `S`, without the box `D × [a, b]`, has floors at the heights `a` and `b`. The
surface is vertical on `[α, a]` and on `[b, β]`. -/
def HasFloors (S V : Set (Sp 3)) (D : Set (Sp 2)) (α a b β : ℝ) : Prop :=
  (∀ α', a < α' → α' < b → ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)), ∀ t : ℕ → ℝ,
    (∀ j < m, b ≤ t j) → (∀ j < m, t j - b ≤ b - α') → (∀ j < m, 2 * (t j - b) ≤ β - b) →
    (∀ j < m, ∀ k < m, j < k → t j < t k) →
    IsFloor (cut (sect V b) (sect S b) D) (sect S b) m Q (removed S V D a b) α' b β t) ∧
  ∀ β', β' < b → ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)), ∀ t : ℕ → ℝ,
    (∀ j < m, a ≤ t j) → (∀ j < m, t j - a ≤ a - α) → (∀ j < m, 2 * (t j - a) ≤ β' - a) →
    (∀ j < m, ∀ k < m, j < k → t j < t k) →
    IsFloor (sect S a) (cut (sect V a) (sect S a) D) m Q (removed S V D a b) α a β' t

/-- **Steps 3 and 5 for a triangulated sphere.** -/
theorem IsTower.straighten_floors {T T' : ℕ → SimplicialComplex ℝ (Sp 3)} {N R₀ δ r : ℝ} {c : Sp 2}
    {v : ℕ → Sp 3} {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {n : ℕ} {P T₀ : SimplicialComplex ℝ (Sp 3)}
    (h : IsTower P.space T T' N R₀ δ c r v q r' a b n) (hT₀ : T₀.faces.Finite) (σ : IsSphCx T₀ P)
    (hS : P.space ⊆ interior (wall (closedBall c r) (a 0) (b n))) :
    ∃ (H : Sp 3 → Sp 3) (T₁ S₁ : SimplicialComplex ℝ (Sp 3)),
      IsDist ((n + 1) * (winConst N R₀ δ + bandC' N R₀ δ)) H (wall (closedBall c r) (a 0) (b n))
        (wall (closedBall c r) (a 0) (b n)) ∧
      (∀ i ≤ n, IsWinMap (T i) c r (v i) (q i) (r' i) (a i) (b i) H) ∧
      (∀ i < n, IsBand (closedBall c r)
        (H '' (P.space ∩ wall (closedBall c r) (b i) (a (i + 1)))) (b i) (a (i + 1))
        ((a (i + 1) - b i) / 4) (bandC' N R₀ δ)) ∧
      T₁.faces.Finite ∧ T₁.space = wall (closedBall c r) (a 0) (b n) ∧ IsSphCx T₁ S₁ ∧
      S₁.space = H '' P.space ∧ S₁.space ⊆ interior T₁.space ∧
      IsSides S₁.space (inside S₁.space) ∧
      ∀ i, i + 1 < n → IsTrans P (q (i + 1)) (r' (i + 1)) (a (i + 1)) →
        IsTrans P (q (i + 1)) (r' (i + 1)) (b (i + 1)) →
        HasFloors S₁.space (inside S₁.space) (closedBall (q (i + 1)) (r' (i + 1)))
          (a (i + 1) - (a (i + 1) - b i) / 4) (a (i + 1)) (b (i + 1))
          (b (i + 1) + (a (i + 2) - b (i + 1)) / 4) := by
  obtain ⟨H, H1, H2, -, H4, H5, -⟩ := straighten h
  have w0 := h.win 0 (Nat.zero_le n)
  have r0 : 0 ≤ r := by
    have h1 := w0.pos.trans_le w0.r'_pos
    linarith [w0.inside 0, abs_nonneg (q 0 0 - c 0)]
  have kA : IsCompact (wall (closedBall c r) (a 0) (b n)) :=
    isCompact_wall (isCompact_closedBall _ _) _ _
  have hS' := hS.trans interior_subset
  obtain ⟨T₁, S₁, t1, t2, t3, t4⟩ := exists_image_sphere σ hT₀ H1 kA
    ((finite_range _).union (toFinite _)) (wall_eq_ineq r0) hS'
  have hint : S₁.space ⊆ interior T₁.space := by
    have o := isOpen_image_three isOpen_interior (H1.contOn.mono interior_subset)
      (H1.inj.mono interior_subset)
    rw [t2, t4]
    exact (image_mono hS).trans (interior_maximal ((image_mono interior_subset).trans
      H1.image.subset) o)
  have hTc : IsPreconnected T₁.spaceᶜ := by
    rw [t2]; exact isPreconnected_compl_of_convex kA (convex_wall (convex_closedBall _ _) _ _)
  obtain ⟨K, -, k2, k3⟩ := t3.exists_region t1 hTc hint
  rw [k2] at k3
  exact ⟨H, T₁, S₁, H1, fun i hi => (H4 i hi).1, H5, t1, t2, t3, t4, hint, k3, fun i hi ta tb =>
    h.floors hS' H2 H4 H5 t1 t3 t4 k3 rfl (fun s hs => σ.card_le hs) hi ta tb⟩

end DetCofPos.Alexander
