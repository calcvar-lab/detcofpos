import DetCofPos.Annulus.Theorem
import DetCofPos.Analysis.Domain

/-!
# Charts, and the region between two nested balls

* `IsChart` : the charts of Section 14 of the article. `K` is `{y | tetN y ≤ 1}`.
* `exists_ring` : `lem:ring`.
-/

open Set Function Metric Topology Geometry

namespace DetCofPos.Paper

open DetCofPos

/-- A polyhedral sphere: a finite union of triangles, homeomorphic to the unit sphere. -/
def IsPolySphere (P : Set (Sp 3)) : Prop :=
  (∃ 𝒯 : Finset (Finset (Sp 3)), (∀ t ∈ 𝒯, t.card = 3 ∧
    AffineIndependent ℝ ((↑) : t → Sp 3)) ∧ P = ⋃ t ∈ 𝒯, convexHull ℝ (t : Set (Sp 3))) ∧
    Nonempty (P ≃ₜ sph 1)

/-- `D` is covered by at most `L` compact convex subsets of `D` on which `f` is affine. -/
def AffineCover (L : ℝ) (D : Set (Sp 3)) (f : Sp 3 → Sp 3) : Prop :=
  ∃ I : Finset (Set (Sp 3)), (I.card : ℝ) ≤ L ∧ (∀ C ∈ I, IsCompact C ∧ Convex ℝ C) ∧
    ⋃ C ∈ I, C = D ∧ ∀ C ∈ I, ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn f A C

/-- `(G, f)` is a chart of `P` with constant `L`. Here `D (P) = P ∪ inner P`. -/
structure IsChart (L : ℝ) (P G : Set (Sp 3)) (f : Sp 3 → Sp 3) : Prop where
  compact : IsCompact G
  sub : P ∪ inner P ⊆ G
  biLip : BiLip L f G
  image : f '' G = {y | tetN y ≤ 2}
  ball : f '' (P ∪ inner P) = {y | tetN y ≤ 1}
  sphere : f '' P = {y | tetN y = 1}
  pieces : AffineCover L (P ∪ inner P) f

theorem IsChart.isBallChart {L : ℝ} (hL : 1 ≤ L) {P G : Set (Sp 3)} {f : Sp 3 → Sp 3}
    (h : IsChart L P G f) : IsBallChart L P G f := by
  have hinj := h.biLip.injOn hL
  have key : ∀ x ∈ G, (tetN (f x) = 1 ↔ x ∈ P) := fun x hx => by
    refine ⟨fun h1 => ?_, fun h1 => h.sphere.subset (mem_image_of_mem f h1)⟩
    obtain ⟨y, hy, e⟩ := h.sphere.symm.subset h1
    exact hinj (h.sub (Or.inl hy)) hx e ▸ hy
  refine ⟨h.compact, h.biLip, h.image, h.sub, key, fun x hx => ⟨fun h1 => ?_, fun h1 => ?_⟩, ?_⟩
  · obtain ⟨y, hy, e⟩ := h.ball.symm.subset (show f x ∈ {y | tetN y ≤ 1} from h1.le)
    obtain rfl := hinj (h.sub hy) hx e
    exact hy.resolve_left fun h2 => h1.ne ((key y hx).2 h2)
  · exact lt_of_le_of_ne (h.ball.subset (mem_image_of_mem f (Or.inr h1)))
      fun h2 => h1.1 ((key x hx).1 h2)
  · obtain ⟨I, h1, h2, h3, h4⟩ := h.pieces
    exact ⟨I, h1, fun C hC => (h2 C hC).2, h3 ▸ subset_union_right, h4⟩

/-- A homeomorphism between compact sets of `ℝ³` maps the boundary onto the boundary. -/
theorem image_frontier {E K₀ : Set (Sp 3)} (hE : IsCompact E) {h : Sp 3 → Sp 3}
    (hc : ContinuousOn h E) (hi : InjOn h E) (him : h '' E = K₀) {x : Sp 3} (hx : x ∈ E) :
    h x ∈ interior K₀ ↔ x ∈ interior E := by
  constructor
  · intro h1
    have hK : IsCompact K₀ := him ▸ hE.image_of_continuousOn hc
    -- the inverse is continuous
    set i := invFunOn h E with hidef
    have hl : LeftInvOn i h E := hi.leftInvOn_invFunOn
    have hiK : ∀ y ∈ K₀, i y ∈ E ∧ h (i y) = y := fun y hy => by
      have : y ∈ h '' E := him ▸ hy
      exact ⟨invFunOn_mem this, invFunOn_eq this⟩
    have hic : ContinuousOn i K₀ := by
      rw [continuousOn_iff_isClosed]
      intro t ht
      have hcomp : IsCompact (h '' (E ∩ t)) :=
        (hE.inter_right ht).image_of_continuousOn (hc.mono inter_subset_left)
      refine ⟨_, hcomp.isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨h2, h3⟩; exact ⟨⟨i y, ⟨(hiK y h3).1, h2⟩, (hiK y h3).2⟩, h3⟩
      · rintro ⟨⟨z, ⟨hz, hzt⟩, rfl⟩, h3⟩
        exact ⟨show i (h z) ∈ t by rw [hl hz]; exact hzt, h3⟩
    have hii : InjOn i K₀ := fun y hy z hz e => by rw [← (hiK y hy).2, e, (hiK z hz).2]
    have ho := isOpen_image_three isOpen_interior (hic.mono interior_subset)
      (hii.mono interior_subset)
    have hsub : i '' interior K₀ ⊆ E := by
      rintro _ ⟨y, hy, rfl⟩; exact (hiK y (interior_subset hy)).1
    exact interior_maximal hsub ho ⟨h x, h1, hl hx⟩
  · intro h1
    have ho := isOpen_image_three isOpen_interior (hc.mono interior_subset)
      (hi.mono interior_subset)
    exact interior_maximal (him ▸ image_mono interior_subset) ho (mem_image_of_mem h h1)

/-- **`lem:ring`.** -/
theorem exists_ring : ∃ (C : ℝ) (l : ℕ), 1 ≤ C ∧ 1 ≤ l ∧ ∀ L : ℝ, 1 ≤ L →
    ∀ (P G : Set (Sp 3)) (f : Sp 3 → Sp 3), IsPolySphere P → IsChart L P G f →
    ∀ (E K₀ : Set (Sp 3)) (h : Sp 3 → Sp 3), IsCompact E → G ⊆ interior E →
      BiLip L h E → h '' E = K₀ → Convex ℝ K₀ → (∀ y ∈ K₀, ∀ z ∈ K₀, eN (y - z) ≤ 2) →
      AffineCover L (P ∪ inner P) h →
      ∃ φ : Sp 3 → Sp 3, BiLip (C * L ^ l) φ (E \ inner P) ∧
        φ '' (E \ inner P) = annulus 1 2 ∧ φ '' P = sph 1 ∧ φ '' frontier E = sph 2 := by
  refine ⟨2 * 10 ^ 12, 25, by norm_num, by norm_num, fun L hL P G f _ hf E K₀ h hE hG hh him hconv
    hdiam hp => ?_⟩
  have hc := hh.continuousOn
  have hi := hh.injOn hL
  have hK : IsCompact K₀ := him ▸ hE.image_of_continuousOn hc
  have key : ∀ x ∈ E, (h x ∈ interior K₀ ↔ x ∈ interior E) := fun x hx =>
    image_frontier hE hc hi him hx
  obtain ⟨I, h1, h2, h3, h4⟩ := hp
  obtain ⟨φ, a1, a2, a3, a4⟩ := exists_annulusChart hL (hf.isBallChart hL) hh him hconv
    hK.isClosed hdiam (fun x hx => ⟨interior_subset (hG hx),
      (key x (interior_subset (hG hx))).2 (hG hx)⟩)
    ⟨I, h1, fun C hC => (h2 C hC).2, h3 ▸ subset_union_right, h4⟩
  refine ⟨φ, a1, a2, a3, ?_⟩
  rw [← a4]
  congr 1
  ext x
  rw [hE.isClosed.frontier_eq]
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨hx, ?_⟩
    rw [hK.isClosed.frontier_eq]
    exact ⟨him ▸ mem_image_of_mem h hx, fun h5 => hx' ((key x hx).1 h5)⟩
  · rintro ⟨hx, hx'⟩
    rw [hK.isClosed.frontier_eq] at hx'
    exact ⟨hx, fun h5 => hx'.2 ((key x hx).2 h5)⟩

end DetCofPos.Paper
