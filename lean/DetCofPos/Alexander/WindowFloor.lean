import DetCofPos.Alexander.SquareCross
import DetCofPos.Alexander.Straighten

/-!
# The floors of the surface given by Step 3

The assumptions of `Floor.lean` are deduced from Step 3 in Section 4 of [Alex]. Let `H` be the map
of `straighten`, and let `S₁` be the image of the sphere. In the window `i`, let `d` be the square
of the box.

* `IsWinMap.vertical`: `S₁` is vertical outside the interior of `d`.
* `IsWinMap.cross`: at the boundary of `d`, one arm of the section of `S₁` enters `d`, and the other
  one leaves it. This follows from the general position `IsTrans` of the initial sphere.
* `IsTower.floors_of_vert`: the surface without the box satisfies `IsFloor` at the two ends of the
  window, if the surface is vertical on each side of the window.
* `IsTower.floors`: the same conclusion for a window between two bands.

Assumptions of `IsTower.floors`: `S₁` is a triangulated sphere that bounds `V`, there is a band on
each side of the window, and the initial sphere satisfies `IsTrans` at the two ends. The
triangulation of `S₁` and the choice of `d` are not constructed.
-/

open Set Metric Filter Topology Geometry

namespace DetCofPos.Alexander

variable {T : SimplicialComplex ℝ (Sp 3)} {N R₀ δ r r' a b R z : ℝ} {c q : Sp 2} {v : Sp 3}
  {E : Sp 3 → Sp 3} {S S₁ : Set (Sp 3)}

theorem outs_iff (h0 : 0 < r') {x : Sp 3} :
    Outs q r' x ↔ hor x ∉ interior (closedBall q r') := by
  have s1 : sg true = 1 := by simp [sg]
  have s2 : sg false = -1 := by simp [sg]
  rw [mem_square_int h0, not_forall]
  constructor
  · rintro ⟨i, ε, h⟩
    refine ⟨i, fun k => ?_⟩
    rw [abs_lt] at k
    rw [hc_apply] at h
    cases ε
    · rw [s2] at h; linarith [k.1]
    · rw [s1] at h; linarith [k.2]
  · rintro ⟨i, h⟩
    rw [not_lt] at h
    rcases le_abs'.1 h with k | k
    · exact ⟨i, false, by rw [hc_apply, s2]; linarith⟩
    · exact ⟨i, true, by rw [hc_apply, s1]; linarith⟩

section Window

variable (w : IsWin T N R₀ δ c r v q r' a b) (hE : IsWinMap T c r v q r' a b E)
  (hR : IsDist R E (wall (closedBall c r) a b) (wall (closedBall c r) a b))
  {K : SimplicialComplex ℝ (Sp 3)} (hK : K.faces ⊆ T.faces)
  (hKS : ∀ x ∈ wall (closedBall c r) a b, x ∈ K.space ↔ x ∈ S)
  (hS : S ⊆ {x | hor x ∈ closedBall c r})
  (h₁ : ∀ x : Sp 3, a ≤ x 2 → x 2 ≤ b → (x ∈ S₁ ↔ x ∈ E '' (S ∩ wall (closedBall c r) a b)))
include w hE hR hK hKS h₁

/-- Outside the interior of `d`, the image is given by the section of the surface at the
height `a`. -/
theorem IsWinMap.mem_iff {x : Sp 3} (h1 : a ≤ x 2) (h2 : x 2 ≤ b)
    (hx : hor x ∉ interior (closedBall q r')) :
    x ∈ S₁ ↔ hor x ∈ closedBall c r ∧ lifted a (hor x) ∈ K.space := by
  have r0 : 0 < r' := w.pos.trans_le w.r'_pos
  rw [h₁ x h1 h2]
  constructor
  · rintro ⟨y, ⟨hy, hyw⟩, rfl⟩
    have ho := (hE.out y hyw).1 ((outs_iff r0).2 hx)
    exact ⟨(hR.mapsTo hyw).1, (hE.vert K hK y hyw ho).2 ((hKS y hyw).2 hy)⟩
  · rintro ⟨hc, k⟩
    have hxw : x ∈ wall (closedBall c r) a b := ⟨hc, h1, h2⟩
    obtain ⟨y, hyw, rfl⟩ := hR.image.symm.subset hxw
    have ho := (hE.out y hyw).1 ((outs_iff r0).2 hx)
    exact ⟨y, ⟨(hKS y hyw).1 ((hE.vert K hK y hyw ho).1 k), hyw⟩, rfl⟩

/-- **The image is vertical outside the box.** -/
theorem IsWinMap.vertical (hz : z ∈ Icc a b) {x : Sp 3} (h1 : a ≤ x 2) (h2 : x 2 ≤ b)
    (hx : hor x ∉ interior (closedBall q r')) : x ∈ S₁ ↔ hor x ∈ sect S₁ z := by
  rw [hE.mem_iff w hR hK hKS h₁ h1 h2 hx]
  have := hE.mem_iff w hR hK hKS h₁ (x := lifted z (hor x)) hz.1 hz.2 (by rwa [hor_lifted])
  rw [hor_lifted] at this
  exact this.symm

omit hK hKS in
include hS in
/-- **The image crosses the boundary of the square.** -/
theorem IsWinMap.cross {P : SimplicialComplex ℝ (Sp 3)} (hP : P.space = S)
    (h3 : ∀ s ∈ P.faces, s.card ≤ 3) (hz : z ∈ Icc a b) (tr : IsTrans P q r' z)
    (arms : ∀ p ∈ sect S₁ z, ∃ d d', TwoArm (sect S₁ z) p d d') :
    ∀ p ∈ sect S₁ z, p ∈ frontier (closedBall q r') → ∃ d d' : Sp 2, TwoArm (sect S₁ z) p d d' ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, p + t • d ∈ interior (closedBall q r')) ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • d' ∉ closedBall q r' := by
  intro p hp hpf
  have r0 : 0 < r' := w.pos.trans_le w.r'_pos
  obtain ⟨d, d', harm⟩ := arms p hp
  obtain ⟨y, ⟨hyS, hyw⟩, e⟩ := (h₁ (lifted z p) hz.1 hz.2).1 hp
  have hyz : y 2 = z := by rw [← hE.height y hyw, e]; rfl
  have hpe : hor (E y) = p := by rw [e, hor_lifted]
  -- the map of the plane at the height `z`
  set u : Sp 2 → Sp 2 := fun p' => hor (E (lifted z p')) with hu
  have hC : ∀ {p'}, p' ∈ closedBall c r → lifted z p' ∈ wall (closedBall c r) a b := fun h =>
    ⟨by rwa [hor_lifted], hz⟩
  have uc : ContinuousOn u (closedBall c r) := hor.continuous.comp_continuousOn
    (hR.contOn.comp continuous_lifted.continuousOn fun _ h => hC h)
  have uy : u (hor y) = p := by
    change hor (E (lifted z (hor y))) = p; rw [lifted_hor hyz, hpe]
  have uin : ∀ p' ∈ closedBall c r,
      (u p' ∈ interior (closedBall q r') ↔ p' ∈ interior (closedBall q r')) := fun p' h => by
    have := not_congr (hE.out _ (hC h))
    rw [outs_iff r0, outs_iff r0, not_not, not_not, hor_lifted] at this
    exact this
  have uD : ∀ p' ∈ closedBall c r, (u p' ∈ closedBall q r' ↔ p' ∈ closedBall q r') := fun p' h => by
    have k := hE.box _ (hC h)
    have k2 := hE.height _ (hC h)
    constructor
    · intro k'
      have := (k.1 ⟨k', by rw [k2]; exact hz⟩).1
      rwa [hor_lifted] at this
    · intro k'
      exact (k.2 ⟨by rwa [hor_lifted], hz⟩).1
  have uS : ∀ p' ∈ sect P.space z, p' ∈ closedBall c r ∧ u p' ∈ sect S₁ z := fun p' h => by
    have h' : lifted z p' ∈ S := hP ▸ h
    have hc := hS h'
    rw [mem_ofPred_eq, hor_lifted] at hc
    refine ⟨hc, ?_⟩
    have k2 : E (lifted z p') 2 = z := hE.height _ (hC hc)
    change lifted z (hor (E (lifted z p'))) ∈ S₁
    rw [lifted_hor k2]
    exact (h₁ _ (by rw [k2]; exact hz.1) (by rw [k2]; exact hz.2)).2 ⟨_, ⟨h', hC hc⟩, rfl⟩
  have hyC : hor y ∈ closedBall c r := hyw.1
  have hyf : hor y ∈ frontier (closedBall q r') := by
    rw [isClosed_closedBall.frontier_eq] at hpf ⊢
    rw [← uy] at hpf
    exact ⟨(uD _ hyC).1 hpf.1, fun k => hpf.2 ((uin _ hyC).2 k)⟩
  obtain ⟨l1, l2⟩ := tr.limits r0 h3 (hP.symm ▸ hyS) hyz hyf
  have push : ∀ A ⊆ sect P.space z, ∀ B : Set (Sp 2), hor y ∈ closure A → (∀ p' ∈ A, u p' ∈ B) →
      p ∈ closure B := fun A hA B hl hB => by
    rw [← uy]
    exact ((uc _ hyC).mono fun p' h => (uS p' (hA h)).1).mem_closure hl hB
  exact cross_of_closure (convex_closedBall _ _) (isClosed_closedBall.frontier_subset hpf) harm
    (push _ inter_subset_left _ l1 fun p' h => ⟨(uS p' h.1).2, (uin p' (uS p' h.1).1).2 h.2⟩)
    (push _ sdiff_subset _ l2 fun p' h => ⟨(uS p' h.1).2, fun k => h.2 ((uD p' (uS p' h.1).1).1 k)⟩)

end Window

/-- The image in a slab is the image of the slab, for a map that preserves the height. -/
theorem image_slab {H : Sp 3 → Sp 3} {X : Set (Sp 3)} {A B : ℝ}
    (hS : S ⊆ wall (closedBall c r) A B) (hh : ∀ x ∈ wall (closedBall c r) A B, H x 2 = x 2)
    (hX : X = H '' S) (lo hi : ℝ) {x : Sp 3} (h1 : lo ≤ x 2) (h2 : x 2 ≤ hi) :
    x ∈ X ↔ x ∈ H '' (S ∩ wall (closedBall c r) lo hi) := by
  rw [hX]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hh y (hS hy)] at h1 h2
    exact ⟨y, ⟨hy, (hS hy).1, h1, h2⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy.1, rfl⟩

/-- If the image of a slab is vertical on `[l, u]`, the image is given on `[l, u]` by each of its
sections. -/
theorem vert_of_image {H : Sp 3 → Sp 3} {X : Set (Sp 3)} {A B : ℝ}
    (hS : S ⊆ wall (closedBall c r) A B) (hh : ∀ x ∈ wall (closedBall c r) A B, H x 2 = x 2)
    (hX : X = H '' S) {lo hi l u : ℝ} (hl : lo ≤ l) (hu : u ≤ hi)
    (hv : ∀ x ∈ H '' (S ∩ wall (closedBall c r) lo hi), x 2 ∈ Icc l u → ∀ z ∈ Icc l u,
      emb (pt (hor x) z) ∈ H '' (S ∩ wall (closedBall c r) lo hi)) {s : ℝ} (hs : s ∈ Icc l u)
    (x : Sp 3) (h1 : l ≤ x 2) (h2 : x 2 ≤ u) : x ∈ X ↔ hor x ∈ sect X s := by
  have slab := fun (y : Sp 3) (k1 : lo ≤ y 2) (k2 : y 2 ≤ hi) => image_slab hS hh hX lo hi k1 k2
  constructor
  · intro hx
    exact (slab _ (hl.trans hs.1) (hs.2.trans hu)).2
      (hv x ((slab x (hl.trans h1) (h2.trans hu)).1 hx) ⟨h1, h2⟩ s hs)
  · intro hx
    have k := hv _ ((slab _ (hl.trans hs.1) (hs.2.trans hu)).1 hx) hs (x 2) ⟨h1, h2⟩
    have e : emb (pt (hor (lifted s (hor x))) (x 2)) = x := by rw [hor_lifted]; exact emb_hor x
    rw [e] at k
    exact (slab x (hl.trans h1) (h2.trans hu)).2 k

/-- **The floors of the surface, for a window with a vertical surface on each side.** The surface
`S₁` is vertical on `[α, a j]` and on `[b j, β]`. -/
theorem IsTower.floors_of_vert {T T' : ℕ → SimplicialComplex ℝ (Sp 3)} {v : ℕ → Sp 3}
    {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {n : ℕ} {H : Sp 3 → Sp 3} {K₁ : ℝ} {V : Set (Sp 3)}
    {P T₁ S₁ : SimplicialComplex ℝ (Sp 3)} (h : IsTower S T T' N R₀ δ c r v q r' a b n)
    (hS : S ⊆ wall (closedBall c r) (a 0) (b n))
    (hh : ∀ x ∈ wall (closedBall c r) (a 0) (b n), H x 2 = x 2)
    (hw : ∀ i ≤ n, IsWinMap (T i) c r (v i) (q i) (r' i) (a i) (b i) H ∧
      IsDist K₁ H (wall (closedBall c r) (a i) (b i)) (wall (closedBall c r) (a i) (b i)))
    (hT₁ : T₁.faces.Finite) (σ : IsSphCx T₁ S₁) (hS₁ : S₁.space = H '' S)
    (sd : IsSides S₁.space V) (hP : P.space = S) (h3 : ∀ s ∈ P.faces, s.card ≤ 3) {j : ℕ}
    (hj : j ≤ n) (ta : IsTrans P (q j) (r' j) (a j)) (tb : IsTrans P (q j) (r' j) (b j))
    {α β : ℝ} (hα : α < a j) (hβ : b j < β)
    (va : ∀ x : Sp 3, α ≤ x 2 → x 2 ≤ a j → (x ∈ S₁.space ↔ hor x ∈ sect S₁.space (a j)))
    (vb : ∀ x : Sp 3, b j ≤ x 2 → x 2 ≤ β → (x ∈ S₁.space ↔ hor x ∈ sect S₁.space (b j))) :
    let D := closedBall (q j) (r' j)
    let X := removed S₁.space V D (a j) (b j)
    (∀ α', a j < α' → α' < b j → ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)), ∀ t : ℕ → ℝ,
      (∀ k < m, b j ≤ t k) → (∀ k < m, t k - b j ≤ b j - α') →
      (∀ k < m, 2 * (t k - b j) ≤ β - b j) →
      (∀ k < m, ∀ l < m, k < l → t k < t l) →
      IsFloor (cut (sect V (b j)) (sect S₁.space (b j)) D)
        (sect S₁.space (b j)) m Q X α' (b j) β t) ∧
    ∀ β', β' < b j → ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)), ∀ t : ℕ → ℝ,
      (∀ k < m, a j ≤ t k) → (∀ k < m, t k - a j ≤ a j - α) →
      (∀ k < m, 2 * (t k - a j) ≤ β' - a j) →
      (∀ k < m, ∀ l < m, k < l → t k < t l) →
      IsFloor (sect S₁.space (a j))
        (cut (sect V (a j)) (sect S₁.space (a j)) D) m Q X α (a j) β' t := by
  intro D X
  have w := h.win j hj
  have r0 : 0 < r' j := w.pos.trans_le w.r'_pos
  have lt1 := w.lt
  obtain ⟨hE, hR⟩ := hw j hj
  obtain ⟨K, hK, hKS⟩ := h.winS j hj
  have hSC : S ⊆ {x | hor x ∈ closedBall c r} := fun x hx => (hS hx).1
  have h₁ : ∀ x : Sp 3, a j ≤ x 2 → x 2 ≤ b j →
      (x ∈ S₁.space ↔ x ∈ H '' (S ∩ wall (closedBall c r) (a j) (b j))) :=
    fun x k1 k2 => image_slab hS hh hS₁ (a j) (b j) k1 k2
  have ma : a j ∈ Icc (a j) (b j) := ⟨le_rfl, lt1.le⟩
  have mb : b j ∈ Icc (a j) (b j) := ⟨lt1.le, le_rfl⟩
  have cD : IsCompact D := isCompact_closedBall _ _
  have iD : (interior D).Nonempty := by
    rw [interior_closedBall _ r0.ne']; exact ⟨_, mem_ball_self r0⟩
  have secb := sd.section hT₁ σ hβ vb ⟨le_rfl, hβ.le⟩ cD (convex_closedBall _ _) iD
    (hE.cross w hR hSC h₁ hP h3 mb tb fun p hp =>
      exists_twoArm hT₁ σ hβ (fun x k1 k2 => vb x k1.le k2.le) hp)
  have seca := sd.section hT₁ σ hα va ⟨hα.le, le_rfl⟩ cD (convex_closedBall _ _) iD
    (hE.cross w hR hSC h₁ hP h3 ma ta fun p hp =>
      exists_twoArm hT₁ σ hα (fun x k1 k2 => va x k1.le k2.le) hp)
  exact ⟨fun α' k1 k2 => exists_floor_top sd secb k1 k2
      (fun x j1 j2 j3 => hE.vertical w hR hK hKS h₁ mb j1 j2 j3) vb,
    fun β' k => exists_floor_bot sd seca hα k lt1
      (fun x j1 j2 j3 => hE.vertical w hR hK hKS h₁ ma j1 j2 j3) va⟩

/-- **The floors of the surface.** The window `i` is between two bands. -/
theorem IsTower.floors {T T' : ℕ → SimplicialComplex ℝ (Sp 3)} {v : ℕ → Sp 3} {q : ℕ → Sp 2}
    {r' a b : ℕ → ℝ} {n : ℕ} {H : Sp 3 → Sp 3} {K₁ K₂ : ℝ} {V : Set (Sp 3)}
    {P T₁ S₁ : SimplicialComplex ℝ (Sp 3)} (h : IsTower S T T' N R₀ δ c r v q r' a b n)
    (hS : S ⊆ wall (closedBall c r) (a 0) (b n))
    (hh : ∀ x ∈ wall (closedBall c r) (a 0) (b n), H x 2 = x 2)
    (hw : ∀ i ≤ n, IsWinMap (T i) c r (v i) (q i) (r' i) (a i) (b i) H ∧
      IsDist K₁ H (wall (closedBall c r) (a i) (b i)) (wall (closedBall c r) (a i) (b i)))
    (hb : ∀ i < n, IsBand (closedBall c r)
      (H '' (S ∩ wall (closedBall c r) (b i) (a (i + 1)))) (b i) (a (i + 1))
      ((a (i + 1) - b i) / 4) K₂)
    (hT₁ : T₁.faces.Finite) (σ : IsSphCx T₁ S₁) (hS₁ : S₁.space = H '' S)
    (sd : IsSides S₁.space V) (hP : P.space = S) (h3 : ∀ s ∈ P.faces, s.card ≤ 3) {i : ℕ}
    (hi : i + 1 < n) (ta : IsTrans P (q (i + 1)) (r' (i + 1)) (a (i + 1)))
    (tb : IsTrans P (q (i + 1)) (r' (i + 1)) (b (i + 1))) :
    let D := closedBall (q (i + 1)) (r' (i + 1))
    let X := removed S₁.space V D (a (i + 1)) (b (i + 1))
    let α := a (i + 1) - (a (i + 1) - b i) / 4
    let β := b (i + 1) + (a (i + 2) - b (i + 1)) / 4
    (∀ α', a (i + 1) < α' → α' < b (i + 1) → ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)), ∀ t : ℕ → ℝ,
      (∀ j < m, b (i + 1) ≤ t j) → (∀ j < m, t j - b (i + 1) ≤ b (i + 1) - α') →
      (∀ j < m, 2 * (t j - b (i + 1)) ≤ β - b (i + 1)) →
      (∀ j < m, ∀ k < m, j < k → t j < t k) →
      IsFloor (cut (sect V (b (i + 1))) (sect S₁.space (b (i + 1))) D)
        (sect S₁.space (b (i + 1))) m Q X α' (b (i + 1)) β t) ∧
    ∀ β', β' < b (i + 1) → ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)), ∀ t : ℕ → ℝ,
      (∀ j < m, a (i + 1) ≤ t j) → (∀ j < m, t j - a (i + 1) ≤ a (i + 1) - α) →
      (∀ j < m, 2 * (t j - a (i + 1)) ≤ β' - a (i + 1)) →
      (∀ j < m, ∀ k < m, j < k → t j < t k) →
      IsFloor (sect S₁.space (a (i + 1)))
        (cut (sect V (a (i + 1))) (sect S₁.space (a (i + 1))) D) m Q X α (a (i + 1)) β' t := by
  intro D X α β
  have g0 := (h.reg i (by omega)).lt
  have g1 : b (i + 1) < a (i + 2) := (h.reg (i + 1) hi).lt
  have eα : α = a (i + 1) - (a (i + 1) - b i) / 4 := rfl
  have eβ : β = b (i + 1) + (a (i + 2) - b (i + 1)) / 4 := rfl
  have va := fun x k1 k2 => vert_of_image hS hh hS₁ (lo := b i) (hi := a (i + 1)) (l := α)
    (u := a (i + 1)) (by linarith) le_rfl (hb i (by omega)).high
    (s := a (i + 1)) ⟨by linarith, le_rfl⟩ x k1 k2
  have vb := fun x k1 k2 => vert_of_image hS hh hS₁ (lo := b (i + 1)) (hi := a (i + 2))
    (l := b (i + 1)) (u := β) le_rfl (by linarith) (hb (i + 1) hi).low
    (s := b (i + 1)) ⟨le_rfl, by linarith⟩ x k1 k2
  exact h.floors_of_vert hS hh hw hT₁ σ hS₁ sd hP h3 hi.le ta tb (by linarith) (by linarith)
    va vb

end DetCofPos.Alexander
