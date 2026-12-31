import DetCofPos.Alexander.Distortion

/-!
# Cones over the visible boundary of a convex body

A tool for Section 4 of [Alex]. Let `X` be a compact convex set and `p` a point of `X`. A finite
family of affine functions `f i`, zero at `p` and at most one on `X`, defines the shell of `X`,
where one of them is equal to one. Each point of `X` other than `p` is on a unique segment from `p`
to the shell. The point `p` may be on the boundary of `X`: the shell is then the part of the
boundary that is visible from `p`.

* `ConeBody`: these data, with the bounds `Λ` for the slopes of the `f i` and `Δ` for the radius.
* `cone_ext`: a homeomorphism between the shells of two bodies, given on each face, extends to a
  homeomorphism of the bodies. The distortion is explicit.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type} {X : Set E} {Y : Set F} {p : E} {q : F} {f : ι → E → ℝ}
  {f' : ι → F → ℝ} {Λ Δ D : ℝ}

/-- A convex body seen from one of its points `p`. -/
structure ConeBody (X : Set E) (p : E) (f : ι → E → ℝ) (Λ Δ : ℝ) : Prop where
  compact : IsCompact X
  convex : Convex ℝ X
  mem : p ∈ X
  radius : ∀ x ∈ X, ‖x - p‖ ≤ Δ
  zero : ∀ i, f i p = 0
  le_one : ∀ i, ∀ x ∈ X, f i x ≤ 1
  aff : ∀ i, AffOn (f i) X
  lip : ∀ i, ∀ x ∈ X, ∀ y ∈ X, |f i x - f i y| ≤ Λ * ‖x - y‖
  exit : ∀ x ∈ X, x ≠ p → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ y ∈ X, (∃ i, f i y = 1) ∧ x = p + r • (y - p)

/-- The face with index `i`. -/
def faceOf (X : Set E) (f : ι → E → ℝ) (i : ι) : Set E := {x ∈ X | f i x = 1}

/-- The shell. -/
def shellOf (X : Set E) (f : ι → E → ℝ) : Set E := {x ∈ X | ∃ i, f i x = 1}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem face_sub_shell (i : ι) : faceOf X f i ⊆ shellOf X f := fun _ h => ⟨h.1, i, h.2⟩

namespace ConeBody

variable (h : ConeBody X p f Λ Δ)
include h

theorem ray_mem {y : E} (hy : y ∈ X) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : p + r • (y - p) ∈ X := by
  have := h.convex h.mem hy (sub_nonneg.2 h1) h0 (sub_add_cancel 1 r)
  convert this using 1; module

theorem value {y : E} (hy : y ∈ X) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (i : ι) :
    f i (p + r • (y - p)) = r * f i y := by
  have := h.aff i p h.mem y hy (1 - r) r (sub_nonneg.2 h1) h0 (sub_add_cancel 1 r)
  rw [h.zero, smul_zero, zero_add, smul_eq_mul] at this
  rw [← this]; congr 1; module

/-- The radius and the point of the shell are unique. -/
theorem unique {y z : E} (hy : y ∈ shellOf X f) (hz : z ∈ shellOf X f) {r s : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (e : p + r • (y - p) = p + s • (z - p)) :
    r = s ∧ (0 < r → y = z) := by
  have key : ∀ {y z : E} {r s : ℝ}, y ∈ shellOf X f → z ∈ X → 0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
      p + r • (y - p) = p + s • (z - p) → r ≤ s := by
    rintro y z r s ⟨hy, i, hi⟩ hz hr hr1 hs hs1 e
    have := congrArg (f i) e
    rw [h.value hy hr hr1, h.value hz hs hs1, hi, mul_one] at this
    rw [this]; exact mul_le_of_le_one_right hs (h.le_one i z hz)
  obtain rfl := le_antisymm (key hy hz.1 hr hr1 hs hs1 e) (key hz hy.1 hs hs1 hr hr1 e.symm)
  exact ⟨rfl, fun h0 => sub_left_injective (smul_right_injective E h0.ne' (add_left_cancel e))⟩

end ConeBody

open Classical in
/-- The extension of `g` by a cone, from the vertex `p` to the vertex `q`. -/
noncomputable def coneExt (S : Set E) (p : E) (q : F) (g : E → F) (x : E) : F :=
  if h : ∃ c : ℝ × E, 0 < c.1 ∧ c.1 ≤ 1 ∧ c.2 ∈ S ∧ x = p + c.1 • (c.2 - p) then
    q + h.choose.1 • (g h.choose.2 - q) else q

theorem ConeBody.ext_apply (h : ConeBody X p f Λ Δ) (g : E → F) {y : E} (hy : y ∈ shellOf X f)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    coneExt (shellOf X f) p q g (p + r • (y - p)) = q + r • (g y - q) := by
  unfold coneExt
  split_ifs with H
  · obtain ⟨h1, h2, h3, h4⟩ := H.choose_spec
    obtain ⟨e1, e2⟩ := h.unique hy h3 hr hr1 h1.le h2 h4
    rw [← e1, ← e2 (e1 ▸ h1)]
  · rcases hr.eq_or_lt with rfl | h0
    · rw [zero_smul, add_zero]
    · exact absurd ⟨(r, y), h0, hr1, hy, rfl⟩ H

theorem ConeBody.ext_shell (h : ConeBody X p f Λ Δ) (g : E → F) {y : E} (hy : y ∈ shellOf X f) :
    coneExt (shellOf X f) p q g y = g y := by
  have := h.ext_apply (q := q) g hy zero_le_one le_rfl
  rwa [one_smul, one_smul, add_sub_cancel, add_sub_cancel] at this

/-- Each point is on a segment from `p` to the shell. -/
theorem ConeBody.polar (h : ConeBody X p f Λ Δ) (hne : (shellOf X f).Nonempty) {x : E}
    (hx : x ∈ X) : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ ∃ y ∈ shellOf X f, x = p + r • (y - p) := by
  by_cases e : x = p
  · obtain ⟨y, hy⟩ := hne
    exact ⟨0, le_rfl, zero_le_one, y, hy, by rw [zero_smul, add_zero, e]⟩
  · obtain ⟨r, h0, h1, y, hy, hi, e⟩ := h.exit x hx e
    exact ⟨r, h0.le, h1, y, ⟨hy, hi⟩, e⟩

/-- The estimate for two points of a cone over a face. -/
theorem ConeBody.bound (h : ConeBody X p f Λ Δ) (hΛ : 0 ≤ Λ) (hD : 1 ≤ D) {i : ι} {y y' : E}
    (hy : y ∈ faceOf X f i) (hy' : y' ∈ faceOf X f i) {w w' q : F} (hw' : ‖w' - q‖ ≤ Δ)
    (hle : ‖w - w'‖ ≤ D * ‖y - y'‖) {r s : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s)
    (hs1 : s ≤ 1) : ‖(q + r • (w - q)) - (q + s • (w' - q))‖ ≤
      (D * (1 + Λ * Δ) + Λ * Δ) * ‖(p + r • (y - p)) - (p + s • (y' - p))‖ := by
  set A := ‖(p + r • (y - p)) - (p + s • (y' - p))‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg _
  have hΔ : 0 ≤ Δ := (norm_nonneg _).trans hw'
  have h1 : |r - s| ≤ Λ * A := by
    have := h.lip i _ (h.ray_mem hy.1 hr hr1) _ (h.ray_mem hy'.1 hs hs1)
    rwa [h.value hy.1 hr hr1, h.value hy'.1 hs hs1, hy.2, hy'.2, mul_one, mul_one] at this
  have h2 : r * ‖y - y'‖ ≤ A + Λ * A * Δ := by
    have e : r • (y - y') = ((p + r • (y - p)) - (p + s • (y' - p))) - (r - s) • (y' - p) := by
      module
    calc r * ‖y - y'‖ = ‖r • (y - y')‖ := by rw [norm_smul, Real.norm_of_nonneg hr]
      _ ≤ A + ‖(r - s) • (y' - p)‖ := by rw [e]; exact norm_sub_le _ _
      _ = A + |r - s| * ‖y' - p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := by
        have := h.radius y' hy'.1
        gcongr
  calc ‖(q + r • (w - q)) - (q + s • (w' - q))‖ = ‖r • (w - w') + (r - s) • (w' - q)‖ := by
        congr 1; module
    _ ≤ r * ‖w - w'‖ + |r - s| * ‖w' - q‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_eq_abs]
    _ ≤ r * (D * ‖y - y'‖) + Λ * A * Δ := by gcongr
    _ = D * (r * ‖y - y'‖) + Λ * A * Δ := by ring
    _ ≤ D * (A + Λ * A * Δ) + Λ * A * Δ := by gcongr
    _ = _ := by ring

theorem cone_combo (o u v : E) {a b r s t A B : ℝ} (hab : a + b = 1) (c1 : t * A = a * r)
    (c2 : t * B = b * s) (ht : t = a * r + b * s) :
    a • (o + r • (u - o)) + b • (o + s • (v - o)) = o + t • (A • u + B • v - o) := by
  have e : t • (A • u + B • v - o) = (a * r) • u + (b * s) • v - (a * r + b * s) • o := by
    rw [smul_sub, smul_add, smul_smul, smul_smul, c1, c2, ← ht]
  rw [e]
  obtain rfl : b = 1 - a := by linarith
  module

/-- The cone over a piece. -/
theorem ConeBody.piece (h : ConeBody X p f Λ Δ) (h' : ConeBody Y q f' Λ Δ) (hΛ : 0 ≤ Λ)
    (hD : 1 ≤ D) {g : E → F} {i : ι} {Q : Set E} (hQ : IsPiece D g Q) (hQi : Q ⊆ faceOf X f i)
    (hgi : MapsTo g Q (faceOf Y f' i)) :
    IsPiece (D * (1 + Λ * Δ) + Λ * Δ) (coneExt (shellOf X f) p q g)
      ((fun c : ℝ × E => p + c.1 • (c.2 - p)) '' (Icc (0 : ℝ) 1 ×ˢ Q)) := by
  have sh : ∀ y ∈ Q, y ∈ shellOf X f := fun y hy => face_sub_shell i (hQi hy)
  have key : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ Q, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Q, ∀ a b : ℝ, 0 ≤ a →
      0 ≤ b → a + b = 1 → ∃ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ Q,
        a • (p + r • (y - p)) + b • (p + s • (y' - p)) = p + t • (z - p) ∧
        a • (q + r • (g y - q)) + b • (q + s • (g y' - q)) = q + t • (g z - q) := by
    rintro r ⟨hr, hr1⟩ y hy s ⟨hs, hs1⟩ y' hy' a b ha hb hab
    have har := mul_nonneg ha hr
    have hbs := mul_nonneg hb hs
    have ht1 : a * r + b * s ≤ 1 := by nlinarith
    rcases (add_nonneg har hbs).eq_or_lt with h0 | h0
    · have e1 : a * r = 0 := by linarith
      have e2 : b * s = 0 := by linarith
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, y, hy, ?_, ?_⟩ <;>
        rw [smul_add, smul_add, smul_smul, smul_smul, e1, e2, zero_smul, zero_smul,
          add_zero, add_zero, add_zero, ← add_smul, hab, one_smul]
    · set t := a * r + b * s with ht
      have ha' : 0 ≤ a * r / t := div_nonneg har h0.le
      have hb' : 0 ≤ b * s / t := div_nonneg hbs h0.le
      have hab' : a * r / t + b * s / t = 1 := by rw [← add_div, ← ht, div_self h0.ne']
      have c1 : t * (a * r / t) = a * r := mul_div_cancel₀ _ h0.ne'
      have c2 : t * (b * s / t) = b * s := mul_div_cancel₀ _ h0.ne'
      refine ⟨t, ⟨h0.le, ht1⟩, _, hQ.convex hy hy' ha' hb' hab', cone_combo p y y' hab c1 c2 ht, ?_⟩
      rw [hQ.aff y hy y' hy' _ _ ha' hb' hab']
      exact cone_combo q (g y) (g y') hab c1 c2 ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (isCompact_Icc.prod hQ.compact).image ?_
    exact continuous_const.add (continuous_fst.smul (continuous_snd.sub continuous_const))
  · rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩ a b ha hb hab
    obtain ⟨t, ht, z, hz, e, -⟩ := key r hr y hy s hs y' hy' a b ha hb hab
    exact ⟨(t, z), ⟨ht, hz⟩, e.symm⟩
  · rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩ a b ha hb hab
    obtain ⟨t, ht, z, hz, e, e'⟩ := key r hr y hy s hs y' hy' a b ha hb hab
    dsimp only at hr hs hy hy' ⊢
    rw [e, h.ext_apply g (sh z hz) ht.1 ht.2, h.ext_apply g (sh y hy) hr.1 hr.2,
      h.ext_apply g (sh y' hy') hs.1 hs.2, e']
  · rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    dsimp only at hr hs hy hy' ⊢
    rw [h.ext_apply g (sh y hy) hr.1 hr.2, h.ext_apply g (sh y' hy') hs.1 hs.2]
    exact h.bound hΛ hD (hQi hy) (hQi hy') (h'.radius _ (hgi hy').1) (hQ.le y hy y' hy') hr.1 hr.2
      hs.1 hs.2
  · rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    dsimp only at hr hs hy hy' ⊢
    rw [h.ext_apply g (sh y hy) hr.1 hr.2, h.ext_apply g (sh y' hy') hs.1 hs.2]
    exact h'.bound hΛ hD (hgi hy) (hgi hy') (h.radius _ (hQi hy').1) (hQ.ge y hy y' hy') hr.1 hr.2
      hs.1 hs.2

/-- **Extension by a cone between two bodies.** The map `g` sends each face of `X` onto the face
of `Y` with the same index, with a distortion at most `D`. -/
theorem cone_ext [Fintype ι] (h : ConeBody X p f Λ Δ) (h' : ConeBody Y q f' Λ Δ) (hΛ : 0 ≤ Λ)
    (hΔ : 0 ≤ Δ) (hD : 1 ≤ D) {g : E → F} (hg : ∀ i, IsDist D g (faceOf X f i) (faceOf Y f' i))
    (hinj : InjOn g (shellOf X f)) (hne : (shellOf X f).Nonempty) {K : ℝ}
    (hK : D * (1 + Λ * Δ) + Λ * Δ ≤ K) (hK' : Fintype.card ι * D ≤ K) :
    IsDist K (coneExt (shellOf X f) p q g) X Y := by
  have maps : MapsTo g (shellOf X f) (shellOf Y f') := by
    rintro y ⟨hy, i, hi⟩
    exact face_sub_shell i ((hg i).mapsTo ⟨hy, hi⟩)
  have surj : ∀ w ∈ shellOf Y f', ∃ y ∈ shellOf X f, g y = w := by
    rintro w ⟨hw, i, hi⟩
    obtain ⟨y, hy, e⟩ := (hg i).image.symm.subset (⟨hw, hi⟩ : w ∈ faceOf Y f' i)
    exact ⟨y, face_sub_shell i hy, e⟩
  have hne' : (shellOf Y f').Nonempty := hne.elim fun y hy => ⟨g y, maps hy⟩
  have hM : 0 ≤ Λ * Δ := mul_nonneg hΛ hΔ
  choose κ inst Q hn hQ hp using fun i => (hg i).pieces
  refine ⟨by nlinarith, ?_, ?_, (i : ι) × κ i, inferInstance, fun c =>
    (fun c : ℝ × E => p + c.1 • (c.2 - p)) '' (Icc (0 : ℝ) 1 ×ˢ Q c.1 c.2), ?_, ?_, ?_⟩
  · intro x hx x' hx' e
    obtain ⟨r, hr, hr1, y, hy, rfl⟩ := h.polar hne hx
    obtain ⟨s, hs, hs1, y', hy', rfl⟩ := h.polar hne hx'
    rw [h.ext_apply g hy hr hr1, h.ext_apply g hy' hs hs1] at e
    obtain ⟨rfl, e2⟩ := h'.unique (maps hy) (maps hy') hr hr1 hs hs1 e
    rcases hr.eq_or_lt with rfl | h0
    · rw [zero_smul, zero_smul]
    · rw [hinj hy hy' (e2 h0)]
  · refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, hr1, y, hy, rfl⟩ := h.polar hne hx
      rw [h.ext_apply g hy hr hr1]
      exact h'.ray_mem (maps hy).1 hr hr1
    · obtain ⟨r, hr, hr1, z, hz, rfl⟩ := h'.polar hne' hw
      obtain ⟨y, hy, rfl⟩ := surj z hz
      exact ⟨_, h.ray_mem hy.1 hr hr1, h.ext_apply g hy hr hr1⟩
  · rw [Fintype.card_sigma]
    push_cast
    refine le_trans ?_ hK'
    calc ∑ i, (Fintype.card (κ i) : ℝ) ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => hn i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  · ext x
    constructor
    · intro hx
      obtain ⟨⟨i, k⟩, ⟨r, y⟩, ⟨hr, hy⟩, rfl⟩ := mem_iUnion.1 hx
      exact h.ray_mem ((hQ i).subset (mem_iUnion.2 ⟨k, hy⟩)).1 hr.1 hr.2
    · intro hx
      obtain ⟨r, hr, hr1, y, ⟨hy, i, hi⟩, rfl⟩ := h.polar hne hx
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((hQ i).symm.subset (⟨hy, hi⟩ : y ∈ faceOf X f i))
      exact mem_iUnion.2 ⟨⟨i, k⟩, (r, y), ⟨⟨hr, hr1⟩, hk⟩, rfl⟩
  · rintro ⟨i, k⟩
    have hsub : Q i k ⊆ faceOf X f i := fun y hy => (hQ i).subset (mem_iUnion.2 ⟨k, hy⟩)
    exact (h.piece h' hΛ hD (hp i k) hsub ((hg i).mapsTo.mono_left hsub)).mono hK

/-- The extension preserves the height, if `g` does and if the vertices have the same height. -/
theorem ConeBody.ext_height (h : ConeBody X p f Λ Δ) (hne : (shellOf X f).Nonempty) {g : E → F}
    (φ : E →L[ℝ] ℝ) (ψ : F →L[ℝ] ℝ) (hpq : ψ q = φ p) (hg : ∀ y ∈ shellOf X f, ψ (g y) = φ y)
    {x : E} (hx : x ∈ X) : ψ (coneExt (shellOf X f) p q g x) = φ x := by
  obtain ⟨r, hr, hr1, y, hy, rfl⟩ := h.polar hne hx
  rw [h.ext_apply g hy hr hr1]
  simp only [map_add, map_smul, map_sub, hpq, hg y hy]

/-- An empty piece. -/
theorem isDist_empty {K : ℝ} (hK : 1 ≤ K) (g : E → F) : IsDist K g ∅ ∅ :=
  ⟨hK, injOn_empty _, image_empty _, Empty, inferInstance, fun _ => ∅, by
    rw [Fintype.card_empty, Nat.cast_zero]; linarith, iUnion_of_empty _, fun i => i.elim⟩

/-- Restriction to a closed convex set. -/
theorem IsDist.restrict_closed {K : ℝ} {g : E → F} {A : Set E} {B B' : Set F} (h : IsDist K g A B)
    {H : Set E} (hc : IsClosed H) (hH : Convex ℝ H) (e : g '' (A ∩ H) = B') :
    IsDist K g (A ∩ H) B' := by
  obtain ⟨κ, i, Q, hn, hQ, hp⟩ := h.pieces
  refine ⟨h.one_le, h.inj.mono inter_subset_left, e, κ, i, fun k => Q k ∩ H, hn, ?_, fun k => ?_⟩
  · rw [← iUnion_inter, hQ]
  · exact ⟨(hp k).compact.inter_right hc, (hp k).convex.inter hH,
      fun x hx y hy => (hp k).aff x hx.1 y hy.1, fun x hx y hy => (hp k).le x hx.1 y hy.1,
      fun x hx y hy => (hp k).ge x hx.1 y hy.1⟩

end DetCofPos.Alexander
