import DetCofPos.Annulus.Model
import DetCofPos.Annulus.UnitMetric
import DetCofPos.Analysis.Domain

/-!
# A chart of a ball and of its outer collar

Let `S` be a polyhedral sphere with a bicollar `J`, and let `g` be a chart of `S ∪ inner S` on the
regular tetrahedron, with a cost for the unit metric.

* `IsBallChart L S G f`: `f` is a bi-Lipschitz map of `G` onto the body `{tetN ≤ 2}`, the sphere `S`
  corresponds to `{tetN = 1}`, and `f` is affine on finitely many convex sets that cover `inner S`.
* `exists_ballChart_of`, `exists_ballChart`: `G` is the union of `S ∪ inner S` and of the outer
  collar. The chart is `g - tetC` in the ball and `(1 + s) (g x - tetC)` at the point `J (x, s)`.

The proof uses invariance of domain: a point of `S` is a limit of points outside the ball, so its
image is on the boundary of the tetrahedron. No cited result is used.
-/

open Set Filter Topology Geometry Function

namespace DetCofPos

theorem BiLip.continuousOn {D : ℝ} {f : Sp 3 → Sp 3} {E : Set (Sp 3)} (h : BiLip D f E) :
    ContinuousOn f E := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun y => D * eN (y - x)) (𝓝[E] x) (𝓝 0) := by
    have h2 : Continuous fun y : Sp 3 => D * eN (y - x) :=
      continuous_const.mul (continuous_eN.comp (continuous_id.sub continuous_const))
    have h3 := h2.tendsto x
    rw [sub_self, eN_eq_zero.2 rfl, mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [dist_eq_norm]
  exact (norm_le_eN _).trans (h y hy x hx).2

/-- Invariance of domain for a chart onto a body. -/
theorem BiLip.mem_nhds {D r m A : ℝ} {f : Sp 3 → Sp 3} {N : Sp 3 → ℝ} {E : Set (Sp 3)} (hD : 1 ≤ D)
    (hf : BiLip D f E) (hN : IsGauge N m A) (him : f '' E = {y | N y ≤ r}) {x : Sp 3} (hx : x ∈ E)
    (h : N (f x) < r) : E ∈ 𝓝 x := by
  have hF : BiLip D (invFunOn f E) (f '' E) := hf.inv hD
  have hUE : {y | N y < r} ⊆ f '' E := by rw [him]; exact fun y (hy : N y < r) => hy.le
  have h1 := isOpen_image_three (isOpen_lt hN.continuous continuous_const)
    (hF.continuousOn.mono hUE) ((hF.injOn hD).mono hUE)
  refine mem_of_superset (h1.mem_nhds ⟨f x, h, (hf.injOn hD).leftInvOn_invFunOn hx⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact invFunOn_mem (hUE hy)

/-! ## Points of a segment -/

theorem eN_segment {x y z : Sp 3} (hz : z ∈ segment ℝ x y) :
    eN (x - y) = eN (x - z) + eN (z - y) := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have e1 : x - (x + t • (y - x)) = t • (x - y) := by module
  have e2 : x + t • (y - x) - y = (1 - t) • (x - y) := by module
  rw [e1, e2, eN_smul, eN_smul, abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.2])]
  ring

/-- A segment that joins `{N ≤ r}` to `{N ≥ r}` meets `{N = r}`. -/
theorem exists_level {N : Sp 3 → ℝ} (hN : Continuous N) {r : ℝ} {x y : Sp 3} (hx : N x ≤ r)
    (hy : r ≤ N y) : ∃ z, N z = r ∧ eN (x - y) = eN (x - z) + eN (z - y) := by
  obtain ⟨z, hz, h⟩ := (convex_segment x y).isPreconnected.intermediate_value
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) hN.continuousOn ⟨hx, hy⟩
  exact ⟨z, h, eN_segment hz⟩

/-- A segment that leaves a closed set crosses its boundary. -/
theorem exists_exit {G : Set (Sp 3)} (hG : IsClosed G) {x y : Sp 3} (hx : x ∈ G) (hy : y ∉ G) :
    ∃ z ∈ G, G ∉ 𝓝 z ∧ eN (x - y) = eN (x - z) + eN (z - y) := by
  by_contra! h
  have hs : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  have h1 : segment ℝ x y ⊆ interior G ∪ Gᶜ := fun z hz => by
    by_cases hzG : z ∈ G
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (by_contra fun h2 => h z hzG h2 (eN_segment hz)))
    · exact Or.inr hzG
  obtain ⟨z, -, hz1, hz2⟩ := hs _ _ isOpen_interior hG.isOpen_compl h1
    ⟨x, left_mem_segment ℝ x y, (h1 (left_mem_segment ℝ x y)).resolve_right fun h => h hx⟩
    ⟨y, right_mem_segment ℝ x y, hy⟩
  exact hz2 (interior_subset hz1)

/-! ## The chart -/

/-- A chart `f` of a neighbourhood `G` of `S ∪ inner S` onto `{tetN ≤ 2}`. -/
structure IsBallChart (L : ℝ) (S G : Set (Sp 3)) (f : Sp 3 → Sp 3) : Prop where
  compact : IsCompact G
  biLip : BiLip L f G
  image : f '' G = {y | tetN y ≤ 2}
  sub : S ∪ inner S ⊆ G
  sphere : ∀ x ∈ G, (tetN (f x) = 1 ↔ x ∈ S)
  inside : ∀ x ∈ G, (tetN (f x) < 1 ↔ x ∈ inner S)
  pieces : ∃ I : Finset (Set (Sp 3)), (I.card : ℝ) ≤ L ∧ (∀ C ∈ I, Convex ℝ C) ∧
    inner S ⊆ ⋃ C ∈ I, C ∧ ∀ C ∈ I, ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn f A C

/-- The points of `G` with an arbitrarily close point outside `G`. -/
theorem IsBallChart.eq_two {L : ℝ} {S G : Set (Sp 3)} {f : Sp 3 → Sp 3} (hL : 1 ≤ L)
    (hf : IsBallChart L S G f) {z : Sp 3} (hz : z ∈ G) (h : G ∉ 𝓝 z) : tetN (f z) = 2 :=
  le_antisymm (hf.image.subset (mem_image_of_mem f hz)) (not_lt.1 fun h1 =>
    h (hf.biLip.mem_nhds hL isGauge_tetN hf.image hz h1))

theorem IsUnionOfFaces.isCompact {K : SimplicialComplex ℝ (Sp 3)}
    (hK : K.faces.Finite) {A : Set (Sp 3)} (hA : IsUnionOfFaces K A) : IsCompact A := by
  have h := Set.Finite.isCompact_biUnion (s := (restrict K A).faces)
    (f := fun s : Finset (Sp 3) => convexHull ℝ (s : Set (Sp 3))) (restrict_finite hK A)
    fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have h1 : ⋃ s ∈ (restrict K A).faces, convexHull ℝ (s : Set (Sp 3)) = A := restrict_space hA
  rwa [h1] at h

theorem not_mem_of_outer {S : Set (Sp 3)} {y : Sp 3} (hy : y ∈ outer S) : y ∉ S ∪ inner S := by
  rintro (h | h)
  · exact hy.1 h
  · exact hy.2 h.2

section Collar

variable {S K₀ : Set (Sp 3)} {J : Sp 3 × ℝ → Sp 3} {L : ℝ}

theorem IsBicollar.injOn (hJ : IsBicollar S K₀ J L) (hL : 1 ≤ L) :
    InjOn J (S ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩ ⟨y, t⟩ ⟨hy, ht⟩ h
  have h1 := (hJ.lip x hx y hy s ⟨by linarith [hs.1], hs.2⟩ t ⟨by linarith [ht.1], ht.2⟩).1
  rw [h, sub_self, eN_eq_zero.2 rfl, inv_mul_le_iff₀ (by linarith), mul_zero] at h1
  have h2 := eN_nonneg (x - y)
  have h3 := abs_nonneg (s - t)
  have h4 : x - y = 0 := eN_eq_zero.1 (by linarith)
  have h5 : s - t = 0 := abs_eq_zero.1 (by linarith)
  rw [sub_eq_zero.1 h4, sub_eq_zero.1 h5]

/-- A point of `S` is a limit of points on the outer side. -/
theorem IsBicollar.not_mem_nhds (hJ : IsBicollar S K₀ J L) (hL : 1 ≤ L) {x : Sp 3} (hx : x ∈ S) :
    S ∪ inner S ∉ 𝓝 x := by
  intro h
  obtain ⟨δ, hδ, h1⟩ := exists_eN_ball h
  have hs0 : 0 < min 1 (δ / (2 * L)) := lt_min one_pos (by positivity)
  have hs1 : min 1 (δ / (2 * L)) ≤ 1 := min_le_left _ _
  refine not_mem_of_outer (hJ.pos x hx _ ⟨hs0, hs1⟩) (h1 _ ?_)
  have h2 := (hJ.lip x hx x hx _ ⟨by linarith, hs1⟩ 0 ⟨by norm_num, by norm_num⟩).2
  rw [hJ.zero x hx, sub_self, eN_eq_zero.2 rfl, zero_add, sub_zero, abs_of_pos hs0] at h2
  calc _ ≤ _ := h2
    _ ≤ L * (δ / (2 * L)) := by gcongr; exact min_le_right _ _
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

end Collar

/-- The estimates for the map `(x, s) ↦ (1 + s) x` on `{|x| ≤ 1} × [0, 1]`. -/
theorem collar_upper {u v : Sp 3} {s t : ℝ} (hv : eN v ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    eN ((1 + s) • u - (1 + t) • v) ≤ 2 * eN (u - v) + |s - t| := by
  have h : (1 + s) • u - (1 + t) • v = (1 + s) • (u - v) + (s - t) • v := by module
  rw [h]
  refine (eN_add_le _ _).trans ?_
  rw [eN_smul, eN_smul, abs_of_nonneg (by linarith : 0 ≤ 1 + s)]
  have h1 := eN_nonneg (u - v)
  have h2 := abs_nonneg (s - t)
  nlinarith

theorem collar_lower {u v : Sp 3} {s t : ℝ} (hu : tetN u = 1) (hv : tetN v = 1) (hs0 : 0 ≤ s)
    (ht0 : 0 ≤ t) : |s - t| ≤ 4 * eN ((1 + s) • u - (1 + t) • v) ∧
      eN (u - v) ≤ 5 * eN ((1 + s) • u - (1 + t) • v) := by
  have h1 : |s - t| ≤ 4 * eN ((1 + s) • u - (1 + t) • v) := by
    have h2 := isGauge_tetN.abs_sub_le ((1 + s) • u) ((1 + t) • v)
    rw [isGauge_tetN.smul _ (by linarith), isGauge_tetN.smul _ (by linarith), hu, hv, mul_one,
      mul_one, add_sub_add_left_eq_sub] at h2
    exact h2
  refine ⟨h1, ?_⟩
  have hv1 : eN v ≤ 1 := by have := isGauge_tetN.lower v; rwa [one_mul, hv] at this
  have h : (1 + s) • (u - v) = ((1 + s) • u - (1 + t) • v) + (t - s) • v := by module
  have h2 := eN_add_le ((1 + s) • u - (1 + t) • v) ((t - s) • v)
  rw [← h, eN_smul, eN_smul, abs_of_nonneg (by linarith : 0 ≤ 1 + s), abs_sub_comm t s] at h2
  have h3 := eN_nonneg (u - v)
  have h4 := abs_nonneg (s - t)
  nlinarith

/-- **A chart of the ball and of its outer collar**, from a bi-Lipschitz chart `g` of the ball which
is affine on finitely many convex sets. -/
theorem exists_ballChart_of {K : SimplicialComplex ℝ (Sp 3)} {L : ℝ} (hfin : K.faces.Finite)
    (hconv : Convex ℝ K.space) (hL : 1 ≤ L) (hU : ∀ s ∈ K.faces, UnitComparable s L)
    {S K₀ : Set (Sp 3)} (hS : IsClosed S) {J : Sp 3 × ℝ → Sp 3} (hJ : IsBicollar S K₀ J L)
    (hE : IsUnionOfFaces K (S ∪ inner S)) (hP : IsUnionOfFaces K (J '' (S ×ˢ Icc 0 1)))
    {g : Sp 3 → Sp 3} (hg : BiLip (32 * L ^ 2) g (S ∪ inner S))
    (himg : g '' (S ∪ inner S) = tetD)
    (hpieces : ∃ I : Finset (Set (Sp 3)), (I.card : ℝ) ≤ L ∧ (∀ C ∈ I, Convex ℝ C) ∧
      ⋃ C ∈ I, C = S ∪ inner S ∧ ∀ C ∈ I, ∃ A : Sp 3 →ᵃ[ℝ] Sp 3, EqOn g A C) :
    ∃ f, IsBallChart (2080 * L ^ 5) S (S ∪ inner S ∪ J '' (S ×ˢ Icc 0 1)) f := by
  classical
  obtain ⟨I, hcard, hconvI, hcovI, haffI⟩ := hpieces
  set E := S ∪ inner S with hEdef
  set P := J '' (S ×ˢ Icc (0 : ℝ) 1) with hPdef
  have hL0 : 0 < L := by linarith
  have hgE : ∀ x ∈ E, g x ∈ tetD := fun x hx => himg.subset (mem_image_of_mem g hx)
  -- the chart in the ball
  set f₁ : Sp 3 → Sp 3 := fun x => g x - tetC with hf₁
  have h1 : BiLip (32 * L ^ 2) f₁ E := by
    intro x hx y hy
    simp only [hf₁, sub_sub_sub_cancel_right]
    exact hg x hx y hy
  have hc1 : (1 : ℝ) ≤ 32 * L ^ 2 := by nlinarith
  have him₁ : f₁ '' E = {y | tetN y ≤ 1} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact mem_tetD_iff.1 (hgE x hx)
    · intro hy
      have h2 : y + tetC ∈ tetD := mem_tetD_iff.2 (by rw [add_sub_cancel_right]; exact hy)
      obtain ⟨x, hx, h3⟩ := himg.symm.subset h2
      exact ⟨x, hx, by simp only [hf₁, h3, add_sub_cancel_right]⟩
  have hle₁ : ∀ x ∈ E, tetN (f₁ x) ≤ 1 := fun x hx => him₁.subset (mem_image_of_mem f₁ hx)
  have hon : ∀ x ∈ S, tetN (f₁ x) = 1 := fun x hx =>
    le_antisymm (hle₁ x (Or.inl hx)) (not_lt.1 fun h =>
      hJ.not_mem_nhds hL hx (h1.mem_nhds hc1 isGauge_tetN him₁ (Or.inl hx) h))
  have hin : ∀ x ∈ inner S, tetN (f₁ x) < 1 := by
    intro x hx
    have h2 : IsOpen (f₁ '' inner S) := isOpen_image_three (isOpen_inner hS)
      (h1.continuousOn.mono subset_union_right) ((h1.injOn hc1).mono subset_union_right)
    have h3 : f₁ '' inner S ⊆ interior {y | tetN y ≤ 1} := interior_maximal (by
      rintro _ ⟨y, hy, rfl⟩; exact hle₁ y (Or.inr hy)) h2
    rw [isGauge_tetN.interior_le one_pos] at h3
    exact h3 (mem_image_of_mem f₁ hx)
  -- the chart in the collar
  set Ji := invFunOn J (S ×ˢ Icc (0 : ℝ) 1) with hJi
  set f : Sp 3 → Sp 3 := fun y => if y ∈ E then f₁ y else (1 + (Ji y).2) • f₁ (Ji y).1 with hf
  have hfE : ∀ x ∈ E, f x = f₁ x := fun x hx => if_pos hx
  have hfJ : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, f (J (x, s)) = (1 + s) • f₁ x := by
    intro x hx s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hJ.zero x hx, hfE x (Or.inl hx), add_zero, one_smul]
    · have h2 := not_mem_of_outer (hJ.pos x hx s ⟨h, hs.2⟩)
      have h3 : Ji (J (x, s)) = (x, s) := (hJ.injOn hL).leftInvOn_invFunOn ⟨hx, hs⟩
      simp only [hf]
      rw [if_neg h2, h3]
  have hNJ : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, tetN (f (J (x, s))) = 1 + s := by
    intro x hx s hs
    rw [hfJ x hx s hs, isGauge_tetN.smul _ (by linarith [hs.1]), hon x hx, mul_one]
  have hN2 : ∀ x ∈ E ∪ P, tetN (f x) ≤ 2 := by
    rintro x (hx | ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩)
    · rw [hfE x hx]; linarith [hle₁ x hx]
    · rw [hNJ y hy s hs]; linarith [hs.2]
  have hSP : S ⊆ P := fun x hx => ⟨(x, 0), ⟨hx, by norm_num, by norm_num⟩, hJ.zero x hx⟩
  have e1 : ∀ x : Sp 3, eN x ≤ tetN x := fun x => by
    have := isGauge_tetN.lower x; rwa [one_mul] at this
  have hlipJ : ∀ x ∈ S, ∀ y ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      eN (x - y) + |s - t| ≤ L * eN (J (x, s) - J (y, t)) ∧
        eN (J (x, s) - J (y, t)) ≤ L * (eN (x - y) + |s - t|) := by
    intro x hx y hy s hs t ht
    have h2 := hJ.lip x hx y hy s ⟨by linarith [hs.1], hs.2⟩ t ⟨by linarith [ht.1], ht.2⟩
    rw [inv_mul_le_iff₀ hL0] at h2
    exact h2
  -- the estimates in the collar
  have hPu : LipE (64 * L ^ 3) f P := by
    rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    rw [hfJ x hx s hs, hfJ y hy t ht]
    have h2 := collar_upper (u := f₁ x) (t := t) ((e1 _).trans (hle₁ y (Or.inl hy))) hs.1 hs.2
    have h3 := (h1 x (Or.inl hx) y (Or.inl hy)).2
    have h4 := (hlipJ x hx y hy s hs t ht).1
    have h5 := abs_nonneg (s - t)
    calc _ ≤ _ := h2
      _ ≤ 2 * (32 * L ^ 2 * eN (x - y)) + 64 * L ^ 2 * |s - t| := by
          gcongr; nlinarith
      _ = 64 * L ^ 2 * (eN (x - y) + |s - t|) := by ring
      _ ≤ 64 * L ^ 2 * (L * eN (J (x, s) - J (y, t))) := by gcongr
      _ = _ := by ring
  have hPl : ∀ x ∈ P, ∀ y ∈ P, eN (x - y) ≤ 288 * L ^ 3 * eN (f x - f y) := by
    rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    rw [hfJ x hx s hs, hfJ y hy t ht]
    obtain ⟨h2, h3⟩ := collar_lower (hon x hx) (hon y hy) hs.1 ht.1
    have h4 := (h1 x (Or.inl hx) y (Or.inl hy)).1
    rw [inv_mul_le_iff₀ (by positivity)] at h4
    set X := eN ((1 + s) • f₁ x - (1 + t) • f₁ y) with hX
    have hX0 : 0 ≤ X := eN_nonneg _
    have h5 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    calc _ ≤ _ := (hlipJ x hx y hy s hs t ht).2
      _ ≤ L * (32 * L ^ 2 * (5 * X) + 4 * X) :=
          mul_le_mul_of_nonneg_left (add_le_add (h4.trans (by gcongr)) h2) hL0.le
      _ ≤ L * (32 * L ^ 2 * (5 * X) + 4 * X * L ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left h5 hX0]) hL0.le
      _ = 164 * (L ^ 3 * X) := by ring
      _ ≤ 288 * (L ^ 3 * X) := by gcongr; norm_num
      _ = _ := by ring
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
  have hEl : ∀ x ∈ E, ∀ y ∈ E, eN (x - y) ≤ 288 * L ^ 3 * eN (f x - f y) := by
    intro x hx y hy
    have h2 := (h1 x hx y hy).1
    rw [inv_mul_le_iff₀ (by positivity)] at h2
    rw [hfE x hx, hfE y hy]
    exact h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hL0 3]) (eN_nonneg _))
  have hEu : LipE (64 * L ^ 3) f E := by
    intro x hx y hy
    rw [hfE x hx, hfE y hy]
    exact (h1 x hx y hy).2.trans
      (mul_le_mul_of_nonneg_right (by nlinarith [pow_pos hL0 3]) (eN_nonneg _))
  have hup := lip_union hfin hconv hL hU hE hP (by positivity) (by norm_num : (0 : ℝ) ≤ 4) hEu hPu
    fun x hx y hy => by
      have h2 := (e1 _).trans (hN2 x hx)
      have h3 := (e1 _).trans (hN2 y hy)
      have h4 := eN_sub_le (f x) 0 (f y)
      rw [sub_zero, zero_sub, eN_neg] at h4
      linarith
  -- a point of the ball and a point of the collar
  have hmix : ∀ x ∈ E, ∀ y ∈ P, eN (x - y) ≤ 288 * L ^ 3 * eN (f x - f y) := by
    intro x hx y hy
    have h2 : tetN (f x) ≤ 1 := by rw [hfE x hx]; exact hle₁ x hx
    have h3 : 1 ≤ tetN (f y) := by
      obtain ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩ := hy
      rw [hNJ w hw s hs]; linarith [hs.1]
    obtain ⟨z, hz, h4⟩ := exists_level isGauge_tetN.continuous h2 h3
    obtain ⟨w, hw, rfl⟩ := him₁.symm.subset (show z ∈ {y | tetN y ≤ 1} from hz.le)
    have hwS : w ∈ S := hw.resolve_right fun h => (hin w h).ne hz
    rw [← hfE w hw] at h4
    calc eN (x - y) ≤ eN (x - w) + eN (w - y) := eN_sub_le _ _ _
      _ ≤ 288 * L ^ 3 * eN (f x - f w) + 288 * L ^ 3 * eN (f w - f y) :=
          add_le_add (hEl x hx w hw) (hPl w (hSP hwS) y hy)
      _ = _ := by rw [h4]; ring
  have hL5 : 288 * L ^ 3 ≤ 2080 * L ^ 5 := by
    have : L ^ 3 ≤ L ^ 5 := pow_le_pow_right₀ hL (by norm_num)
    nlinarith [pow_pos hL0 3]
  have hLL : L ≤ L ^ 5 := le_self_pow₀ hL (by norm_num)
  refine ⟨f, (hE.isCompact hfin).union (hP.isCompact hfin), ?_, ?_, subset_union_left, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hX0 := eN_nonneg (f x - f y)
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hL5 hX0)
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hEl x hx y hy
      · exact hmix x hx y hy
      · rw [eN_sub_comm x, eN_sub_comm (f x)]; exact hmix y hy x hx
      · exact hPl x hx y hy
    · refine (hup x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (eN_nonneg _))
      calc 32 * L ^ 2 * (64 * L ^ 3) + 8 * L * 4 = 2048 * L ^ 5 + 32 * L := by ring
        _ ≤ 2048 * L ^ 5 + 32 * L ^ 5 := by gcongr
        _ = _ := by ring
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hN2 x hx
    · intro hy
      by_cases h2 : tetN y ≤ 1
      · obtain ⟨x, hx, rfl⟩ := him₁.symm.subset h2
        exact ⟨x, Or.inl hx, hfE x hx⟩
      · rw [not_le] at h2
        have h3 : tetN ((tetN y)⁻¹ • y) = 1 := by
          rw [isGauge_tetN.smul _ (by positivity), inv_mul_cancel₀ (by linarith)]
        obtain ⟨x, hx, h4⟩ := him₁.symm.subset (show _ ∈ {y | tetN y ≤ 1} from h3.le)
        have hxS : x ∈ S := hx.resolve_right fun h => (hin x h).ne (by rw [h4, h3])
        have h5 : tetN y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by
          have : tetN y ≤ 2 := hy
          linarith⟩
        refine ⟨J (x, tetN y - 1), Or.inr ⟨_, ⟨hxS, h5⟩, rfl⟩, ?_⟩
        rw [hfJ x hxS _ h5, h4, smul_smul, add_sub_cancel, mul_inv_cancel₀ (by linarith), one_smul]
  · intro x hx
    constructor
    · intro h2
      rcases hx with hx | ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
      · rw [hfE x hx] at h2
        exact hx.resolve_right fun h => (hin x h).ne h2
      · rw [hNJ w hw s hs] at h2
        have h3 : s = 0 := by linarith
        rw [h3, hJ.zero w hw]; exact hw
    · intro h2; rw [hfE x (Or.inl h2)]; exact hon x h2
  · intro x hx
    constructor
    · intro h2
      rcases hx with hx | ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩
      · rw [hfE x hx] at h2
        exact hx.resolve_left fun h => h2.ne (hon x h)
      · rw [hNJ w hw s hs] at h2
        linarith [hs.1]
    · intro h2; rw [hfE x (Or.inr h2)]; exact hin x h2
  · refine ⟨I, ?_, hconvI, fun x hx => hcovI.symm.subset (Or.inr hx), fun C hC => ?_⟩
    · have : 0 < L ^ 5 := by positivity
      linarith
    · obtain ⟨A, hA⟩ := haffI C hC
      refine ⟨A + AffineMap.const ℝ (Sp 3) (-tetC), fun x hx => ?_⟩
      have hxE : x ∈ E := hcovI.subset (mem_iUnion₂.2 ⟨C, hC, hx⟩)
      rw [hfE x hxE, AffineMap.coe_add, Pi.add_apply, AffineMap.const_apply, ← hA hx,
        ← sub_eq_add_neg]

/-- **A chart of the ball and of its outer collar**, from a chart for the unit metric. -/
theorem exists_ballChart {K : SimplicialComplex ℝ (Sp 3)} {L : ℝ} (hfin : K.faces.Finite)
    (hconv : Convex ℝ K.space) (hL : 1 ≤ L) (hU : ∀ s ∈ K.faces, UnitComparable s L)
    {S K₀ : Set (Sp 3)} (hS : IsClosed S) {J : Sp 3 × ℝ → Sp 3} (hJ : IsBicollar S K₀ J L)
    (hE : IsUnionOfFaces K (S ∪ inner S)) (hP : IsUnionOfFaces K (J '' (S ×ˢ Icc 0 1)))
    (hg : HasUnitChart (restrict K (S ∪ inner S)) L) :
    ∃ f, IsBallChart (2080 * L ^ 5) S (S ∪ inner S ∪ J '' (S ×ˢ Icc 0 1)) f := by
  classical
  obtain ⟨g, 𝒬, hcard, hspace, hpieces, -, himg, hmetric⟩ := hg
  rw [restrict_space hE] at hspace himg hmetric
  have hgE : ∀ x ∈ S ∪ inner S, g x ∈ tetD := fun x hx => himg.subset (mem_image_of_mem g hx)
  have h := chart_biLip hfin hconv hL hU hE hL hmetric
    fun x hx y hy => eN_sub_le_of_mem_tetD (hgE x hx) (hgE y hy)
  rw [show 32 * L * L = 32 * L ^ 2 by ring] at h
  refine exists_ballChart_of hfin hconv hL hU hS hJ hE hP h himg
    ⟨𝒬.image fun s : Finset (Sp 3) => convexHull ℝ (s : Set (Sp 3)), ?_, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.2 Finset.card_image_le).trans hcard
  · intro C hC
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hC
    exact convex_convexHull ℝ _
  · rw [hspace]
    ext x
    simp only [mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and]
  · intro C hC
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hC
    exact (hpieces s hs).2

end DetCofPos
