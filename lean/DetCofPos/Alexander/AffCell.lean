import DetCofPos.Alexander.ArrangeBound
import DetCofPos.Alexander.Move

/-!
# A triangulation on which a piecewise affine map is affine

Let `H` be a piecewise affine homeomorphism between two sets `A` and `A'` (`IsDist`). The pieces of
`H` are compact convex sets, and they are not assumed to be polytopes. Here `A` is a compact set
defined by finitely many affine inequalities.

* `AffOn.exists_linear`: a map that is affine on a convex set is the restriction of an affine map.
* `cell_affine`: consider an arrangement that contains the planes where two of these affine maps
  have the same coordinate. Then `H` is affine on each closed cell. The open cell is connected, and
  it is a disjoint union of two closed parts, given by the maps that agree with a given one.
* `exists_halfspaces`: a simplex is defined by finitely many affine inequalities.
* `exists_adapted`: a triangulation of `A` such that `H` is affine on each simplex, and such that
  given complexes are subcomplexes, after subdivision.

The number of simplices and their constants are not bounded here.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A map that is affine on a convex set is the restriction of an affine map.** -/
theorem AffOn.exists_linear {f : E → F} {Q : Set E} (h : AffOn f Q) (hQ : Convex ℝ Q) :
    ∃ (M : E →ₗ[ℝ] F) (b : F), ∀ x ∈ Q, f x = M x + b := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, fun x hx => absurd hx (notMem_empty x)⟩
  let W : Submodule ℝ (E × F) :=
    { carrier := {p | ∃ c : ℝ, 0 ≤ c ∧ ∃ x ∈ Q, ∃ y ∈ Q, p = (c • (x - y), c • (f x - f y))}
      zero_mem' := ⟨0, le_rfl, x₀, hx₀, x₀, hx₀, by rw [zero_smul, zero_smul]; rfl⟩
      add_mem' := by
        rintro _ _ ⟨c, hc, x, hx, y, hy, rfl⟩ ⟨d, hd, x', hx', y', hy', rfl⟩
        rcases (add_nonneg hc hd).eq_or_lt with e | e
        · obtain rfl : c = 0 := by linarith
          obtain rfl : d = 0 := by linarith
          exact ⟨0, le_rfl, x₀, hx₀, x₀, hx₀, by simp⟩
        have k1 : 0 ≤ c / (c + d) := div_nonneg hc e.le
        have k2 : 0 ≤ d / (c + d) := div_nonneg hd e.le
        have k3 : c / (c + d) + d / (c + d) = 1 := by field_simp
        have m1 : (c + d) * (c / (c + d)) = c := by field_simp
        have m2 : (c + d) * (d / (c + d)) = d := by field_simp
        refine ⟨c + d, e.le, _, hQ hx hx' k1 k2 k3, _, hQ hy hy' k1 k2 k3, ?_⟩
        rw [h x hx x' hx' _ _ k1 k2 k3, h y hy y' hy' _ _ k1 k2 k3]
        refine Prod.ext ?_ ?_
        · simp only [Prod.mk_add_mk, smul_sub, smul_add, smul_smul, m1, m2]; abel
        · simp only [Prod.mk_add_mk, smul_sub, smul_add, smul_smul, m1, m2]; abel
      smul_mem' := by
        rintro a _ ⟨c, hc, x, hx, y, hy, rfl⟩
        rcases le_total 0 a with ha | ha
        · exact ⟨a * c, mul_nonneg ha hc, x, hx, y, hy, by simp [smul_smul]⟩
        · refine ⟨-a * c, mul_nonneg (by linarith) hc, y, hy, x, hx, ?_⟩
          refine Prod.ext ?_ ?_
          · simp only [Prod.smul_mk, smul_smul, smul_sub, neg_mul, neg_smul]; abel
          · simp only [Prod.smul_mk, smul_smul, smul_sub, neg_mul, neg_smul]; abel }
  have hW : ∀ p ∈ W, p.1 = 0 → p.2 = 0 := by
    rintro _ ⟨c, hc, x, hx, y, hy, rfl⟩ e
    rcases smul_eq_zero.1 e with rfl | e
    · exact zero_smul _ _
    · change c • (f x - f y) = 0
      rw [sub_eq_zero.1 e, sub_self, smul_zero]
  obtain ⟨M, hM⟩ := W.toLinearPMap.toFun.exists_extend
  refine ⟨M, f x₀ - M x₀, fun x hx => ?_⟩
  have h1 : (x - x₀, f x - f x₀) ∈ W.toLinearPMap.graph := by
    rw [Submodule.toLinearPMap_graph_eq W fun p hp => hW p hp]
    exact ⟨1, zero_le_one, x, hx, x₀, hx₀, by simp⟩
  obtain ⟨y, h2, h3⟩ := (LinearPMap.mem_graph_iff _).1 h1
  have h4 : M (y : E) = W.toLinearPMap y := LinearMap.congr_fun hM y
  rw [h2, h3] at h4
  have h5 : M x - M x₀ = f x - f x₀ := by rw [← map_sub]; exact h4
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at h5
  rw [← neg_eq_zero, ← h5]; abel

section Cell

variable {ι : Type*} {L : ι → E →L[ℝ] ℝ} {b : ι → ℝ}

/-- The segment from a point of the closed cell to `x` is in the open cell. -/
theorem Fc.open_seg {x y : E} (h : Fc L b y x) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) :
    Fc L b (t • x + (1 - t) • y) x ∧ Fc L b x (t • x + (1 - t) • y) := by
  refine ⟨Fc.combo (Fc.refl x) h t0.le (by linarith) (by ring), fun i => ?_⟩
  rw [ff_combo i x y (by ring)]
  by_cases h0 : ff L b i x = 0
  · exact Or.inl h0
  · have h1 : 0 ≤ ff L b i y * ff L b i x := (h i).elim (fun k => by rw [k, zero_mul]) le_of_lt
    have h2 := mul_pos t0 (mul_self_pos.2 h0)
    have h3 := mul_nonneg (sub_nonneg.2 t1) h1
    exact Or.inr (by nlinarith)

/-- **The map is affine on each closed cell.** -/
theorem cell_affine {κ : Type*} [Finite κ] {n : ℕ} {H : E → Sp n} {A : Set E}
    (hH : ContinuousOn H A) {Q : κ → Set E} (hQ : ∀ j, IsClosed (Q j)) (hA : A ⊆ ⋃ j, Q j)
    {g : κ → E → Sp n} (hg : ∀ j, Continuous (g j)) (hgQ : ∀ j, ∀ x ∈ Q j, H x = g j x)
    (hp : ∀ j j' k, ∃ i, ∀ x, ff L b i x = 0 ↔ g j x k = g j' x k) {x : E}
    (hx : ∀ y, Fc L b y x → y ∈ A) : ∃ j, ∀ y, Fc L b y x → H y = g j y := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hA (hx x (Fc.refl x)))
  have same : ∀ {y}, Fc L b y x → Fc L b x y → ∀ l l', g l y = g l' y → g l x = g l' x := by
    intro y h1 h2 l l' e
    funext k
    obtain ⟨i, hi⟩ := hp l l' k
    have e1 : ff L b i y = 0 := (hi y).2 (by rw [e])
    exact (hi x).1 ((h2 i).resolve_right (by rw [e1, mul_zero]; exact lt_irrefl _))
  have same' : ∀ {y}, Fc L b y x → ∀ l l', g l x = g l' x → g l y = g l' y := by
    intro y h1 l l' e
    funext k
    obtain ⟨i, hi⟩ := hp l l' k
    have e1 : ff L b i x = 0 := (hi x).2 (by rw [e])
    exact (hi y).1 ((h1 i).resolve_right (by rw [e1, mul_zero]; exact lt_irrefl _))
  let C : Set E := {y | Fc L b y x ∧ Fc L b x y}
  have cC : IsPreconnected C := by
    refine Convex.isPreconnected fun y hy z hz s t hs ht hst => ⟨Fc.combo hy.1 hz.1 hs ht hst, ?_⟩
    intro i
    by_cases h0 : ff L b i x = 0
    · exact Or.inl h0
    · right
      have h1 := (hy.2 i).resolve_left h0
      have h2 := (hz.2 i).resolve_left h0
      rw [ff_combo i y z hst]
      rcases hs.eq_or_lt with rfl | hs
      · obtain rfl : t = 1 := by linarith
        linarith
      · nlinarith [mul_pos hs h1, mul_nonneg ht h2.le]
  let U : Set E := ⋃ l ∈ {l | g l x = g j x}, Q l
  let V : Set E := ⋃ l ∈ {l | g l x ≠ g j x}, Q l
  have cU : IsClosed U := (toFinite _).isClosed_biUnion fun l _ => hQ l
  have cV : IsClosed V := (toFinite _).isClosed_biUnion fun l _ => hQ l
  have cov : C ⊆ U ∪ V := by
    intro y hy
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hA (hx y hy.1))
    by_cases e : g l x = g j x
    · exact Or.inl (mem_biUnion (show l ∈ {l | g l x = g j x} from e) hl)
    · exact Or.inr (mem_biUnion (show l ∈ {l | g l x ≠ g j x} from e) hl)
  have onC : ∀ y ∈ C, H y = g j y := by
    intro y hy
    rcases cov hy with k | k
    · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 k
      rw [hgQ l y hyl]; exact same' hy.1 l j hl
    · obtain ⟨z, hz, hzU, hzV⟩ := isPreconnected_closed_iff.1 cC U V cU cV cov
        ⟨x, ⟨Fc.refl x, Fc.refl x⟩, mem_biUnion (show j ∈ {l | g l x = g j x} from rfl) hj⟩
        ⟨y, hy, k⟩
      obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hzU
      obtain ⟨l', hl', hzl'⟩ := mem_iUnion₂.1 hzV
      exact absurd ((same hz.1 hz.2 l' l (by rw [← hgQ l' z hzl', hgQ l z hzl])).trans hl) hl'
  refine ⟨j, fun y hy => ?_⟩
  -- the point `y` is a limit of points of the open cell
  have c1 : Continuous fun t : ℝ => t • x + (1 - t) • y := by fun_prop
  have l1 : Tendsto (fun t : ℝ => t • x + (1 - t) • y) (𝓝[>] 0) (𝓝 y) := by
    have := (c1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t • x + (1 - t) • y ∈ C := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using hy.open_seg ht.1 ht.2
  have l2 : Tendsto (fun t : ℝ => H (t • x + (1 - t) • y)) (𝓝[>] 0) (𝓝 (H y)) :=
    (hH y (hx y hy)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨l1, ev.mono fun t ht => hx _ ht.1⟩)
  have l3 : Tendsto (fun t : ℝ => H (t • x + (1 - t) • y)) (𝓝[>] 0) (𝓝 (g j y)) :=
    (((hg j).tendsto y).comp l1).congr' (ev.mono fun t ht => (onC _ ht).symm)
  exact tendsto_nhds_unique l2 l3

end Cell

/-- The value of an affine function given by its linear part and its constant part. -/
def affEv (φ : (E →L[ℝ] ℝ) × ℝ) (x : E) : ℝ := φ.1 x + φ.2

theorem convex_ev (Φ : Set ((E →L[ℝ] ℝ) × ℝ)) : Convex ℝ {x | ∀ φ ∈ Φ, 0 ≤ affEv φ x} := by
  intro x hx y hy a c ha hc hac ψ hψ
  have e : affEv ψ (a • x + c • y) = a * affEv ψ x + c * affEv ψ y := by
    unfold affEv; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (-ψ.2) * hac
  rw [e]
  exact add_nonneg (mul_nonneg ha (hx ψ hψ)) (mul_nonneg hc (hy ψ hψ))

/-- **A simplex is defined by finitely many affine inequalities.** -/
theorem exists_halfspaces [FiniteDimensional ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    ∃ Φ : Set ((E →L[ℝ] ℝ) × ℝ), Φ.Finite ∧
      convexHull ℝ (s : Set E) = {x | ∀ φ ∈ Φ, 0 ≤ affEv φ x} := by
  classical
  obtain ⟨t, hst, ht, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top
    (s := (s : Set E)) hs
  let B : AffineBasis t ℝ E := ⟨((↑) : t → E), ht, by rwa [Subtype.range_coe]⟩
  have : Finite t := B.finite
  have := Fintype.ofFinite t
  let φ : t → (E →L[ℝ] ℝ) × ℝ := fun v =>
    (LinearMap.toContinuousLinearMap (B.coord v).linear, B.coord v 0)
  have hφ : ∀ v x, affEv (φ v) x = B.coord v x := fun v x => by
    have := congrFun (B.coord v).decomp x
    simpa [affEv, φ] using this.symm
  have hB : ∀ v u : t, B.coord v (u : E) = if v = u then 1 else 0 := fun v u => B.coord_apply v u
  refine ⟨range φ ∪ (fun v => -φ v) '' {v | (v : E) ∉ s},
    (finite_range _).union (toFinite _), ?_⟩
  have key : ∀ x, x ∈ {x | ∀ ψ ∈ range φ ∪ (fun v => -φ v) '' {v | (v : E) ∉ s}, 0 ≤ affEv ψ x} ↔
      (∀ v, 0 ≤ B.coord v x) ∧ ∀ v : t, (v : E) ∉ s → B.coord v x = 0 := by
    intro x
    have hn : ∀ v, affEv (-φ v) x = -B.coord v x := fun v => by
      rw [← hφ]; simp [affEv]; ring
    constructor
    · intro h
      have h1 : ∀ v, 0 ≤ B.coord v x := fun v => hφ v x ▸ h _ (Or.inl (mem_range_self v))
      refine ⟨h1, fun v hv => le_antisymm ?_ (h1 v)⟩
      have := h _ (Or.inr (mem_image_of_mem _ hv))
      rw [hn] at this; linarith
    · rintro ⟨h1, h2⟩ ψ (⟨v, rfl⟩ | ⟨v, hv, rfl⟩)
      · rw [hφ]; exact h1 v
      · change 0 ≤ affEv (-φ v) x
        rw [hn, h2 v hv, neg_zero]
  refine Subset.antisymm (convexHull_min ?_ ?_) fun x hx => ?_
  · intro u hu
    refine (key u).2 ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [hB v ⟨u, hst hu⟩]; split_ifs <;> norm_num
    · rw [hB v ⟨u, hst hu⟩, if_neg]; rintro rfl; exact hv hu
  · exact convex_ev _
  · obtain ⟨h1, h2⟩ := (key x).1 hx
    have e1 := B.linear_combination_coord_eq_self x
    have e2 : ∀ v ∈ Finset.univ, B.coord v x • B v ≠ 0 → (v : E) ∈ s := fun v _ hv => by
      by_contra k; exact hv (by rw [h2 v k, zero_smul])
    have e3 : ∀ v ∈ Finset.univ, B.coord v x ≠ 0 → (v : E) ∈ s := fun v _ hv => by
      by_contra k; exact hv (h2 v k)
    rw [← e1, ← Finset.sum_filter_of_ne e2]
    refine (convex_convexHull ℝ (s : Set E)).sum_mem (fun v _ => h1 v) ?_ fun v hv =>
      subset_convexHull ℝ _ (Finset.mem_filter.1 hv).2
    rw [Finset.sum_filter_of_ne e3]; exact B.sum_coord_apply_eq_one x

/-- An arrangement has finitely many vertices. -/
theorem finite_vx {ι : Type*} [Finite ι] {L : ι → E →L[ℝ] ℝ} {b : ι → ℝ} :
    {v | IsVx L b v}.Finite := by
  refine Set.Finite.of_finite_image (f := fun v i => SignType.sign (ff L b i v)) (toFinite _) ?_
  intro v hv w hw e
  refine hw v fun i => ?_
  have e1 : SignType.sign (ff L b i v) = SignType.sign (ff L b i w) := congrFun e i
  rcases lt_trichotomy (ff L b i v) 0 with h | h | h
  · rw [sign_neg h] at e1
    exact Or.inr (mul_pos_of_neg_of_neg h (sign_eq_neg_one_iff.1 e1.symm))
  · exact Or.inl h
  · rw [sign_pos h] at e1
    exact Or.inr (mul_pos h (sign_eq_one_iff.1 e1.symm))

/-- **A triangulation on which a piecewise affine map is affine.** The set `A` is defined by the
inequalities of `Φ`. The simplices of `𝒮` are unions of simplices of the triangulation. -/
theorem exists_adapted {R : ℝ} {H : Sp 3 → Sp 3} {A A' : Set (Sp 3)} (hH : IsDist R H A A')
    (kA : IsCompact A) {Φ : Set ((Sp 3 →L[ℝ] ℝ) × ℝ)} (hΦ : Φ.Finite)
    (hA : A = {x | ∀ φ ∈ Φ, 0 ≤ affEv φ x}) {𝒮 : Set (Finset (Sp 3))} (h𝒮 : 𝒮.Finite)
    (ind : ∀ s ∈ 𝒮, AffineIndependent ℝ ((↑) : s → Sp 3)) :
    ∃ T : SimplicialComplex ℝ (Sp 3), T.faces.Finite ∧ T.space = A ∧
      (∀ s ∈ T.faces, AffOn H (convexHull ℝ (s : Set (Sp 3)))) ∧
      ∀ Y ⊆ A, (∀ x ∈ Y, ∃ s ∈ 𝒮, x ∈ convexHull ℝ (s : Set (Sp 3)) ∧
          convexHull ℝ (s : Set (Sp 3)) ⊆ Y) →
        ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = Y := by
  obtain ⟨κ, _, Q, -, hQ, hp⟩ := hH.pieces
  choose M c hM using fun j => (hp j).aff.exists_linear (hp j).convex
  choose! Ψ fΨ hΨ using fun s (hs : s ∈ 𝒮) => exists_halfspaces (ind s hs)
  -- the planes where two affine maps have the same coordinate
  let pl : κ × κ × Fin 3 → (Sp 3 →L[ℝ] ℝ) × ℝ := fun p =>
    (LinearMap.toContinuousLinearMap ((LinearMap.proj p.2.2).comp (M p.1 - M p.2.1)),
      c p.1 p.2.2 - c p.2.1 p.2.2)
  let Θ : Set ((Sp 3 →L[ℝ] ℝ) × ℝ) := Φ ∪ range pl ∪ ⋃ s ∈ 𝒮, Ψ s
  have fΘ : Θ.Finite := (hΦ.union (finite_range pl)).union (h𝒮.biUnion fΨ)
  have : Finite Θ := fΘ
  let L : Θ → Sp 3 →L[ℝ] ℝ := fun i => i.1.1
  let b : Θ → ℝ := fun i => i.1.2
  have cell : ∀ Φ' ⊆ Θ, ∀ x ∈ {x | ∀ φ ∈ Φ', 0 ≤ affEv φ x}, ∀ y, Fc L b y x →
      y ∈ {x | ∀ φ ∈ Φ', 0 ≤ affEv φ x} := fun Φ' hs x hx y h φ hφ =>
    cell_ineq (i := (⟨φ, hs hφ⟩ : Θ)) h (hx φ hφ)
  have hX : ∀ x ∈ A, ∀ y, Fc L b y x → y ∈ A := by
    rw [hA]; exact cell Φ fun φ h => Or.inl (Or.inl h)
  have vA : Convex ℝ A := by
    rw [hA]; exact convex_ev Φ
  have hc := isApex_first (L := L) (b := b) kA hX
  have fV := finite_vx (L := L) (b := b)
  refine ⟨pullCx L b A (first L b) vA hc, (card_faces_le
    (T := pullCx L b A (first L b) vA hc) (V := fV.toFinset) fun s hs v hv =>
      fV.mem_toFinset.2 (IsPull.isVx kA hX hs hv)).1, pullCx_space kA vA hX hc, fun s hs => ?_,
    fun Y hYA hY => ?_⟩
  · -- the simplex is in one closed cell
    have hs' : IsPull L b A (first L b) s := hs
    have w := isWeight_bar hs'.nonempty
    have h1 : ∀ v ∈ s, Fc L b v (bar s) := by
      have hn : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hs'.nonempty.card_pos)
      refine (hs'.compat.relint (w := fun _ => (s.card : ℝ)⁻¹) (fun v _ => hn) ?_).1
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast hs'.nonempty.card_pos.ne'
    have h2 : ∀ y ∈ convexHull ℝ (s : Set (Sp 3)), Fc L b y (bar s) := fun y hy =>
      convexHull_min (t := {y | Fc L b y (bar s)}) h1
        (fun y hy z hz _ _ hs ht hst => Fc.combo hy hz hs ht hst) hy
    obtain ⟨j, hj⟩ := cell_affine (L := L) (b := b) hH.contOn
      (fun j => (hp j).compact.isClosed) hQ.symm.subset
      (g := fun j x => M j x + c j)
      (fun j => (LinearMap.continuous_of_finiteDimensional (M j)).add continuous_const) hM
      (fun j j' k => ⟨⟨pl (j, j', k), Or.inl (Or.inr (mem_range_self _))⟩, fun x => by
        change (M j - M j') x k + (c j k - c j' k) = 0 ↔ (M j x + c j) k = (M j' x + c j') k
        rw [LinearMap.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply]
        constructor <;> intro h <;> linarith⟩)
      (hX _ (hs'.bar_mem vA))
    intro x hx y hy t u ht hu htu
    have hz := (convex_convexHull ℝ (s : Set (Sp 3))) hx hy ht hu htu
    rw [hj _ (h2 _ hz), hj _ (h2 _ hx), hj _ (h2 _ hy), map_add, map_smul, map_smul, smul_add,
      smul_add]
    have : c j = t • c j + u • c j := by rw [← add_smul, htu, one_smul]
    nth_rewrite 1 [this]
    abel
  · obtain ⟨K, k1, k2⟩ := pullCx_union kA vA hX hc hYA fun x hx y h => by
      obtain ⟨s, hs, hxs, hsY⟩ := hY x hx
      refine hsY ?_
      rw [hΨ s hs] at hxs ⊢
      exact cell (Ψ s) (fun φ hφ => Or.inr (mem_biUnion hs hφ)) x hxs y h
    exact ⟨K, fun s hs => ((k1 s).1 hs).1, k2⟩

end DetCofPos.Alexander
