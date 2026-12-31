import DetCofPos.Alexander.Bary
import DetCofPos.Disc.Local
import DetCofPos.Annulus.UnitMetric

/-!
# The link of a simplex of a triangulated region of space is a sphere

`T` is a finite simplicial complex in `ℝ³` and `σ` a simplex of `T` whose barycentre is in the
interior of `T.space`.

* `linkCx T σ`: the simplices of the simplices that contain `σ`, which do not contain `σ`. Its space
  is `link T σ`.
* `eraseCx L t₀`: the complex `L` without a maximal simplex `t₀`.
* `nonempty_sqChart_link`: if `t₀` is a triangle of `linkCx T σ`, the rest of `linkCx T σ` is a
  disc. The chart is explicit: a central projection from `bar σ`, in the coordinates given by `t₀`.

No cited result is used.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

section general

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The link of `σ`, as a complex. -/
def linkCx (K : SimplicialComplex ℝ E) (σ : Finset E) : SimplicialComplex ℝ E where
  faces := {t ∈ K.faces | ¬ σ ⊆ t ∧ ∃ s ∈ K.faces, σ ⊆ s ∧ t ⊆ s}
  isRelLowerSet_faces := fun _ hs => ⟨K.nonempty_of_mem_faces hs.1, fun _ hts ht =>
    ⟨K.down_closed hs.1 hts ht, fun h => hs.2.1 (h.trans hts),
      hs.2.2.imp fun _ h => ⟨h.1, h.2.1, hts.trans h.2.2⟩⟩⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

/-- The complex `L` without the maximal simplex `t₀`. -/
def eraseCx (L : SimplicialComplex ℝ E) (t₀ : Finset E) (h : ∀ t ∈ L.faces, t₀ ⊆ t → t = t₀) :
    SimplicialComplex ℝ E where
  faces := {t ∈ L.faces | t ≠ t₀}
  isRelLowerSet_faces := fun _ hs => ⟨L.nonempty_of_mem_faces hs.1, fun _ hts ht =>
    ⟨L.down_closed hs.1 hts ht, fun e => hs.2 (h _ hs.1 (e ▸ hts))⟩⟩
  indep := fun hs => L.indep hs.1
  inter_subset_convexHull := fun hs ht => L.inter_subset_convexHull hs.1 ht.1

variable {K : SimplicialComplex ℝ E} {σ : Finset E}

theorem mem_linkCx {t : Finset E} :
    t ∈ (linkCx K σ).faces ↔ t ∈ K.faces ∧ ¬ σ ⊆ t ∧ ∃ s ∈ K.faces, σ ⊆ s ∧ t ⊆ s := Iff.rfl

theorem linkCx_space : (linkCx K σ).space = link K σ := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  exact ⟨fun ⟨t, ⟨h1, h2, s, h3, h4, h5⟩, hx⟩ => ⟨s, h3, h4, t, h1, h5, h2, hx⟩,
    fun ⟨s, h3, h4, t, h1, h5, h2, hx⟩ => ⟨t, ⟨h1, h2, s, h3, h4, h5⟩, hx⟩⟩

theorem linkCx_finite (hK : K.faces.Finite) : (linkCx K σ).faces.Finite :=
  hK.subset fun _ h => h.1

theorem eraseCx_finite {L : SimplicialComplex ℝ E} {t₀ : Finset E}
    {h : ∀ t ∈ L.faces, t₀ ⊆ t → t = t₀} (hL : L.faces.Finite) : (eraseCx L t₀ h).faces.Finite :=
  hL.subset fun _ h => h.1

/-- The coordinates in a subcomplex. -/
theorem coord_sub {L : SimplicialComplex ℝ E} (hL : L.faces ⊆ K.faces) {s : Finset E}
    (hs : s ∈ L.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) : coord L x = coord K x :=
  coord_eq hs (coord_weight (hL hs) hx)

theorem Ctrl.sub {R : ℝ} {L : SimplicialComplex ℝ E} (hL : L.faces ⊆ K.faces) {s : Finset E}
    (hs : s ∈ L.faces) (h : Ctrl K R s) : Ctrl L R s := fun x hx y hy => by
  rw [coord_sub hL hs hx, coord_sub hL hs hy]
  exact h x hx y hy

/-- Two points of the link on the same ray are equal. -/
theorem link_ray (hσ : σ ∈ K.faces) {x y : E} (hx : x ∈ link K σ) (hy : y ∈ link K σ) {r : ℝ}
    (hr : 0 ≤ r) (h : y - bar σ = r • (x - bar σ)) : x = y := by
  wlog h1 : r ≤ 1 generalizing x y r
  · have h1 : 1 < r := not_le.1 h1
    refine (this hy hx (inv_nonneg.2 hr) ?_ (inv_le_one_of_one_le₀ h1.le)).symm
    rw [h, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  · have e : y = (1 - r) • bar σ + r • x := by
      rw [← sub_add_cancel y (bar σ), h]; module
    have h2 := beta_join hσ hx hr h1
    rw [← e, beta_link hy] at h2
    have : r = 1 := by linarith
    rw [e, this]; simp

omit [NormedSpace ℝ E] in
/-- A chart from a continuous bijection. -/
theorem nonempty_sqChart_of {X : Set E} (hX : IsCompact X) {φ : E → ℝ × ℝ} (hc : ContinuousOn φ X)
    (hi : InjOn φ X) (hs : φ '' X = closedBall 0 1) : Nonempty (SqChart X) := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  let f : X → closedBall (0 : ℝ × ℝ) 1 := fun x => ⟨φ x, hs ▸ mem_image_of_mem φ x.2⟩
  have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val h)), fun z => ?_⟩
    have hz : (z : ℝ × ℝ) ∈ φ '' X := by rw [hs]; exact z.2
    obtain ⟨x, hx, e⟩ := hz
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let e₁ : X ≃ₜ closedBall (0 : ℝ × ℝ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf
  -- the unit ball of the sup norm is a square
  let a : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => ((p.1 + 1) / 2, (p.2 + 1) / 2)
      invFun := fun p => (2 * p.1 - 1, 2 * p.2 - 1)
      left_inv := fun p => by ext <;> simp <;> ring
      right_inv := fun p => by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have ha : a '' closedBall (0 : ℝ × ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_le, abs_le] at hq
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
      change (0 ≤ (q.1 + 1) / 2 ∧ (q.1 + 1) / 2 ≤ 1) ∧ 0 ≤ (q.2 + 1) / 2 ∧ (q.2 + 1) / 2 ≤ 1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨a.symm p, ?_, a.apply_symm_apply p⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_le, abs_le]
      change (-1 ≤ 2 * p.1 - 1 ∧ 2 * p.1 - 1 ≤ 1) ∧ (-1 ≤ 2 * p.2 - 1 ∧ 2 * p.2 - 1 ≤ 1)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  obtain ⟨q⟩ := exists_square
  exact IsDisc.nonempty_sqChart ⟨q.trans ((Homeomorph.setCongr ha.symm).trans
    ((a.image _).symm.trans e₁.symm))⟩

end general

/-! ### The central projection -/

/-- The smallest of three numbers. -/
noncomputable def mn (u : Fin 3 → ℝ) : ℝ := min (u 0) (min (u 1) (u 2))

theorem mn_le (u : Fin 3 → ℝ) (i : Fin 3) : mn u ≤ u i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem mn_cases (u : Fin 3 → ℝ) : mn u = u 0 ∨ mn u = u 1 ∨ mn u = u 2 := by
  unfold mn
  rcases min_choice (u 0) (min (u 1) (u 2)) with h | h
  · exact Or.inl h
  · rw [h]
    rcases min_choice (u 1) (u 2) with h' | h' <;> rw [h'] <;> simp

theorem mn_smul {r : ℝ} (hr : 0 ≤ r) (u : Fin 3 → ℝ) : mn (r • u) = r * mn u := by
  unfold mn
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_min_of_nonneg _ _ hr, mul_min_of_nonneg _ _ hr]

theorem continuous_mn : Continuous mn := by unfold mn; fun_prop

/-- The two differences of the coordinates. -/
noncomputable def df (u : Fin 3 → ℝ) : ℝ × ℝ := (u 0 - u 1, u 1 - u 2)

theorem continuous_df : Continuous df := by unfold df; fun_prop

theorem df_smul (r : ℝ) (u : Fin 3 → ℝ) : df (r • u) = r • df u := by
  ext <;> simp [df] <;> ring

/-- A vector is determined by its differences and its smallest coordinate. -/
theorem df_mn_inj {u v : Fin 3 → ℝ} (h1 : df u = df v) (h2 : mn u = mn v) : u = v := by
  have a1 : u 0 - u 1 = v 0 - v 1 := congrArg Prod.fst h1
  have a2 : u 1 - u 2 = v 1 - v 2 := congrArg Prod.snd h1
  have key : u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 := by
    have b0 := mn_le u 0; have b1 := mn_le u 1; have b2 := mn_le u 2
    have c0 := mn_le v 0; have c1 := mn_le v 1; have c2 := mn_le v 2
    rcases mn_cases u with h | h | h <;> rcases mn_cases v with h' | h' | h' <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  ext i
  fin_cases i
  exacts [key.1, key.2.1, key.2.2]

theorem exists_df_mn (z : ℝ × ℝ) (m : ℝ) : ∃ u : Fin 3 → ℝ, df u = z ∧ mn u = m := by
  set w : Fin 3 → ℝ := ![z.1 + z.2, z.2, 0] with hw
  refine ⟨fun i => w i + (m - mn w), ?_, ?_⟩
  · ext <;> simp [df, hw]
  · unfold mn
    dsimp only
    rw [min_add_add_right, min_add_add_right]
    change mn w + (m - mn w) = m
    ring

/-- The projection onto the unit ball of the plane. -/
noncomputable def proj (u : Fin 3 → ℝ) : ℝ × ℝ := (‖df u‖ - mn u)⁻¹ • df u

theorem proj_pos {u : Fin 3 → ℝ} (h : mn u ≤ 0) (h0 : u ≠ 0) : 0 < ‖df u‖ - mn u := by
  rcases (norm_nonneg (df u)).eq_or_lt with h1 | h1
  · rcases h.eq_or_lt with h2 | h2
    · refine absurd (df_mn_inj (v := 0) ?_ ?_) h0
      · rw [norm_eq_zero.1 h1.symm]; ext <;> simp [df]
      · rw [h2]; simp [mn]
    · linarith
  · linarith

theorem proj_mem {u : Fin 3 → ℝ} (h : mn u ≤ 0) (h0 : u ≠ 0) : proj u ∈ closedBall 0 1 := by
  have h1 := proj_pos h h0
  rw [mem_closedBall_zero_iff, proj, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
    inv_mul_le_iff₀ h1]
  linarith

theorem proj_inj {u v : Fin 3 → ℝ} (hu : mn u ≤ 0) (hu0 : u ≠ 0) (hv : mn v ≤ 0) (hv0 : v ≠ 0)
    (h : proj u = proj v) : ∃ r : ℝ, 0 ≤ r ∧ v = r • u := by
  have h1 := proj_pos hu hu0
  have h2 := proj_pos hv hv0
  set a := ‖df u‖ - mn u with ha
  set b := ‖df v‖ - mn v with hb
  have h3 : a⁻¹ • df u = b⁻¹ • df v := h
  have e1 : df v = (b * a⁻¹) • df u := by
    rw [mul_smul, h3, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
  have hr : 0 ≤ b * a⁻¹ := by positivity
  refine ⟨b * a⁻¹, hr, df_mn_inj (by rw [df_smul, e1]) ?_⟩
  rw [mn_smul hr]
  have e2 : ‖df v‖ = b * a⁻¹ * ‖df u‖ := by rw [e1, norm_smul, Real.norm_of_nonneg hr]
  have e3 : b * a⁻¹ * a = b := by field_simp
  have e4 : mn u = ‖df u‖ - a := by rw [ha]; ring
  have e5 : mn v = ‖df v‖ - b := by rw [hb]; ring
  rw [e4, e5, e2, mul_sub, e3]

theorem exists_proj {z : ℝ × ℝ} (hz : z ∈ closedBall (0 : ℝ × ℝ) 1) :
    ∃ u : Fin 3 → ℝ, mn u ≤ 0 ∧ u ≠ 0 ∧ ∀ r : ℝ, 0 < r → proj (r • u) = z := by
  have h := mem_closedBall_zero_iff.1 hz
  obtain ⟨u, h1, h2⟩ := exists_df_mn z (-(1 - ‖z‖))
  have h3 : ‖df u‖ - mn u = 1 := by rw [h1, h2]; ring
  refine ⟨u, by linarith, ?_, fun r hr => ?_⟩
  · rintro rfl
    simp [mn, df] at h3
  · rw [proj, df_smul, mn_smul hr.le, norm_smul, Real.norm_of_nonneg hr.le, ← mul_sub, h3, mul_one,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul, h1]

/-! ### The link without a triangle -/

variable {T : SimplicialComplex ℝ (Sp 3)} {σ t₀ : Finset (Sp 3)}

theorem card_linkCx {t : Finset (Sp 3)} (ht : t ∈ (linkCx T σ).faces) : t.card ≤ 3 := by
  obtain ⟨-, h1, s, hs, h2, h3⟩ := ht
  have h4 := card_le_four hs
  have h5 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨h3, fun e => h1 (e ▸ h2)⟩)
  omega

theorem maximal_triangle (h3 : t₀.card = 3) : ∀ t ∈ (linkCx T σ).faces, t₀ ⊆ t → t = t₀ :=
  fun _ ht h => (Finset.eq_of_subset_of_card_le h (by rw [h3]; exact card_linkCx ht)).symm

/-- The coordinates given by a triangle of the link. -/
theorem exists_frame (hσ : σ ∈ T.faces) (h₀ : t₀ ∈ (linkCx T σ).faces) (h3 : t₀.card = 3) :
    ∃ (P : Fin 3 → Sp 3) (Λ : Sp 3 ≃ₗ[ℝ] (Fin 3 → ℝ)), Function.Injective P ∧
      t₀ = Finset.univ.image P ∧ ∀ g : Fin 3 → ℝ, Λ (∑ i, g i • (P i - bar σ)) = g := by
  classical
  obtain ⟨-, hσt, s, hs, hσs, hts⟩ := h₀
  have hσn := T.nonempty_of_mem_faces hσ
  set P : Fin 3 → Sp 3 := fun i => ((t₀.equivFinOfCardEq h3).symm i).1 with hP
  have hPi : Function.Injective P := fun i j h =>
    (t₀.equivFinOfCardEq h3).symm.injective (Subtype.ext h)
  have hPt : ∀ i, P i ∈ t₀ := fun i => ((t₀.equivFinOfCardEq h3).symm i).2
  have him : t₀ = Finset.univ.image P := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_).symm
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu; exact hPt i
    · rw [Finset.card_image_of_injective _ hPi, h3]; simp
  obtain ⟨v, hv, hvt⟩ := Finset.not_subset.1 hσt
  have hli : LinearIndependent ℝ fun i => P i - bar σ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hb := (isWeight_bar hσn).mono hσs
    have b1 : ∑ u ∈ s, (if u ∈ σ then (σ.card : ℝ)⁻¹ else 0) = 1 := by convert hb.sum
    have b2 : ∑ u ∈ s, (if u ∈ σ then (σ.card : ℝ)⁻¹ else 0) • u = bar σ := by convert hb.bary
    have e1 : ∑ i, g i • P i = (∑ i, g i) • bar σ := by
      simp only [smul_sub, Finset.sum_sub_distrib] at hg
      rw [sub_eq_zero.1 hg, Finset.sum_smul]
    have hw := weights_unique (T.indep hs) (w := fun u => ∑ i, if P i = u then g i else 0)
      (w' := fun u => (∑ i, g i) * (if u ∈ σ then (σ.card : ℝ)⁻¹ else 0)) (by
        rw [← Finset.mul_sum, b1, mul_one, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq, if_pos (hts (hPt i))]) (by
        simp only [mul_smul]
        rw [← Finset.smul_sum, b2, ← e1]
        simp only [Finset.sum_smul, ite_smul, zero_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq, if_pos (hts (hPt i))])
    have h1 := hw v (hσs hv)
    rw [if_pos hv, Finset.sum_eq_zero fun i _ => if_neg fun (e : P i = v) => hvt (e ▸ hPt i)] at h1
    have hc : (σ.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hσn.card_pos.ne')
    have hG : ∑ i, g i = 0 := (mul_eq_zero.1 h1.symm).resolve_right hc
    intro j
    have h2 := hw (P j) (hts (hPt j))
    rw [hG, zero_mul, Finset.sum_eq_single j (fun i _ hij => if_neg fun e => hij (hPi e))
      (by simp), if_pos rfl] at h2
    exact h2
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hbdef
  refine ⟨P, b.equivFun, hPi, him, fun g => ?_⟩
  have : ∑ i, g i • (P i - bar σ) = b.equivFun.symm g := by
    rw [Module.Basis.equivFun_symm_apply]
    simp [hbdef]
  rw [this, LinearEquiv.apply_symm_apply]

/-- **The link of an interior simplex, without a triangle, is a disc.** -/
theorem nonempty_sqChart_link (hT : T.faces.Finite) (hσ : σ ∈ T.faces)
    (hc : bar σ ∈ interior T.space) (h₀ : t₀ ∈ (linkCx T σ).faces) (h3 : t₀.card = 3) :
    Nonempty (SqChart (eraseCx (linkCx T σ) t₀ (maximal_triangle h3)).space) := by
  classical
  obtain ⟨P, Λ, hPi, him, hΛ⟩ := exists_frame hσ h₀ h3
  set L := eraseCx (linkCx T σ) t₀ (maximal_triangle h3) with hL
  set c := bar σ with hcdef
  have hσn := T.nonempty_of_mem_faces hσ
  have hPt : ∀ i, P i ∈ t₀ := fun i => him ▸ Finset.mem_image_of_mem P (Finset.mem_univ i)
  have hsumt : ∀ f : Sp 3 → ℝ, ∑ u ∈ t₀, f u = ∑ i, f (P i) := fun f => by
    rw [him, Finset.sum_image fun i _ j _ h => hPi h]
  -- a point from its coordinates
  have hpt : ∀ x : Sp 3, x - c = ∑ i, (Λ (x - c)) i • (P i - c) := fun x =>
    Λ.injective (by rw [hΛ])
  have hbary : ∀ x : Sp 3, ∑ i, (Λ (x - c)) i = 1 → ∑ i, (Λ (x - c)) i • P i = x := fun x h => by
    have h1 := hpt x
    simp only [smul_sub, Finset.sum_sub_distrib] at h1
    rw [← Finset.sum_smul, h, one_smul] at h1
    exact (sub_left_injective h1).symm
  -- the weights
  have hwt : ∀ x : Sp 3, (∀ i, 0 ≤ (Λ (x - c)) i) → ∑ i, (Λ (x - c)) i = 1 → ∀ t : Finset (Sp 3),
      t ⊆ t₀ → (∀ i, P i ∉ t → (Λ (x - c)) i = 0) →
      IsWeight t (fun u => ∑ i, if P i = u then (Λ (x - c)) i else 0) x := by
    intro x h0 h1 t htt hz
    have k1 : ∀ i, (if P i ∈ t then (Λ (x - c)) i else 0) = (Λ (x - c)) i := fun i => by
      split_ifs with h
      · rfl
      · exact (hz i h).symm
    refine ⟨fun u => Finset.sum_nonneg fun i _ => ?_, fun u hu => ?_, ?_, ?_⟩
    · split_ifs; exacts [h0 i, le_rfl]
    · refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · exact hz i (h ▸ hu)
      · rfl
    · rw [Finset.sum_comm, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq, k1]
    · simp only [Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      conv_rhs => rw [← hbary x h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · rw [hz i h, zero_smul]
  have hval : ∀ (x : Sp 3) j, (∑ i, if P i = P j then (Λ (x - c)) i else 0) = (Λ (x - c)) j :=
    fun x j => by
      rw [Finset.sum_eq_single j (fun i _ hij => if_neg fun e => hij (hPi e)) (by simp), if_pos rfl]
  -- the points of the triangle
  have htri : ∀ x ∈ convexHull ℝ (t₀ : Set (Sp 3)), (∀ i, 0 ≤ (Λ (x - c)) i) ∧
      ∑ i, (Λ (x - c)) i = 1 := by
    intro x hx
    obtain ⟨w, hw⟩ := exists_isWeight hx
    have h1 : ∑ i, w (P i) = 1 := by rw [← hsumt]; exact hw.sum
    have h2 : ∑ i, w (P i) • (P i - c) = x - c := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, h1, one_smul, ← hw.bary, him,
        Finset.sum_image fun i _ j _ h => hPi h]
    rw [← h2, hΛ]
    exact ⟨fun i => hw.nonneg _, h1⟩
  have hLlink : L.space ⊆ link T σ := fun x hx => by
    obtain ⟨t, ht, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
    rw [← linkCx_space]
    exact SimplicialComplex.mem_space_iff.2 ⟨t, ht.1, hx⟩
  have hne0 : ∀ x ∈ link T σ, Λ (x - c) ≠ 0 := by
    intro x hx h
    have h1 : x = c := sub_eq_zero.1 (Λ.map_eq_zero_iff.1 h)
    have h2 := beta_join hσ hx le_rfl zero_le_one
    rw [sub_zero, one_smul, zero_smul, add_zero, ← hcdef, ← h1, beta_link hx] at h2
    exact zero_ne_one h2
  have hmn : ∀ x ∈ L.space, mn (Λ (x - c)) ≤ 0 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hpos : ∀ i, 0 < (Λ (x - c)) i := fun i => hcon.trans_le (mn_le _ i)
    set S := ∑ i, (Λ (x - c)) i with hS
    have hS0 : 0 < S := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
    set y := c + S⁻¹ • (x - c) with hy
    have hyc : y - c = S⁻¹ • (x - c) := by rw [hy, add_sub_cancel_left]
    have hΛy : ∀ i, (Λ (y - c)) i = S⁻¹ * (Λ (x - c)) i := fun i => by
      rw [hyc, map_smul]; rfl
    have h1 : ∑ i, (Λ (y - c)) i = 1 := by
      simp only [hΛy]
      rw [← Finset.mul_sum, ← hS, inv_mul_cancel₀ hS0.ne']
    have hw := hwt y (fun i => by rw [hΛy]; exact mul_nonneg (inv_nonneg.2 hS0.le) (hpos i).le) h1
      t₀ subset_rfl fun i h => absurd (hPt i) h
    have hyl : y ∈ link T σ := by
      rw [← linkCx_space]
      exact SimplicialComplex.mem_space_iff.2 ⟨t₀, h₀, hw.mem⟩
    have hxy := link_ray hσ (hLlink hx) hyl (inv_nonneg.2 hS0.le) hyc
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    refine ht.2 (maximal_triangle h3 t ht.1 fun u hu => ?_)
    rw [him] at hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    by_contra hn
    have h4 := coord_eq_zero ht.1.1 (hxy ▸ hxt) hn
    rw [coord_eq h₀.1 hw] at h4
    dsimp only at h4
    rw [hval, hΛy] at h4
    exact (mul_pos (inv_pos.2 hS0) (hpos i)).ne' h4
  have hLfin : L.faces.Finite := eraseCx_finite (linkCx_finite hT)
  have hcpt : IsCompact L.space := by
    have e : L.space = ⋃ s ∈ L.faces, convexHull ℝ (s : Set (Sp 3)) := by
      ext x; rw [SimplicialComplex.mem_space_iff]; simp
    rw [e]
    exact hLfin.isCompact_biUnion fun s _ => (Finset.finite_toSet s).isCompact_convexHull ℝ
  have hΛc : Continuous Λ := Λ.toLinearMap.continuous_of_finiteDimensional
  refine nonempty_sqChart_of hcpt (φ := fun x => proj (Λ (x - c))) ?_ ?_ ?_
  · have h1 : Continuous fun x : Sp 3 => Λ (x - c) := hΛc.comp (continuous_id.sub continuous_const)
    have h2 : ContinuousOn (fun x => ‖df (Λ (x - c))‖ - mn (Λ (x - c))) L.space :=
      ((continuous_df.comp h1).norm.sub (continuous_mn.comp h1)).continuousOn
    have h3 : ContinuousOn (fun x => df (Λ (x - c))) L.space :=
      (continuous_df.comp h1).continuousOn
    exact (h2.inv₀ fun x hx => (proj_pos (hmn x hx) (hne0 x (hLlink hx))).ne').smul h3
  · intro x hx y hy e
    obtain ⟨r, hr, e⟩ := proj_inj (hmn x hx) (hne0 x (hLlink hx)) (hmn y hy)
      (hne0 y (hLlink hy)) e
    rw [← map_smul] at e
    exact link_ray hσ (hLlink hx) (hLlink hy) hr (Λ.injective e)
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact proj_mem (hmn x hx) (hne0 x (hLlink hx))
    · obtain ⟨u, hu, hu0, huz⟩ := exists_proj hz
      set d := Λ.symm u with hd
      have hd0 : d ≠ 0 := fun h => hu0 (by rw [← Λ.apply_symm_apply u, ← hd, h, map_zero])
      -- near the barycentre, the points are in the star
      have hnear : ∀ᶠ x in 𝓝 c, x ∈ star T σ := by
        have h1 : T.space ∈ 𝓝 c := mem_interior_iff_mem_nhds.1 hc
        have hcT : c ∈ T.space := interior_subset hc
        have h2 : ∀ v ∈ σ, ∀ᶠ x in 𝓝 c, 0 < coord T x v := fun v hv => by
          have h3 := coord_pos_mem_nhds hT hcT (v := v) (by
            rw [hcdef, coord_bar hσ hv]
            exact inv_pos.2 (by exact_mod_cast hσn.card_pos))
          rwa [nhdsWithin_eq_nhds.2 h1] at h3
        filter_upwards [h1, (Filter.eventually_all_finset σ).2 h2] with x hx h3
        obtain ⟨s, hs, hw, hpos⟩ := exists_carrier hx
        exact ⟨s, hs, fun v hv => (hpos v).1 (h3 v hv), hw.mem⟩
      have hlim : Tendsto (fun ε : ℝ => c + ε • d) (𝓝[>] 0) (𝓝 c) := by
        have h1 : Continuous fun ε : ℝ => c + ε • d := by fun_prop
        have h2 := h1.tendsto 0
        rw [zero_smul, add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      obtain ⟨ε, hε, hε0⟩ := ((hlim.eventually hnear).and self_mem_nhdsWithin).exists
      have hε0 : 0 < ε := hε0
      have hlne : (link T σ).Nonempty := by
        obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces h₀.1
        rw [← linkCx_space]
        exact ⟨v, SimplicialComplex.mem_space_iff.2 ⟨t₀, h₀, subset_convexHull ℝ _ hv⟩⟩
      obtain ⟨r, ⟨r0, r1⟩, k, hk, e⟩ := (mem_star_iff hσ hlne).1 hε
      have e1 : ε • d = r • (k - c) := by
        have : ε • d = (c + ε • d) - c := by module
        rw [this, e, ← hcdef]; module
      have hr0 : 0 < r := by
        refine r0.lt_of_ne' fun h => ?_
        rw [h, zero_smul] at e1
        exact (smul_ne_zero hε0.ne' hd0) e1
      have e2 : Λ (k - c) = (r⁻¹ * ε) • u := by
        have : k - c = (r⁻¹ * ε) • d := by
          rw [mul_smul, e1, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
        rw [this, map_smul, hd, Λ.apply_symm_apply]
      have hre : 0 < r⁻¹ * ε := mul_pos (inv_pos.2 hr0) hε0
      refine ⟨k, ?_, by dsimp only; rw [e2]; exact huz _ hre⟩
      have hk' := hk
      rw [← linkCx_space] at hk'
      obtain ⟨t, ht, hkt⟩ := SimplicialComplex.mem_space_iff.1 hk'
      by_cases htt : t = t₀
      · subst htt
        obtain ⟨h4, h5⟩ := htri k hkt
        have h6 : mn (Λ (k - c)) ≤ 0 := by
          rw [e2, mn_smul hre.le]; exact mul_nonpos_of_nonneg_of_nonpos hre.le hu
        obtain ⟨j, hj⟩ : ∃ j, (Λ (k - c)) j = 0 := by
          rcases mn_cases (Λ (k - c)) with h | h | h
          exacts [⟨0, le_antisymm (h ▸ h6) (h4 0)⟩, ⟨1, le_antisymm (h ▸ h6) (h4 1)⟩,
            ⟨2, le_antisymm (h ▸ h6) (h4 2)⟩]
        have hw := hwt k h4 h5 (t.erase (P j)) (Finset.erase_subset _ _) fun i hi => by
          have : P i = P j := by
            by_contra hn
            exact hi (Finset.mem_erase.2 ⟨hn, hPt i⟩)
          rw [hPi this]; exact hj
        have hcard : (t.erase (P j)).card = 2 := by rw [Finset.card_erase_of_mem (hPt j), h3]
        refine SimplicialComplex.mem_space_iff.2 ⟨t.erase (P j), ⟨(linkCx T σ).down_closed h₀
          (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega)), fun h => ?_⟩, hw.mem⟩
        rw [h] at hcard; omega
      · exact SimplicialComplex.mem_space_iff.2 ⟨t, ⟨ht, htt⟩, hkt⟩

end DetCofPos.Alexander
