import DetCofPos.Alexander.Event

/-!
# The final spheres of a displacement

Step 2 of the proof of Proposition 3.2 of [Alex], for a stage that is a displacement.

* `ext G lo hi`: the homeomorphism `G` of `C × [lo, hi]`, extended by the identity below `lo` and by
  the vertical extension of its values at the height `hi` above `hi`.
* `ext_isDist`: its distortion.
* `tube_fill`: a sphere that contains the image of the lateral part of a cylinder, with two
  horizontal discs, is the image of the boundary of this cylinder, and it is filled.

The note says that `B(S')` is the image of a cylinder by a homeomorphism that preserves the height.
Invariance of domain is not used for this. The connectedness of the boundary of the square `C`
shows that the image of the interior of `D(γ)` does not meet this boundary.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T R : SimplicialComplex ℝ (Sp 3)} {N R₀ : ℝ}

theorem sp3_ext {x y : Sp 3} (h : hor x = hor y) (h' : x 2 = y 2) : x = y := by
  rw [← emb_hor x, ← emb_hor y, h, h']

theorem wall_eq (Γ : Set (Sp 2)) (α β : ℝ) : wall Γ α β = emb '' cyl Γ α β :=
  Band.cyl_eq ⟨Γ, α, β⟩

theorem isCompact_wall {Γ : Set (Sp 2)} (h : IsCompact Γ) (α β : ℝ) : IsCompact (wall Γ α β) := by
  have e : wall Γ α β = (fun p : Sp 2 × ℝ => emb (pt p.1 p.2)) '' Γ ×ˢ Icc α β := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hor x, x 2), ⟨h1, h2⟩, emb_hor x⟩
    · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨by rw [hor_emb]; exact h1, h2⟩
  rw [e]; exact (h.prod isCompact_Icc).image continuous_embpt

theorem convex_wall {Γ : Set (Sp 2)} (h : Convex ℝ Γ) (α β : ℝ) : Convex ℝ (wall Γ α β) := by
  rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ a b ha hb hab
  exact ⟨by rw [map_add, map_smul, map_smul]; exact h h1 h3 ha hb hab,
    convex_Icc α β h2 h4 ha hb hab⟩

theorem IsDist.contOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ} {f : E → F} {A : Set E} {B : Set F}
    (hf : IsDist K f A B) : ContinuousOn f A := by
  obtain ⟨ι, _, Q, -, hu, hp⟩ := hf.pieces
  rw [← hu]
  exact (locallyFinite_of_finite Q).continuousOn_iUnion (fun i => (hp i).compact.isClosed)
    fun i => (hp i).continuousOn

/-- The projection on the plane of height `h`. -/
def lev (h : ℝ) (x : Sp 3) : Sp 3 := emb (pt (hor x) h)

theorem hor_lev (h : ℝ) (x : Sp 3) : hor (lev h x) = hor x := hor_emb _

theorem lev_combo (h : ℝ) (x y : Sp 3) {a b : ℝ} (hab : a + b = 1) :
    lev h (a • x + b • y) = a • lev h x + b • lev h y := by
  refine sp3_ext ?_ ?_
  · rw [hor_lev, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hor_lev, hor_lev]
  · change h = a * h + b * h
    rw [← add_mul, hab, one_mul]

theorem continuous_lev (h : ℝ) : Continuous (lev h) :=
  continuous_embpt.comp (hor.continuous.prodMk continuous_const)

theorem norm_lev (h : ℝ) (x y : Sp 3) : ‖lev h x - lev h y‖ ≤ ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  have k := fun i => norm_le_pi_norm (x - y) i
  intro i
  fin_cases i
  · exact k 0
  · exact k 1
  · change |h - h| ≤ _; rw [sub_self, abs_zero]; exact norm_nonneg _

open Classical in
/-- The vertical extension of `G`. -/
noncomputable def ext (G : Sp 3 → Sp 3) (lo hi : ℝ) (x : Sp 3) : Sp 3 :=
  if x 2 ≤ lo then x else if x 2 ≤ hi then G x else emb (pt (hor (G (lev hi x))) (x 2))

section

variable {G : Sp 3 → Sp 3} {C : Set (Sp 2)} {lo hi α β K : ℝ}
  (hG : IsDist K G (wall C lo hi) (wall C lo hi)) (hh : ∀ x ∈ wall C lo hi, G x 2 = x 2)
  (hid : ∀ x ∈ wall C lo hi, x 2 = lo → G x = x) (hα : α < lo) (hlh : lo < hi) (hβ : hi < β)

theorem ext_low {x : Sp 3} (h : x 2 ≤ lo) : ext G lo hi x = x := if_pos h

include hid in
theorem ext_mid {x : Sp 3} (hx : x ∈ wall C lo hi) : ext G lo hi x = G x := by
  unfold ext
  by_cases h : x 2 ≤ lo
  · rw [if_pos h, hid x hx (le_antisymm h hx.2.1)]
  · rw [if_neg h, if_pos hx.2.2]

include hlh in
theorem lev_mem {x : Sp 3} (hx : hor x ∈ C) : lev hi x ∈ wall C lo hi :=
  ⟨by rw [hor_lev]; exact hx, hlh.le, le_rfl⟩

include hh hlh in
theorem ext_top {x : Sp 3} (hx : hor x ∈ C) (h : hi ≤ x 2) :
    ext G lo hi x = emb (pt (hor (G (lev hi x))) (x 2)) := by
  unfold ext
  rw [if_neg (by linarith)]
  by_cases k : x 2 ≤ hi
  · have e : x 2 = hi := le_antisymm k h
    have e1 : lev hi x = x := sp3_ext (hor_lev _ _) e.symm
    rw [if_pos k, e1]
    refine sp3_ext (by rw [hor_emb]; rfl) ?_
    exact hh x ⟨hx, by linarith, k⟩
  · rw [if_neg k]

include hG hh hid hlh

theorem ext_height {x : Sp 3} (hx : hor x ∈ C) :
    ext G lo hi x 2 = x 2 ∧ hor (ext G lo hi x) ∈ C := by
  rcases le_total (x 2) lo with h | h
  · rw [ext_low h]; exact ⟨rfl, hx⟩
  rcases le_total (x 2) hi with h' | h'
  · have hw : x ∈ wall C lo hi := ⟨hx, h, h'⟩
    rw [ext_mid hid hw]
    exact ⟨hh x hw, (hG.mapsTo hw).1⟩
  · rw [ext_top hh hlh hx h']
    exact ⟨rfl, by rw [hor_emb]; exact (hG.mapsTo (lev_mem hlh hx)).1⟩

theorem ext_inj {x y : Sp 3} (hx : hor x ∈ C) (hy : hor y ∈ C)
    (e : ext G lo hi x = ext G lo hi y) : x = y := by
  have e2 : x 2 = y 2 := by
    rw [← (ext_height hG hh hid hlh hx).1, e, (ext_height hG hh hid hlh hy).1]
  rcases le_total (x 2) lo with h | h
  · rwa [ext_low h, ext_low (e2 ▸ h)] at e
  rcases le_total (x 2) hi with h' | h'
  · have hw : x ∈ wall C lo hi := ⟨hx, h, h'⟩
    have hw' : y ∈ wall C lo hi := ⟨hy, e2 ▸ h, e2 ▸ h'⟩
    rw [ext_mid hid hw, ext_mid hid hw'] at e
    exact hG.inj hw hw' e
  · rw [ext_top hh hlh hx h', ext_top hh hlh hy (e2 ▸ h')] at e
    have e3 := congrArg hor e
    rw [hor_emb, hor_emb] at e3
    have a := lev_mem (lo := lo) hlh hx
    have b := lev_mem (lo := lo) hlh hy
    have e4 := hG.inj a b (sp3_ext e3 ((hh _ a).trans (hh _ b).symm))
    have e5 := congrArg hor e4
    rw [hor_lev, hor_lev] at e5
    exact sp3_ext e5 e2

theorem ext_surj {y : Sp 3} (hy : hor y ∈ C) : ∃ x, hor x ∈ C ∧ x 2 = y 2 ∧
    ext G lo hi x = y := by
  rcases le_total (y 2) lo with h | h
  · exact ⟨y, hy, rfl, ext_low h⟩
  rcases le_total (y 2) hi with h' | h'
  · obtain ⟨x, hx, e⟩ := hG.image.symm.subset (⟨hy, h, h'⟩ : y ∈ wall C lo hi)
    exact ⟨x, hx.1, by rw [← e, hh x hx], by rw [ext_mid hid hx, e]⟩
  · obtain ⟨x, hx, e⟩ := hG.image.symm.subset (lev_mem (lo := lo) hlh hy)
    have hx2 : x 2 = hi := by rw [← hh x hx, e]; rfl
    refine ⟨emb (pt (hor x) (y 2)), by rw [hor_emb]; exact hx.1, rfl, ?_⟩
    rw [ext_top hh hlh (x := emb (pt (hor x) (y 2))) (by rw [hor_emb]; exact hx.1) h']
    have e1 : lev hi (emb (pt (hor x) (y 2))) = x :=
      sp3_ext (by rw [hor_lev, hor_emb]; rfl) hx2.symm
    rw [e1, e]
    exact sp3_ext (by rw [hor_emb]; exact hor_lev _ _) rfl

include hα hβ in
/-- The distortion of the extension, on a cylinder. -/
theorem ext_isDist {n : ℝ} {P : Set (Sp 2)} (hPC : P ⊆ C) (hn : 1 ≤ n) (hP : IsCells n P) :
    IsDist (n * (2 * K + 1)) (ext G lo hi) (wall P α β) (ext G lo hi '' wall P α β) := by
  have hK := hG.one_le
  have hKn : K ≤ n * (2 * K + 1) := by nlinarith
  obtain ⟨ι, _, A, hA, hAP, hAc⟩ := hP
  obtain ⟨κ, _, Q, hQ, hQC, hQp⟩ := hG.pieces
  have sA : ∀ j, A j ⊆ P := fun j => hAP ▸ subset_iUnion A j
  have sQ : ∀ i, Q i ⊆ wall C lo hi := fun i => hQC ▸ subset_iUnion Q i
  have cK : ∀ {x : ℝ}, 0 ≤ x → x ≤ K * x := fun h => le_mul_of_one_le_left h hK
  refine ⟨by nlinarith, fun x hx y hy e => ext_inj hG hh hid hlh (hPC hx.1) (hPC hy.1) e, rfl,
    ι ⊕ (ι × κ) ⊕ (ι × κ), inferInstance, Sum.elim (fun j => wall (A j) α lo) (Sum.elim
      (fun p => {x ∈ Q p.2 | hor x ∈ A p.1})
      fun p => {x ∈ wall (A p.1) hi β | lev hi x ∈ Q p.2}), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
    push_cast
    have h1 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
    nlinarith [mul_le_mul hA hQ h2 (by linarith)]
  · rw [iUnion_sum, iUnion_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ext x
    constructor
    · rintro (h | h | h)
      · obtain ⟨j, h1, h2, h3⟩ := mem_iUnion.1 h
        exact ⟨sA j h1, h2, by linarith⟩
      · obtain ⟨p, h1, h2⟩ := mem_iUnion.1 h
        obtain ⟨-, h3, h4⟩ := sQ _ h1
        exact ⟨sA _ h2, by linarith, by linarith⟩
      · obtain ⟨p, ⟨h1, h2, h3⟩, -⟩ := mem_iUnion.1 h
        exact ⟨sA _ h1, by linarith, h3⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hAP.symm ▸ h1 : hor x ∈ ⋃ i, A i)
      rcases le_total (x 2) lo with h | h
      · exact Or.inl (mem_iUnion.2 ⟨j, hj, h2, h⟩)
      rcases le_total (x 2) hi with h' | h'
      · obtain ⟨i, hi'⟩ := mem_iUnion.1 (hQC.symm ▸ ⟨hPC h1, h, h'⟩ : x ∈ ⋃ i, Q i)
        exact Or.inr (Or.inl (mem_iUnion.2 ⟨(j, i), hi', hj⟩))
      · obtain ⟨i, hi'⟩ := mem_iUnion.1 (hQC.symm ▸ lev_mem hlh (hPC h1) : lev hi x ∈ ⋃ i, Q i)
        exact Or.inr (Or.inr (mem_iUnion.2 ⟨(j, i), ⟨hj, h', h3⟩, hi'⟩))
  · rintro (j | ⟨j, i⟩ | ⟨j, i⟩)
    · have p : IsPiece (n * (2 * K + 1)) id (wall (A j) α lo) :=
        ⟨isCompact_wall (hAc j).1 _ _, convex_wall (hAc j).2 _ _, fun _ _ _ _ _ _ _ _ _ => rfl,
          fun x _ y _ => le_mul_of_one_le_left (norm_nonneg _) (by linarith),
          fun x _ y _ => le_mul_of_one_le_left (norm_nonneg _) (by linarith)⟩
      exact p.congr fun x hx => (ext_low hx.2.2).symm
    · have hsub : {x ∈ Q i | hor x ∈ A j} ⊆ Q i := fun x hx => hx.1
      have hconv : Convex ℝ {x ∈ Q i | hor x ∈ A j} :=
        (hQp i).convex.inter ((hAc j).2.linear_preimage (hor : Sp 3 →ₗ[ℝ] Sp 2))
      have p : IsPiece K G {x ∈ Q i | hor x ∈ A j} :=
        ⟨(hQp i).compact.inter_right ((hAc j).1.isClosed.preimage hor.continuous), hconv,
          fun x hx y hy => (hQp i).aff x (hsub hx) y (hsub hy),
          fun x hx y hy => (hQp i).le x (hsub hx) y (hsub hy),
          fun x hx y hy => (hQp i).ge x (hsub hx) y (hsub hy)⟩
      exact (p.congr fun x hx => (ext_mid hid (sQ i hx.1)).symm).mono hKn
    · have inC : ∀ {x : Sp 3}, hor x ∈ A j → hor x ∈ C := fun h => hPC (sA j h)
      have p : IsPiece K (fun x => emb (pt (hor (G (lev hi x))) (x 2)))
          {x ∈ wall (A j) hi β | lev hi x ∈ Q i} := by
        refine ⟨(isCompact_wall (hAc j).1 _ _).inter_right
          ((hQp i).compact.isClosed.preimage (continuous_lev hi)), ?_, ?_, ?_, ?_⟩
        · rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ a b ha hb hab
          refine ⟨convex_wall (hAc j).2 _ _ h1 h3 ha hb hab, ?_⟩
          change lev hi (a • x + b • y) ∈ Q i
          rw [lev_combo hi x y hab]
          exact (hQp i).convex h2 h4 ha hb hab
        · rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ a b ha hb hab
          beta_reduce
          rw [lev_combo hi x y hab, (hQp i).aff _ h2 _ h4 a b ha hb hab]
          refine sp3_ext ?_ rfl
          simp only [map_add, map_smul, hor_emb, pt_fst]
        · rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩
          have k1 := ((hQp i).le _ h2 _ h4).trans
            (mul_le_mul_of_nonneg_left (norm_lev hi x y) (by linarith))
          have k2 := fun m => norm_le_pi_norm (G (lev hi x) - G (lev hi y)) m
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro m
          fin_cases m
          · exact (k2 0).trans k1
          · exact (k2 1).trans k1
          · exact (norm_le_pi_norm (x - y) 2).trans (cK (norm_nonneg _))
        · rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩
          set u := emb (pt (hor (G (lev hi x))) (x 2)) - emb (pt (hor (G (lev hi y))) (y 2)) with hu
          have k0 : ‖G (lev hi x) - G (lev hi y)‖ ≤ ‖u‖ := by
            rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            have k := fun m => norm_le_pi_norm u m
            intro m
            fin_cases m
            · exact k 0
            · exact k 1
            · change ‖G (lev hi x) 2 - G (lev hi y) 2‖ ≤ _
              rw [hh _ (lev_mem hlh (inC h1.1)), hh _ (lev_mem hlh (inC h3.1))]
              change ‖hi - hi‖ ≤ _
              rw [sub_self, norm_zero]; exact norm_nonneg _
          have k1 := ((hQp i).ge _ h2 _ h4).trans (mul_le_mul_of_nonneg_left k0 (by linarith))
          have k2 := fun m => norm_le_pi_norm (lev hi x - lev hi y) m
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro m
          fin_cases m
          · exact (k2 0).trans k1
          · exact (k2 1).trans k1
          · exact (norm_le_pi_norm u 2).trans (cK (norm_nonneg _))
      exact (p.congr fun x hx => (ext_top hh hlh (inC hx.1.1) hx.1.2.1).symm).mono hKn

end

/-- **Step 2 for a displacement.** The sphere `R` contains the horizontal discs `P × {α}` and
`P' × {β}`, and the image of the lateral part of `P × [α, β]`. -/
theorem tube_fill (g : Good T N R₀) (σ : IsSphCx T R) (hRi : R.space ⊆ interior T.space)
    {c : Sp 2} {r : ℝ} (hr : 0 < r) {G : Sp 3 → Sp 3} {lo hi α β : ℝ}
    (hG : IsDist (Real.exp (N ^ 2)) G (wall (closedBall c r) lo hi) (wall (closedBall c r) lo hi))
    (hh : ∀ x ∈ wall (closedBall c r) lo hi, G x 2 = x 2)
    (hid : ∀ x ∈ wall (closedBall c r) lo hi, x 2 = lo → G x = x) (hα : α < lo) (hlh : lo < hi)
    (hβ : hi < β) {P P' : Set (Sp 2)} (hP : IsPlaneDisc P) (hP' : IsPlaneDisc P')
    (hPC : frontier P ⊆ interior (closedBall c r))
    (hgP : ∀ p ∈ frontier P, hor (G (emb (pt p hi))) ∈ frontier P') (h0 : HasDisc T P α)
    (hlow : 1 ≤ 2 * R₀ * (β - α)) (hbot : flat P α ⊆ R.space) (htop : flat P' β ⊆ R.space)
    (hwall : ext G lo hi '' wall (frontier P) α β ⊆ R.space)
    (hwC : ∀ x ∈ ext G lo hi '' wall (frontier P) α β, hor x ∈ interior (closedBall c r)) :
    Filled (Dbl ℝ) (bdConst N) (Real.exp (600 * N ^ 2)) (inside R.space) R.space := by
  set C := closedBall c r with hC
  set M := ext G lo hi with hM
  have hN1 := g.one_le
  have hαβ : α < β := by linarith
  have cC : IsCompact C := isCompact_closedBall c r
  have vC : Convex ℝ C := convex_closedBall c r
  -- `P` is in the interior of the square
  have hPC1 : P ⊆ C := sub_of_frontier cC (isPreconnected_compl_of_convex_of_lt one_lt_two cC vC)
    hP.isCompact (hPC.trans interior_subset)
  have hPC2 : P ⊆ interior C := fun p hp => by
    by_cases k : p ∈ interior P
    · exact interior_mono hPC1 k
    · exact hPC ⟨subset_closure hp, k⟩
  have cM : ContinuousOn M (wall C α β) :=
    (ext_isDist hG hh hid hα hlh hβ subset_rfl le_rfl ⟨Unit, inferInstance, fun _ => C, by simp,
      iUnion_const _, fun _ => ⟨cC, vC⟩⟩).contOn
  have wm : ∀ {A : Set (Sp 2)}, A ⊆ C → wall A α β ⊆ wall C α β := fun h x hx => ⟨h hx.1, hx.2⟩
  have inj : ∀ {x y : Sp 3}, hor x ∈ C → hor y ∈ C → M x = M y → x = y := fun hx hy e =>
    ext_inj hG hh hid hlh hx hy e
  have ht : ∀ {x : Sp 3}, hor x ∈ C → M x 2 = x 2 ∧ hor (M x) ∈ C := fun hx =>
    ext_height hG hh hid hlh hx
  have cI : ∀ {A : Set (Sp 3)}, A ⊆ wall C α β → IsClosed A → IsCompact (M '' A) := fun h h' =>
    ((isCompact_wall cC α β).of_isClosed_subset h' h).image_of_continuousOn (cM.mono h)
  have h2 : Continuous fun x : Sp 3 => x 2 := continuous_apply 2
  -- the boundary of the square does not meet the image of `P`
  have avoid : ∀ x ∈ wall P α β, hor (M x) ∈ interior C := by
    have hc1 := cI (wm hPC1) (isCompact_wall hP.isCompact α β).isClosed
    have hc2 := cI (wm (sdiff_subset (s := C) (t := interior P)))
      (isCompact_wall (cC.inter_right isOpen_interior.isClosed_compl) α β).isClosed
    have hfr : frontier C = sphere c r := frontier_closedBall c hr.ne'
    have conn : IsPreconnected {x : Sp 3 | hor x ∈ frontier C ∧ x 2 ∈ Icc α β} :=
      isPreconnected_product (hfr ▸ isPreconnected_sphere (by simp) c r) isPreconnected_Icc
    have key := subset_or_of_closed conn hc2.isClosed hc1.isClosed (fun y hy => by
      obtain ⟨x, h3, h4, e⟩ := ext_surj hG hh hid hlh (cC.isClosed.frontier_subset hy.1)
      have h5 : α ≤ x 2 ∧ x 2 ≤ β := h4 ▸ hy.2
      by_cases k : hor x ∈ interior P
      · exact Or.inr ⟨x, ⟨interior_subset k, h5⟩, e⟩
      · exact Or.inl ⟨x, ⟨⟨h3, k⟩, h5⟩, e⟩) (by
      rintro y hy ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
      obtain rfl := inj (hPC1 hx'.1) hx.1.1 e
      exact hy.1.2 (hwC _ ⟨x', ⟨⟨subset_closure hx'.1, hx.1.2⟩, hx.2⟩, rfl⟩))
    have key := key.resolve_right fun k => by
      obtain ⟨p, hp⟩ : (frontier C).Nonempty := hfr ▸ NormedSpace.sphere_nonempty.2 hr.le
      obtain ⟨x, hx, e⟩ := k (show emb (pt p α) ∈ _ from
        ⟨by rw [hor_emb]; exact hp, le_rfl, hαβ.le⟩)
      have e1 : M (emb (pt p α)) = emb (pt p α) := ext_low hα.le
      have e2 := inj (hPC1 hx.1) (by rw [hor_emb]; exact cC.isClosed.frontier_subset hp)
        (e.trans e1.symm)
      rw [e2, wall, mem_ofPred_eq, hor_emb] at hx
      exact hp.2 (hPC2 hx.1)
    intro x hx
    by_contra k
    obtain ⟨h3, h4⟩ := ht (hPC1 hx.1)
    obtain ⟨y, hy, e⟩ := key (show M x ∈ _ from ⟨⟨subset_closure h4, k⟩, by rw [h3]; exact hx.2⟩)
    obtain rfl := inj hy.1.1 (hPC1 hx.1) e
    exact k (hwC _ ⟨y, ⟨⟨subset_closure hx.1, hy.1.2⟩, hx.2⟩, rfl⟩)
  -- the image of the open cylinder is open
  set O : Set (Sp 3) := {x | hor x ∈ interior P ∧ α < x 2 ∧ x 2 < β} with hO
  have openO : IsOpen O := (isOpen_interior.preimage hor.continuous).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))
  have Ow : O ⊆ wall P α β := fun x hx => ⟨interior_subset hx.1, hx.2.1.le, hx.2.2.le⟩
  have openM : IsOpen (M '' O) := by
    have e : M '' O = {x | hor x ∈ interior C ∧ α < x 2 ∧ x 2 < β} \ M '' (wall C α β \ O) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨avoid x (Ow hx), ?_⟩, ?_⟩
        · rw [(ht (hPC1 (Ow hx).1)).1]; exact hx.2
        · rintro ⟨x', ⟨h3, h4⟩, e⟩
          exact h4 (inj h3.1 (hPC1 (Ow hx).1) e ▸ hx)
      · rintro ⟨⟨h3, h4⟩, h5⟩
        obtain ⟨x, h6, h7, rfl⟩ := ext_surj hG hh hid hlh (interior_subset h3)
        by_contra k
        exact h5 ⟨x, ⟨⟨h6, by rw [h7]; exact h4.1.le, by rw [h7]; exact h4.2.le⟩,
          fun k' => k ⟨x, k', rfl⟩⟩, rfl⟩
    rw [e]
    refine IsOpen.sdiff ((isOpen_interior.preimage hor.continuous).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))) ?_
    exact (cI sdiff_subset ((isCompact_wall cC α β).isClosed.sdiff openO)).isClosed
  have Mhi : ∀ p ∈ C, M (emb (pt p hi)) = G (emb (pt p hi)) := fun p hp =>
    ext_mid hid ⟨by rw [hor_emb]; exact hp, hlh.le, le_rfl⟩
  -- the image of `P` at the height `hi` is contained in `P'`
  have gP : ∀ p ∈ P, hor (M (emb (pt p hi))) ∈ P' := by
    set φ : Sp 2 → Sp 2 := fun p => hor (M (emb (pt p hi))) with hφ
    have hs : Continuous fun p : Sp 2 => emb (pt p hi) :=
      continuous_embpt.comp (continuous_id.prodMk continuous_const)
    have cφ : IsCompact (φ '' P) := hP.isCompact.image_of_continuousOn
      (hor.continuous.comp_continuousOn (cM.comp hs.continuousOn fun p hp =>
        ⟨by rw [hor_emb]; exact hPC1 hp, by change α ≤ hi; linarith, hβ.le⟩))
    have oφ : IsOpen (φ '' interior P) := by
      have e : φ '' interior P = (fun p => emb (pt p hi)) ⁻¹' (M '' O) := by
        ext q
        constructor
        · rintro ⟨p, hp, rfl⟩
          refine ⟨emb (pt p hi), ⟨by rw [hor_emb]; exact hp, by change α < hi; linarith, hβ⟩, ?_⟩
          refine sp3_ext (by rw [hor_emb]; rfl) ?_
          rw [(ht (by rw [hor_emb]; exact hPC1 (interior_subset hp))).1]; rfl
        · rintro ⟨x, hx, e⟩
          refine ⟨hor x, hx.1, ?_⟩
          have h3 := (ht (hPC1 (interior_subset hx.1))).1
          rw [e] at h3
          have h4 : emb (pt (hor x) hi) = x := sp3_ext (hor_emb _) h3
          change hor (M (emb (pt (hor x) hi))) = q
          rw [h4, e, hor_emb]; rfl
      rw [e]; exact openM.preimage hs
    have := hP'.sub_of_frontier cφ (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := cφ.isClosed.frontier_subset hq
      by_cases k : p ∈ interior P
      · exact absurd (interior_maximal (image_mono interior_subset) oφ ⟨p, k, rfl⟩) hq.2
      · refine hP'.frontier_sub ?_
        change hor (M (emb (pt p hi))) ∈ _
        rw [Mhi p (hPC1 hp)]
        exact hgP p ⟨subset_closure hp, k⟩)
    exact fun p hp => this ⟨p, hp, rfl⟩
  -- the boundary of the image
  set b : Band := ⟨P, α, β⟩ with hb
  have shellR : M '' b.shell ⊆ R.space := by
    rintro _ ⟨x, hx | ⟨h3, h4 | h4⟩, rfl⟩
    · exact hwall ⟨x, hx, rfl⟩
    · have h4 : x 2 = α := h4
      have e : M x = x := ext_low (by linarith)
      rw [e]; exact hbot ⟨h3, h4⟩
    · have h4 : x 2 = β := h4
      have h3 : hor x ∈ P := h3
      refine htop ⟨?_, by rw [(ht (hPC1 h3)).1, h4]⟩
      have e : M x = emb (pt (hor (G (lev hi x))) (x 2)) :=
        ext_top hh hlh (hPC1 h3) (by linarith)
      rw [e, hor_emb]
      have := gP _ h3
      rwa [Mhi _ (hPC1 h3)] at this
  have cZ := cI (wm hPC1) (isCompact_wall hP.isCompact α β).isClosed
  have frZ : frontier (M '' wall P α β) ⊆ M '' b.shell := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := cZ.isClosed.frontier_subset hy
    refine ⟨x, ?_, rfl⟩
    have hx' : x ∉ O := fun k => hy.2 (interior_maximal (image_mono Ow) openM ⟨x, k, rfl⟩)
    by_cases k : hor x ∈ interior P
    · refine Or.inr ⟨hx.1, ?_⟩
      change x 2 = α ∨ x 2 = β
      by_contra! k'
      exact hx' ⟨k, hx.2.1.lt_of_ne' k'.1, hx.2.2.lt_of_ne k'.2⟩
    · exact Or.inl ⟨⟨subset_closure hx.1, k⟩, hx.2⟩
  obtain ⟨K, hK, hKs, hV⟩ := σ.exists_region g.fin g.compl hRi
  obtain ⟨p₀, hp₀⟩ : (interior P).Nonempty := by
    obtain ⟨p, hp⟩ := hP.nonempty
    exact closure_nonempty_iff.1 ⟨p, hP.regular hp⟩
  obtain ⟨e1, e2⟩ := hV.eq_of_frontier cZ (frZ.trans shellR)
    ⟨_, interior_maximal (image_mono Ow) openM ⟨emb (pt p₀ hi),
      ⟨by rw [hor_emb]; exact hp₀, by change α < hi; linarith, hβ⟩, rfl⟩⟩
  have e3 : R.space = M '' b.shell := Subset.antisymm (e2 ▸ frZ) shellR
  -- the constants
  obtain ⟨U, cU, dU, hU, hcU⟩ := h0
  have cells : IsCells N P := by
    obtain ⟨ι, i, A, c1, c2, -⟩ := isCells_faces (g.fin.subset dU.sub) (fun _ => True) id
      ((Nat.cast_le.2 (ncard_le_ncard dU.sub g.fin)).trans g.card)
    have h3 : IsCells N U.space :=
      ⟨ι, i, fun i => convexHull ℝ ((id (A i) : Finset (Sp 3)) : Set (Sp 3)), c1,
        c2.trans space_eq.symm,
        fun i => ⟨(Finset.finite_toSet _).isCompact_convexHull ℝ, convex_convexHull ℝ _⟩⟩
    have h4 := h3.linear hor
    have e : hor '' U.space = P := by
      rw [hU]; ext p
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx.1
      · intro hp; exact ⟨emb (pt p α), ⟨by rw [hor_emb]; exact hp, rfl⟩, hor_emb _⟩
    rwa [e] at h4
  have b1 : N ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
  have b2 : (8 : ℝ) ≤ Real.exp 3 := exp_three
  have b3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have b4 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_gt_d9]
  have dist := (ext_isDist hG hh hid hα hlh hβ hPC1 hN1 cells).mono (R' := Real.exp (4 * N ^ 2)) (by
    have h3 : 1 ≤ Real.exp (N ^ 2) := Real.one_le_exp (by positivity)
    calc N * (2 * Real.exp (N ^ 2) + 1) ≤ Real.exp N * (Real.exp 2 * Real.exp (N ^ 2)) :=
          mul_le_mul b1 (by nlinarith) (by positivity) (by positivity)
      _ = Real.exp (N + (2 + N ^ 2)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith))
  obtain ⟨F', dF, hF, hS⟩ := σ.compl_disc g.fin dU fun s hs => mem_of_bar σ.sub (dU.sub hs) (by
    have := bar_mem_space hs
    rw [hU] at this; exact hbot this)
  have eS := space_of_iff hS
  have fixα : ∀ A : Set (Sp 2),
      M '' ((fun x => emb (pt x α)) '' A) = (fun x => emb (pt x α)) '' A := by
    intro A
    rw [image_image]
    exact image_congr fun x _ => ext_low hα.le
  have fill := cyl_fill_map g.fin dU dF hF hN1 g.card g.one_le' g.le_exp g.ctrl hP.frontier_sub hαβ
    (γ := α) ⟨le_rfl, hαβ.le⟩ ?_ ?_ (G := M) (A := K.space)
    (by rw [← wall_eq, e1]; exact dist) (by rw [fixα]; exact hU.trans (level_eq _ _))
    (by rw [fixα]; exact hcU.trans (level_eq _ _))
    (by rw [← eS, e3]; exact congrArg _ (b.shell_eq hP.isCompact.isClosed hαβ.le))
  · rwa [← eS, hKs] at fill
  · -- the height is bounded above
    obtain ⟨w, hw⟩ := hP.frontier_nonempty
    have hwC' : hor (emb (pt w α)) ∈ C := by rw [hor_emb]; exact hPC1 (hP.frontier_sub hw)
    have h3 := height_le_path g.fin g.card g.one_le' g.ctrl (α := α) (β := β)
      (x := fun t => M (emb (pt w t))) (fun t _ => (ht (x := emb (pt w t)) hwC').1) fun t ht' =>
        interior_subset (hRi (hwall ⟨emb (pt w t), ⟨by rw [hor_emb]; exact hw, ht'⟩, rfl⟩))
    calc β - α ≤ N * (2 * R₀) := h3
      _ ≤ Real.exp N * (2 * Real.exp N) := by
        have := g.one_le'
        have := g.le_exp
        gcongr
      _ = 2 * Real.exp (N + N) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        have : Real.exp (N + N) ≤ Real.exp (3 * N ^ 2) := Real.exp_le_exp.2 (by nlinarith)
        linarith
  · have hd : 0 < β - α := by linarith
    calc (2 : ℝ) ≤ 4 * (R₀ * (β - α)) := by linarith
      _ ≤ Real.exp 2 * (Real.exp N * (β - α)) := by
        have := g.one_le'
        have := g.le_exp
        gcongr
      _ = Real.exp (2 + N) * (β - α) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) hd.le

end DetCofPos.Alexander
