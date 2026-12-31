import DetCofPos.Alexander.Sides

/-!
# The final spheres of an event

Step 2 of the proof of Proposition 3.2 of [Alex], for a stage that contains an event.

* `Good`: the assumptions on the triangulation `T`, with the bounds `N` and `R₀`.
* `cup_cut`, `cups_cut`: a sphere that contains a vertical cylinder with a lid is cut along the
  other basis `D(γ) × {s}`. The cylinder is removed and this basis replaces it.
* `event_fill`: a final sphere of an event at the height `s` is filled.

The note distinguishes three cases, according to the number of arcs of `Q ∩ Γ`. This is not needed
here. Each curve `γ` of the final sphere is such that `Q` is inside or outside `D(γ)`. The sphere is
cut along `D(γ) × {s}` for the curves of the second kind. There is exactly one curve of the first
kind, and what remains is a cylinder. The hypothesis on the arcs is not used, and `Q` is not assumed
to be a disc: it is the closure of a bounded connected open set (`IsPlate`).
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T R : SimplicialComplex ℝ (Sp 3)} {N R₀ : ℝ}

/-- The assumptions on the triangulation. The complex has at most `N` simplices, and the constant
`R₀` controls it. -/
structure Good (T : SimplicialComplex ℝ (Sp 3)) (N R₀ : ℝ) : Prop where
  fin : T.faces.Finite
  compl : IsPreconnected T.spaceᶜ
  one_le : 1 ≤ N
  card : (T.faces.ncard : ℝ) ≤ N
  one_le' : 1 ≤ R₀
  le_exp : R₀ ≤ Real.exp N
  ctrl : ∀ s ∈ T.faces, Ctrl T R₀ s

/-- A connected set in the union of a finite family of disjoint closed sets is in one of them. -/
theorem conn_in_one {E ι : Type*} [TopologicalSpace E] {F : Finset ι} {f : ι → Set E}
    (hf : ∀ i ∈ F, IsClosed (f i)) (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (f i) (f j))
    {A : Set E} (hA : IsPreconnected A) (h : ∀ x ∈ A, ∃ i ∈ F, x ∈ f i) {x : E} (hx : x ∈ A) {i : ι}
    (hi : i ∈ F) (hxi : x ∈ f i) : A ⊆ f i := by
  classical
  have key : ∀ j ∈ F.erase i, Disjoint (f j) (f i) := fun j hj =>
    hd j (Finset.mem_of_mem_erase hj) i hi (Finset.ne_of_mem_erase hj)
  refine (subset_or_of_closed hA (hf i hi) (Y := ⋃ j ∈ F.erase i, f j)
    (isClosed_biUnion_finset fun j hj => hf j (Finset.mem_of_mem_erase hj)) (fun y hy => ?_)
    fun y _ h1 h2 => ?_).resolve_right fun h' => ?_
  · obtain ⟨j, hj, hyj⟩ := h y hy
    by_cases e : j = i
    · exact Or.inl (e ▸ hyj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨e, hj⟩, hyj⟩)
  · obtain ⟨j, hj, h3⟩ := mem_iUnion₂.1 h2
    exact disjoint_left.1 (key j hj) h3 h1
  · obtain ⟨j, hj, h3⟩ := mem_iUnion₂.1 (h' hx)
    exact disjoint_left.1 (key j hj) h3 hxi

theorem eq_not_of_ne' : ∀ {b b' : Bool}, b' ≠ b → b' = !b := by decide

/-- A compact set whose boundary is contained in a disc is contained in this disc. -/
theorem sub_of_frontier {P Q : Set (Sp 2)} (hP : IsCompact P) (ho : IsPreconnected Pᶜ)
    (hQ : IsCompact Q) (h : frontier Q ⊆ P) : Q ⊆ P := by
  have split : Pᶜ ⊆ interior Q ∪ Qᶜ := by
    intro y hy
    by_cases k : y ∈ Q
    · refine Or.inl ?_
      by_contra k'
      exact hy (h ⟨subset_closure k, k'⟩)
    · exact Or.inr k
  refine compl_subset_compl.1 (ho.subset_right_of_subset_union isOpen_interior
    hQ.isClosed.isOpen_compl (disjoint_left.2 fun y a b => b (interior_subset a)) split ?_)
  by_contra k
  refine noncompact_univ (Sp 2) ((hP.union hQ).of_isClosed_subset isClosed_univ
    fun w _ => ?_)
  by_contra hw
  exact k ⟨w, fun a => hw (Or.inl a), fun a => hw (Or.inr a)⟩

theorem IsPlaneDisc.sub_of_frontier {P Q : Set (Sp 2)} (hP : IsPlaneDisc P) (hQ : IsCompact Q)
    (h : frontier Q ⊆ P) : Q ⊆ P :=
  Alexander.sub_of_frontier hP.isCompact hP.outer hQ h

/-! ### Cutting off a cylinder with a lid -/

/-- The cylinder with its lid, without the curve at the height `s`. -/
def cupo (s : ℝ) (P : Set (Sp 2)) (t : ℝ) : Set (Sp 3) := {x ∈ cup s P t | x 2 ≠ s}

theorem isPreconnected_cup {s t : ℝ} {P : Set (Sp 2)} (hP : IsPlaneDisc P) :
    IsPreconnected (cup s P t) := by
  obtain ⟨w, hw⟩ := hP.frontier_nonempty
  refine IsPreconnected.union (emb (pt w t)) ⟨by rw [hor_emb]; exact hw, min_le_right _ _,
    le_max_right _ _⟩ ⟨by rw [hor_emb]; exact hP.frontier_sub hw, rfl⟩
    (isPreconnected_product hP.curve isPreconnected_Icc)
    (isPreconnected_product hP.isPreconnected isPreconnected_singleton)

theorem isPreconnected_cupo {s t : ℝ} (hst : t ≠ s) {P : Set (Sp 2)} (hP : IsPlaneDisc P) :
    IsPreconnected (cupo s P t) := by
  obtain ⟨w, hw⟩ := hP.frontier_nonempty
  obtain ⟨I, hI, htI, e⟩ : ∃ I : Set ℝ, IsPreconnected I ∧ t ∈ I ∧
      ∀ r, r ∈ I ↔ (min s t ≤ r ∧ r ≤ max s t) ∧ r ≠ s := by
    rcases lt_or_gt_of_ne hst with h | h
    · refine ⟨Ico t s, isPreconnected_Ico, ⟨le_rfl, h⟩, fun r => ?_⟩
      rw [min_eq_right h.le, max_eq_left h.le]
      exact ⟨fun k => ⟨⟨k.1, k.2.le⟩, k.2.ne⟩, fun k => ⟨k.1.1, k.1.2.lt_of_ne k.2⟩⟩
    · refine ⟨Ioc s t, isPreconnected_Ioc, ⟨h, le_rfl⟩, fun r => ?_⟩
      rw [min_eq_left h.le, max_eq_right h.le]
      exact ⟨fun k => ⟨⟨k.1.le, k.2⟩, k.1.ne'⟩, fun k => ⟨k.1.1.lt_of_ne' k.2, k.1.2⟩⟩
  have e2 : cupo s P t = {x | hor x ∈ frontier P ∧ x 2 ∈ I} ∪
      {x | hor x ∈ P ∧ x 2 ∈ ({t} : Set ℝ)} := by
    ext x
    constructor
    · rintro ⟨h | h, h'⟩
      · exact Or.inl ⟨h.1, (e _).2 ⟨h.2, h'⟩⟩
      · exact Or.inr h
    · rintro (h | h)
      · have := (e _).1 h.2; exact ⟨Or.inl ⟨h.1, this.1⟩, this.2⟩
      · exact ⟨Or.inr h, by rw [mem_singleton_iff.1 h.2]; exact hst⟩
  rw [e2]
  exact IsPreconnected.union (emb (pt w t)) ⟨by rw [hor_emb]; exact hw, htI⟩
    ⟨by rw [hor_emb]; exact hP.frontier_sub hw, rfl⟩ (isPreconnected_product hP.curve hI)
    (isPreconnected_product hP.isPreconnected isPreconnected_singleton)

/-- The constant of `cup_cut`. -/
noncomputable def cutConst (N : ℝ) : ℝ := thetaConst N * Real.exp (600 * N ^ 2)

theorem cutConst_eq (N : ℝ) : cutConst N = Real.exp (40000600 * N ^ 2) := by
  unfold cutConst thetaConst; rw [← Real.exp_add]; ring_nf

theorem le_cutConst (N : ℝ) : Real.exp (600 * N ^ 2) ≤ cutConst N := by
  rw [cutConst_eq]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg N])

theorem HasDisc.min {s t : ℝ} {P : Set (Sp 2)} (h : HasDisc T P s) (h' : HasDisc T P t) :
    HasDisc T P (min s t) ∧ HasDisc T P (max s t) := by
  rcases le_total s t with k | k
  · rw [min_eq_left k, max_eq_right k]; exact ⟨h, h'⟩
  · rw [min_eq_right k, max_eq_left k]; exact ⟨h', h⟩

/-- **Cutting off a cylinder with a lid.** -/
theorem cup_cut (g : Good T N R₀) (σ : IsSphCx T R) (hRi : R.space ⊆ interior T.space) {s t : ℝ}
    (hst : t ≠ s) {P : Set (Sp 2)} (hP : IsPlaneDisc P) (hs : HasDisc T P s) (ht : HasDisc T P t)
    (hfl : flat P s ⊆ interior T.space) (hcup : cup s P t ⊆ R.space)
    (hlev : ∀ x ∈ R.space, hor x ∈ P → x 2 = s → hor x ∈ frontier P) :
    ∃ R', IsSphCx T R' ∧ R'.space = (R.space \ cupo s P t) ∪ flat P s ∧
      ∀ L, Filled (Dbl ℝ) (bdConst N) L (inside R'.space) R'.space →
        Filled (Dbl ℝ) (bdConst N) (cutConst N * L) (inside R.space) R.space := by
  obtain ⟨U, c, dU, hU, hcU⟩ := id hs
  have hU' : U.space = flat P s := hU
  obtain ⟨D₁, D₂, θ, e, hA, fill⟩ := cut_toward g.fin g.compl σ dU
    (fun a ha => mem_of_bar σ.sub (dU.sub (dU.bdSub ha)) (hcup (by
      have h := bar_mem_space ha
      rw [hcU] at h
      exact Or.inl ⟨h.1, by rw [h.2]; exact min_le_left _ _, by rw [h.2]; exact le_max_left _ _⟩)))
    (fun a ha ha' => mem_of_bar (fun _ h => dU.sub (dU.bdSub h)) (dU.sub ha) (by
      have h1 := bar_mem_space ha
      rw [hU] at h1; rw [hcU]
      exact ⟨hlev _ (bar_mem_space ha') h1.1 h1.2, h1.2⟩))
    hRi (hU' ▸ hfl) g.one_le g.card g.one_le' g.le_exp g.ctrl (isPreconnected_cupo hst hP)
    (fun x hx => hcup hx.1) (fun x hx h => by rw [hcU] at h; exact hx.2 h.2)
  have s1 : (joinCx T D₁ U).space = D₁.space ∪ U.space :=
    space_of_iff fun s => mem_joinCx θ.d₁.sub dU.sub
  have s2 : (joinCx T D₂ U).space = D₂.space ∪ U.space :=
    space_of_iff fun s => mem_joinCx θ.d₂.sub dU.sub
  have shell_sub : (cupBand s P t).shell ⊆ (joinCx T D₁ U).space := by
    rw [shell_cupBand, s1, hU']
    rintro x (hx | hx)
    · by_cases k : x 2 = s
      · refine Or.inr ⟨?_, k⟩
        rcases hx with hx | hx
        exacts [hP.frontier_sub hx.1, hx.1]
      · exact Or.inl (hA ⟨hx, k⟩)
    · exact Or.inr hx
  obtain ⟨h1, h2⟩ := shell_fill g.fin g.compl g.one_le g.card g.one_le' g.le_exp g.ctrl θ.sph.1
    (by rw [s1]; exact union_subset ((e ▸ subset_union_left).trans hRi) (hU' ▸ hfl))
    (b := cupBand s P t) hP (min_lt_max.2 hst.symm) (hs.min ht).1 (hs.min ht).2 shell_sub
  refine ⟨joinCx T D₂ U, θ.sph.2, ?_, fun L hL => ?_⟩
  · rw [s2, hU']
    have hD₁ : ∀ x ∈ D₁.space, x ∈ cup s P t ∪ flat P s := fun x hx => by
      rw [← shell_cupBand, ← h2, s1]; exact Or.inl hx
    ext x
    constructor
    · rintro (hx | hx)
      · refine Or.inl ⟨e ▸ Or.inr hx, fun k => ?_⟩
        have h3 : x ∈ c.space := θ.inter.2.2 ▸ ⟨hA k, hx⟩
        rw [hcU] at h3; exact k.2 h3.2
      · exact Or.inr hx
    · rintro (⟨hx, k⟩ | hx)
      · rw [e] at hx
        rcases hx with hx | hx
        · rcases hD₁ x hx with h3 | h3
          · have h4 : x 2 = s := by
              by_contra h4; exact k ⟨h3, h4⟩
            refine Or.inr ⟨?_, h4⟩
            rcases h3 with h3 | h3
            exacts [hP.frontier_sub h3.1, h3.1]
          · exact Or.inr h3
        · exact Or.inl hx
      · exact Or.inr hx
  · rw [s1] at h1; rw [s2] at hL
    have := fill _ _ h1 hL
    rwa [← mul_assoc] at this

/-- Several cylinders with a lid are cut off. -/
theorem cups_cut (g : Good T N R₀) {s : ℝ} : ∀ (l : List (Set (Sp 2) × ℝ))
    (R : SimplicialComplex ℝ (Sp 3)), IsSphCx T R → R.space ⊆ interior T.space →
    (∀ c ∈ l, c.2 ≠ s ∧ IsPlaneDisc c.1 ∧ HasDisc T c.1 s ∧ HasDisc T c.1 c.2 ∧
      flat c.1 s ⊆ interior T.space ∧ cup s c.1 c.2 ⊆ R.space ∧
      ∀ x ∈ R.space, hor x ∈ c.1 → x 2 = s → hor x ∈ frontier c.1) →
    l.Pairwise (fun c c' => Disjoint (cupo s c.1 c.2) (cup s c'.1 c'.2) ∧
      ∀ p ∈ c.1, p ∈ c'.1 → p ∈ frontier c'.1) →
    ∃ R', IsSphCx T R' ∧ R'.space ⊆ interior T.space ∧
      (∀ x, x ∈ R'.space ↔ (x ∈ R.space ∧ ∀ c ∈ l, x ∉ cupo s c.1 c.2) ∨
        ∃ c ∈ l, x ∈ flat c.1 s) ∧
      ∀ L, Filled (Dbl ℝ) (bdConst N) L (inside R'.space) R'.space →
        Filled (Dbl ℝ) (bdConst N) (cutConst N ^ l.length * L) (inside R.space) R.space
  | [], R, σ, hRi, _, _ => ⟨R, σ, hRi, fun x => by simp, fun L h => by simpa using h⟩
  | c :: l, R, σ, hRi, h, hp => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h c List.mem_cons_self
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
    obtain ⟨R₁, σ₁, e, fill⟩ := cup_cut g σ hRi h1 h2 h3 h4 h5 h6 h7
    have hR₁ : R₁.space ⊆ interior T.space := by
      rw [e]; exact union_subset (sdiff_subset.trans hRi) h5
    obtain ⟨R', σ', hR', e', fill'⟩ := cups_cut g l R₁ σ₁ hR₁ (fun c' hc' => by
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := h c' (List.mem_cons_of_mem _ hc')
      refine ⟨k1, k2, k3, k4, k5, fun x hx => ?_, fun x hx hx1 hx2 => ?_⟩
      · rw [e]; exact Or.inl ⟨k6 hx, fun k => disjoint_left.1 (p1 c' hc').1 k hx⟩
      · rw [e] at hx
        rcases hx with hx | hx
        exacts [k7 x hx.1 hx1 hx2, (p1 c' hc').2 _ hx.1 hx1]) p2
    refine ⟨R', σ', hR', fun x => ?_, fun L hL => ?_⟩
    · rw [e', e, List.forall_mem_cons]
      simp only [mem_union, mem_sdiff, List.mem_cons, exists_eq_or_imp]
      have k : x ∈ flat c.1 s → ∀ c' ∈ l, x ∉ cupo s c'.1 c'.2 := fun k c' _ k' => k'.2 k.2
      tauto
    · have := fill _ (fill' L hL)
      rwa [← mul_assoc, ← pow_succ'] at this

/-! ### The final spheres -/

set_option maxHeartbeats 1000000 in
-- The proof is long, but each step is short.
/-- **Step 2 for an event.** The cylinders with a lid of the lower level (`false`) and of the upper
level (`true`) are given by the discs `F b` and the heights `t b`. The sphere `R` is a component of
their union with `Q × {s}`. The set `W` contains one element for each cylinder of `R`. -/
theorem event_fill (g : Good T N R₀) {s : ℝ} {F : Bool → Finset (Set (Sp 2))}
    {t : Bool → Set (Sp 2) → ℝ} {Q : Set (Sp 2)}
    (ht0 : ∀ P ∈ F false, t false P < s) (ht1 : ∀ P ∈ F true, s < t true P)
    (hd : ∀ b, ∀ P ∈ F b, IsPlaneDisc P)
    (hdis : ∀ b, ∀ P ∈ F b, ∀ P' ∈ F b, P ≠ P' → Disjoint (frontier P) (frontier P'))
    (hord : ∀ b, ∀ P ∈ F b, ∀ P' ∈ F b, P ⊆ interior P' → |t b P - s| < |t b P' - s|)
    (hQ : IsPlate Q) (hQi : ∀ b, ∀ P ∈ F b, Disjoint (interior Q) (frontier P))
    (hrel : ∀ b, ∀ P ∈ F b, ∀ x ∈ frontier P, x ∈ Q ∨ ∃ P' ∈ F (!b), x ∈ frontier P')
    (hs : ∀ b, ∀ P ∈ F b, HasDisc T P s) (ht : ∀ b, ∀ P ∈ F b, HasDisc T P (t b P))
    (hfl : ∀ b, ∀ P ∈ F b, flat P s ⊆ interior T.space)
    (σ : IsSphCx T R) (hRi : R.space ⊆ interior T.space)
    (hR : ∀ x ∈ R.space, x ∈ flat Q s ∨ ∃ b, ∃ P ∈ F b, x ∈ cup s P (t b P))
    (hcomp : ∀ A : Set (Sp 3), IsPreconnected A →
      (∀ x ∈ A, x ∈ flat Q s ∨ ∃ b, ∃ P ∈ F b, x ∈ cup s P (t b P)) →
      (∃ x ∈ A, x ∈ R.space) → A ⊆ R.space) :
    ∃ W : Finset (Bool × Set (Sp 2)), W.Nonempty ∧
      (∀ c ∈ W, c.2 ∈ F c.1 ∧ cup s c.2 (t c.1 c.2) ⊆ R.space) ∧
      Filled (Dbl ℝ) (bdConst N) (cutConst N ^ W.card) (inside R.space) R.space := by
  classical
  have tne : ∀ b, ∀ P ∈ F b, t b P ≠ s := by
    rintro (_ | _) P hP
    exacts [(ht0 P hP).ne, (ht1 P hP).ne']
  -- the heights of a cylinder
  have low : ∀ P ∈ F false, ∀ x ∈ cup s P (t false P), x 2 ≤ s := by
    rintro P hP x (⟨-, -, h⟩ | ⟨-, h⟩)
    · rwa [max_eq_left (ht0 P hP).le] at h
    · exact h.trans_le (ht0 P hP).le
  have upp : ∀ P ∈ F true, ∀ x ∈ cup s P (t true P), s ≤ x 2 := by
    rintro P hP x (⟨-, h, -⟩ | ⟨-, h⟩)
    · rwa [min_eq_left (ht1 P hP).le] at h
    · exact (ht1 P hP).le.trans h.ge
  have far : ∀ b, ∀ P ∈ F b, ∀ x ∈ cup s P (t b P), |x 2 - s| ≤ |t b P - s| := by
    rintro b P hP x (⟨-, h1, h2⟩ | ⟨-, h⟩)
    · rcases le_total s (t b P) with k | k
      · rw [min_eq_left k] at h1; rw [max_eq_right k] at h2
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right k] at h1; rw [max_eq_left k] at h2
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [h]
  have inP : ∀ b, ∀ P ∈ F b, ∀ x ∈ cup s P (t b P), hor x ∈ P := by
    rintro b P hP x (h | h)
    exacts [(hd b P hP).frontier_sub h.1, h.1]
  have rim : ∀ b, ∀ P ∈ F b, ∀ p ∈ frontier P, emb (pt p s) ∈ cup s P (t b P) :=
    fun b P _ p hp => Or.inl ⟨by rw [hor_emb]; exact hp, min_le_left _ _, le_max_left _ _⟩
  have cupR : ∀ b, ∀ P ∈ F b, (∃ x ∈ cup s P (t b P), x ∈ R.space) →
      cup s P (t b P) ⊆ R.space := fun b P hP h =>
    hcomp _ (isPreconnected_cup (hd b P hP)) (fun x hx => Or.inr ⟨b, P, hP, hx⟩) h
  -- a curve that does not touch `Q` is in the two levels
  have transfer : ∀ b, ∀ P ∈ F b, Disjoint (frontier P) Q → P ∈ F (!b) := by
    intro b P hP hPQ
    have dP := hd b P hP
    obtain ⟨p, hp⟩ := dP.frontier_nonempty
    have h1 : ∀ x ∈ frontier P, ∃ P' ∈ F (!b), x ∈ frontier P' := fun x hx =>
      (hrel b P hP x hx).resolve_left (disjoint_left.1 hPQ hx)
    obtain ⟨P', hP', hpP'⟩ := h1 p hp
    have dP' := hd _ P' hP'
    have h2 : frontier P ⊆ frontier P' := conn_in_one (f := fun P : Set (Sp 2) => frontier P)
      (fun _ _ => isClosed_frontier) (hdis (!b)) dP.curve h1 hp hP' hpP'
    have h3 : frontier P' ⊆ frontier P := by
      refine (subset_or_of_closed dP'.curve isClosed_frontier
        (Y := Q ∪ ⋃ P'' ∈ (F b).erase P, frontier P'') (hQ.isCompact.isClosed.union
          (isClosed_biUnion_finset fun _ _ => isClosed_frontier)) (fun y hy => ?_)
          fun y _ k1 k2 => ?_).resolve_right fun k => ?_
      · rcases hrel _ P' hP' y hy with k | ⟨P'', hP'', k⟩
        · exact Or.inr (Or.inl k)
        · rw [Bool.not_not] at hP''
          by_cases k' : P'' = P
          · exact Or.inl (k' ▸ k)
          · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨P'', Finset.mem_erase.2 ⟨k', hP''⟩, k⟩))
      all_goals
        have k3 : ∀ y ∈ frontier P, y ∉ Q ∪ ⋃ P'' ∈ (F b).erase P, frontier P'' := by
          rintro y hy (k4 | k4)
          · exact disjoint_left.1 hPQ hy k4
          · obtain ⟨P'', hP'', k4⟩ := mem_iUnion₂.1 k4
            obtain ⟨k5, k6⟩ := Finset.mem_erase.1 hP''
            exact disjoint_left.1 (hdis b P'' k6 P hP k5) k4 hy
      · exact k3 y k1 k2
      · exact k3 p hp (k hpP')
    have h4 : P = P' := Subset.antisymm
      (dP'.sub_of_frontier dP.isCompact (h2.trans dP'.frontier_sub))
      (dP.sub_of_frontier dP'.isCompact (h3.trans dP.frontier_sub))
    exact h4 ▸ hP'
  -- a vertical cylinder that crosses the stage
  by_cases both : ∃ P ∈ F false, P ∈ F true ∧ cup s P (t false P) ⊆ R.space ∧
      cup s P (t true P) ⊆ R.space
  · obtain ⟨P, hP, hP', h1, h2⟩ := both
    have k1 := ht0 P hP
    have k2 := ht1 P hP'
    refine ⟨{(false, P)}, Finset.singleton_nonempty _, fun c hc => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 hc]; exact ⟨hP, h1⟩
    · rw [Finset.card_singleton, pow_one]
      refine (shell_fill g.fin g.compl g.one_le g.card g.one_le' g.le_exp g.ctrl σ hRi
        (b := ⟨P, t false P, t true P⟩) (hd _ P hP) (k1.trans k2) (ht _ P hP) (ht _ P hP')
        ?_).1.mono le_rfl (le_cutConst N)
      rintro x (⟨a1, a2, a3⟩ | ⟨a1, a2 | a2⟩)
      · have a2 : t false P ≤ x 2 := a2
        have a3 : x 2 ≤ t true P := a3
        rcases le_total (x 2) s with a4 | a4
        · exact h1 (Or.inl ⟨a1, (min_le_right _ _).trans a2, a4.trans (le_max_left _ _)⟩)
        · exact h2 (Or.inl ⟨a1, (min_le_left _ _).trans a4, a3.trans (le_max_right _ _)⟩)
      · exact h1 (Or.inr ⟨a1, a2⟩)
      · exact h2 (Or.inr ⟨a1, a2⟩)
  have noBoth : ∀ b, ∀ P ∈ F b, P ∈ F (!b) → cup s P (t b P) ⊆ R.space →
      ¬ cup s P (t (!b) P) ⊆ R.space := by
    rintro (_ | _) P h1 h2 h3 h4
    exacts [both ⟨P, h1, h2, h3, h4⟩, both ⟨P, h2, h1, h4, h3⟩]
  -- the cylinders of `R`
  set W : Finset (Bool × Set (Sp 2)) := (Finset.univ ×ˢ (F false ∪ F true)).filter fun c =>
    c.2 ∈ F c.1 ∧ cup s c.2 (t c.1 c.2) ⊆ R.space with hW
  have mW : ∀ c, c ∈ W ↔ c.2 ∈ F c.1 ∧ cup s c.2 (t c.1 c.2) ⊆ R.space := by
    rintro ⟨b, P⟩
    rw [hW, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨h, -⟩
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩
    cases b
    exacts [Finset.mem_union_left _ h, Finset.mem_union_right _ h]
  have touch : ∀ c ∈ W, ∃ p ∈ frontier c.2, p ∈ Q := by
    rintro ⟨b, P⟩ hc
    obtain ⟨h1, h2⟩ := (mW _).1 hc
    by_contra! k
    have h3 := transfer b P h1 (disjoint_left.2 k)
    obtain ⟨p, hp⟩ := (hd b P h1).frontier_nonempty
    exact noBoth b P h1 h3 h2 (cupR _ P h3 ⟨_, rim _ P h3 p hp, h2 (rim _ P h1 p hp)⟩)
  have QR : flat Q s ⊆ R.space := by
    obtain ⟨x, hx⟩ := σ.nonempty g.fin
    refine hcomp _ (isPreconnected_product hQ.isPreconnected isPreconnected_singleton)
      (fun x hx => Or.inl hx) ?_
    rcases hR x hx with h | ⟨b, P, hP, h⟩
    · exact ⟨x, h, hx⟩
    · have h1 := cupR b P hP ⟨x, h, hx⟩
      obtain ⟨p, hp, hpQ⟩ := touch (b, P) ((mW _).2 ⟨hP, h1⟩)
      exact ⟨emb (pt p s), ⟨by rw [hor_emb]; exact hpQ, rfl⟩, h1 (rim b P hP p hp)⟩
  -- the position of `Q`
  have Qreg : ∀ {O : Set (Sp 2)}, IsOpen O → (Q ∩ O).Nonempty → (interior Q ∩ O).Nonempty := by
    rintro O hO ⟨p, hp, hpO⟩
    obtain ⟨y, h1, h2⟩ := mem_closure_iff.1 (hQ.regular hp) O hO hpO
    exact ⟨y, h2, h1⟩
  have dich : ∀ c ∈ W, Disjoint (interior Q) c.2 ∨ interior Q ⊆ interior c.2 := by
    rintro ⟨b, P⟩ hc
    obtain ⟨h1, -⟩ := (mW _).1 hc
    by_cases k : Disjoint (interior Q) P
    · exact Or.inl k
    · obtain ⟨y, hy, hyP⟩ := not_disjoint_iff.1 k
      have sp : ∀ y ∈ interior Q, y ∈ interior P ∪ Pᶜ := fun y hy => by
        by_cases k : y ∈ P
        · refine Or.inl ?_
          by_contra k'
          exact disjoint_left.1 (hQi b P h1) hy ⟨subset_closure k, k'⟩
        · exact Or.inr k
      exact Or.inr (hQ.inner.subset_left_of_subset_union isOpen_interior
        (hd b P h1).isCompact.isClosed.isOpen_compl
        (disjoint_left.2 fun y a b => b (interior_subset a)) sp
        ⟨y, hy, (sp y hy).resolve_right fun a => a hyP⟩)
  -- the curves with `Q` outside
  have Hint : ∀ c ∈ W, Disjoint (interior Q) c.2 → Disjoint Q (interior c.2) := by
    intro c _ h
    rw [disjoint_iff_inter_eq_empty]
    by_contra k
    obtain ⟨y, h1, h2⟩ := Qreg isOpen_interior (nonempty_iff_ne_empty.2 k)
    exact disjoint_left.1 h h1 (interior_subset h2)
  have claim1 : ∀ c ∈ W, Disjoint (interior Q) c.2 → ∀ c' ∈ W, c' ≠ c →
      Disjoint (frontier c'.2) (interior c.2) := by
    rintro ⟨b, P⟩ hc hQP ⟨b', P'⟩ hc' hne
    obtain ⟨h1, h2⟩ := (mW _).1 hc
    obtain ⟨h1', h2'⟩ := (mW _).1 hc'
    have hQP' := Hint _ hc hQP
    obtain ⟨p, hp, hpQ⟩ := touch _ hc'
    rw [disjoint_left]
    intro x hx hxP
    by_cases e : b' = b
    · subst e
      have hPP : P' ≠ P := fun e => hne (by rw [e])
      have h3 := (hd _ P h1).sub_interior (hd _ P' h1') (hdis _ P' h1' P h1 hPP) hx
        (interior_subset hxP)
      exact disjoint_left.1 hQP' hpQ (h3 ((hd _ P' h1').frontier_sub hp))
    · have e : b' = !b := eq_not_of_ne' e
      subst e
      obtain ⟨P'', hP'', hx'⟩ := (hrel _ P' h1' x hx).resolve_left fun k =>
        disjoint_left.1 hQP' k hxP
      rw [Bool.not_not] at hP''
      have hPP : P'' ≠ P := fun e => (e ▸ hx').2 hxP
      have h3 := (hd _ P h1).sub_interior (hd _ P'' hP'') (hdis _ P'' hP'' P h1 hPP) hx'
        (interior_subset hxP)
      have h4 := transfer b P'' hP'' (disjoint_left.2 fun y hy hyQ =>
        disjoint_left.1 hQP' hyQ (h3 ((hd _ P'' hP'').frontier_sub hy)))
      have h5 : P'' = P' := by
        by_contra k
        exact disjoint_left.1 (hdis _ P'' h4 P' h1' k) hx' hx
      subst h5
      exact disjoint_left.1 hQP' hpQ (h3 ((hd _ P'' hP'').frontier_sub hp))
  have claim2 : ∀ c ∈ W, Disjoint (interior Q) c.2 → ∀ c' ∈ W, Disjoint (interior Q) c'.2 →
      c ≠ c' → ∀ p ∈ c.2, p ∈ c'.2 → p ∈ frontier c'.2 := by
    intro c hc hQc c' hc' hQc' hne p hp hp'
    have d := hd _ _ ((mW _).1 hc).1
    have d' := hd _ _ ((mW _).1 hc').1
    -- an interior that meets the other one is contained in it
    have key : ∀ {A B : Set (Sp 2)}, IsPlaneDisc A → IsPlaneDisc B →
        Disjoint (frontier B) (interior A) → (interior A ∩ interior B).Nonempty →
          interior A ⊆ interior B := by
      intro A B hA hB h k
      refine hA.inner.subset_left_of_subset_union isOpen_interior
        hB.isCompact.isClosed.isOpen_compl (disjoint_left.2 fun y a b => b (interior_subset a))
        (fun y hy => ?_) k
      by_cases k' : y ∈ B
      · refine Or.inl ?_
        by_contra k''
        exact disjoint_left.1 h ⟨subset_closure k', k''⟩ hy
      · exact Or.inr k'
    refine ⟨subset_closure hp', fun hpi => ?_⟩
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (d.regular hp) _ isOpen_interior hpi
    have k1 := key d d' (claim1 c hc hQc c' hc' hne.symm) ⟨y, hy', hy⟩
    have k2 := key d' d (claim1 c' hc' hQc' c hc hne) ⟨y, hy, hy'⟩
    have reg : ∀ {A B : Set (Sp 2)}, IsPlaneDisc A → IsPlaneDisc B → interior A ⊆ interior B →
        A ⊆ B := fun hA hB k =>
      hA.regular.trans (closure_minimal (k.trans interior_subset) hB.isCompact.isClosed)
    have k3 : c.2 = c'.2 := Subset.antisymm (reg d d' k1) (reg d' d k2)
    obtain ⟨b, P⟩ := c
    obtain ⟨b', P'⟩ := c'
    obtain rfl : P = P' := k3
    have e : b' = !b := eq_not_of_ne' fun e => hne (by rw [e])
    subst e
    exact noBoth b P ((mW _).1 hc).1 ((mW _).1 hc').1 ((mW _).1 hc).2 ((mW _).1 hc').2
  -- different cylinders do not meet outside the plane of `Q`
  have claim3 : ∀ c ∈ W, ∀ c' ∈ W, c ≠ c' →
      Disjoint (cupo s c.2 (t c.1 c.2)) (cup s c'.2 (t c'.1 c'.2)) := by
    rintro ⟨b, P⟩ hc ⟨b', P'⟩ hc' hne
    obtain ⟨h1, -⟩ := (mW _).1 hc
    obtain ⟨h1', -⟩ := (mW _).1 hc'
    rw [disjoint_left]
    rintro x ⟨hx, hxs⟩ hx'
    by_cases e : b = b'
    · subst e
      have hPP : P ≠ P' := fun e => hne (by rw [e])
      have nest : ∀ A ∈ F b, ∀ B ∈ F b, A ⊆ interior B → x ∈ cup s A (t b A) →
          x ∉ cup s B (t b B) := by
        intro A hA B hB hAB k1 k2
        have k3 := hAB (inP b A hA x k1)
        rcases k2 with k2 | k2
        · exact k2.1.2 k3
        · have k4 := far b A hA x k1
          rw [k2.2] at k4
          exact absurd (hord b A hA B hB hAB) (not_lt.2 k4)
      by_cases k1 : P' ⊆ interior P
      · exact nest P' h1' P h1 k1 hx' hx
      by_cases k2 : P ⊆ interior P'
      · exact nest P h1 P' h1' k2 hx hx'
      · exact disjoint_left.1 ((hd b P h1).disjoint (hd b P' h1') (hdis b P' h1' P h1 hPP.symm)
          k1 k2) (inP b P h1 x hx) (inP b P' h1' x hx')
    · refine hxs ?_
      cases b <;> cases b'
      · exact absurd rfl e
      · exact le_antisymm (low P h1 x hx) (upp P' h1' x hx')
      · exact le_antisymm (low P' h1' x hx') (upp P h1 x hx)
      · exact absurd rfl e
  -- the cuts
  set H := W.filter fun c => Disjoint (interior Q) c.2 with hH
  have mH : ∀ c, c ∈ H ↔ c ∈ W ∧ Disjoint (interior Q) c.2 := fun c => Finset.mem_filter
  have H1 : ∀ x ∈ R.space, ∀ c ∈ H, hor x ∈ c.2 → x 2 = s → hor x ∈ frontier c.2 := by
    intro x hx c hc h1 h2
    obtain ⟨hcW, hcQ⟩ := (mH c).1 hc
    refine ⟨subset_closure h1, fun hxi => ?_⟩
    rcases hR x hx with h | ⟨b, P, hP, h⟩
    · exact disjoint_left.1 (Hint c hcW hcQ) h.1 hxi
    · have h3 : (b, P) ∈ W := (mW _).2 ⟨hP, cupR b P hP ⟨x, h, hx⟩⟩
      have h4 : hor x ∈ frontier P := by
        rcases h with h | h
        exacts [h.1, absurd (h.2.symm.trans h2) (tne b P hP)]
      by_cases e : (b, P) = c
      · subst e; exact h4.2 hxi
      · exact disjoint_left.1 (claim1 c hcW hcQ (b, P) h3 e) h4 hxi
  obtain ⟨R', σ', hR', e, fill⟩ := cups_cut g (s := s)
    (H.toList.map fun c => (c.2, t c.1 c.2)) R σ hRi (fun c' hc' => by
      obtain ⟨⟨b, P⟩, hc, rfl⟩ := List.mem_map.1 hc'
      have hc := Finset.mem_toList.1 hc
      obtain ⟨h1, h2⟩ := (mW _).1 ((mH _).1 hc).1
      exact ⟨tne b P h1, hd b P h1, hs b P h1, ht b P h1, hfl b P h1, h2, fun x hx =>
        H1 x hx _ hc⟩) (by
    rw [List.pairwise_map]
    refine (Finset.nodup_toList H).imp_of_mem fun {c c'} hc hc' hne => ?_
    obtain ⟨h1, h2⟩ := (mH _).1 (Finset.mem_toList.1 hc)
    obtain ⟨h1', h2'⟩ := (mH _).1 (Finset.mem_toList.1 hc')
    exact ⟨claim3 c h1 c' h1' hne, claim2 c h1 h2 c' h1' h2' hne⟩)
  rw [List.length_map, Finset.length_toList] at fill
  have e : ∀ x, x ∈ R'.space ↔ (x ∈ R.space ∧ ∀ c ∈ H, x ∉ cupo s c.2 (t c.1 c.2)) ∨
      ∃ c ∈ H, x ∈ flat c.2 s := by
    intro x
    rw [e]
    simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, exists_exists_and_eq_and]
  -- the curves with `Q` inside
  have outer : ∀ o ∈ W, o ∉ H → interior Q ⊆ interior o.2 ∧
      cup s o.2 (t o.1 o.2) ⊆ R'.space := by
    intro o ho hoH
    refine ⟨(dich o ho).resolve_left fun k => hoH ((mH o).2 ⟨ho, k⟩), fun x hx => ?_⟩
    refine (e x).2 (Or.inl ⟨((mW o).1 ho).2 hx, fun c hc k => ?_⟩)
    exact disjoint_left.1 (claim3 c ((mH c).1 hc).1 o ho fun e => hoH (e ▸ hc)) k hx
  have uniq : ∀ o ∈ W, o ∉ H → ∀ o' ∈ W, o' ∉ H → o.1 = o'.1 → o = o' := by
    rintro ⟨b, P⟩ ho hoH ⟨b', P'⟩ ho' hoH' rfl
    by_contra hne
    have hPP : P ≠ P' := fun e => hne (by rw [e])
    obtain ⟨h1, -⟩ := (mW _).1 ho
    obtain ⟨h1', -⟩ := (mW _).1 ho'
    have a := (outer _ ho hoH).1
    have a' := (outer _ ho' hoH').1
    have cQ : ∀ {A : Set (Sp 2)}, IsPlaneDisc A → interior Q ⊆ interior A → Q ⊆ A := fun hA k =>
      hQ.regular.trans (closure_minimal (k.trans interior_subset) hA.isCompact.isClosed)
    have dP := hd _ P h1
    have dP' := hd _ P' h1'
    have hdj := hdis _ P' h1' P h1 hPP.symm
    by_cases k1 : P' ⊆ interior P
    · obtain ⟨p, hp, hpQ⟩ := touch _ ho
      exact hp.2 (k1 (cQ dP' a' hpQ))
    by_cases k2 : P ⊆ interior P'
    · obtain ⟨p, hp, hpQ⟩ := touch _ ho'
      exact hp.2 (k2 (cQ dP a hpQ))
    · obtain ⟨p, hp⟩ := hQ.nonempty
      exact disjoint_left.1 (dP.disjoint dP' hdj k1 k2) (cQ dP a hp) (cQ dP' a' hp)
  have rest : ∀ x ∈ R'.space, x 2 ≠ s → ∃ o ∈ W, o ∉ H ∧ x ∈ cup s o.2 (t o.1 o.2) := by
    intro x hx hxs
    rcases (e x).1 hx with ⟨h1, h2⟩ | ⟨c, -, h⟩
    · rcases hR x h1 with h | ⟨b, P, hP, h⟩
      · exact absurd h.2 hxs
      · exact ⟨(b, P), (mW _).2 ⟨hP, cupR b P hP ⟨x, h, h1⟩⟩, fun k => h2 _ k ⟨h, hxs⟩, h⟩
    · exact absurd h.2 hxs
  obtain ⟨K, -, -, hV⟩ := σ'.exists_region g.fin g.compl hR'
  obtain ⟨o, ho, hoH⟩ : ∃ o ∈ W, o ∉ H := by
    by_contra! k
    refine hV.no_flat (s := s) (fun x hx => ?_) (σ'.nonempty g.fin)
    by_contra hxs
    obtain ⟨o, h1, h2, -⟩ := rest x hx hxs
    exact h2 (k o h1)
  -- the other curve with `Q` inside does not exist
  have only : ∀ o' ∈ W, o' ∉ H → o' = o := by
    intro o' ho' hoH'
    by_contra hne
    obtain ⟨q, hq⟩ : (interior Q).Nonempty := by
      obtain ⟨p, hp⟩ := hQ.nonempty
      exact closure_nonempty_iff.1 ⟨p, hQ.regular hp⟩
    have hqR : emb (pt q s) ∈ R'.space := (e _).2 (Or.inl
      ⟨QR ⟨by rw [hor_emb]; exact interior_subset hq, rfl⟩, fun c _ k => k.2 rfl⟩)
    have two : ∀ a ∈ W, a ∉ H → ∀ a' ∈ W, a' ∉ H → a.1 = false → a'.1 = true → False := by
      rintro ⟨b, P⟩ ha haH ⟨b', P'⟩ ha' haH' rfl rfl
      obtain ⟨h1, -⟩ := (mW _).1 ha
      obtain ⟨h1', -⟩ := (mW _).1 ha'
      refine hV.no_two_cups (ht0 P h1) (ht1 P' h1') (hd _ P h1) (hd _ P' h1') (outer _ ha haH).2
        (outer _ ha' haH').2 (fun x hx hxs => ?_) hqR rfl
        (by rw [hor_emb]; exact (outer _ ha haH).1 hq)
        (by rw [hor_emb]; exact (outer _ ha' haH').1 hq)
      obtain ⟨⟨b'', P''⟩, k1, k2, k3⟩ := rest x hx hxs
      cases b''
      · rw [uniq _ k1 k2 _ ha haH rfl] at k3; exact Or.inl k3
      · rw [uniq _ k1 k2 _ ha' haH' rfl] at k3; exact Or.inr k3
    rcases h : o.1 with _ | _ <;> rcases h' : o'.1 with _ | _
    · exact hne (uniq o' ho' hoH' o ho hoH (h'.trans h.symm))
    · exact two o ho hoH o' ho' hoH' h h'
    · exact two o' ho' hoH' o ho hoH h' h
    · exact hne (uniq o' ho' hoH' o ho hoH (h'.trans h.symm))
  obtain ⟨h1, -⟩ := (mW _).1 ho
  have hcup := (outer o ho hoH).2
  have hflat := hV.cup_plane (tne _ _ h1).symm (hd _ _ h1)
    (isCompact_space (g.fin.subset σ'.sub)).isClosed hcup fun x hx hxs => by
      obtain ⟨o', k1, k2, k3⟩ := rest x hx hxs
      rwa [only o' k1 k2] at k3
  have hD := (hs _ _ h1).min (ht _ _ h1)
  have last := (shell_fill g.fin g.compl g.one_le g.card g.one_le' g.le_exp g.ctrl σ' hR'
    (b := cupBand s o.2 (t o.1 o.2)) (hd _ _ h1) (min_lt_max.2 (tne _ _ h1).symm) hD.1 hD.2
    (by rw [shell_cupBand]; exact union_subset hcup hflat)).1
  refine ⟨insert o H, Finset.insert_nonempty _ _, fun c hc => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hc with rfl | hc
    exacts [(mW _).1 ho, (mW _).1 ((mH c).1 hc).1]
  · refine (fill _ last).mono le_rfl ?_
    rw [Finset.card_insert_of_notMem hoH, pow_succ]
    have : 0 ≤ cutConst N := by rw [cutConst_eq]; positivity
    exact mul_le_mul_of_nonneg_left (le_cutConst N) (pow_nonneg this _)

end DetCofPos.Alexander
