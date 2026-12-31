import DetCofPos.Alexander.Sides

/-!
# Staged spheres

Definition 3.1 and step 1 of the proof of Proposition 3.2 of [Alex].

* `Staging`: the heights `z i`, the number `η`, and for each level a finite set of polygonal discs.
  In the note, the curves are given and `D(γ)` is the disc bounded by `γ`. Here the discs are
  given and the curves are their frontiers.
* `Staging.IsStaged`: Definition 3.1. Between two levels, the surface is a displacement (`IsMove`)
  or an event (`IsEvent`).
* `Staging.depth`, `Staging.width`: the numbers `e(γ)` and `a_γ` of the note.
* `Staging.Adapted`: the discs and the cylinders of the cuts are subcomplexes of `T`. For step
  2, see `Staging.AdaptedEvents`.
* `multi_cut`: successive cuts along a list of cylinders.
* `staged_cut`: step 1 of the proof. The sphere is cut into spheres that are between two consecutive
  levels. If these spheres are filled, then the staged sphere is filled.

Step 2, that is the bound for the final spheres, is in `StagedFill.lean`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T S : SimplicialComplex ℝ (Sp 3)}

/-! ### Definition 3.1 -/

/-- A displacement: the part of `S` over `[α, β]` is the image of `Γ × [α, β]` by a piecewise affine
homeomorphism of `C × [α, β]` that preserves the height and is the identity at the height `α`. Its
distortion is at most `exp (N ^ 2)`, as in Lemma 2.8. -/
def IsMove (N : ℝ) (C Γ : Set (Sp 2)) (S : Set (Sp 3)) (α β : ℝ) : Prop :=
  ∃ G : Sp 3 → Sp 3, IsDist (Real.exp (N ^ 2)) G (wall C α β) (wall C α β) ∧
    (∀ x ∈ wall C α β, G x 2 = x 2) ∧ (∀ x ∈ wall C α β, x 2 = α → G x = x) ∧
    {x ∈ S | α ≤ x 2 ∧ x 2 ≤ β} = G '' wall Γ α β

/-- An event at the height `s`, on the region `Q`. In the note, `Q` is a disc and `Q ∩ Γ` or
`Q ∩ Γ'` is empty, an arc, or two disjoint arcs. These two conditions are not used in the proof of
Proposition 3.2, so they are not in the definition. The class of staged spheres is larger. -/
def IsEventAt (Γ Γ' : Set (Sp 2)) (S : Set (Sp 3)) (α β s : ℝ) (Q : Set (Sp 2)) : Prop :=
  s ∈ Ioo α β ∧ IsPlate Q ∧
    {x ∈ S | α ≤ x 2 ∧ x 2 ≤ β} = wall Γ α s ∪ {x | hor x ∈ Q ∧ x 2 = s} ∪ wall Γ' s β ∧
    Disjoint (interior Q) (Γ ∪ Γ') ∧
    Γ' = closure ((Γ \ frontier Q) ∪ (frontier Q \ Γ))

/-- An event. -/
def IsEvent (Γ Γ' : Set (Sp 2)) (S : Set (Sp 3)) (α β : ℝ) : Prop :=
  ∃ s Q, IsEventAt Γ Γ' S α β s Q

/-- The data of a staged sphere: the number of stages, the heights, the thickness of the levels and
the discs bounded by the curves of each level. -/
structure Staging where
  n : ℕ
  z : ℕ → ℝ
  η : ℝ
  discs : ℕ → Finset (Set (Sp 2))

namespace Staging

variable (σ : Staging)

/-- The curves of the level `i`. -/
def curves (i : ℕ) : Set (Sp 2) := {x | ∃ P ∈ σ.discs i, x ∈ frontier P}

/-- **Definition 3.1 of [Alex].** -/
structure IsStaged (N : ℝ) (C : Set (Sp 2)) (S : Set (Sp 3)) : Prop where
  square : ∃ c : Sp 2, ∃ r > 0, C = closedBall c r
  inside : ∀ x ∈ S, hor x ∈ interior C
  eta_pos : 0 < σ.η
  gap : ∀ i < σ.n, 2 * σ.η < σ.z (i + 1) - σ.z i
  range : ∀ x ∈ S, σ.z 0 + σ.η < x 2 ∧ x 2 < σ.z σ.n - σ.η
  disc : ∀ i ≤ σ.n, ∀ P ∈ σ.discs i, IsPlaneDisc P
  disj : ∀ i ≤ σ.n, ∀ P ∈ σ.discs i, ∀ Q ∈ σ.discs i, P ≠ Q → Disjoint (frontier P) (frontier Q)
  level : ∀ i ≤ σ.n, ∀ x : Sp 3, σ.z i - σ.η ≤ x 2 → x 2 ≤ σ.z i + σ.η →
    (x ∈ S ↔ hor x ∈ σ.curves i)
  stage : ∀ i < σ.n,
    IsMove N C (σ.curves i) S (σ.z i + σ.η) (σ.z (i + 1) - σ.η) ∨
      IsEvent (σ.curves i) (σ.curves (i + 1)) S (σ.z i + σ.η) (σ.z (i + 1) - σ.η)

open Classical in
/-- The number `e(γ)`: the maximal length of a chain of discs of the level in the interior
of `P`. -/
noncomputable def depth (i : ℕ) (P : Set (Sp 2)) : ℕ :=
  ((σ.discs i).powerset.filter fun c : Finset (Set (Sp 2)) =>
    IsChain (· ⊆ ·) (c : Set (Set (Sp 2))) ∧ ∀ Q ∈ c, Q ⊆ interior P).sup Finset.card

/-- The number `a_γ`. -/
noncomputable def width (i : ℕ) (P : Set (Sp 2)) : ℝ := σ.η / (2 + σ.depth i P)

/-- The cylinder `D(γ) × [z i - a_γ, z i + a_γ]`. -/
noncomputable def band (p : (_ : ℕ) × Set (Sp 2)) : Band :=
  ⟨p.2, σ.z p.1 - σ.width p.1 p.2, σ.z p.1 + σ.width p.1 p.2⟩

/-- The curves of all the levels. -/
def idx : Finset ((_ : ℕ) × Set (Sp 2)) := (Finset.range (σ.n + 1)).sigma σ.discs

/-- The cylinders of the cuts and their bases are subcomplexes of `T`. -/
def Adapted (T : SimplicialComplex ℝ (Sp 3)) : Prop := ∀ p ∈ σ.idx, IsBandCx T (σ.band p)

variable {σ}

theorem mem_idx {p : (_ : ℕ) × Set (Sp 2)} : p ∈ σ.idx ↔ p.1 ≤ σ.n ∧ p.2 ∈ σ.discs p.1 := by
  rw [idx, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]

/-- The depth increases strictly with the disc. -/
theorem depth_lt {i : ℕ} {P Q : Set (Sp 2)} (hP : IsPlaneDisc P) (hPi : P ∈ σ.discs i)
    (h : P ⊆ interior Q) : σ.depth i P < σ.depth i Q := by
  classical
  set F := fun R : Set (Sp 2) => (σ.discs i).powerset.filter fun c : Finset (Set (Sp 2)) =>
    IsChain (· ⊆ ·) (c : Set (Set (Sp 2))) ∧ ∀ Q ∈ c, Q ⊆ interior R with hF
  have hne : (F P).Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _,
    by rw [Finset.coe_empty]; exact IsChain.empty, fun R hR => absurd hR (Finset.notMem_empty R)⟩⟩
  obtain ⟨c, hc, hcard⟩ := Finset.exists_mem_eq_sup (F P) hne Finset.card
  have e : σ.depth i P = c.card := by rw [← hcard]; unfold depth; congr!
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hc
  have hPc : P ∉ c := fun h' => hP.not_sub_self (h3 P h')
  have hm : insert P c ∈ F Q := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hPi
      (Finset.mem_powerset.1 h1)), ?_, fun R hR => ?_⟩
    · rw [Finset.coe_insert]
      exact h2.insert fun R hR _ => Or.inr ((h3 R hR).trans interior_subset)
    · rcases Finset.mem_insert.1 hR with rfl | hR
      · exact h
      · exact (h3 R hR).trans (interior_mono (h.trans interior_subset))
  have h4 := Finset.le_sup (f := Finset.card) hm
  rw [Finset.card_insert_of_notMem hPc] at h4
  have e' : σ.depth i Q = (F Q).sup Finset.card := by unfold depth; congr!
  omega

theorem width_pos (h : 0 < σ.η) (i : ℕ) (P : Set (Sp 2)) : 0 < σ.width i P := by
  unfold width; positivity

theorem width_lt (h : 0 < σ.η) (i : ℕ) (P : Set (Sp 2)) : σ.width i P < σ.η := by
  have : (0 : ℝ) ≤ σ.depth i P := Nat.cast_nonneg _
  exact div_lt_self h (by linarith)

theorem width_anti (h : 0 < σ.η) {i : ℕ} {P Q : Set (Sp 2)} (hd : σ.depth i P < σ.depth i Q) :
    σ.width i Q < σ.width i P := by
  have h1 : (σ.depth i P : ℝ) < σ.depth i Q := by exact_mod_cast hd
  have h2 : (0 : ℝ) ≤ σ.depth i P := Nat.cast_nonneg _
  exact div_lt_div_of_pos_left h (by linarith) (by linarith)

end Staging

/-! ### Successive cuts -/

/-- The surface after the cuts along the cylinders of a list. -/
def cutAll : List Band → Set (Sp 3) → Set (Sp 3)
  | [], X => X
  | b :: l, X => cutAll l ((X \ b.gap) ∪ b.lids)

/-- At each step, the current surface meets the cylinder in its lateral part. -/
def CutOk : List Band → Set (Sp 3) → Prop
  | [], _ => True
  | b :: l, X => X ∩ b.cyl = b.lat ∧ CutOk l ((X \ b.gap) ∪ b.lids)

theorem Band.gap_sub_cyl {b : Band} (h : IsClosed b.P) : b.gap ⊆ b.cyl :=
  fun _ hx => ⟨h.frontier_subset hx.1, hx.2.1.le, hx.2.2.le⟩

theorem mem_cutAll : ∀ (l : List Band), (∀ b ∈ l, IsClosed b.P) →
    l.Pairwise (fun b b' => Disjoint b.lids b'.cyl) → ∀ (X : Set (Sp 3)) (x : Sp 3),
      x ∈ cutAll l X ↔ (x ∈ X ∧ ∀ b ∈ l, x ∉ b.gap) ∨ ∃ b ∈ l, x ∈ b.lids
  | [], _, _, X, x => by simp [cutAll]
  | b :: l, hc, hp, X, x => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    rw [cutAll, mem_cutAll l (fun c hc' => hc c (List.mem_cons_of_mem _ hc')) h2]
    have h3 : x ∈ b.lids → ∀ c ∈ l, x ∉ c.gap := fun h c hc' h' =>
      disjoint_left.1 (h1 c hc') h (Band.gap_sub_cyl (hc c (List.mem_cons_of_mem _ hc')) h')
    rw [List.forall_mem_cons]
    simp only [mem_union, mem_sdiff, List.mem_cons, exists_eq_or_imp]
    tauto

theorem cutOk_of : ∀ (l : List Band) (X : Set (Sp 3)),
    l.Pairwise (fun b b' => Disjoint b.lids b'.cyl ∧ Disjoint b'.lat b.gap) →
    (∀ b ∈ l, b.lat ⊆ X) → (∀ b ∈ l, b.lat ⊆ b.cyl) →
    (∀ l₁ b l₂, l = l₁ ++ b :: l₂ → ∀ x ∈ X, x ∈ b.cyl → x ∈ b.lat ∨ ∃ c ∈ l₁, x ∈ c.gap) →
      CutOk l X
  | [], _, _, _, _, _ => trivial
  | b :: l, X, hp, h1, h2, h3 => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
    refine ⟨Subset.antisymm (fun x hx => ?_) fun x hx => ⟨h1 b List.mem_cons_self hx,
      h2 b List.mem_cons_self hx⟩, cutOk_of l _ p2 (fun c hc x hx => ?_)
      (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) fun l₁ c l₂ e x hx hxc => ?_⟩
    · exact (h3 [] b l rfl x hx.1 hx.2).resolve_right (by simp)
    · exact Or.inl ⟨h1 c (List.mem_cons_of_mem _ hc) hx, disjoint_left.1 (p1 c hc).2 hx⟩
    · have hc : c ∈ l := e ▸ List.mem_append_right _ List.mem_cons_self
      rcases hx with ⟨hx, hg⟩ | hx
      · rcases h3 (b :: l₁) c l₂ (by rw [e]; rfl) x hx hxc with h | ⟨d, hd, h⟩
        · exact Or.inl h
        · rcases List.mem_cons.1 hd with rfl | hd
          · exact absurd h hg
          · exact Or.inr ⟨d, hd, h⟩
      · exact absurd hxc (disjoint_left.1 (p1 c hc).1 hx)

/-- A finite family of disjoint spheres of `T`, with union `X`. -/
structure IsFam (T : SimplicialComplex ℝ (Sp 3)) (G : Finset (SimplicialComplex ℝ (Sp 3)))
    (X : Set (Sp 3)) : Prop where
  sph : ∀ R ∈ G, IsSphCx T R
  disj : ∀ R ∈ G, ∀ R' ∈ G, R ≠ R' → Disjoint R.space R'.space
  union : ∀ x, x ∈ X ↔ ∃ R ∈ G, x ∈ R.space

theorem IsFam.comp {G : Finset (SimplicialComplex ℝ (Sp 3))} {X : Set (Sp 3)} (h : IsFam T G X)
    (hT : T.faces.Finite) {R : SimplicialComplex ℝ (Sp 3)} (hR : R ∈ G) {A : Set (Sp 3)}
    (hA : IsPreconnected A) (hAX : A ⊆ X) (hne : ∃ x ∈ A, x ∈ R.space) : A ⊆ R.space := by
  classical
  obtain ⟨x, hx, hxR⟩ := hne
  have cl : ∀ R ∈ G, IsClosed R.space := fun R hR =>
    (isCompact_space (hT.subset (h.sph R hR).sub)).isClosed
  refine (subset_or_of_closed hA (cl R hR) (Y := ⋃ R' ∈ G.erase R, R'.space)
    (isClosed_biUnion_finset fun R' h' => cl R' (Finset.mem_of_mem_erase h')) (fun y hy => ?_)
    fun y _ h1 h2 => ?_).resolve_right fun k => ?_
  · obtain ⟨R', hR', h1⟩ := (h.union y).1 (hAX hy)
    by_cases e : R' = R
    · exact Or.inl (e ▸ h1)
    · exact Or.inr (mem_iUnion₂.2 ⟨R', Finset.mem_erase.2 ⟨e, hR'⟩, h1⟩)
  · obtain ⟨R', hR', h3⟩ := mem_iUnion₂.1 h2
    obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hR'
    exact disjoint_left.1 (h.disj R' h5 R hR h4) h3 h1
  · obtain ⟨R', hR', h3⟩ := mem_iUnion₂.1 (k hx)
    obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hR'
    exact disjoint_left.1 (h.disj R' h5 R hR h4) h3 hxR

/-- **Successive cuts.** Each cut replaces one sphere of the family by two spheres. -/
theorem multi_cut {N R₀ : ℝ} (hT : T.faces.Finite) (hTc : IsPreconnected T.spaceᶜ) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R₀) (hRN : R₀ ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R₀ s) : ∀ (l : List Band), (∀ b ∈ l, IsBandCx T b) →
    ∀ (X : Set (Sp 3)) (G : Finset (SimplicialComplex ℝ (Sp 3))), IsFam T G X →
      X ⊆ interior T.space → CutOk l X →
        ∃ G' : Finset (SimplicialComplex ℝ (Sp 3)), IsFam T G' (cutAll l X) ∧
          G'.card = G.card + l.length ∧
          ∀ L : SimplicialComplex ℝ (Sp 3) → ℝ,
            (∀ R ∈ G', Filled (Dbl ℝ) (bdConst N) (L R) (inside R.space) R.space) →
            ∃ ℓ : SimplicialComplex ℝ (Sp 3) → ℝ,
              (∀ R ∈ G, Filled (Dbl ℝ) (bdConst N) (ℓ R) (inside R.space) R.space) ∧
              ∏ R ∈ G, ℓ R = bandConst N ^ l.length * ∏ R ∈ G', L R
  | [], _, X, G, hG, _, _ => ⟨G, hG, rfl, fun L h => ⟨L, h, by simp⟩⟩
  | b :: l, hb, X, G, hG, hX, hok => by
    classical
    have hbb := hb b List.mem_cons_self
    obtain ⟨hcut, hok⟩ := hok
    have latX : b.lat ⊆ X := hcut ▸ inter_subset_left
    -- the sphere that contains the lateral part
    obtain ⟨S, hS, hlat⟩ : ∃ S ∈ G, b.lat ⊆ S.space := by
      obtain ⟨w, hw⟩ := hbb.disc.frontier_nonempty
      have hx : emb (pt w b.lo) ∈ b.lat := ⟨by rw [hor_emb]; exact hw, le_rfl, hbb.lt.le⟩
      obtain ⟨S, hS, hxS⟩ := (hG.union _).1 (latX hx)
      refine ⟨S, hS, ?_⟩
      have cl : ∀ R ∈ G, IsClosed R.space := fun R hR =>
        (isCompact_space (hT.subset (hG.sph R hR).sub)).isClosed
      have h1 := subset_or_of_closed (A := b.lat)
        (isPreconnected_product hbb.disc.curve isPreconnected_Icc) (cl S hS)
        (Y := ⋃ R ∈ G.erase S, R.space)
        (isClosed_biUnion_finset fun R hR => cl R (Finset.mem_of_mem_erase hR)) (fun x hx => by
          obtain ⟨R, hR, h⟩ := (hG.union x).1 (latX hx)
          by_cases e : R = S
          · exact Or.inl (e ▸ h)
          · exact Or.inr (mem_iUnion₂.2 ⟨R, Finset.mem_erase.2 ⟨e, hR⟩, h⟩))
        (fun x _ h h' => by
          obtain ⟨R, hR, h'⟩ := mem_iUnion₂.1 h'
          obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hR
          exact disjoint_left.1 (hG.disj R h3 S hS h2) h' h)
      refine h1.resolve_right fun h => ?_
      obtain ⟨R, hR, h'⟩ := mem_iUnion₂.1 (h hx)
      obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hR
      exact disjoint_left.1 (hG.disj R h3 S hS h2) h' hxS
    have SX : S.space ⊆ X := fun x hx => (hG.union x).2 ⟨S, hS, hx⟩
    have hSb : S.space ∩ b.cyl = b.lat := Subset.antisymm
      (fun x hx => hcut ▸ ⟨SX hx.1, hx.2⟩)
      fun x hx => ⟨hlat hx, (hcut.symm ▸ hx : x ∈ X ∩ b.cyl).2⟩
    obtain ⟨S₁, S₂, σ₁, σ₂, h12, hun, hfill⟩ :=
      band_cut hT hTc hN1 hN hR hRN hc (hG.sph S hS) (SX.trans hX) hbb hSb
    have lids_cyl : b.lids ⊆ b.cyl := by
      rintro x ⟨h, h' | h'⟩
      · exact ⟨h, h'.ge, h'.trans_le hbb.lt.le⟩
      · exact ⟨h, hbb.lt.le.trans h'.ge, h'.le⟩
    -- the two new spheres are disjoint from the other ones
    have far : ∀ R ∈ G.erase S, ∀ x ∈ R.space, x ∉ S₁.space ∪ S₂.space := by
      intro R hR x hx h
      obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hR
      have h4 := disjoint_left.1 (hG.disj R h3 S hS h2) hx
      rw [hun] at h
      rcases h with h | h
      · exact h4 h.1
      · exact h4 (hlat (hcut ▸ ⟨(hG.union x).2 ⟨R, h3, hx⟩, lids_cyl h⟩))
    have ne1 : S₁ ∉ G.erase S := fun h => by
      obtain ⟨x, hx⟩ := σ₁.nonempty hT
      exact far S₁ h x hx (Or.inl hx)
    have ne2 : S₂ ∉ G.erase S := fun h => by
      obtain ⟨x, hx⟩ := σ₂.nonempty hT
      exact far S₂ h x hx (Or.inr hx)
    have ne12 : S₁ ≠ S₂ := fun h => by
      obtain ⟨x, hx⟩ := σ₁.nonempty hT
      exact disjoint_left.1 h12 hx (h ▸ hx)
    have ne1' : S₁ ∉ insert S₂ (G.erase S) := fun h =>
      (Finset.mem_insert.1 h).elim ne12 ne1
    set G₁ := insert S₁ (insert S₂ (G.erase S)) with hG₁
    have m₁ : ∀ R, R ∈ G₁ ↔ R = S₁ ∨ R = S₂ ∨ R ∈ G.erase S := fun R => by
      rw [hG₁, Finset.mem_insert, Finset.mem_insert]
    have card₁ : G₁.card = G.card + 1 := by
      rw [hG₁, Finset.card_insert_of_notMem ne1', Finset.card_insert_of_notMem ne2,
        Finset.card_erase_add_one hS]
    have fam : IsFam T G₁ ((X \ b.gap) ∪ b.lids) := by
      refine ⟨fun R hR => ?_, fun R hR R' hR' hne => ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
      · rcases (m₁ R).1 hR with rfl | rfl | h
        exacts [σ₁, σ₂, hG.sph R (Finset.mem_of_mem_erase h)]
      · rcases (m₁ R).1 hR with rfl | rfl | h <;> rcases (m₁ R').1 hR' with rfl | rfl | h'
        · exact absurd rfl hne
        · exact h12
        · exact disjoint_left.2 fun x hx hx' => far R' h' x hx' (Or.inl hx)
        · exact h12.symm
        · exact absurd rfl hne
        · exact disjoint_left.2 fun x hx hx' => far R' h' x hx' (Or.inr hx)
        · exact disjoint_left.2 fun x hx hx' => far R h x hx (Or.inl hx')
        · exact disjoint_left.2 fun x hx hx' => far R h x hx (Or.inr hx')
        · exact hG.disj R (Finset.mem_of_mem_erase h) R' (Finset.mem_of_mem_erase h') hne
      · have new : x ∈ (S.space \ b.gap) ∪ b.lids → ∃ R ∈ G₁, x ∈ R.space := fun h => by
          rw [← hun] at h
          rcases h with h | h
          exacts [⟨S₁, (m₁ _).2 (Or.inl rfl), h⟩, ⟨S₂, (m₁ _).2 (Or.inr (Or.inl rfl)), h⟩]
        rcases hx with ⟨hx, hg⟩ | hx
        · obtain ⟨R, hR, h⟩ := (hG.union x).1 hx
          by_cases e : R = S
          · exact new (Or.inl ⟨e ▸ h, hg⟩)
          · exact ⟨R, (m₁ _).2 (Or.inr (Or.inr (Finset.mem_erase.2 ⟨e, hR⟩))), h⟩
        · exact new (Or.inr hx)
      · rintro ⟨R, hR, hx⟩
        have old : x ∈ S₁.space ∪ S₂.space → x ∈ (X \ b.gap) ∪ b.lids := fun h => by
          rw [hun] at h
          exact h.imp_left fun h => ⟨SX h.1, h.2⟩
        rcases (m₁ R).1 hR with rfl | rfl | h
        · exact old (Or.inl hx)
        · exact old (Or.inr hx)
        · refine Or.inl ⟨(hG.union x).2 ⟨R, Finset.mem_of_mem_erase h, hx⟩, fun hg => ?_⟩
          obtain ⟨h2, h3⟩ := Finset.mem_erase.1 h
          exact disjoint_left.1 (hG.disj R h3 S hS h2) hx
            (hlat ⟨hg.1, hg.2.1.le, hg.2.2.le⟩)
    obtain ⟨G', hG', hcard, hL⟩ := multi_cut hT hTc hN1 hN hR hRN hc l
      (fun c hc' => hb c (List.mem_cons_of_mem _ hc')) _ G₁ fam
      (union_subset (sdiff_subset.trans hX) (lids_cyl.trans hbb.int)) hok
    refine ⟨G', hG', by rw [hcard, card₁, List.length_cons]; omega, fun L h => ?_⟩
    obtain ⟨ℓ, h1, h2⟩ := hL L h
    refine ⟨fun R => if R = S then bandConst N * (ℓ S₁ * ℓ S₂) else ℓ R, fun R hR => ?_, ?_⟩
    · by_cases e : R = S
      · subst e
        beta_reduce
        rw [if_pos rfl]
        exact hfill _ _ (h1 _ ((m₁ _).2 (Or.inl rfl))) (h1 _ ((m₁ _).2 (Or.inr (Or.inl rfl))))
      · beta_reduce
        rw [if_neg e]
        exact h1 R ((m₁ _).2 (Or.inr (Or.inr (Finset.mem_erase.2 ⟨e, hR⟩))))
    · rw [← Finset.mul_prod_erase _ _ hS, if_pos rfl,
        Finset.prod_congr rfl fun R hR => if_neg (Finset.ne_of_mem_erase hR)]
      rw [hG₁, Finset.prod_insert ne1', Finset.prod_insert ne2] at h2
      rw [List.length_cons, pow_succ]
      linear_combination bandConst N * h2

/-! ### Step 1 of the proof of Proposition 3.2 -/

namespace Staging

variable {σ : Staging} {N : ℝ} {C : Set (Sp 2)} {X : Set (Sp 3)}

theorem IsStaged.far (h : σ.IsStaged N C X) : ∀ {i j : ℕ}, i < j → j ≤ σ.n →
    σ.z i + 2 * σ.η < σ.z j := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro hj; have := h.gap i hj; linarith
  | succ j hij ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h.gap j hj
    have h3 := h.eta_pos
    linarith

theorem IsStaged.level_unique (h : σ.IsStaged N C X) {i j : ℕ} (hi : i ≤ σ.n) (hj : j ≤ σ.n)
    {t : ℝ} (h1 : σ.z i - σ.η ≤ t) (h2 : t ≤ σ.z i + σ.η) (h3 : σ.z j - σ.η ≤ t)
    (h4 : t ≤ σ.z j + σ.η) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'
  · have := h.far h' hj; linarith
  · exact h'
  · have := h.far h' hi; linarith

/-- A height in the cylinder of a curve is near its level. -/
theorem IsStaged.near (h : σ.IsStaged N C X) (p : (_ : ℕ) × Set (Sp 2)) {t : ℝ}
    (h1 : (σ.band p).lo ≤ t) (h2 : t ≤ (σ.band p).hi) :
    σ.z p.1 - σ.η < t ∧ t < σ.z p.1 + σ.η := by
  have h3 := width_lt h.eta_pos p.1 p.2
  have h4 : σ.z p.1 - σ.width p.1 p.2 ≤ t := h1
  have h5 : t ≤ σ.z p.1 + σ.width p.1 p.2 := h2
  constructor <;> linarith

theorem IsStaged.lat_sub (h : σ.IsStaged N C X) {p : (_ : ℕ) × Set (Sp 2)} (hp : p ∈ σ.idx) :
    (σ.band p).lat ⊆ X := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_idx.1 hp
  obtain ⟨h3, h4⟩ := h.near p hx.2.1 hx.2.2
  exact (h.level p.1 h1 x h3.le h4.le).2 ⟨p.2, h2, hx.1⟩

theorem lids_height {p : (_ : ℕ) × Set (Sp 2)} {x : Sp 3} (hη : 0 < σ.η)
    (hx : x ∈ (σ.band p).lids) : (σ.band p).lo ≤ x 2 ∧ x 2 ≤ (σ.band p).hi := by
  have h1 := width_pos hη p.1 p.2
  have h2 : (σ.band p).lo ≤ (σ.band p).hi := by
    change σ.z p.1 - σ.width p.1 p.2 ≤ σ.z p.1 + σ.width p.1 p.2
    linarith
  rcases hx.2 with h | h
  exacts [⟨h.ge, h.trans_le h2⟩, ⟨h2.trans h.ge, h.le⟩]

/-- Two curves, treated in the order of the depths. -/
theorem IsStaged.pair (h : σ.IsStaged N C X) {p q : (_ : ℕ) × Set (Sp 2)} (hp : p ∈ σ.idx)
    (hq : q ∈ σ.idx) (hne : p ≠ q) (hd : σ.depth p.1 p.2 ≤ σ.depth q.1 q.2) :
    Disjoint (σ.band p).lids (σ.band q).cyl ∧ Disjoint (σ.band q).lat (σ.band p).gap := by
  obtain ⟨hp1, hp2⟩ := mem_idx.1 hp
  obtain ⟨hq1, hq2⟩ := mem_idx.1 hq
  have same : ∀ t : ℝ, (σ.band p).lo ≤ t → t ≤ (σ.band p).hi → (σ.band q).lo ≤ t →
      t ≤ (σ.band q).hi → p.1 = q.1 := by
    intro t a1 a2 a3 a4
    obtain ⟨b1, b2⟩ := h.near p a1 a2
    obtain ⟨b3, b4⟩ := h.near q a3 a4
    exact h.level_unique hp1 hq1 b1.le b2.le b3.le b4.le
  obtain ⟨i, P⟩ := p
  obtain ⟨j, Q⟩ := q
  constructor
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨a1, a2⟩ := lids_height h.eta_pos hx
    obtain rfl : i = j := same _ a1 a2 hx'.2.1 hx'.2.2
    have hPQ : P ≠ Q := fun e => hne (by rw [e])
    have dP := h.disc i hp1 P hp2
    have dQ := h.disc i hp1 Q hq2
    have dis := h.disj i hp1 Q hq2 P hp2 hPQ.symm
    rcases hd.lt_or_eq with hlt | heq
    · -- the bases are above and below the cylinder
      have w := width_anti h.eta_pos hlt
      have b1 : σ.z i - σ.width i Q ≤ x 2 := hx'.2.1
      have b2 : x 2 ≤ σ.z i + σ.width i Q := hx'.2.2
      have b3 : x 2 = σ.z i - σ.width i P ∨ x 2 = σ.z i + σ.width i P := hx.2
      have w : σ.width i Q < σ.width i P := w
      rcases b3 with b3 | b3 <;> linarith
    · have heq : σ.depth i P = σ.depth i Q := heq
      exact disjoint_left.1 (dP.disjoint dQ dis (fun k => (depth_lt dQ hq2 k).ne' heq)
        fun k => (depth_lt dP hp2 k).ne heq) hx.1 hx'.1
  · rw [disjoint_left]
    intro x hx hx'
    obtain rfl : i = j := same _ hx'.2.1.le hx'.2.2.le hx.2.1 hx.2.2
    exact disjoint_left.1 (h.disj i hp1 P hp2 Q hq2 fun e => hne (by rw [e])) hx'.1 hx.1

/-- A curve inside the disc of `q` is treated before `q`, and its wall is longer. -/
theorem IsStaged.inner (h : σ.IsStaged N C X) {q : (_ : ℕ) × Set (Sp 2)} (hq : q ∈ σ.idx)
    {x : Sp 3} (hx : x ∈ X) (hxq : x ∈ (σ.band q).cyl) : x ∈ (σ.band q).lat ∨
      ∃ p ∈ σ.idx, σ.depth p.1 p.2 < σ.depth q.1 q.2 ∧ x ∈ (σ.band p).gap := by
  obtain ⟨hq1, hq2⟩ := mem_idx.1 hq
  obtain ⟨a1, a2⟩ := h.near q hxq.2.1 hxq.2.2
  obtain ⟨j, Q⟩ := q
  obtain ⟨P, hP, hxP⟩ := (h.level j hq1 x a1.le a2.le).1 hx
  by_cases e : P = Q
  · exact Or.inl ⟨e ▸ hxP, hxq.2⟩
  have hd := depth_lt (h.disc j hq1 P hP) hP ((h.disc j hq1 Q hq2).sub_interior
    (h.disc j hq1 P hP) (h.disj j hq1 P hP Q hq2 e) hxP hxq.1)
  have w := width_anti h.eta_pos hd
  have b1 : σ.z j - σ.width j Q ≤ x 2 := hxq.2.1
  have b2 : x 2 ≤ σ.z j + σ.width j Q := hxq.2.2
  refine Or.inr ⟨⟨j, P⟩, mem_idx.2 ⟨hq1, hP⟩, hd, hxP, ?_, ?_⟩
  · change σ.z j - σ.width j P < x 2; linarith
  · change x 2 < σ.z j + σ.width j P; linarith

/-- The number of curves is at most the number of simplices of `T`. -/
theorem IsStaged.card_idx (h : σ.IsStaged N C X) (hT : T.faces.Finite) (ha : σ.Adapted T) :
    σ.idx.card ≤ T.faces.ncard := by
  classical
  have ex : ∀ p ∈ σ.idx, ∃ s ∈ T.faces, hor (bar s) ∈ frontier p.2 ∧
      bar s 2 = (σ.band p).hi := by
    intro p hp
    obtain ⟨U, c, dU, -, hc⟩ := (ha p hp).top
    obtain ⟨e, he, -⟩ := dU.exists_edge (hT.subset dU.sub)
    have h1 := bar_mem_space he
    rw [hc] at h1
    exact ⟨e, dU.sub (dU.bdSub he), h1⟩
  choose! f hf using ex
  rw [ncard_eq_toFinset_card _ hT]
  refine Finset.card_le_card_of_injOn f (fun p hp => hT.mem_toFinset.2 (hf p hp).1) ?_
  intro p hp q hq e
  obtain ⟨-, a1, a2⟩ := hf p hp
  obtain ⟨-, b1, b2⟩ := hf q hq
  rw [← e] at b1 b2
  obtain ⟨hp1, hp2⟩ := mem_idx.1 hp
  obtain ⟨hq1, hq2⟩ := mem_idx.1 hq
  obtain ⟨c1, c2⟩ := h.near p (a2 ▸ (ha p hp).lt.le) a2.le
  obtain ⟨c3, c4⟩ := h.near q (b2 ▸ (ha q hq).lt.le) b2.le
  have hij := h.level_unique hp1 hq1 c1.le c2.le c3.le c4.le
  obtain ⟨i, P⟩ := p
  obtain ⟨j, Q⟩ := q
  obtain rfl : i = j := hij
  by_contra hne
  exact disjoint_left.1 (h.disj i hp1 P hp2 Q hq2 fun e => hne (by rw [e])) a1 b1

/-- After the cuts, the surface does not meet the levels, and it is between the first one and the
last one. -/
theorem IsStaged.avoid (h : σ.IsStaged N C X) {x : Sp 3}
    (hx : (x ∈ X ∧ ∀ p ∈ σ.idx, x ∉ (σ.band p).gap) ∨ ∃ p ∈ σ.idx, x ∈ (σ.band p).lids) :
    (∀ i ≤ σ.n, x 2 ≠ σ.z i) ∧ σ.z 0 < x 2 ∧ x 2 < σ.z σ.n := by
  have hη := h.eta_pos
  rcases hx with ⟨hx, hg⟩ | ⟨p, hp, hx⟩
  · obtain ⟨h1, h2⟩ := h.range x hx
    refine ⟨fun i hi e => ?_, by linarith, by linarith⟩
    obtain ⟨P, hP, hxP⟩ := (h.level i hi x (by linarith) (by linarith)).1 hx
    have w := width_pos hη i P
    refine hg ⟨i, P⟩ (mem_idx.2 ⟨hi, hP⟩) ⟨hxP, ?_, ?_⟩
    · change σ.z i - σ.width i P < x 2; linarith
    · change x 2 < σ.z i + σ.width i P; linarith
  · obtain ⟨hp1, hp2⟩ := mem_idx.1 hp
    obtain ⟨a1, a2⟩ := lids_height hη hx
    obtain ⟨b1, b2⟩ := h.near p a1 a2
    obtain ⟨i, P⟩ := p
    have w := width_pos hη i P
    -- a point of the curve
    obtain ⟨w', hw'⟩ := (h.disc i hp1 P hp2).frontier_nonempty
    have h3 : emb (pt w' (σ.z i)) ∈ X := (h.level i hp1 _
      (by change σ.z i - σ.η ≤ σ.z i; linarith) (by change σ.z i ≤ σ.z i + σ.η; linarith)).2
      ⟨P, hp2, by rw [hor_emb]; exact hw'⟩
    obtain ⟨h4, h5⟩ := h.range _ h3
    have h4 : σ.z 0 + σ.η < σ.z i := h4
    have h5 : σ.z i < σ.z σ.n - σ.η := h5
    have b1 : σ.z i - σ.η < x 2 := b1
    have b2 : x 2 < σ.z i + σ.η := b2
    refine ⟨fun j hj e => ?_, by linarith, by linarith⟩
    obtain rfl := h.level_unique hp1 hj b1.le b2.le (by linarith) (by linarith)
    have h6 : x 2 = σ.z i - σ.width i P ∨ x 2 = σ.z i + σ.width i P := hx.2
    rcases h6 with h6 | h6 <;> linarith

/-- A connected set that does not meet the levels is between two consecutive levels. -/
theorem slab_of {A : Set (Sp 3)} (hA : IsPreconnected A) (hne : A.Nonempty)
    (h : ∀ x ∈ A, (∀ i ≤ σ.n, x 2 ≠ σ.z i) ∧ σ.z 0 < x 2 ∧ x 2 < σ.z σ.n) :
    ∃ i < σ.n, ∀ x ∈ A, σ.z i < x 2 ∧ x 2 < σ.z (i + 1) := by
  classical
  obtain ⟨x, hx⟩ := hne
  have side : ∀ i ≤ σ.n, ∀ y ∈ A, (σ.z i < x 2 → σ.z i < y 2) ∧ (x 2 < σ.z i → y 2 < σ.z i) := by
    intro i hi y hy
    have hc : ContinuousOn (fun w : Sp 3 => w 2) A := (continuous_apply 2).continuousOn
    constructor <;> intro h1 <;> by_contra! h2
    · obtain ⟨w, hw, e⟩ := hA.intermediate_value hy hx hc ⟨h2, h1.le⟩
      exact (h w hw).1 i hi e
    · obtain ⟨w, hw, e⟩ := hA.intermediate_value hx hy hc ⟨h1.le, h2⟩
      exact (h w hw).1 i hi e
  have ex : ∃ k, k ≤ σ.n ∧ x 2 < σ.z k := ⟨σ.n, le_rfl, (h x hx).2.2⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec ex
  obtain ⟨i, hi⟩ : ∃ i, Nat.find ex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0] at h2
    exact lt_asymm h2 (h x hx).2.1
  rw [hi] at h1 h2
  have h3 : σ.z i < x 2 := by
    have h4 := Nat.find_min ex (m := i) (by omega)
    have h5 : ¬ x 2 < σ.z i := fun h' => h4 ⟨by omega, h'⟩
    exact (not_lt.1 h5).lt_of_ne ((h x hx).1 i (by omega)).symm
  exact ⟨i, h1, fun y hy => ⟨(side i (by omega) y hy).1 h3, (side (i + 1) h1 y hy).2 h2⟩⟩

end Staging

open Staging

/-- **Step 1 of the proof of Proposition 3.2 of [Alex].** A staged sphere is cut into `k + 1`
disjoint spheres, where `k` is the number of curves. Each of them is between two consecutive
levels. -/
theorem staged_cut {σ : Staging} {N R₀ : ℝ} {C : Set (Sp 2)} (hT : T.faces.Finite)
    (hTc : IsPreconnected T.spaceᶜ) (hN1 : 1 ≤ N) (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R₀)
    (hRN : R₀ ≤ Real.exp N) (hc : ∀ s ∈ T.faces, Ctrl T R₀ s) (hS : IsSphCx T S)
    (hSi : S.space ⊆ interior T.space) (h : σ.IsStaged N C S.space) (ha : σ.Adapted T) :
    σ.idx.card ≤ T.faces.ncard ∧ ∃ G : Finset (SimplicialComplex ℝ (Sp 3)),
      G.card = σ.idx.card + 1 ∧
      IsFam T G ((S.space \ ⋃ p ∈ σ.idx, (σ.band p).gap) ∪ ⋃ p ∈ σ.idx, (σ.band p).lids) ∧
      (∀ R ∈ G, ∃ i < σ.n, ∀ x ∈ R.space, σ.z i < x 2 ∧ x 2 < σ.z (i + 1)) ∧
      ∀ L : SimplicialComplex ℝ (Sp 3) → ℝ,
        (∀ R ∈ G, Filled (Dbl ℝ) (bdConst N) (L R) (inside R.space) R.space) →
        Filled (Dbl ℝ) (bdConst N) (bandConst N ^ σ.idx.card * ∏ R ∈ G, L R)
          (inside S.space) S.space := by
  classical
  refine ⟨h.card_idx hT ha, ?_⟩
  -- the curves in the order of the depths
  let r : ((_ : ℕ) × Set (Sp 2)) → ((_ : ℕ) × Set (Sp 2)) → Prop :=
    fun p q => σ.depth p.1 p.2 ≤ σ.depth q.1 q.2
  have : Std.Total r := ⟨fun p q => le_total (σ.depth p.1 p.2) (σ.depth q.1 q.2)⟩
  have : IsTrans _ r := ⟨fun p q s h1 h2 => le_trans (α := ℕ) h1 h2⟩
  set l := σ.idx.toList.insertionSort r with hl
  have perm : l.Perm σ.idx.toList := List.perm_insertionSort r _
  have ml : ∀ p, p ∈ l ↔ p ∈ σ.idx := fun p => perm.mem_iff.trans Finset.mem_toList
  have nd : l.Nodup := perm.nodup_iff.2 σ.idx.nodup_toList
  have len : l.length = σ.idx.card := perm.length_eq.trans (Finset.length_toList _)
  have srt : l.Pairwise r := List.pairwise_insertionSort r _
  have hpair : (l.map σ.band).Pairwise
      (fun b b' => Disjoint b.lids b'.cyl ∧ Disjoint b'.lat b.gap) := by
    rw [List.pairwise_map]
    refine (List.pairwise_and_iff.2 ⟨srt, nd⟩).imp_of_mem fun hp hq hpq => ?_
    exact h.pair ((ml _).1 hp) ((ml _).1 hq) hpq.2 hpq.1
  have closed : ∀ b ∈ l.map σ.band, IsClosed b.P := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    exact (ha p ((ml p).1 hp)).disc.isCompact.isClosed
  have ok : CutOk (l.map σ.band) S.space := by
    refine cutOk_of _ _ hpair (fun b hb => ?_) (fun b hb x hx => ⟨(closed b hb).frontier_subset
      hx.1, hx.2⟩) fun l₁ b l₂ e x hx hxb => ?_
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      exact h.lat_sub ((ml p).1 hp)
    · obtain ⟨m₁, m', e1, rfl, e2⟩ := List.map_eq_append_iff.1 e
      obtain ⟨q, m₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e2
      have hq : q ∈ σ.idx := (ml q).1 (e1 ▸ List.mem_append_right _ List.mem_cons_self)
      rcases h.inner hq hx hxb with h1 | ⟨p, hp, hd, hg⟩
      · exact Or.inl h1
      · refine Or.inr ⟨σ.band p, List.mem_map_of_mem ?_, hg⟩
        have h2 : p ∈ m₁ ++ q :: m₂ := e1 ▸ (ml p).2 hp
        rw [e1] at srt
        have h3 := (List.pairwise_append.1 srt).2.1
        rcases List.mem_append.1 h2 with h2 | h2
        · exact h2
        · exfalso
          rcases List.mem_cons.1 h2 with rfl | h2
          · exact lt_irrefl _ hd
          · exact absurd ((List.pairwise_cons.1 h3).1 p h2) (not_le.2 hd)
  have fam : IsFam T {S} S.space :=
    ⟨fun R hR => Finset.mem_singleton.1 hR ▸ hS, fun R hR R' hR' hne =>
      absurd ((Finset.mem_singleton.1 hR).trans (Finset.mem_singleton.1 hR').symm) hne,
      fun x => by simp⟩
  obtain ⟨G, hG, hcard, hL⟩ := multi_cut hT hTc hN1 hN hR hRN hc (l.map σ.band) (fun b hb => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
    exact ha p ((ml p).1 hp)) S.space {S} fam hSi ok
  have mem : ∀ x, x ∈ cutAll (l.map σ.band) S.space ↔
      (x ∈ S.space ∧ ∀ p ∈ σ.idx, x ∉ (σ.band p).gap) ∨ ∃ p ∈ σ.idx, x ∈ (σ.band p).lids := by
    intro x
    rw [mem_cutAll _ closed (hpair.imp fun h => h.1)]
    refine or_congr (and_congr_right fun _ => ?_) ⟨?_, ?_⟩
    · rw [List.forall_mem_map]; exact forall_congr' fun p => by rw [ml]
    · rintro ⟨b, hb, h⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      exact ⟨p, (ml p).1 hp, h⟩
    · rintro ⟨p, hp, h⟩; exact ⟨_, List.mem_map_of_mem ((ml p).2 hp), h⟩
  have hun : cutAll (l.map σ.band) S.space =
      (S.space \ ⋃ p ∈ σ.idx, (σ.band p).gap) ∪ ⋃ p ∈ σ.idx, (σ.band p).lids := by
    ext x
    rw [mem]
    simp only [mem_union, mem_sdiff, mem_iUnion, exists_prop, not_exists, not_and]
  rw [Finset.card_singleton, List.length_map, len] at hcard
  refine ⟨G, by omega, hun ▸ hG, fun R hR => ?_, fun L hf => ?_⟩
  · exact slab_of ((hG.sph R hR).isPreconnected hT) ((hG.sph R hR).nonempty hT) fun x hx =>
      h.avoid ((mem x).1 ((hG.union x).2 ⟨R, hR, hx⟩))
  · obtain ⟨ℓ, h1, h2⟩ := hL L hf
    rw [Finset.prod_singleton, List.length_map, len] at h2
    exact h2 ▸ h1 S (Finset.mem_singleton_self S)

end DetCofPos.Alexander
