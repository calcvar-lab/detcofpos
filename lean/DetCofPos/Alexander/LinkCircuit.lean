import DetCofPos.Alexander.LinkCx
import DetCofPos.Alexander.Disc

/-!
# The boundary of a link is a simple closed curve

* `link_circuit`: let `σ` be a simplex of a triangulated disc `F`. The edges opposite to `σ` in the
  triangles that contain `σ` do not contain a proper nonempty even subset.
* `exists_two_tetra`, `link_two`: in a complex `T` of `ℝ³`, if the barycentre of `σ` is in the
  interior of `T.space`, a triangle that contains `σ` is in two tetrahedra of `T`, and an edge of
  `linkCx T σ` is in exactly two triangles of `linkCx T σ`.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

section disc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {F : SimplicialComplex ℝ E} (hF : F.faces.Finite)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- An even set that contains one of at most two edges at `x` contains both. -/
theorem even_closed {Z Z' : Finset (Finset E)} (hZ : Z' ⊆ Z)
    (heven : ∀ x, Even {e ∈ Z' | x ∈ e}.card) {x : E} (h2 : {e ∈ Z | x ∈ e}.card ≤ 2)
    {e e' : Finset E} (he : e ∈ Z') (hx : x ∈ e) (he' : e' ∈ Z) (hx' : x ∈ e') : e' ∈ Z' := by
  have h1 : 0 < {e ∈ Z' | x ∈ e}.card := Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hx⟩⟩
  obtain ⟨k, hk⟩ := heven x
  have h3 := Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter (fun e => x ∈ e) hZ)
    (by omega)
  exact (Finset.mem_filter.1 (h3 ▸ Finset.mem_filter.2 ⟨he', hx'⟩ :
    e' ∈ Finset.filter (fun e => x ∈ e) Z')).1

theorem link_circuit (C : SqChart F.space) {σ : Finset E} (hσ : σ ∈ F.faces)
    {Z Z' : Finset (Finset E)}
    (hZ : ∀ e, e ∈ Z ↔ e.card = 2 ∧ ¬ σ ⊆ e ∧ ∃ τ ∈ triSet hF, σ ⊆ τ ∧ e ⊆ τ) (hZ' : Z' ⊆ Z)
    (heven : ∀ x, Even {e ∈ Z' | x ∈ e}.card) (hne : Z'.Nonempty) : Z' = Z := by
  have hσ3 := C.card_le_three hσ
  have hσ0 := (F.nonempty_of_mem_faces hσ).card_pos
  obtain ⟨e₀, he₀⟩ := hne
  -- a triangle that contains `σ` and `e` is their union
  have huni : ∀ e τ : Finset E, e.card = 2 → ¬ σ ⊆ e → τ.card = 3 → σ ⊆ τ → e ⊆ τ →
      e ∪ σ = τ := by
    intro e τ h1 h2 h3 h4 h5
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset h5 h4) ?_
    have : e.card < (e ∪ σ).card := Finset.card_lt_card
      ⟨Finset.subset_union_left, fun h => h2 (Finset.subset_union_right.trans h)⟩
    omega
  have hedge : ∀ {a b : E}, a ≠ b → ∀ τ ∈ triSet hF, a ∈ τ → b ∈ τ → {a, b} ∈ edgeSet hF :=
    fun hab τ hτ ha hb => edge_of_triangle hF hτ ha hb hab.symm
  have key : (∀ x, {e ∈ Z | x ∈ e}.card ≤ 2) ∧
      ((∀ e ∈ Z', ∀ x ∈ e, ∀ e' ∈ Z, x ∈ e' → e' ∈ Z') → ∀ e ∈ Z, e ∈ Z') := by
    obtain h1 | h1 | h1 : σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 := by omega
    · -- a vertex
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      have hv : ∀ e ∈ Z, v ∉ e := fun e he h => ((hZ e).1 he).2.1 (by simpa using h)
      constructor
      · intro x
        rcases Finset.eq_empty_or_nonempty {e ∈ Z | x ∈ e} with h | ⟨e, he⟩
        · rw [h]; simp
        obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
        obtain ⟨-, -, τ, hτ, hvτ, heτ⟩ := (hZ e).1 he
        have hvx : v ≠ x := fun h => hv e he (h ▸ hxe)
        have h3 := hedge hvx τ hτ (by simpa using hvτ) (heτ hxe)
        have h4 : (trisOf hF {v, x}).card ≤ 2 := by
          rcases C.card_trisOf hF h3 with h | h <;> omega
        refine le_trans (Finset.card_le_card_of_injOn (fun e => insert v e) ?_ ?_) h4
        · intro e' he'
          obtain ⟨he', hxe'⟩ := Finset.mem_filter.1 he'
          obtain ⟨h5, h6, τ', hτ', hvτ', heτ'⟩ := (hZ e').1 he'
          have h7 := huni e' τ' h5 h6 ((mem_triSet hF).1 hτ').2 hvτ' heτ'
          have h8 : insert v e' = τ' := by rw [← h7]; ext; simp
          refine Finset.mem_coe.2 ((mem_trisOf hF).2 ⟨by dsimp only; rwa [h8], ?_⟩)
          exact pair_subset (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hxe')
        · intro e' he' e'' he'' h
          have h5 := hv e' (Finset.mem_filter.1 he').1
          have h6 := hv e'' (Finset.mem_filter.1 he'').1
          have h : insert v e' = insert v e'' := h
          rw [← Finset.erase_insert h5, h, Finset.erase_insert h6]
      · intro hcl e he
        have hlink : ∀ t ∈ F.faces, v ∈ t → ∀ u ∈ t, ∀ w ∈ t, u ≠ v → w ≠ v →
            u ∈ {x | ∃ e ∈ Z', x ∈ e} → w ∈ {x | ∃ e ∈ Z', x ∈ e} := by
          rintro t ht hvt u hut w hwt huv hwv ⟨e₁, h3, h4⟩
          rcases eq_or_ne u w with rfl | huw
          · exact ⟨e₁, h3, h4⟩
          have h5 : ({v, u, w} : Finset E) ⊆ t := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> assumption
          have h6 : ({v, u, w} : Finset E) ∈ triSet hF := (mem_triSet hF).2
            ⟨F.down_closed ht h5 (by simp), card_triple huv.symm hwv.symm huw⟩
          refine ⟨{u, w}, hcl e₁ h3 u h4 _ ((hZ _).2 ⟨Finset.card_pair huw, ?_, _, h6, by simp,
            by intro y; simp; tauto⟩) (by simp), by simp⟩
          simp [huv.symm, hwv.symm]
        have hends : ∀ e ∈ Z, ∀ x ∈ e, {v, x} ∈ F.faces ∧ x ≠ v := by
          intro e he x hx
          obtain ⟨-, -, τ, hτ, hvτ, heτ⟩ := (hZ e).1 he
          have hxv : x ≠ v := fun h => hv e he (h ▸ hx)
          exact ⟨((mem_edgeSet hF).1 (hedge hxv.symm τ hτ (by simpa using hvτ) (heτ hx))).1, hxv⟩
        obtain ⟨u₁, hu₁⟩ : e₀.Nonempty := Finset.card_pos.1 (by
          rw [((hZ e₀).1 (hZ' he₀)).1]; norm_num)
        obtain ⟨u₂, hu₂⟩ : e.Nonempty := Finset.card_pos.1 (by rw [((hZ e).1 he).1]; norm_num)
        obtain ⟨a1, a2⟩ := hends e₀ (hZ' he₀) u₁ hu₁
        obtain ⟨b1, b2⟩ := hends e he u₂ hu₂
        obtain ⟨e₁, h3, h4⟩ := C.link hF hlink a1 a2 ⟨e₀, he₀, hu₁⟩ b1 b2
        exact hcl e₁ h3 u₂ h4 e he hu₂
    · -- an edge
      have hσE : σ ∈ edgeSet hF := (mem_edgeSet hF).2 ⟨hσ, h1⟩
      -- the edges of `Z`: one vertex of `σ` is missing
      have hshape : ∀ e ∈ Z, ∃ a ∈ σ, a ∉ e ∧ e = (e ∪ σ).erase a ∧ e ∪ σ ∈ triSet hF := by
        intro e he
        obtain ⟨h5, h6, τ, hτ, hστ, heτ⟩ := (hZ e).1 he
        have h7 := huni e τ h5 h6 ((mem_triSet hF).1 hτ).2 hστ heτ
        obtain ⟨a, ha, hae⟩ := Finset.not_subset.1 h6
        refine ⟨a, ha, hae, ?_, h7 ▸ hτ⟩
        refine Finset.eq_of_subset_of_card_le (fun y hy => Finset.mem_erase.2
          ⟨fun h => hae (h ▸ hy), Finset.mem_union_left _ hy⟩) ?_
        rw [Finset.card_erase_of_mem (Finset.mem_union_right _ ha), h7,
          ((mem_triSet hF).1 hτ).2, h5]
      constructor
      · intro x
        by_cases hx : x ∈ σ
        · have h4 : (trisOf hF σ).card ≤ 2 := by
            rcases C.card_trisOf hF hσE with h | h <;> omega
          refine le_trans (Finset.card_le_card_of_injOn (fun e => e ∪ σ) ?_ ?_) h4
          · intro e he
            obtain ⟨a, -, -, -, h⟩ := hshape e (Finset.mem_filter.1 he).1
            exact Finset.mem_coe.2 ((mem_trisOf hF).2 ⟨h, Finset.subset_union_right⟩)
          · intro e he e' he' h
            obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
            obtain ⟨he', hxe'⟩ := Finset.mem_filter.1 he'
            obtain ⟨a, ha, hae, h5, -⟩ := hshape e he
            obtain ⟨b, hb, hbe, h6, -⟩ := hshape e' he'
            have h : e ∪ σ = e' ∪ σ := h
            have hab : a = b := by
              have h7 : (σ.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, h1]
              obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h7
              have h8 : a ∈ σ.erase x := Finset.mem_erase.2 ⟨fun h => hae (h ▸ hxe), ha⟩
              have h9 : b ∈ σ.erase x := Finset.mem_erase.2 ⟨fun h => hbe (h ▸ hxe'), hb⟩
              rw [hy, Finset.mem_singleton] at h8 h9
              rw [h8, h9]
            rw [h5, h6, h, hab]
        · rcases Finset.eq_empty_or_nonempty {e ∈ Z | x ∈ e} with h | ⟨e, he⟩
          · rw [h]; simp
          obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
          have hins : ∀ e ∈ Z, x ∈ e → e ∪ σ = insert x σ := by
            intro e he hxe
            obtain ⟨-, -, -, -, h⟩ := hshape e he
            refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset
              (Finset.mem_union_left _ hxe) Finset.subset_union_right) ?_).symm
            rw [((mem_triSet hF).1 h).2, Finset.card_insert_of_notMem hx, h1]
          have ht : insert x σ ∈ triSet hF := by
            obtain ⟨-, -, -, -, h⟩ := hshape e he
            rwa [hins e he hxe] at h
          rw [← card_edges_at hF ht (Finset.mem_insert_self x σ)]
          refine Finset.card_le_card fun e' he' => ?_
          obtain ⟨he', hxe'⟩ := Finset.mem_filter.1 he'
          have h5 : e' ⊆ insert x σ := by rw [← hins e' he' hxe']; exact Finset.subset_union_left
          have h6 := (hZ e').1 he'
          exact Finset.mem_filter.2 ⟨(mem_edgeSet hF).2 ⟨F.down_closed ((mem_triSet hF).1 ht).1 h5
            ⟨x, hxe'⟩, h6.1⟩, hxe', h5⟩
      · intro hcl e he
        obtain ⟨a, ha, hae, h5, h6⟩ := hshape e he
        obtain ⟨b, hb, hbe, h7, h8⟩ := hshape e₀ (hZ' he₀)
        have h10 := ((mem_triSet hF).1 h8).2
        have h12 := ((mem_triSet hF).1 h6).2
        -- the vertex of `σ` in `e`
        obtain ⟨a', ha', haa'⟩ := Finset.exists_mem_ne (by omega : 1 < σ.card) a
        have ha'e : a' ∈ e := by
          rw [h5]; exact Finset.mem_erase.2 ⟨haa', Finset.mem_union_right _ ha'⟩
        by_cases hb' : a' = b
        · -- pass by the other edge of the triangle of `e₀`
          obtain ⟨c, hc, hcσ⟩ : ∃ c ∈ e₀ ∪ σ, c ∉ σ := by
            by_contra! hcon
            have := Finset.card_le_card hcon
            omega
          have hce : c ∈ e₀ := (Finset.mem_union.1 hc).resolve_right hcσ
          have h11 : (e₀ ∪ σ).erase a ∈ Z := by
            refine (hZ _).2 ⟨by rw [Finset.card_erase_of_mem (Finset.mem_union_right _ ha), h10],
              fun h => Finset.notMem_erase a _ (h ha), _, h8, Finset.subset_union_right,
              Finset.erase_subset _ _⟩
          have h13 := hcl e₀ he₀ c hce _ h11
            (Finset.mem_erase.2 ⟨fun h => hcσ (h ▸ ha), hc⟩)
          exact hcl _ h13 a' (Finset.mem_erase.2 ⟨haa', Finset.mem_union_right _ ha'⟩) e he ha'e
        · refine hcl e₀ he₀ a' ?_ e he ha'e
          rw [h7]; exact Finset.mem_erase.2 ⟨hb', Finset.mem_union_right _ ha'⟩
    · -- a triangle
      have hσT : σ ∈ triSet hF := (mem_triSet hF).2 ⟨hσ, h1⟩
      have hsub : ∀ e ∈ Z, e ⊆ σ := by
        intro e he
        obtain ⟨-, -, τ, hτ, hστ, heτ⟩ := (hZ e).1 he
        rw [Finset.eq_of_subset_of_card_le hστ (by rw [h1, ((mem_triSet hF).1 hτ).2])]
        exact heτ
      constructor
      · intro x
        rcases Finset.eq_empty_or_nonempty {e ∈ Z | x ∈ e} with h | ⟨e, he⟩
        · rw [h]; simp
        obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
        rw [← card_edges_at hF hσT (hsub e he hxe)]
        refine Finset.card_le_card fun e' he' => ?_
        obtain ⟨he', hxe'⟩ := Finset.mem_filter.1 he'
        exact Finset.mem_filter.2 ⟨(mem_edgeSet hF).2 ⟨F.down_closed hσ (hsub e' he') ⟨x, hxe'⟩,
          ((hZ e').1 he').1⟩, hxe', hsub e' he'⟩
      · intro hcl e he
        obtain ⟨x, hx, hx'⟩ := exists_common (hsub e₀ (hZ' he₀)) (hsub e he) h1
          ((hZ e₀).1 (hZ' he₀)).1 ((hZ e).1 he).1
        exact hcl e₀ he₀ x hx e he hx'
  exact Finset.Subset.antisymm hZ' fun e he => key.2 (fun e₁ h1 x hx e₂ h2 hx' =>
    even_closed hZ' heven (key.1 x) h1 hx h2 hx') e he

end disc

/-! ### The tetrahedra around a triangle -/

variable {T : SimplicialComplex ℝ (Sp 3)} {σ τ : Finset (Sp 3)}

theorem exists_two_tetra (hT : T.faces.Finite) (hσ : σ ∈ T.faces) (hc : bar σ ∈ interior T.space)
    (hτ : τ ∈ T.faces) (h3 : τ.card = 3) (hστ : σ ⊆ τ) :
    ∃ s ∈ T.faces, ∃ s' ∈ T.faces, s ≠ s' ∧ s.card = 4 ∧ s'.card = 4 ∧ τ ⊆ s ∧ τ ⊆ s' := by
  have hτn := T.nonempty_of_mem_faces hτ
  have hcτ := hull_mono hστ (bar_mem (T.nonempty_of_mem_faces hσ))
  -- a point of the interior of the triangle near `bar σ`
  obtain ⟨z, hz, hzτ, hzpos⟩ : ∃ z ∈ interior T.space, z ∈ convexHull ℝ (τ : Set (Sp 3)) ∧
      ∀ u ∈ τ, 0 < coord T z u := by
    have h1 : Tendsto (fun d : ℝ => (1 - d) • bar σ + d • bar τ) (𝓝[>] 0) (𝓝 (bar σ)) := by
      have h2 : Continuous fun d : ℝ => (1 - d) • bar σ + d • bar τ := by fun_prop
      have h3 := h2.tendsto 0
      rw [sub_zero, one_smul, zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨d, hd, hd0, hd1⟩ := ((h1.eventually (isOpen_interior.mem_nhds hc)).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    refine ⟨_, hd, convex_convexHull ℝ _ hcτ (bar_mem hτn) (by linarith) hd0.le (by ring),
      fun u hu => ?_⟩
    rw [coord_combo hτ hcτ (bar_mem hτn) (by linarith) hd0.le (by ring), coord_bar hτ hu]
    have h4 : (0 : ℝ) < (τ.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hτn.card_pos)
    have := mul_nonneg (by linarith : 0 ≤ 1 - d) (coord_nonneg T (bar σ) u)
    have := mul_pos hd0 h4
    linarith
  -- a direction that is not parallel to the triangle
  obtain ⟨ν, hν⟩ : ∃ ν, ν ∉ vectorSpan ℝ (τ : Set (Sp 3)) := by
    by_contra! hcon
    have h1 : vectorSpan ℝ (τ : Set (Sp 3)) = ⊤ := by
      rw [eq_top_iff]; exact fun x _ => hcon x
    have h2 := (T.indep hτ).finrank_vectorSpan (n := 2) (by rw [Fintype.card_coe, h3])
    have h4 : vectorSpan ℝ (range ((↑) : τ → Sp 3)) = ⊤ := by rw [Subtype.range_coe]; exact h1
    rw [h4, finrank_top] at h2
    simp at h2
  have hspan : ∀ (ε : ℝ) (μ : Sp 3), ε ≠ 0 → μ ∉ vectorSpan ℝ (τ : Set (Sp 3)) →
      z + ε • μ ∉ convexHull ℝ (τ : Set (Sp 3)) := by
    intro ε μ hε hμ h
    have h1 := vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (convexHull_subset_affineSpan _ h) (convexHull_subset_affineSpan _ hzτ)
    rw [vsub_eq_sub, add_sub_cancel_left] at h1
    exact hμ ((Submodule.smul_mem_iff _ hε).1 h1)
  have hdir : ∀ μ ∉ vectorSpan ℝ (τ : Set (Sp 3)), ∃ s ∈ T.faces, s.card = 4 ∧ τ ⊆ s ∧
      ∃ ε : ℝ, 0 < ε ∧ z + ε • μ ∈ convexHull ℝ (s : Set (Sp 3)) := by
    intro μ hμ
    have h1 : Tendsto (fun ε : ℝ => z + ε • μ) (𝓝[>] 0) (𝓝 z) := by
      have h2 : Continuous fun ε : ℝ => z + ε • μ := by fun_prop
      have h3 := h2.tendsto 0
      rw [zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s ∈ T.faces, z + ε • μ ∈ convexHull ℝ (s : Set (Sp 3)) := by
      filter_upwards [h1.eventually (mem_interior_iff_mem_nhds.1 hz)] with ε hε
      exact SimplicialComplex.mem_space_iff.1 hε
    obtain ⟨s, hs, hf⟩ : ∃ s ∈ T.faces, ∃ᶠ ε in 𝓝[>] (0 : ℝ),
        z + ε • μ ∈ convexHull ℝ (s : Set (Sp 3)) := by
      by_contra! hcon
      have h4 := (Filter.eventually_all_finite hT).2 fun s hs => hcon s hs
      obtain ⟨ε, ⟨s, hs, h5⟩, h6⟩ := (h2.and h4).exists
      exact h6 s hs h5
    have hzs : z ∈ convexHull ℝ (s : Set (Sp 3)) :=
      ((Finset.finite_toSet s).isCompact_convexHull ℝ).isClosed.mem_of_frequently_of_tendsto hf h1
    have hτs : τ ⊆ s := fun u hu => by
      by_contra hn
      exact (hzpos u hu).ne' (coord_eq_zero hs hzs hn)
    obtain ⟨ε, h5, h6⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
    have h6 : 0 < ε := h6
    refine ⟨s, hs, ?_, hτs, ε, h6, h5⟩
    have h7 : s ≠ τ := fun e => hspan ε μ h6.ne' hμ (e ▸ h5)
    have h8 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hτs, h7.symm⟩)
    have h9 := card_le_four hs
    omega
  obtain ⟨s, hs, h4, hτs, ε, hε, h5⟩ := hdir ν hν
  obtain ⟨s', hs', h4', hτs', ε', hε', h5'⟩ := hdir (-ν) fun h => hν (by simpa using h)
  refine ⟨s, hs, s', hs', ?_, h4, h4', hτs, hτs'⟩
  rintro rfl
  refine hspan ε ν hε.ne' hν ?_
  refine mem_hull_of_coord hs h5 hτs fun w hw hwτ => ?_
  have hsum : 0 < ε + ε' := by linarith
  have e1 : z = (ε' / (ε + ε')) • (z + ε • ν) + (ε / (ε + ε')) • (z + ε' • -ν) := by
    have h6 : ε' / (ε + ε') + ε / (ε + ε') = 1 := by field_simp; ring
    have h7 : ε' / (ε + ε') * ε = ε / (ε + ε') * ε' := by ring
    calc z = (ε' / (ε + ε') + ε / (ε + ε')) • z +
          (ε' / (ε + ε') * ε - ε / (ε + ε') * ε') • ν := by rw [h6, h7]; simp
      _ = _ := by module
  have h6 := coord_combo hs h5 h5' (a := ε' / (ε + ε')) (b := ε / (ε + ε')) (by positivity)
    (by positivity) (by field_simp; ring) w
  rw [← e1, coord_eq_zero hτ hzτ hwτ] at h6
  have h7 := coord_nonneg T (z + ε • ν) w
  have h8 := mul_nonneg (by positivity : 0 ≤ ε / (ε + ε')) (coord_nonneg T (z + ε' • -ν) w)
  have h9 : 0 < ε' / (ε + ε') := by positivity
  nlinarith

end DetCofPos.Alexander
