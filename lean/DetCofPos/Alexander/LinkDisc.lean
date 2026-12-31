import DetCofPos.Alexander.LinkCircuit
import DetCofPos.Alexander.Star

/-!
# The chart of a link, in a triangulated region of space

`T` is a finite simplicial complex in `ℝ³`, `K` a subcomplex that is a union of tetrahedra, `F` a
triangulated disc in the boundary of `K`, and `σ` a simplex of `F` whose barycentre is in the
interior of `T.space`. The hypothesis `hbd` says that near `σ` the boundary of `K` is `F`: a
triangle that contains `σ` is in `F` if and only if it is in exactly one tetrahedron of `K`.

* `link_two`: an edge of `linkCx T σ` is in exactly two triangles of `linkCx T σ`.
* `exists_linkChart`: `link K σ` has a chart that sends `link F σ` onto the unit sphere
  (`LinkChart`), of distortion `discConst R m`, where `m` is the number of triangles of
  `linkCx K σ`.

`K` is not supposed to be a ball. The proof removes from the sphere `linkCx T σ` a triangle outside
`K`. The rest is a disc, `link F σ` is a simple closed curve in it, and `link K σ` is the side of
this curve given by `filled_curve`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T K F : SimplicialComplex ℝ (Sp 3)} {σ : Finset (Sp 3)}

/-- The triangles of the link are the faces of the tetrahedra around `σ` opposite to a vertex of
`σ`. -/
theorem tri_link {t : Finset (Sp 3)} (ht : t ∈ (linkCx T σ).faces) (h3 : t.card = 3) :
    ∃ s ∈ T.faces, s.card = 4 ∧ σ ⊆ s ∧ ∃ x ∈ σ, t = s.erase x := by
  obtain ⟨-, h1, s, hs, h2, h4⟩ := ht
  obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 h1
  have h5 := card_le_four hs
  have h6 : t ⊆ s.erase x := fun y hy => Finset.mem_erase.2 ⟨fun e => hxt (e ▸ hy), h4 hy⟩
  have h7 := Finset.card_le_card h6
  rw [Finset.card_erase_of_mem (h2 hx)] at h7
  refine ⟨s, hs, by omega, h2, x, hx, Finset.eq_of_subset_of_card_le h6 ?_⟩
  rw [Finset.card_erase_of_mem (h2 hx)]; omega

theorem link_tri {s : Finset (Sp 3)} (hs : s ∈ T.faces) (h4 : s.card = 4) (hσ : σ ⊆ s) {x : Sp 3}
    (hx : x ∈ σ) : s.erase x ∈ (linkCx T σ).faces ∧ (s.erase x).card = 3 := by
  have h1 : (s.erase x).card = 3 := by rw [Finset.card_erase_of_mem (hσ hx), h4]
  exact ⟨⟨T.down_closed hs (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega)),
    fun h => Finset.notMem_erase x s (h hx), s, hs, hσ, Finset.erase_subset _ _⟩, h1⟩

theorem card_union_ge {e : Finset (Sp 3)} (h2 : e.card = 2) (h : ¬ σ ⊆ e) : 3 ≤ (e ∪ σ).card := by
  have : e.card < (e ∪ σ).card := Finset.card_lt_card
    ⟨Finset.subset_union_left, fun h' => h (Finset.subset_union_right.trans h')⟩
  omega

theorem link_at_least (hT : T.faces.Finite) (hσ : σ ∈ T.faces) (hc : bar σ ∈ interior T.space)
    {e : Finset (Sp 3)} (he : e ∈ (linkCx T σ).faces) (h2 : e.card = 2) :
    ∃ t ∈ (linkCx T σ).faces, ∃ t' ∈ (linkCx T σ).faces, t ≠ t' ∧ t.card = 3 ∧ t'.card = 3 ∧
      e ⊆ t ∧ e ⊆ t' := by
  obtain ⟨-, h1, s, hs, h3, h4⟩ := he
  obtain ⟨x, hx, hxe⟩ := Finset.not_subset.1 h1
  have h5 := card_union_ge h2 h1
  have h6 : e ∪ σ ⊆ s := Finset.union_subset h4 h3
  have h7 := card_le_four hs
  have h8 := Finset.card_le_card h6
  have hsub : ∀ {u : Finset (Sp 3)} {y : Sp 3}, e ⊆ u → y ∉ e → e ⊆ u.erase y := fun h hy z hz =>
    Finset.mem_erase.2 ⟨fun h' => hy (h' ▸ hz), h hz⟩
  by_cases h9 : (e ∪ σ).card = 3
  · have hτ : e ∪ σ ∈ T.faces := T.down_closed hs h6 (Finset.card_pos.1 (by omega))
    obtain ⟨u, hu, u', hu', hne, k1, k2, k3, k4⟩ :=
      exists_two_tetra hT hσ hc hτ h9 Finset.subset_union_right
    have m1 := Finset.subset_union_right.trans k3
    have m2 := Finset.subset_union_right.trans k4
    obtain ⟨a1, a2⟩ := link_tri hu k1 m1 hx
    obtain ⟨b1, b2⟩ := link_tri hu' k2 m2 hx
    refine ⟨_, a1, _, b1, fun h => hne ?_, a2, b2, hsub (Finset.subset_union_left.trans k3) hxe,
      hsub (Finset.subset_union_left.trans k4) hxe⟩
    rw [← Finset.insert_erase (m1 hx), h, Finset.insert_erase (m2 hx)]
  · have h10 : e ∪ σ = s := Finset.eq_of_subset_of_card_le h6 (by omega)
    have h11 : (σ \ e).card = 2 := by
      have := Finset.card_sdiff_add_card σ e
      rw [Finset.union_comm, h10] at this
      have h12 : s.card = 4 := by rw [← h10]; have := h10 ▸ h7; omega
      omega
    obtain ⟨y, y', hy, h12⟩ := Finset.card_eq_two.1 h11
    have my := Finset.mem_sdiff.1 (h12 ▸ Finset.mem_insert_self y {y'} : y ∈ σ \ e)
    have my' := Finset.mem_sdiff.1 (h12 ▸ (by simp) : y' ∈ σ \ e)
    have h13 : s.card = 4 := by rw [← h10]; have := h10 ▸ h7; omega
    obtain ⟨a1, a2⟩ := link_tri hs h13 h3 my.1
    obtain ⟨b1, b2⟩ := link_tri hs h13 h3 my'.1
    refine ⟨_, a1, _, b1, fun h => ?_, a2, b2, hsub h4 my.2, hsub h4 my'.2⟩
    have : y' ∈ s.erase y := Finset.mem_erase.2 ⟨hy.symm, h3 my'.1⟩
    rw [h] at this
    exact Finset.notMem_erase _ _ this

theorem link_at_most (hT : T.faces.Finite) (hσ : σ ∈ T.faces) (hc : bar σ ∈ interior T.space)
    {e : Finset (Sp 3)} (h2 : e.card = 2) {t : Fin 3 → Finset (Sp 3)}
    (ht : ∀ i, t i ∈ (linkCx T σ).faces ∧ (t i).card = 3 ∧ e ⊆ t i) :
    ¬ Function.Injective t := by
  intro hinj
  -- a triangle that does not contain `e`
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨h1, h3, h4⟩ := ht 0
  obtain ⟨w, hxw, hyw, e0⟩ := exists_third hxy h3 h4
  have h5 : ({x, w} : Finset (Sp 3)) ∈ (linkCx T σ).faces :=
    (linkCx T σ).down_closed h1 (by rw [e0]; intro z; simp; tauto) (by simp)
  obtain ⟨u, hu, u', hu', hne, k1, k2, k3, k4⟩ :=
    link_at_least hT hσ hc h5 (Finset.card_pair hxw)
  obtain ⟨t₀, ht₀, l1, l2, l3⟩ : ∃ t₀ ∈ (linkCx T σ).faces, t₀.card = 3 ∧ {x, w} ⊆ t₀ ∧
      t₀ ≠ t 0 := by
    by_cases h : u = t 0
    · exact ⟨u', hu', k2, k4, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨u, hu, k1, k3, h⟩
  have l4 : ¬ {x, y} ⊆ t₀ := fun h => l3 (by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [l1, h3])).symm
    rw [e0]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [h (by simp), h (by simp), l2 (by simp)])
  obtain ⟨C⟩ := nonempty_sqChart_link hT hσ hc ht₀ l1
  have hL : (eraseCx (linkCx T σ) t₀ (maximal_triangle l1)).faces.Finite :=
    eraseCx_finite (linkCx_finite hT)
  have hmem : ∀ i, t i ∈ trisOf hL {x, y} := fun i => (mem_trisOf hL).2
    ⟨(mem_triSet hL).2 ⟨⟨(ht i).1, fun h => l4 (h ▸ (ht i).2.2)⟩, (ht i).2.1⟩, (ht i).2.2⟩
  have h6 : ({x, y} : Finset (Sp 3)) ∈ edgeSet hL := (mem_edgeSet hL).2
    ⟨(eraseCx (linkCx T σ) t₀ (maximal_triangle l1)).down_closed
      ((mem_triSet hL).1 ((mem_trisOf hL).1 (hmem 0)).1).1 (ht 0).2.2 (by simp), h2⟩
  have h7 : 3 ≤ (trisOf hL {x, y}).card := by
    have := Finset.card_le_card_of_injOn (s := Finset.univ) t (fun i _ => hmem i) hinj.injOn
    simpa using this
  rcases C.card_trisOf hL h6 with h | h <;> omega

/-- **An edge of the link is in exactly two triangles.** -/
theorem link_two (hT : T.faces.Finite) (hσ : σ ∈ T.faces) (hc : bar σ ∈ interior T.space)
    {e : Finset (Sp 3)} (he : e ∈ (linkCx T σ).faces) (h2 : e.card = 2) :
    ∃ t t', t ≠ t' ∧ ∀ u, u ∈ (linkCx T σ).faces ∧ u.card = 3 ∧ e ⊆ u ↔ u = t ∨ u = t' := by
  obtain ⟨t, ht, t', ht', hne, h3, h3', h4, h4'⟩ := link_at_least hT hσ hc he h2
  refine ⟨t, t', hne, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · by_contra! hcon
    refine link_at_most hT hσ hc h2 (t := ![t, t', u]) (fun i => ?_) fun i j hij => ?_
    · fin_cases i
      exacts [⟨ht, h3, h4⟩, ⟨ht', h3', h4'⟩, hu]
    · fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hij hne
        | exact absurd hij.symm hne
        | exact absurd hij hcon.1
        | exact absurd hij.symm hcon.1
        | exact absurd hij hcon.2
        | exact absurd hij.symm hcon.2
  · rintro (rfl | rfl)
    exacts [⟨ht, h3, h4⟩, ⟨ht', h3', h4'⟩]

/-- **The chart of the link of an interior simplex of `F`.** -/
theorem exists_linkChart (hT : T.faces.Finite) (hKT : K.faces ⊆ T.faces) (hFK : F.faces ⊆ K.faces)
    {R : ℝ} (hR : 1 ≤ R) (hctrl : ∀ s ∈ T.faces, Ctrl T R s) (hF : F.faces.Finite)
    (CF : SqChart F.space) (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t)
    (hσF : σ ∈ F.faces) (hc : bar σ ∈ interior T.space)
    (hbd : ∀ τ : Finset (Sp 3), σ ⊆ τ → τ.card = 3 → (τ ∈ F.faces ↔ τ ∈ bdryTri K)) :
    ∃ κ : Sp 3 → Dbl ℝ, LinkChart K F σ
      (discConst R (triSet (linkCx_finite (σ := σ) (hT.subset hKT))).card) κ := by
  classical
  have hσ : σ ∈ T.faces := hKT (hFK hσF)
  have hKfin : K.faces.Finite := hT.subset hKT
  have hLK : (linkCx K σ).faces ⊆ (linkCx T σ).faces := fun t ⟨h1, h2, s, hs, h3⟩ =>
    ⟨hKT h1, h2, s, hKT hs, h3⟩
  -- a triangle opposite to a vertex of `σ` is in the link in `K` if its tetrahedron is in `K`
  have hKL : ∀ s ∈ T.faces, s.card = 4 → σ ⊆ s → ∀ x ∈ σ,
      (s.erase x ∈ (linkCx K σ).faces ↔ s ∈ K.faces) := by
    intro s hs h4 hσs x hx
    constructor
    · rintro ⟨-, -, s', hs', h5, h6⟩
      have h7 : s ⊆ s' := by
        rw [← Finset.insert_erase (hσs hx)]; exact Finset.insert_subset (h5 hx) h6
      rw [Finset.eq_of_subset_of_card_le h7 (by rw [h4]; exact card_le_four (hKT hs'))]
      exact hs'
    · intro h
      obtain ⟨⟨h5, h6, -⟩, h7⟩ := link_tri hs h4 hσs hx
      exact ⟨K.down_closed h (Finset.erase_subset _ _) (Finset.card_pos.1 (by omega)), h6, s, h,
        hσs, Finset.erase_subset _ _⟩
  -- a triangle of the link outside `K`
  obtain ⟨τ₀, hτ₀, hστ₀⟩ := CF.exists_triangle_of_mem hF hσF
  obtain ⟨hτ₀F, hτ₀3⟩ := (mem_triSet hF).1 hτ₀
  obtain ⟨x₀, hx₀⟩ := F.nonempty_of_mem_faces hσF
  obtain ⟨t₀, ht₀, h₀3, h₀K⟩ : ∃ t₀ ∈ (linkCx T σ).faces, t₀.card = 3 ∧
      t₀ ∉ (linkCx K σ).faces := by
    obtain ⟨s, hs, s', hs', hne, k1, k2, k3, k4⟩ :=
      exists_two_tetra hT hσ hc (hKT (hFK hτ₀F)) hτ₀3 hστ₀
    obtain ⟨u, hu⟩ := ncard_eq_one.1 ((hbd τ₀ hστ₀ hτ₀3).1 hτ₀F).2.2
    obtain ⟨v, hv, hv4, hτv, hvK⟩ : ∃ v ∈ T.faces, v.card = 4 ∧ τ₀ ⊆ v ∧ v ∉ K.faces := by
      by_contra! hcon
      have h1 : s ∈ ({u} : Set (Finset (Sp 3))) := hu ▸ ⟨hcon s hs k1 k3, k1, k3⟩
      have h2 : s' ∈ ({u} : Set (Finset (Sp 3))) := hu ▸ ⟨hcon s' hs' k2 k4, k2, k4⟩
      exact hne (h1.trans h2.symm)
    obtain ⟨h1, h2⟩ := link_tri hv hv4 (hστ₀.trans hτv) hx₀
    exact ⟨_, h1, h2, fun h => hvK ((hKL v hv hv4 (hστ₀.trans hτv) x₀ hx₀).1 h)⟩
  obtain ⟨C⟩ := nonempty_sqChart_link hT hσ hc ht₀ h₀3
  set L := eraseCx (linkCx T σ) t₀ (maximal_triangle h₀3) with hLdef
  have hL : L.faces.Finite := eraseCx_finite (linkCx_finite hT)
  have mL : ∀ t, t ∈ L.faces ↔ t ∈ (linkCx T σ).faces ∧ t ≠ t₀ := fun _ => Iff.rfl
  have hLT : L.faces ⊆ T.faces := fun t ht => ht.1.1
  have hKLL : ∀ t ∈ (linkCx K σ).faces, t ∈ L.faces := fun t ht =>
    ⟨hLK ht, fun e => h₀K (e ▸ ht)⟩
  set A : Finset (Option (triSet hL)) :=
    Finset.univ.filter fun φ => ∃ t, φ = some t ∧ t.1 ∈ (linkCx K σ).faces with hA
  have mA : ∀ t : triSet hL, some t ∈ A ↔ t.1 ∈ (linkCx K σ).faces := fun t => by simp [hA]
  have hnone : none ∉ A := by simp [hA]
  -- the edges of the link of `σ` in `F`
  have hZL : ∀ e : Finset (Sp 3), e.card = 2 → ¬ σ ⊆ e → (∃ τ ∈ triSet hF, σ ⊆ τ ∧ e ⊆ τ) →
      e ∈ edgeSet hL := by
    rintro e h2 h1 ⟨τ, hτ, h3, h4⟩
    have hτT := hKT (hFK ((mem_triSet hF).1 hτ).1)
    refine (mem_edgeSet hL).2 ⟨⟨⟨T.down_closed hτT h4 (Finset.card_pos.1 (by omega)), h1, τ, hτT,
      h3, h4⟩, fun h => ?_⟩, h2⟩
    rw [h, h₀3] at h2; omega
  have hbdZ : ∀ e : edgeSet hL, e ∈ (C.polySphere hL).bd A ↔
      ∃ τ ∈ triSet hF, σ ⊆ τ ∧ e.1 ⊆ τ := by
    rintro ⟨e, he⟩
    obtain ⟨heL, h2⟩ := (mem_edgeSet hL).1 he
    obtain ⟨t, t', hne, htt⟩ := link_two hT hσ hc heL.1 h2
    obtain ⟨a1, a2, a3⟩ := (htt t).2 (Or.inl rfl)
    obtain ⟨b1, b2, b3⟩ := (htt t').2 (Or.inr rfl)
    -- the polygon of a triangle of the link
    set o : Finset (Sp 3) → Option (triSet hL) := fun u =>
      if h : u ∈ triSet hL then some ⟨u, h⟩ else none with ho
    have mo : ∀ u, u ∈ (linkCx T σ).faces → u.card = 3 → (u ∈ triSet hL ↔ u ≠ t₀) :=
      fun u h1 h3 => ⟨fun h => ((mem_triSet hL).1 h).1.2, fun h => (mem_triSet hL).2 ⟨⟨h1, h⟩, h3⟩⟩
    have o1 : ∀ u, u ∈ (linkCx T σ).faces → u.card = 3 → (none = o u ↔ u = t₀) := by
      intro u h1 h3
      by_cases h : u = t₀
      · refine iff_of_true ?_ h
        simp only [ho, dif_neg (fun h' => (mo u h1 h3).1 h' h)]
      · simp [ho, (mo u h1 h3).2 h, h]
    have o2 : ∀ u, u ∈ (linkCx T σ).faces → u.card = 3 → ∀ v : triSet hL,
        (some v = o u ↔ v.1 = u) := by
      intro u h1 h3 v
      by_cases h : u = t₀
      · simp only [ho, dif_neg (fun h' => (mo u h1 h3).1 h' h)]
        exact ⟨fun h' => absurd h' (by simp), fun h' =>
          absurd (h'.trans h) ((mem_triSet hL).1 v.2).1.2⟩
      · simp only [ho, dif_pos ((mo u h1 h3).2 h), Option.some.injEq]
        exact Subtype.ext_iff
    have o3 : ∀ u, u ∈ (linkCx T σ).faces → u.card = 3 →
        (o u ∈ A ↔ u ∈ (linkCx K σ).faces) := by
      intro u h1 h3
      by_cases h : u = t₀
      · simp only [ho, dif_neg (fun h' => (mo u h1 h3).1 h' h)]
        exact iff_of_false hnone (h ▸ h₀K)
      · simp only [ho, dif_pos ((mo u h1 h3).2 h)]
        exact mA _
    have htris : trisOf hL e = ({t, t'} : Finset (Finset (Sp 3))).erase t₀ := by
      ext u
      rw [mem_trisOf, mem_triSet, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, ← htt,
        mL]
      tauto
    have hdef : ∀ φ, (⟨e, he⟩ : edgeSet hL) ∈ (C.polySphere hL).edges φ ↔
        φ = o t ∨ φ = o t' := by
      rintro (_ | v)
      · rw [o1 t a1 a2, o1 t' b1 b2]
        refine (mem_polyEdges_none hL).trans ?_
        rw [htris]
        by_cases h : t₀ ∈ ({t, t'} : Finset (Finset (Sp 3)))
        · rw [Finset.card_erase_of_mem h, Finset.card_pair hne]
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact iff_of_true rfl (h.imp Eq.symm Eq.symm)
        · rw [Finset.erase_eq_of_notMem h, Finset.card_pair hne]
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          exact iff_of_false (by norm_num) fun h' => h (h'.imp Eq.symm Eq.symm)
      · rw [o2 t a1 a2, o2 t' b1 b2, ← htt]
        refine (mem_polyEdges_some hL).trans ⟨fun h => ?_, fun h => h.2.2⟩
        exact ⟨((mem_triSet hL).1 v.2).1.1, ((mem_triSet hL).1 v.2).2, h⟩
    rw [(C.polySphere hL).mem_bd_iff hdef, o3 t a1 a2, o3 t' b1 b2]
    obtain ⟨s, hs, hs4, hσs, x, hx, rfl⟩ := tri_link a1 a2
    obtain ⟨s', hs', hs4', hσs', x', hx', rfl⟩ := tri_link b1 b2
    rw [hKL s hs hs4 hσs x hx, hKL s' hs' hs4' hσs' x' hx']
    have hes : e ∪ σ ⊆ s := Finset.union_subset (a3.trans (Finset.erase_subset _ _)) hσs
    have hes' : e ∪ σ ⊆ s' := Finset.union_subset (b3.trans (Finset.erase_subset _ _)) hσs'
    have hge := card_union_ge h2 heL.1.2.1
    have hle := Finset.card_le_card hes
    have hxe : x ∉ e := fun h => Finset.notMem_erase _ _ (a3 h)
    have hxe' : x' ∉ e := fun h => Finset.notMem_erase _ _ (b3 h)
    by_cases h3 : (e ∪ σ).card = 3
    · -- the tetrahedra of `T` around the triangle `e ∪ σ` are `s` and `s'`
      have hxx : x = x' := by
        have h4 : (σ \ e).card = 1 := by
          have := Finset.card_sdiff_add_card σ e
          rw [Finset.union_comm, h3, h2] at this; omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h4
        have h5 : x ∈ σ \ e := Finset.mem_sdiff.2 ⟨hx, hxe⟩
        have h6 : x' ∈ σ \ e := Finset.mem_sdiff.2 ⟨hx', hxe'⟩
        rw [hy, Finset.mem_singleton] at h5 h6
        rw [h5, h6]
      subst hxx
      have hss : s ≠ s' := fun h => hne (by rw [h])
      have honly : ∀ u ∈ T.faces, u.card = 4 → e ∪ σ ⊆ u → u = s ∨ u = s' := by
        intro u hu hu4 hsu
        have hσu := Finset.subset_union_right.trans hsu
        obtain ⟨c1, c2⟩ := link_tri hu hu4 hσu hx
        have c3 : e ⊆ u.erase x := fun y hy => Finset.mem_erase.2
          ⟨fun h => hxe (h ▸ hy), hsu (Finset.mem_union_left _ hy)⟩
        rcases (htt _).1 ⟨c1, c2, c3⟩ with h | h
        · left; rw [← Finset.insert_erase (hσu hx), h, Finset.insert_erase (hσs hx)]
        · right; rw [← Finset.insert_erase (hσu hx), h, Finset.insert_erase (hσs' hx)]
      have hbdτ : e ∪ σ ∈ bdryTri K ↔ (s ∈ K.faces ↔ s' ∉ K.faces) := by
        constructor
        · rintro ⟨-, -, h4⟩
          obtain ⟨u, hu⟩ := ncard_eq_one.1 h4
          have huK : u ∈ {t ∈ K.faces | t.card = 4 ∧ e ∪ σ ⊆ t} := hu ▸ rfl
          have h5 : ∀ v ∈ K.faces, v.card = 4 → e ∪ σ ⊆ v → v = u := fun v h6 h7 h8 => by
            have : v ∈ ({u} : Set (Finset (Sp 3))) := hu ▸ ⟨h6, h7, h8⟩
            exact this
          constructor
          · intro h6 h7
            exact hss ((h5 s h6 hs4 hes).trans (h5 s' h7 hs4' hes').symm)
          · intro h6
            rcases honly u (hKT huK.1) huK.2.1 huK.2.2 with h7 | h7
            · exact h7 ▸ huK.1
            · exact absurd (h7 ▸ huK.1) h6
        · intro h4
          obtain ⟨u, hu, hu4, hus, hu1⟩ : ∃ u ∈ K.faces, u.card = 4 ∧ e ∪ σ ⊆ u ∧
              ∀ v ∈ K.faces, v.card = 4 → e ∪ σ ⊆ v → v = u := by
            by_cases h5 : s ∈ K.faces
            · refine ⟨s, h5, hs4, hes, fun v h6 h7 h8 => ?_⟩
              rcases honly v (hKT h6) h7 h8 with h9 | h9
              · exact h9
              · exact absurd (h9 ▸ h6) (h4.1 h5)
            · have h5' : s' ∈ K.faces := by by_contra h6; exact h5 (h4.2 h6)
              refine ⟨s', h5', hs4', hes', fun v h6 h7 h8 => ?_⟩
              rcases honly v (hKT h6) h7 h8 with h9 | h9
              · exact absurd (h9 ▸ h6) h5
              · exact h9
          refine ⟨K.down_closed hu hus (Finset.card_pos.1 (by omega)), h3, ncard_eq_one.2 ⟨u, ?_⟩⟩
          ext v
          exact ⟨fun h => hu1 v h.1 h.2.1 h.2.2, fun h => by
            rw [mem_singleton_iff] at h; exact h ▸ ⟨hu, hu4, hus⟩⟩
      rw [← hbdτ, ← hbd _ Finset.subset_union_right h3]
      constructor
      · exact fun h => ⟨_, (mem_triSet hF).2 ⟨h, h3⟩, Finset.subset_union_right,
          Finset.subset_union_left⟩
      · rintro ⟨τ, hτ, h4, h5⟩
        obtain ⟨h6, h7⟩ := (mem_triSet hF).1 hτ
        rwa [Finset.eq_of_subset_of_card_le (Finset.union_subset h5 h4) (h7.trans_le h3.ge)]
    · -- the tetrahedra are equal
      have h4 : (e ∪ σ).card = 4 := by omega
      have h5 := Finset.eq_of_subset_of_card_le hes (by omega)
      have h6 := Finset.eq_of_subset_of_card_le hes' (by omega)
      refine iff_of_false ?_ ?_
      · rw [← h5, ← h6]; tauto
      · rintro ⟨τ, hτ, h7, h8⟩
        have : (e ∪ σ).card ≤ τ.card := Finset.card_le_card (Finset.union_subset h8 h7)
        rw [((mem_triSet hF).1 hτ).2] at this
        omega
  -- the boundary of `A` is a simple closed curve
  have hcirc : (C.polySphere hL).Circuit ((C.polySphere hL).bd A) := by
    refine ⟨?_, (C.polySphere hL).evenSet_bd A, fun z' hz' heven => ?_⟩
    · have h1 : (τ₀.erase x₀).card = 2 := by rw [Finset.card_erase_of_mem (hστ₀ hx₀), hτ₀3]
      have h2 : ∃ τ ∈ triSet hF, σ ⊆ τ ∧ τ₀.erase x₀ ⊆ τ :=
        ⟨τ₀, hτ₀, hστ₀, Finset.erase_subset _ _⟩
      exact ⟨⟨τ₀.erase x₀, hZL _ h1 (fun h => Finset.notMem_erase _ _ (h hx₀)) h2⟩,
        (hbdZ _).2 h2⟩
    · rcases z'.eq_empty_or_nonempty with h | h
      · exact Or.inl h
      right
      have hinj := Function.Embedding.subtype (· ∈ edgeSet hL)
      have h1 := link_circuit hF CF hσF
        (Z := ((C.polySphere hL).bd A).map (Function.Embedding.subtype (· ∈ edgeSet hL)))
        (Z' := z'.map (Function.Embedding.subtype (· ∈ edgeSet hL))) (by
          intro e
          rw [Finset.mem_map]
          constructor
          · rintro ⟨e, he, rfl⟩
            obtain ⟨h2, h3⟩ := (mem_edgeSet hL).1 e.2
            exact ⟨h3, h2.1.2.1, (hbdZ e).1 he⟩
          · rintro ⟨h2, h3, h4⟩
            exact ⟨⟨e, hZL e h2 h3 h4⟩, (hbdZ _).2 h4, rfl⟩)
        (Finset.map_subset_map.2 hz') (by
          intro x
          rw [Finset.filter_map, Finset.card_map]
          exact heven x) (h.map)
      exact Finset.map_injective _ h1
  obtain ⟨φ₀, hφ₀⟩ : A.Nonempty := by
    obtain ⟨e, he⟩ := hcirc.1
    obtain ⟨φ, hφ, -⟩ := (C.polySphere hL).mem_bd.1 he
    exact ⟨φ, hφ⟩
  have hcard : A.card = (triSet (linkCx_finite (σ := σ) hKfin)).card := by
    refine Finset.card_bij (fun φ _ => (φ.map Subtype.val).getD ∅) ?_ ?_ ?_
    · rintro (_ | t) h
      · exact absurd h hnone
      · exact (mem_triSet _).2 ⟨(mA t).1 h, ((mem_triSet hL).1 t.2).2⟩
    · rintro (_ | t) h (_ | t') h' e
      · rfl
      · exact absurd h hnone
      · exact absurd h' hnone
      · exact congrArg some (Subtype.ext e)
    · intro t ht
      obtain ⟨h1, h3⟩ := (mem_triSet _).1 ht
      exact ⟨some ⟨t, (mem_triSet hL).2 ⟨hKLL t h1, h3⟩⟩, (mA _).2 h1, rfl⟩
  have hctrl' : ∀ t ∈ triSet hL, Ctrl L R t := fun t ht =>
    Ctrl.sub (K := T) hLT ((mem_triSet hL).1 ht).1 (hctrl t (hLT ((mem_triSet hL).1 ht).1))
  obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.2 ⟨φ₀, hφ₀⟩).ne'
  obtain ⟨p, hp, hS, f, hf, hfS⟩ := C.filled_curve hL hR hctrl' (M := (A.card : ℝ) + 2) n A hn
    hnone hcirc le_rfl
  have e1 : triSp hL A = link K σ := by
    ext y
    constructor
    · rintro ⟨t, ht, hy⟩
      rw [← linkCx_space]
      exact SimplicialComplex.mem_space_iff.2 ⟨t.1, (mA t).1 ht, hy⟩
    · rintro ⟨s, hs, hσs, t, ht, hts, hσt, hy⟩
      obtain ⟨u, hu, hu4, hsu⟩ := hpure s hs
      obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 hσt
      have h1 := (hKL u (hKT hu) hu4 (hσs.trans hsu) x hx).2 hu
      have h2 : (u.erase x).card = 3 := (link_tri (hKT hu) hu4 (hσs.trans hsu) hx).2
      refine ⟨⟨u.erase x, (mem_triSet hL).2 ⟨hKLL _ h1, h2⟩⟩, (mA _).2 h1, hull_mono ?_ hy⟩
      exact fun z hz => Finset.mem_erase.2 ⟨fun e => hxt (e ▸ hz), hsu (hts hz)⟩
  have e2 : sp (cyc p) = link F σ := by
    ext y
    rw [mem_sp]
    constructor
    · rintro ⟨e, he, hy⟩
      have h1 := hp.edge e he
      obtain ⟨τ, hτ, h2, h3⟩ := (hbdZ ⟨e, h1⟩).1 ((hp.mem ⟨e, h1⟩).2 he)
      obtain ⟨h4, h5⟩ := (mem_edgeSet hL).1 h1
      have hτF := ((mem_triSet hF).1 hτ).1
      exact ⟨τ, hτF, h2, e, F.down_closed hτF h3 (Finset.card_pos.1 (by omega)), h3, h4.1.2.1, hy⟩
    · rintro ⟨s, hs, hσs, t, ht, hts, hσt, hy⟩
      obtain ⟨τ, hτ, hsτ⟩ := CF.exists_triangle_of_mem hF hs
      obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 hσt
      have h1 : (τ.erase x).card = 2 := by
        rw [Finset.card_erase_of_mem (hsτ (hσs hx)), ((mem_triSet hF).1 hτ).2]
      have h2 : ∃ τ' ∈ triSet hF, σ ⊆ τ' ∧ τ.erase x ⊆ τ' :=
        ⟨τ, hτ, hσs.trans hsτ, Finset.erase_subset _ _⟩
      have h3 := hZL _ h1 (fun h => Finset.notMem_erase _ _ (h hx)) h2
      refine ⟨τ.erase x, (hp.mem ⟨_, h3⟩).1 ((hbdZ _).2 h2), hull_mono ?_ hy⟩
      exact fun z hz => Finset.mem_erase.2 ⟨fun e => hxt (e ▸ hz), hsτ (hts hz)⟩
  refine ⟨f, ?_, ?_⟩
  · rw [← e1, ← hcard, discConst, hn]
    rw [hn] at hf
    exact hf
  · rw [← e2]; exact hfS.image

end DetCofPos.Alexander
