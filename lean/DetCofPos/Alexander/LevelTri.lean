import DetCofPos.Alexander.CellPlanes
import DetCofPos.Alexander.LevelArr
import DetCofPos.Alexander.MultiLift

/-!
# A triangulation adapted to horizontal planes

* `exists_good_image`: the image of a triangulated sphere by a map with controlled coefficients is
  a sphere of a controlled triangulation with rational vertices. This is `exists_window_good`
  without the windows.
* `isFace_boxBd`: the upper face of the boundary of a box.
* `exists_level_planes`: integral planes for a sphere with rational vertices, a box and finitely
  many rational heights.
* `exists_levelArr`: a controlled triangulation of the box that satisfies `IsLevelArr` for these
  heights. The sphere is a sphere of this triangulation.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- **The image of a triangulated sphere in a controlled triangulation.** The sphere and the domain
are unions of closed cells of integral planes, with coefficients at most `Q`. -/
theorem exists_good_image {T₀ P : SimplicialComplex ℝ (Sp 3)} {H : Sp 3 → Sp 3} {A : Set (Sp 3)}
    {Q R : ℝ} (hQ : 1 ≤ Q) (hr : IsRatMap Q H A) (hH : IsDist R H A A) (kA : IsCompact A)
    (vA : Convex ℝ A) {σ : Type} [Fintype σ] {C : σ → Fin 4 → ℤ}
    (hC : ∀ i l, |(C i l : ℝ)| ≤ Q) (hσ : (Fintype.card σ : ℝ) ≤ Q) (cA : CellClosed C A)
    (hT₀ : T₀.faces.Finite) (sph : IsSphCx T₀ P) (hS : P.space ⊆ interior A)
    (cP : ∀ s ∈ P.faces, CellClosed C (convexHull ℝ (s : Set (Sp 3)))) :
    ∃ T₁ S₁ : SimplicialComplex ℝ (Sp 3),
      Good T₁ (imgN Q R) (R * (96 * (48 * Q ^ 6) ^ 5)) ∧ T₁.space = A ∧
      (∀ s ∈ T₁.faces, ∀ w ∈ s, IsRat (192 * Q ^ 7) w) ∧
      IsSphCx T₁ S₁ ∧ S₁.space = H '' P.space ∧ S₁.space ⊆ interior T₁.space ∧
      ∀ Y ⊆ A, CellClosed C Y →
        ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T₁.faces ∧ K.space = H '' Y := by
  have hS' := hS.trans interior_subset
  obtain ⟨T₂, T₁, t1, -, t3, t4, tr, t5, t6⟩ := exists_image_good hQ hr hH kA vA vA hC hσ cA
  have img : ∀ Y ⊆ A, CellClosed C Y →
      ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T₁.faces ∧ K.space = H '' Y := by
    intro Y hY hc
    obtain ⟨K, k1, rfl⟩ := t6 Y hY hc
    exact t5 K k1
  obtain ⟨G, hG, hGH, -⟩ := hH.symm
  obtain ⟨S₁, s1, s2⟩ := sph.image hT₀ t4.fin (hH.contOn.mono hS')
    (hG.contOn.mono (hH.image ▸ image_mono hS')) (fun x hx => hGH (hS' hx)) fun K hK =>
      img K.space ((space_mono hK).trans hS') (CellClosed.space fun s hs => cP s (hK hs))
  have hint : S₁.space ⊆ interior T₁.space := by
    have o := isOpen_image_three isOpen_interior (hH.contOn.mono interior_subset)
      (hH.inj.mono interior_subset)
    rw [t3, s2]
    exact (image_mono hS).trans (interior_maximal ((image_mono interior_subset).trans
      hH.image.subset) o)
  exact ⟨T₁, S₁, t4, t3, tr, s1, s2, hint, img⟩

/-! ### The boundary of a box -/

/-- The boundary of a box over a square is the union of its lateral part and its two bases. -/
theorem boxBd_eq_boxShell {c : Sp 2} {r lo s : ℝ} (r0 : 0 < r) (h : lo ≤ s) :
    boxBd (boxO c lo s) (boxR r lo s) = boxShell (closedBall c r) lo s := by
  have e1 : sg true = 1 := by simp [sg]
  have e2 : sg false = -1 := by simp [sg]
  have out : ∀ x : Sp 3, hor x ∈ closedBall c r →
      (Outs c r x ↔ hor x ∈ frontier (closedBall c r)) := by
    intro x hx
    rw [frontier_closedBall c r0.ne', mem_sphere_iff_norm]
    have hle : ‖hor x - c‖ ≤ r := mem_closedBall_iff_norm.1 hx
    constructor
    · rintro ⟨i, ε, hi⟩
      rw [hc_apply] at hi
      refine le_antisymm hle ?_
      have hn : |hor x i - c i| ≤ ‖hor x - c‖ := by
        have := norm_le_pi_norm (hor x - c) i
        rwa [Pi.sub_apply, Real.norm_eq_abs] at this
      cases ε
      · rw [e2] at hi
        have := neg_abs_le (hor x i - c i)
        linarith
      · rw [e1] at hi
        have := le_abs_self (hor x i - c i)
        linarith
    · intro heq
      by_contra hno
      have : ‖hor x - c‖ < r := by
        rw [pi_norm_lt_iff r0]
        intro i
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
        constructor
        · by_contra k
          exact hno ⟨i, false, by rw [hc_apply, e2]; linarith [not_lt.1 k]⟩
        · by_contra k
          exact hno ⟨i, true, by rw [hc_apply, e1]; linarith [not_lt.1 k]⟩
      linarith
  ext x
  rw [mem_boxBd_iff r0.le]
  constructor
  · rintro ⟨hw, ho | ha | hb⟩
    · exact Or.inl (Or.inl ⟨(out x hw.1).1 ho, hw.2⟩)
    · exact Or.inl (Or.inr ⟨hw.1, ha⟩)
    · exact Or.inr ⟨hw.1, hb⟩
  · rintro ((hx | hx) | hx)
    · have hC := isClosed_closedBall.frontier_subset hx.1
      exact ⟨⟨hC, hx.2⟩, Or.inl ((out x hC).2 hx.1)⟩
    · exact ⟨⟨hx.1, hx.2.ge, hx.2 ▸ h⟩, Or.inr (Or.inl hx.2)⟩
    · exact ⟨⟨hx.1, hx.2 ▸ h, hx.2.le⟩, Or.inr (Or.inr hx.2)⟩

/-- **The upper face of the boundary of a box.** -/
theorem isFace_boxBd {c : Sp 2} {r lo s : ℝ} (r0 : 0 < r) (h : lo < s) :
    IsFace (boxBd (boxO c lo s) (boxR r lo s)) (closedBall c r) s := by
  rw [boxBd_eq_boxShell r0 h.le]
  exact isFace_boxShell (isCompact_closedBall c r) (convex_closedBall c r)
    (by rw [interior_closedBall c r0.ne']; exact ⟨c, mem_ball_self r0⟩) h

/-! ### The planes -/

variable {Q : ℝ} {k : ℕ}

/-- **Integral planes for the box, the sphere and horizontal planes.** All the data are rational of
weight `k`. For each height `s i`, the two horizontal half-spaces, the upper face of the box
`C × [lo, s i]` and the union of its other faces are unions of closed cells. -/
theorem exists_level_planes (hQ : 1 ≤ Q) {P : SimplicialComplex ℝ (Sp 3)} (hP : P.faces.Finite)
    (wP : ∀ t ∈ P.faces, ∀ w ∈ t, ∀ l, Wt Q k (w l)) {c : Sp 2} {r lo hi : ℝ} (hr : 0 ≤ r)
    (wc : ∀ i, Wt Q k (c i)) (wr : Wt Q k r) (wlo : Wt Q k lo) (whi : Wt Q k hi) {n : ℕ}
    {s : ℕ → ℝ} (ws : ∀ i < n, Wt Q k (s i)) :
    ∃ (σ : Type) (_ : Fintype σ) (C : σ → Fin 4 → ℤ),
      (∀ i l, |(C i l : ℝ)| ≤ ((2 * Q) ^ simpW k / 2) ^ 4) ∧
      (Fintype.card σ : ℝ) ≤ 8 * P.faces.ncard + 6 * (n + 1) ∧
      CellClosed C (wall (closedBall c r) lo hi) ∧
      (∀ t ∈ P.faces, CellClosed C (convexHull ℝ (t : Set (Sp 3)))) ∧
      ∀ i < n, CellClosed C {x : Sp 3 | x 2 ≤ s i} ∧ CellClosed C {x : Sp 3 | s i ≤ x 2} ∧
        CellClosed C (side (boxO c lo (s i)) (boxR r lo (s i)) 2 true) ∧
        CellClosed C (boxRest (boxO c lo (s i)) (boxR r lo (s i))) := by
  classical
  have := hP.fintype
  -- the functions of the simplices
  have h1 := fun t : P.faces => exists_simplex_funs t.2 hQ (wP t.1 t.2)
  choose F1 F1w F1e using h1
  -- the functions of a box
  have hb : ∀ a b : ℝ, Wt Q k a → Wt Q k b →
      ∃ F : Fin 3 × Bool → Fin 4 → ℝ, (∀ i l, Wt Q (simpW k) (F i l)) ∧
        ∀ j ε x, affFn (F (j, ε)) x = x j - (boxO c a b j + sg ε * boxR r a b j) := by
    intro a b wa wb
    obtain ⟨F, F1, F2⟩ := exists_box_funs hQ (boxO_wt hQ wc wa wb) (boxR_wt hQ wr wa wb)
    exact ⟨F, fun i l => (F1 i l).mono hQ (by unfold simpW coordW; omega), F2⟩
  obtain ⟨F2, F2w, F2e⟩ := hb lo hi wlo whi
  have h3 := fun i : Fin n => hb lo (s i) wlo (ws i i.2)
  choose F3 F3w F3e using h3
  let F : ((Σ t : P.faces, (t.1 ⊕ Fin 4)) ⊕ (Fin 3 × Bool)) ⊕ (Fin n × (Fin 3 × Bool)) →
      Fin 4 → ℝ := Sum.elim (Sum.elim (fun p => F1 p.1 p.2) F2) (fun p => F3 p.1 p.2)
  have Fw : ∀ i l, Wt Q (simpW k) (F i l) := by
    rintro ((⟨t, i⟩ | i) | ⟨i, j⟩) l
    exacts [F1w t i l, F2w i l, F3w i j l]
  obtain ⟨C, C1, C2⟩ := exists_planes Fw
  refine ⟨_, inferInstance, C, C1, ?_, ?_, fun t ht => ?_, fun i hi => ?_⟩
  · have e0 : Fintype.card P.faces = P.faces.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have e1 : Fintype.card (Σ t : P.faces, (t.1 ⊕ Fin 4)) ≤ 8 * P.faces.ncard := by
      rw [Fintype.card_sigma, ← e0]
      calc ∑ t : P.faces, Fintype.card (t.1 ⊕ Fin 4) ≤ ∑ _t : P.faces, 8 :=
            Finset.sum_le_sum fun t _ => by
              rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
              have := card_le_four t.2
              omega
        _ = 8 * Fintype.card P.faces := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have e2 : Fintype.card (((Σ t : P.faces, (t.1 ⊕ Fin 4)) ⊕ (Fin 3 × Bool)) ⊕
        (Fin n × (Fin 3 × Bool))) =
        Fintype.card (Σ t : P.faces, (t.1 ⊕ Fin 4)) + 6 + n * 6 := by
      simp [Fintype.card_sum, Fintype.card_prod]
    rw [e2]
    have := (Nat.cast_le (α := ℝ)).2 e1
    push_cast at this ⊢
    linarith
  · rw [← box_wall hr]
    exact (cellClosed_box C2 (fun p => Sum.inl (Sum.inr p)) F2e).1
  · have es : convexHull ℝ (t : Set (Sp 3)) =
        (⋂ v : t, {y | 0 ≤ affFn (F (Sum.inl (Sum.inl ⟨⟨t, ht⟩, Sum.inl v⟩))) y}) ∩
        ⋂ j : Fin 4, {y | affFn (F (Sum.inl (Sum.inl ⟨⟨t, ht⟩, Sum.inr j⟩))) y = 0} := by
      ext y
      rw [F1e ⟨t, ht⟩ y, mem_inter_iff, mem_iInter, mem_iInter]
      rfl
    rw [es]
    exact (CellClosed.iInter fun v => (C2 _).2.1).inter (CellClosed.iInter fun j => (C2 _).2.2)
  · have hbox := cellClosed_box (o := boxO c lo (s i)) (ρ := boxR r lo (s i)) C2
      (fun p => Sum.inr (⟨i, hi⟩, p)) (F3e ⟨i, hi⟩)
    have eF : ∀ x : Sp 3, affFn (F (Sum.inr (⟨i, hi⟩, ((2 : Fin 3), true)))) x = x 2 - s i :=
      fun x => by
        have e1 : boxO c lo (s i) 2 = (lo + s i) / 2 := rfl
        have e2 : boxR r lo (s i) 2 = (s i - lo) / 2 := rfl
        have e3 : sg true = 1 := by simp [sg]
        exact (F3e ⟨i, hi⟩ 2 true x).trans (by rw [e1, e2, e3]; ring)
    have le : {x : Sp 3 | x 2 ≤ s i} =
        {x | affFn (F (Sum.inr (⟨i, hi⟩, ((2 : Fin 3), true)))) x ≤ 0} := by
      ext x
      change x 2 ≤ s i ↔ affFn (F (Sum.inr (⟨i, hi⟩, ((2 : Fin 3), true)))) x ≤ 0
      rw [eF]
      exact sub_nonpos.symm
    have ge : {x : Sp 3 | s i ≤ x 2} =
        {x | 0 ≤ affFn (F (Sum.inr (⟨i, hi⟩, ((2 : Fin 3), true)))) x} := by
      ext x
      change s i ≤ x 2 ↔ 0 ≤ affFn (F (Sum.inr (⟨i, hi⟩, ((2 : Fin 3), true)))) x
      rw [eF]
      exact sub_nonneg.symm
    exact ⟨le ▸ (C2 _).1, ge ▸ (C2 _).2.1, hbox.2.1 2 true, hbox.2.2⟩

/-! ### The triangulation -/

/-- **A controlled triangulation adapted to horizontal planes.** The sphere `S₁` has rational
vertices of weight `k`, and the heights `s i` are rational of weight `k`. -/
theorem exists_levelArr {T₁ S₁ : SimplicialComplex ℝ (Sp 3)} (hQ : 1 ≤ Q)
    (hT₁ : T₁.faces.Finite) (σ₁ : IsSphCx T₁ S₁)
    (wS : ∀ t ∈ S₁.faces, ∀ w ∈ t, ∀ l, Wt Q k (w l)) {c : Sp 2} {r lo hi : ℝ} (r0 : 0 < r)
    (hS₁ : S₁.space ⊆ interior (wall (closedBall c r) lo hi))
    (wc : ∀ i, Wt Q k (c i)) (wr : Wt Q k r) (wlo : Wt Q k lo) (whi : Wt Q k hi) {n : ℕ}
    {s : ℕ → ℝ} (ws : ∀ i < n, Wt Q k (s i)) (hs : ∀ i < n, lo < s i ∧ s i < hi) {Q' : ℝ}
    (hQ' : ((2 * Q) ^ simpW k / 2) ^ 4 ≤ Q')
    (hn : 8 * (S₁.faces.ncard : ℝ) + 6 * (n + 1) ≤ Q') :
    ∃ (T₂ S₂ : SimplicialComplex ℝ (Sp 3)) (σ : Type) (𝒞 : σ → Fin 4 → ℤ),
      Good T₂ (imgN Q' 1) (1 * (96 * (48 * Q' ^ 6) ^ 5)) ∧ IsSphCx T₂ S₂ ∧
      S₂.space = S₁.space ∧ S₂.space ⊆ interior T₂.space ∧
      IsLevelArr T₂ S₁ 𝒞 (closedBall c r) lo hi {t | ∃ i < n, t = s i} := by
  have cC := isCompact_closedBall c r
  have vC := convex_closedBall c r
  have hS₁fin := hT₁.subset σ₁.sub
  obtain ⟨σ, _, C, C1, C2, C3, C4, C5⟩ :=
    exists_level_planes hQ hS₁fin wS r0.le wc wr wlo whi ws
  have Q'1 : 1 ≤ Q' := by
    have : (0 : ℝ) ≤ S₁.faces.ncard := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    linarith
  obtain ⟨T₂, S₂, t1, t2, -, t4, t5, t6, t7⟩ := exists_good_image Q'1
    ((isRatMap_id _).mono Q'1 subset_rfl) (isDist_id_wall cC vC lo hi) (isCompact_wall cC lo hi)
    (convex_wall vC lo hi) (fun i l => (C1 i l).trans hQ') (C2.trans hn) C3 hT₁ σ₁ hS₁ C4
  rw [image_id] at t5
  have sub : ∀ Z ⊆ wall (closedBall c r) lo hi, CellClosed C Z →
      ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T₂.faces ∧ K.space = Z := fun Z hZ cZ => by
    obtain ⟨K, k1, k2⟩ := t7 Z hZ cZ
    exact ⟨K, k1, by rw [k2, image_id]⟩
  refine ⟨T₂, S₂, σ, C, t1, t4, t5, t6, hS₁fin, C4, t2, sub, ?_, ?_, ?_, ?_⟩
  · rintro t ⟨i, hin, rfl⟩
    exact hs i hin
  · rintro t ⟨i, hin, rfl⟩
    exact (C5 i hin).1
  · rintro t ⟨i, hin, rfl⟩
    exact (C5 i hin).2.1
  · rintro t ⟨i, hin, rfl⟩
    obtain ⟨-, -, c3, c4⟩ := C5 i hin
    have hρ : ∀ j, 0 < boxR r lo (s i) j := by
      intro j
      fin_cases j
      · exact r0
      · exact r0
      · change 0 < (s i - lo) / 2
        linarith [(hs i hin).1]
    have bsub : box (boxO c lo (s i)) (boxR r lo (s i)) Finset.univ ⊆
        wall (closedBall c r) lo hi := by
      rw [box_wall r0.le]
      exact fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans (hs i hin).2.le⟩
    obtain ⟨F, f1, f2⟩ := sub _ (fun x hx => bsub hx.1) c3
    obtain ⟨D, d1, d2⟩ := sub _ (fun x hx => bsub ((mem_boxRest_iff hρ).1 hx).1) c4
    obtain ⟨Qs, q1, q2⟩ := isSphCx_boxBd t1.fin hρ f1 d1 f2 d2
    exact ⟨Qs, q1, q2 ▸ isFace_boxBd r0 (hs i hin).1⟩

end DetCofPos.Alexander
