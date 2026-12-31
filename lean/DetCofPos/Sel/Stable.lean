import DetCofPos.Analysis.Domain
import DetCofPos.Sel.Weight

/-!
# Separation is stable under small moves

Let `F ⊆ ℝ³` be compact and let `g` be continuous on `F`. If the point `a` is on the bounded side
of `F` and no segment from `x` to `g x` contains `a`, then `a` is on the bounded side of `g (F)`. If
`g` is injective, the same is true for the unbounded side. Section 2.3 of [v2] uses the index for
this. Here the proof uses only Brouwer's theorem (`exists_zero`), which is proved in this project.

* `mem_inner_image`, `mem_outer_image`: the two statements.
* `moved_separates`: the sphere `h (S_ρ) + u` of `exists_shell_weight`, moved again by less than
  `1/n`, still separates the two sides of the shell. This is the form needed after the approximation
  theorem of Bing, which is not proved here.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos

theorem isBounded_inner' {F : Set (Sp 3)} (hF : IsCompact F) : Bornology.IsBounded (inner F) := by
  obtain ⟨R, hR⟩ := hF.isBounded.exists_norm_le
  refine (isBounded_eN_lt (2 * |R| + 1)).subset fun y hy => ?_
  by_contra hcon
  refine not_mem_inner_of_far (ρ := 2 * |R| + 1) (by positivity) (fun z hz => ?_)
    (not_lt.1 hcon) hy
  have h1 : eN z ≤ 2 * |R| := eN_le_two_of_abs fun i =>
    (norm_le_pi_norm z i).trans ((hR z hz).trans (le_abs_self R))
  linarith

theorem frontier_inner_subset' {F : Set (Sp 3)} (hF : IsClosed F) : frontier (inner F) ⊆ F := by
  intro y hy
  by_contra hyF
  rw [(isOpen_inner hF).frontier_eq] at hy
  obtain ⟨z, hz, hzi⟩ := mem_closure_iff.1 hy.1 _ (hF.isOpen_compl.connectedComponentIn (x := y))
    (mem_connectedComponentIn hyF)
  exact hy.2 ⟨hyF, by rw [connectedComponentIn_eq hz]; exact hzi.2⟩

/-- **The bounded side is stable.** -/
theorem mem_inner_image {F : Set (Sp 3)} (hF : IsCompact F) {g : Sp 3 → Sp 3}
    (hg : ContinuousOn g F) {a : Sp 3} (ha : a ∈ inner F)
    (hseg : ∀ x ∈ F, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (g x - x) ≠ a) : a ∈ inner (g '' F) := by
  have hgF : IsCompact (g '' F) := hF.image_of_continuousOn hg
  have hag : a ∈ (g '' F)ᶜ := by
    rintro ⟨x, hx, hxa⟩
    exact hseg x hx 1 ⟨zero_le_one, le_rfl⟩ (by rw [one_smul, add_sub_cancel, hxa])
  refine ⟨hag, ?_⟩
  by_contra hub
  -- a bounded continuous extension of `g`
  obtain ⟨M, hM⟩ := hgF.isBounded.exists_norm_le
  obtain ⟨G, hG, hGg, hGM⟩ : ∃ G : Sp 3 → Sp 3, Continuous G ∧ (∀ x ∈ F, G x = g x) ∧
      ∀ x, ‖G x‖ ≤ |M| + 1 := by
    have hF' : IsClosed F := hF.isClosed
    obtain ⟨G₀, hG₀⟩ := ContinuousMap.exists_restrict_eq hF' ⟨F.domRestrict g, hg.domRestrict⟩
    have hpos : 0 < |M| + 1 := by positivity
    refine ⟨fun x => clamp (|M| + 1) (G₀ x),
      (uniformContinuous_clamp _).continuous.comp G₀.continuous, fun x hx => ?_, fun x =>
      mem_closedBall_zero_iff.1 (clamp_mem hpos _)⟩
    have e : G₀ x = g x := congrArg (fun k => k ⟨x, hx⟩) hG₀
    simp only [e]
    refine clamp_of_mem (mem_closedBall_zero_iff.2 ?_)
    linarith [hM _ (mem_image_of_mem g hx), le_abs_self M]
  -- a path from `a` to a far point in the complement of the image
  set U := connectedComponentIn (g '' F)ᶜ a with hU
  have hUo : IsOpen U := hgF.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨b, hbU, hb⟩ : ∃ b ∈ U, |M| + 1 < ‖b‖ := by
    by_contra! hcon
    exact hub (isBounded_iff_forall_norm_le.2 ⟨_, hcon⟩)
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 hag
  obtain ⟨γ, hγ⟩ := (hUo.isConnected_iff_isPathConnected.1 hUc).joinedIn a
    (mem_connectedComponentIn hag) b hbU
  -- the homotopy, first from the identity to `g`, then along the path
  set Φ : Sp 3 × ℝ → Sp 3 := fun z =>
    z.1 + min z.2 1 • (G z.1 - z.1) - γ.extend (max (z.2 - 1) 0) with hΦ
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun z : Sp 3 × ℝ => γ.extend (max (z.2 - 1) 0) :=
      γ.continuous_extend.comp (by fun_prop)
    have h2 : Continuous fun z : Sp 3 × ℝ => G z.1 := hG.comp continuous_fst
    exact (continuous_fst.add ((continuous_snd.min continuous_const).smul
      (h2.sub continuous_fst))).sub h1
  have hΦF : ∀ x ∈ F, ∀ t ∈ Icc (0 : ℝ) 2, Φ (x, t) ≠ 0 := by
    intro x hx t ht h0
    simp only [hΦ, hGg x hx] at h0
    rcases le_total t 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith), γ.extend_zero] at h0
      exact hseg x hx t ⟨ht.1, h1⟩ (sub_eq_zero.1 h0)
    · rw [min_eq_right h1, one_smul, add_sub_cancel, max_eq_left (by linarith)] at h0
      have h2 : t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      rw [γ.extend_apply h2] at h0
      exact connectedComponentIn_subset _ _ (hγ ⟨t - 1, h2⟩)
        ⟨x, hx, sub_eq_zero.1 h0⟩
  have hΦ2 : ∀ x, Φ (x, 2) ≠ 0 := by
    intro x h0
    simp only [hΦ] at h0
    rw [min_eq_right (by norm_num), one_smul, add_sub_cancel,
      max_eq_left (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, γ.extend_one] at h0
    have h1 := hGM x
    rw [sub_eq_zero.1 h0] at h1
    linarith
  -- the points where the homotopy has no zero
  set N : Set (Sp 3) := {x | ∀ t ∈ Icc (0 : ℝ) 2, Φ (x, t) ≠ 0} with hN
  have hNo : IsOpen N := by
    have h1 : IsClosed {z : Sp 3 × ℝ | Φ z = 0} := isClosed_eq hΦc continuous_const
    have h2 : IsClosed (Prod.fst '' ({z : Sp 3 × ℝ | Φ z = 0} ∩ univ ×ˢ Icc (0 : ℝ) 2)) := by
      have : Prod.fst '' ({z : Sp 3 × ℝ | Φ z = 0} ∩ univ ×ˢ Icc (0 : ℝ) 2) =
          Prod.fst '' ((fun z : Sp 3 × Icc (0 : ℝ) 2 => (z.1, (z.2 : ℝ))) ⁻¹'
            {z : Sp 3 × ℝ | Φ z = 0}) := by
        ext x
        constructor
        · rintro ⟨⟨x, t⟩, ⟨h, -, ht⟩, rfl⟩; exact ⟨(x, ⟨t, ht⟩), h, rfl⟩
        · rintro ⟨⟨x, t⟩, h, rfl⟩; exact ⟨(x, t), ⟨h, mem_univ _, t.2⟩, rfl⟩
      rw [this]
      exact isClosedMap_fst_of_compactSpace _ (h1.preimage (by fun_prop))
    have e : N = (Prod.fst '' ({z : Sp 3 × ℝ | Φ z = 0} ∩ univ ×ˢ Icc (0 : ℝ) 2))ᶜ := by
      ext x
      constructor
      · rintro hx ⟨⟨y, t⟩, ⟨h, -, ht⟩, rfl⟩; exact hx t ht h
      · intro hx t ht h; exact hx ⟨(x, t), ⟨h, mem_univ _, ht⟩, rfl⟩
    rw [e]; exact h2.isOpen_compl
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := exists_continuous_zero_one_of_isClosed hF.isClosed hNo.isClosed_compl
    (disjoint_compl_right_iff_subset.2 fun x hx => hΦF x hx)
  -- a map without zeros at bounded distance from the identity
  classical
  set E : Sp 3 → Sp 3 := fun x => if x ∈ inner F then Φ (x, 2 * τ x) else x - a with hE
  have hE0 : ∀ x, E x ≠ 0 := by
    intro x
    by_cases hx : x ∈ inner F
    · simp only [hE, if_pos hx]
      by_cases hxN : x ∈ N
      · exact hxN _ ⟨by linarith [(hτ x).1], by linarith [(hτ x).2]⟩
      · rw [hτ1 hxN]; simpa using hΦ2 x
    · simp only [hE, if_neg hx]
      exact fun h => hx (sub_eq_zero.1 h ▸ ha)
  have hEin : Continuous fun x => Φ (x, 2 * τ x) :=
    hΦc.comp (continuous_id.prodMk (continuous_const.mul τ.continuous))
  have hEc : Continuous E := by
    refine Continuous.if (fun x hx => ?_) hEin (continuous_id.sub continuous_const)
    have hxF : x ∈ F := frontier_inner_subset' hF.isClosed hx
    rw [hτ0 hxF]
    simp [hΦ]
  obtain ⟨M', hM'⟩ : ∃ M', ∀ x, ‖E x - x‖ ≤ M' := by
    have hc : IsCompact (closure (inner F)) := (isBounded_inner' hF).isCompact_closure
    obtain ⟨m, hm⟩ := hc.exists_bound_of_continuousOn (hEc.sub continuous_id).continuousOn
    refine ⟨max m ‖a‖, fun x => ?_⟩
    by_cases hx : x ∈ inner F
    · exact (hm x (subset_closure hx)).trans (le_max_left _ _)
    · simp only [hE, if_neg hx]
      rw [sub_sub_cancel_left, norm_neg]; exact le_max_right _ _
  have hr : 0 < |M'| + 1 := by positivity
  obtain ⟨x, -, hx⟩ := exists_zero hr hEc.continuousOn fun x _ =>
    (hM' x).trans (by linarith [le_abs_self M'])
  exact hE0 x hx

/-- **The unbounded side is stable**, if `g` is injective. -/
theorem mem_outer_image {F : Set (Sp 3)} (hF : IsCompact F) {g : Sp 3 → Sp 3}
    (hg : ContinuousOn g F) (hinj : InjOn g F) {a : Sp 3} (ha : a ∈ outer F)
    (hseg : ∀ x ∈ F, ∀ t ∈ Icc (0 : ℝ) 1, x + t • (g x - x) ≠ a) : a ∈ outer (g '' F) := by
  have hag : a ∈ (g '' F)ᶜ := by
    rintro ⟨x, hx, hxa⟩
    exact hseg x hx 1 ⟨zero_le_one, le_rfl⟩ (by rw [one_smul, add_sub_cancel, hxa])
  refine ⟨hag, fun hb => ?_⟩
  have hl : LeftInvOn (Function.invFunOn g F) g F := hinj.leftInvOn_invFunOn
  have hc : ContinuousOn (Function.invFunOn g F) (g '' F) := by
    have : CompactSpace F := isCompact_iff_compactSpace.1 hF
    have h1 : Topology.IsClosedEmbedding (F.domRestrict g) :=
      hg.domRestrict.isClosedEmbedding hinj.injective
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨g '' (F ∩ t), ((hF.inter_right ht).image_of_continuousOn
      (hg.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨h2, x, hx, rfl⟩
      rw [mem_preimage, hl hx] at h2
      exact ⟨⟨x, ⟨hx, h2⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, h2⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hl hx]; exact h2, x, hx, rfl⟩
  have h2 := mem_inner_image (hF.image_of_continuousOn hg) hc (a := a) ⟨hag, hb⟩ (by
    rintro _ ⟨x, hx, rfl⟩ t ht h
    rw [hl hx] at h
    refine hseg x hx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_
    rw [← h]; module)
  rw [hl.image_image] at h2
  exact ha.2 h2.2

variable {p q : ℝ}

/-- **A moved sphere still separates.** With the data of `exists_shell_weight`, let `ψ` be injective
and continuous on `F' = h (S_ρ) + u` and move the points by less than `1/n`. Then `ψ (F')` is in the
interior of the shell and separates its two sides. -/
theorem moved_separates {n : ℕ} (hn : 0 < n) {F K : Set (Sp 3)} (hF : IsCompact F) {u : Sp 3}
    (hu : u ∈ boxT n) (hin : inner K ⊆ inner F) (hout : outer K ⊆ outer F)
    (hFK : ∀ y ∈ F, ball y (4 / n) ⊆ K) {ψ : Sp 3 → Sp 3}
    (hψ : ContinuousOn ψ ((fun y => y + u) '' F)) (hinj : InjOn ψ ((fun y => y + u) '' F))
    (hnear : ∀ x ∈ (fun y => y + u) '' F, ‖ψ x - x‖ < 1 / n) :
    ψ '' ((fun y => y + u) '' F) ⊆ interior K ∧
      inner K ⊆ inner (ψ '' ((fun y => y + u) '' F)) ∧
      outer K ⊆ outer (ψ '' ((fun y => y + u) '' F)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : (0 : ℝ) < 1 / n := by positivity
  have hun : ‖u‖ ≤ 1 / n := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu i).1]; exact (hu i).2
  set g : Sp 3 → Sp 3 := fun y => ψ (y + u) with hg
  have e : ψ '' ((fun y => y + u) '' F) = g '' F := by rw [image_image]
  have hgd : ∀ y ∈ F, ‖g y - y‖ < 2 / n := by
    intro y hy
    have h1 := hnear _ (mem_image_of_mem (fun y => y + u) hy)
    have h2 : g y - y = (ψ (y + u) - (y + u)) + u := by rw [hg]; simp only; abel
    have h3 : (2 : ℝ) / n = 1 / n + 1 / n := by ring
    rw [h2, h3]
    exact (norm_add_le _ _).trans_lt (by simpa using add_lt_add_of_lt_of_le h1 hun)
  have hgc : ContinuousOn g F := hψ.comp (by fun_prop) (mapsTo_image _ _)
  have hgi : InjOn g F := fun y hy y' hy' h => by
    have := hinj (mem_image_of_mem (fun y => y + u) hy) (mem_image_of_mem (fun y => y + u) hy') h
    exact add_right_cancel this
  have hsegK : ∀ y ∈ F, ∀ t ∈ Icc (0 : ℝ) 1, y + t • (g y - y) ∈ K := by
    intro y hy t ht
    refine hFK y hy ?_
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1]
    have h2 := norm_nonneg (g y - y)
    calc t * ‖g y - y‖ ≤ 1 * ‖g y - y‖ := by gcongr; exact ht.2
      _ < 4 / n := by
        rw [one_mul]; refine (hgd y hy).trans ?_
        exact div_lt_div_of_pos_right (by norm_num) h0
  rw [e]
  refine ⟨?_, fun a ha => mem_inner_image hF hgc (hin ha) fun y hy t ht h =>
      ha.1 (h ▸ hsegK y hy t ht),
    fun a ha => mem_outer_image hF hgc hgi (hout ha) fun y hy t ht h =>
      ha.1 (h ▸ hsegK y hy t ht)⟩
  rintro _ ⟨y, hy, rfl⟩
  refine interior_maximal (hFK y hy) isOpen_ball (mem_ball.2 ?_)
  rw [dist_eq_norm]
  exact (hgd y hy).trans (div_lt_div_of_pos_right (by norm_num) h0)

end DetCofPos
