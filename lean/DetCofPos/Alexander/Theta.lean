import DetCofPos.Alexander.Parity
import DetCofPos.Alexander.Remove

/-!
# Additivity for three discs

Proposition 2.6 of [Alex]. `T` is a finite simplicial complex in `ℝ³` with at most `N` simplices,
controlled by `R ≤ exp N`. `D`, `D₁`, `D₂` are three discs with the same boundary that meet nowhere
else (`IsTheta`).

* `exists_charts`: the three discs have charts with the same values on the common boundary.
* `theta_fill`: if the regions bounded by `D₁ ∪ D` and `D₂ ∪ D` have charts of distortion `L₁` and
  `L₂`, there is a region bounded by `D₁ ∪ D₂`, and it has a chart of distortion at most
  `exp (C N ^ 2) L₁ L₂`, with an explicit `C`. The factors `L₁` and `L₂` have exponent one.
* `IsRegion.unique`: a region is determined by its two discs.

The bound `bdConst N` on the distortion of the chart of the boundary sphere is the same in the
hypotheses and in the conclusion, so that the statement can be iterated. In [Alex] this is the role
of the fixed homeomorphisms `θ_A`.

The space of a region is `B(S)`, defined with the bounded component of the complement of `S`: this
is proved in `Inside`. That a sphere of `T` bounds a region is
proved in `Exists`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T K K₁ K₂ F D D₁ D₂ B : SimplicialComplex ℝ (Sp 3)} {R N : ℝ}

/-! ### Charts of the three discs -/

theorem IsDiscCx.bdSp_eq (d : IsDiscCx T D B) (hD : D.faces.Finite) : bdSp hD = B.space := by
  ext x
  rw [SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨e, he, h1, hx⟩
    obtain ⟨h2, h3⟩ := (mem_edgeSet hD).1 he
    exact ⟨e, (d.bd e h2 h3).2 (by rw [IsDiscCx.ncard_eq hD, h1]), hx⟩
  · rintro ⟨s, hs, hx⟩
    obtain ⟨e, he, h2, hse⟩ := d.bdPure s hs
    exact ⟨e, (mem_edgeSet hD).2 ⟨d.bdSub he, h2⟩, by
      rw [← IsDiscCx.ncard_eq hD]; exact (d.bd e (d.bdSub he) h2).1 he, hull_mono hse hx⟩

/-- The bounds of Lemma 2.1 for a disc with at most `N` triangles. -/
theorem disc_bounds {m : ℕ} (hN1 : 1 ≤ N) (hm : (m : ℝ) ≤ N) (hR : 1 ≤ R)
    (hRN : R ≤ Real.exp N) :
    discConst R m ≤ Real.exp (20 * N ^ 2) ∧ 8 * R * ((m : ℝ) + 2) ^ 2 ≤ Real.exp (8 * N) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h9 : (4608 : ℝ) ≤ Real.exp 9 := by
    calc (4608 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := by gcongr
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (8 : ℝ) ≤ Real.exp 3 := by
    calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (m : ℝ) + 2 ≤ Real.exp (N + 1) := by linarith [Real.add_one_le_exp (N + 1)]
  constructor
  · have hb : 4608 * R ^ 3 * ((m : ℝ) + 2) ^ 4 ≤ Real.exp (20 * N) := by
      calc 4608 * R ^ 3 * ((m : ℝ) + 2) ^ 4
          ≤ Real.exp 9 * Real.exp N ^ 3 * Real.exp (N + 1) ^ 4 := by gcongr
        _ = Real.exp (9 + 3 * N + 4 * (N + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add]; norm_num
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    unfold discConst
    calc (4608 * R ^ 3 * ((m : ℝ) + 2) ^ 4) ^ m ≤ Real.exp (20 * N) ^ m := by gcongr
      _ = Real.exp (m * (20 * N)) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · calc 8 * R * ((m : ℝ) + 2) ^ 2
        ≤ Real.exp 3 * Real.exp N * Real.exp (N + 1) ^ 2 := by gcongr
      _ = Real.exp (3 + N + 2 * (N + 1)) := by
        rw [← Real.exp_nat_mul, Real.exp_add, Real.exp_add]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem card_triSet_le (hT : T.faces.Finite) (hD : D.faces.Finite) (h : D.faces ⊆ T.faces)
    (hN : (T.faces.ncard : ℝ) ≤ N) : ((triSet hD).card : ℝ) ≤ N := by
  refine le_trans ?_ hN
  rw [← ncard_coe_finset]
  exact_mod_cast ncard_le_ncard (fun t ht => h ((mem_triSet hD).1 (Finset.mem_coe.1 ht)).1) hT

/-- The chart of a disc of `T`, with a better bound on the boundary. -/
theorem IsDiscCx.exists_chart (hT : T.faces.Finite) (d : IsDiscCx T D B) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) :
    ∃ δ : Sp 3 → Dbl ℝ, IsDiscChart (Real.exp (38 * N ^ 2)) B.space D.space δ ∧
      IsDist (Real.exp (8 * N)) δ B.space (sphere 0 1) := by
  have hD := hT.subset d.sub
  obtain ⟨C⟩ := d.chart
  obtain ⟨δ, h1, h2⟩ := exists_discChart hD C hR fun t ht =>
    Ctrl.sub d.sub ((mem_triSet hD).1 ht).1 (hc t (d.sub ((mem_triSet hD).1 ht).1))
  rw [d.bdSp_eq hD] at h1 h2
  obtain ⟨b1, b2⟩ := disc_bounds hN1 (card_triSet_le hT hD d.sub hN) hR hRN
  exact ⟨δ, ⟨h1.sub, h1.dist.mono (b1.trans (Real.exp_le_exp.2 (by nlinarith))), h1.bdry⟩,
    h2.mono b2⟩

/-- The chart of a disc of `T`, with given values on the boundary. -/
theorem IsDiscCx.exists_chart_ext {X : SimplicialComplex ℝ (Sp 3)} (hT : T.faces.Finite)
    (dX : IsDiscCx T X B) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) {δ : Sp 3 → Dbl ℝ}
    (h2 : IsDist (Real.exp (8 * N)) δ B.space (sphere 0 1)) :
    ∃ δ' : Sp 3 → Dbl ℝ, IsDiscChart (Real.exp (38 * N ^ 2)) B.space X.space δ' ∧
      EqOn δ' δ B.space := by
  have hX := hT.subset dX.sub
  obtain ⟨CX⟩ := dX.chart
  obtain ⟨c1, c2⟩ := disc_bounds hN1 (card_triSet_le hT hX dX.sub hN) hR hRN
  obtain ⟨δ', h3, h4⟩ := exists_discChart_ext hX CX hR (fun t ht =>
    Ctrl.sub dX.sub ((mem_triSet hX).1 ht).1 (hc t (dX.sub ((mem_triSet hX).1 ht).1))) (τ := δ)
    (Rτ := Real.exp (8 * N)) (by rw [dX.bdSp_eq hX]; exact h2)
  rw [dX.bdSp_eq hX] at h3 h4
  refine ⟨δ', ⟨h3.sub, h3.dist.mono ?_, h3.bdry⟩, h4⟩
  have h5 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h6 : 0 ≤ discConst R (triSet hX).card := by unfold discConst; positivity
  calc 3 * (Real.exp (8 * N) * (8 * R * (((triSet hX).card : ℝ) + 2) ^ 2)) *
        discConst R (triSet hX).card
      ≤ Real.exp 2 * (Real.exp (8 * N) * Real.exp (8 * N)) * Real.exp (20 * N ^ 2) := by
        gcongr
    _ = Real.exp (2 + (8 * N + 8 * N) + 20 * N ^ 2) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- **Charts of the three discs**, with the same values on the common boundary. -/
theorem exists_charts (hT : T.faces.Finite) (θ : IsTheta T D D₁ D₂ B) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R) (hRN : R ≤ Real.exp N)
    (hc : ∀ s ∈ T.faces, Ctrl T R s) :
    ∃ δ δ₁ δ₂ : Sp 3 → Dbl ℝ, IsDiscChart (Real.exp (38 * N ^ 2)) B.space D.space δ ∧
      IsDiscChart (Real.exp (38 * N ^ 2)) B.space D₁.space δ₁ ∧
      IsDiscChart (Real.exp (38 * N ^ 2)) B.space D₂.space δ₂ ∧
      EqOn δ₁ δ B.space ∧ EqOn δ₂ δ B.space := by
  obtain ⟨δ, h1, h2⟩ := θ.d.exists_chart hT hN1 hN hR hRN hc
  obtain ⟨δ₁, a1, a2⟩ := θ.d₁.exists_chart_ext hT hN1 hN hR hRN hc h2
  obtain ⟨δ₂, a3, a4⟩ := θ.d₂.exists_chart_ext hT hN1 hN hR hRN hc h2
  exact ⟨δ, δ₁, δ₂, h1, a1, a3, a2, a4⟩

/-! ### The spaces -/

theorem IsRegion.space_eq (r : IsRegion T K F D) : K.space = tetraSp T K.faces := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, h4, hst⟩ := r.pure s hs
    exact ⟨t, r.sub ht, h4, ht, hull_mono hst hx⟩
  · rintro ⟨s, -, -, hs, hx⟩
    exact SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx⟩

/-- Two regions without a common tetrahedron meet in their common disc. -/
theorem inter_eq {K K' F G G' B : SimplicialComplex ℝ (Sp 3)} (hT : T.faces.Finite)
    (dF : IsDiscCx T F B) (hGG' : ∀ s ∈ G.faces, s ∈ G'.faces → s ∈ B.faces)
    (r : IsRegion T K G F) (r' : IsRegion T K' G' F)
    (h : ∀ s ∈ T.faces, s.card = 4 → s ∈ K.faces → s ∉ K'.faces) :
    K.space ∩ K'.space = F.space := by
  refine space_inter r.sub r'.sub fun s => ⟨fun hs =>
    ⟨r.symm.disc_sub hT dF hs, r'.symm.disc_sub hT dF hs⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨t, ht, h4, hst⟩ := r.pure s h1
  obtain ⟨t', ht', h4', hst'⟩ := r'.pure s h2
  have a1 := r.mem_bdry hT h1 (r'.sub ht') h4' hst' fun h5 => h t' (r'.sub ht') h4' h5 ht'
  have a2 := r'.mem_bdry hT h2 (r.sub ht) h4 hst (h t (r.sub ht) h4 ht)
  rcases a1 with a1 | a1
  · rcases a2 with a2 | a2
    · exact dF.bdSub (hGG' s a1 a2)
    · exact a2
  · exact a1

theorem IsTheta.inter (θ : IsTheta T D D₁ D₂ B) : D₁.space ∩ D.space = B.space ∧
    D₂.space ∩ D.space = B.space ∧ D₁.space ∩ D₂.space = B.space :=
  ⟨space_inter θ.d₁.sub θ.d.sub fun s => ⟨fun h => ⟨θ.d₁.bdSub h, θ.d.bdSub h⟩,
      fun h => θ.h₁ s h.1 h.2⟩,
    space_inter θ.d₂.sub θ.d.sub fun s => ⟨fun h => ⟨θ.d₂.bdSub h, θ.d.bdSub h⟩,
      fun h => θ.h₂ s h.1 h.2⟩,
    space_inter θ.d₁.sub θ.d₂.sub fun s => ⟨fun h => ⟨θ.d₁.bdSub h, θ.d₂.bdSub h⟩,
      fun h => θ.h₁₂ s h.1 h.2⟩⟩

/-! ### The two gluings -/

/-- The bound for the chart of the boundary sphere. -/
noncomputable def bdConst (N : ℝ) : ℝ := 2 * 4 * Real.exp (38 * N ^ 2)

/-- The bound of Proposition 2.6. -/
noncomputable def thetaConst (N : ℝ) : ℝ := Real.exp (40000000 * N ^ 2)

/-- The case of two regions without a common tetrahedron: Lemma 2.3. -/
theorem theta_union (hT : T.faces.Finite) (θ : IsTheta T D D₁ D₂ B) (r₁ : IsRegion T K₁ D₁ D)
    (r₂ : IsRegion T K₂ D₂ D) (hN1 : 1 ≤ N) (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R)
    (hRN : R ≤ Real.exp N) (hc : ∀ s ∈ T.faces, Ctrl T R s) {L₁ L₂ : ℝ}
    (h₁ : Filled (Dbl ℝ) (bdConst N) L₁ K₁.space (D₁.space ∪ D.space))
    (h₂ : Filled (Dbl ℝ) (bdConst N) L₂ K₂.space (D₂.space ∪ D.space))
    (h : ∀ s ∈ T.faces, s.card = 4 → s ∈ K₁.faces → s ∉ K₂.faces) :
    Filled (Dbl ℝ) (bdConst N) (thetaConst N * (L₁ * L₂)) (diffCx T K₁ K₂).space
      (D₁.space ∪ D₂.space) := by
  obtain ⟨δ, δ₁, δ₂, d, d₁, d₂, e₁, e₂⟩ := exists_charts hT θ hN1 hN hR hRN hc
  obtain ⟨i₁, i₂, i₁₂⟩ := θ.inter
  have r := region_symmDiff hT θ r₁ r₂
  have hsp : (diffCx T K₁ K₂).space = K₁.space ∪ K₂.space := by
    rw [r.space_eq, r₁.space_eq, r₂.space_eq]
    ext x
    constructor
    · rintro ⟨s, h1, h2, h3, hx⟩
      have h3 := (mem_genCx h1 h2).1 h3
      by_cases h4 : s ∈ K₁.faces
      · exact Or.inl ⟨s, h1, h2, h4, hx⟩
      · exact Or.inr ⟨s, h1, h2, by by_contra h5; exact h3 (iff_of_false h4 h5), hx⟩
    · rintro (⟨s, h1, h2, h3, hx⟩ | ⟨s, h1, h2, h3, hx⟩)
      · exact ⟨s, h1, h2, (mem_genCx h1 h2).2 fun h4 => h s h1 h2 h3 (h4.1 h3), hx⟩
      · exact ⟨s, h1, h2, (mem_genCx h1 h2).2 fun h4 => h s h1 h2 (h4.2 h3) h3, hx⟩
  rw [hsp]
  have hL₁ : 1 ≤ L₁ := h₁.2.choose_spec.1.one_le
  have hL₂ : 1 ≤ L₂ := h₂.2.choose_spec.1.one_le
  refine (fill_union' isPolyNorm_dbl h₁ h₂ (inter_eq hT θ.d θ.h₁₂ r₁ r₂ h) d d₁ d₂ i₁ i₂ i₁₂ e₁
    e₂).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h8 : (1536 : ℝ) ≤ Real.exp 8 := by
    calc (1536 : ℝ) ≤ 2.7 ^ 8 := by norm_num
      _ ≤ Real.exp 1 ^ 8 := by gcongr
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  unfold bdConst thetaConst
  calc 12 * (4 : ℝ) ^ 2 * Real.exp (38 * N ^ 2) * (2 * 4 * Real.exp (38 * N ^ 2))
      = 1536 * (Real.exp (38 * N ^ 2) * Real.exp (38 * N ^ 2)) := by ring
    _ ≤ Real.exp 8 * (Real.exp (38 * N ^ 2) * Real.exp (38 * N ^ 2)) := by gcongr
    _ = Real.exp (8 + (38 * N ^ 2 + 38 * N ^ 2)) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- The case where the first region is contained in the second one: Lemma 2.5. -/
theorem theta_remove (hT : T.faces.Finite) (θ : IsTheta T D D₁ D₂ B) (r₁ : IsRegion T K₁ D₁ D)
    (r₂ : IsRegion T K₂ D₂ D) (hN1 : 1 ≤ N) (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R)
    (hRN : R ≤ Real.exp N) (hc : ∀ s ∈ T.faces, Ctrl T R s) {L₁ L₂ : ℝ}
    (h₁ : Filled (Dbl ℝ) (bdConst N) L₁ K₁.space (D₁.space ∪ D.space))
    (h₂ : Filled (Dbl ℝ) (bdConst N) L₂ K₂.space (D₂.space ∪ D.space))
    (h : ∀ s ∈ T.faces, s.card = 4 → s ∈ K₁.faces → s ∈ K₂.faces) :
    Filled (Dbl ℝ) (bdConst N) (thetaConst N * (L₁ * L₂)) (diffCx T K₁ K₂).space
      (D₁.space ∪ D₂.space) := by
  classical
  obtain ⟨δ, δ₁, δ₂, d, d₁, d₂, e₁, e₂⟩ := exists_charts hT θ hN1 hN hR hRN hc
  obtain ⟨i₁, i₂, i₁₂⟩ := θ.inter
  have r := region_symmDiff hT θ r₁ r₂
  have hsp : (diffCx T K₁ K₂).space ∪ K₁.space = K₂.space := by
    rw [r.space_eq, r₁.space_eq, r₂.space_eq]
    ext x
    constructor
    · rintro (⟨s, h1, h2, h3, hx⟩ | ⟨s, h1, h2, h3, hx⟩)
      · have h3 := (mem_genCx h1 h2).1 h3
        refine ⟨s, h1, h2, ?_, hx⟩
        by_contra h4
        exact h3 (iff_of_false (fun h5 => h4 (h s h1 h2 h5)) h4)
      · exact ⟨s, h1, h2, h s h1 h2 h3, hx⟩
    · rintro ⟨s, h1, h2, h3, hx⟩
      by_cases h4 : s ∈ K₁.faces
      · exact Or.inr ⟨s, h1, h2, h4, hx⟩
      · exact Or.inl ⟨s, h1, h2, (mem_genCx h1 h2).2 fun h5 => h4 (h5.2 h3), hx⟩
  have hAN : (diffCx T K₁ K₂).space ∩ K₁.space = D₁.space := by
    refine inter_eq hT θ.d₁ θ.h₂ r.symm r₁.symm fun s h1 h2 h3 h4 => ?_
    exact (mem_genCx h1 h2).1 h3 (iff_of_true h4 (h s h1 h2 h4))
  have hKN : ((diffCx T K₁ K₂).faces.ncard : ℝ) ≤ N :=
    le_trans (by exact_mod_cast ncard_le_ncard r.sub hT) hN
  have hD₁ := hT.subset θ.d₁.sub
  set S : Finset (Finset (Sp 3)) := hD₁.toFinset.filter fun σ => σ ∉ B.faces with hSdef
  have hS : ∀ σ, σ ∈ S ↔ σ ∈ D₁.faces ∧ σ ∉ B.faces := fun σ => by simp [hSdef]
  obtain ⟨C₁⟩ := θ.d₁.chart
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (8 : ℝ) ≤ Real.exp 3 := by
    calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h13 : (168192 : ℝ) ≤ Real.exp 13 := by
    calc (168192 : ℝ) ≤ 2.7 ^ 13 := by norm_num
      _ ≤ Real.exp 1 ^ 13 := by gcongr
      _ = Real.exp 13 := by rw [← Real.exp_nat_mul]; norm_num
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
  set M := Real.exp (2000608 * N ^ 2) with hMdef
  have hPM : Real.exp (38 * N ^ 2) ≤ M := Real.exp_le_exp.2 (by nlinarith)
  have hPb : bdConst N ≤ M := by
    unfold bdConst
    calc 2 * 4 * Real.exp (38 * N ^ 2) ≤ Real.exp 3 * Real.exp (38 * N ^ 2) := by
          gcongr; linarith
      _ = Real.exp (3 + 38 * N ^ 2) := by rw [Real.exp_add]
      _ ≤ M := Real.exp_le_exp.2 (by nlinarith)
  have h4M : 4 ≤ M := by
    have : Real.exp 3 ≤ M := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hM : collarConst 4 (Real.exp (38 * N ^ 2)) (4 * N * R) (65536 * N) S
      (linkBound (hT.subset r.sub) R) ≤ M := by
    refine (regionConst_le (hT.subset r.sub) (r.disc_sub hT θ.d₁) (fun σ hσ => ((hS σ).1 hσ).1)
      hKN hN1 hR hRN (Real.exp_pos _).le le_rfl).trans (Real.exp_le_exp.2 ?_)
    linarith
  have hfill := fill_remove_region (n := N) hT r.sub r.int r.pure (r.disc_sub hT θ.d₁)
    (r.symm.disc_sub hT θ.d₂) (fun s => ⟨fun h => ⟨θ.d₁.bdSub h, θ.d₂.bdSub h⟩,
      fun h => θ.h₁₂ s h.1 h.2⟩) r.bd hS C₁ hR hc hKN hN1 (N := K₁.space) (N₁ := D.space)
    (by rw [hsp, union_comm]; exact h₂) (by rw [union_comm]; exact h₁) hAN d₁ d₂ d
    (by rw [inter_comm]; exact i₁) (by rw [inter_comm]; exact i₂) (e₁.trans e₂.symm) e₁.symm
    hM hPM hPb h4M
  -- back to the fixed bound on the boundary
  obtain ⟨φ, hφ, -, -⟩ := exists_sphereChart isPolyNorm_dbl d₁ d₂ i₁₂ (e₁.trans e₂.symm)
  obtain ⟨f, hf, hfφ⟩ := hfill.refill hφ
  have hL₁ : 1 ≤ L₁ := h₁.2.choose_spec.1.one_le
  have hL₂ : 1 ≤ L₂ := h₂.2.choose_spec.1.one_le
  refine ⟨hfill.1, f, hf.mono ?_, hφ.congr hfφ.symm⟩
  have hfin : 168192 * (Real.exp (38 * N ^ 2) * M ^ 15) ≤ thetaConst N := by
    calc 168192 * (Real.exp (38 * N ^ 2) * M ^ 15)
        ≤ Real.exp 13 * (Real.exp (38 * N ^ 2) * M ^ 15) := by gcongr
      _ = Real.exp (13 + (38 * N ^ 2 + 15 * (2000608 * N ^ 2))) := by
          rw [hMdef, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add]; norm_num
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  calc 3 * (2 * 4 * Real.exp (38 * N ^ 2) * (2 * 4 * M)) * (876 * M ^ 14 * (L₂ * L₁))
      = 168192 * (Real.exp (38 * N ^ 2) * M ^ 15) * (L₁ * L₂) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfin (by positivity)

/-- **Proposition 2.6 of [Alex].** `D`, `D₁`, `D₂` are three discs with the same boundary that meet
nowhere else. If the regions bounded by `D₁ ∪ D` and `D₂ ∪ D` have charts of distortion `L₁` and
`L₂`, then `diffCx T K₁ K₂` is bounded by `D₁ ∪ D₂` and has a chart of distortion at most
`exp (4 * 10 ^ 7 * N ^ 2) * (L₁ * L₂)`. -/
theorem theta_fill (hT : T.faces.Finite) (θ : IsTheta T D D₁ D₂ B) (r₁ : IsRegion T K₁ D₁ D)
    (r₂ : IsRegion T K₂ D₂ D) (hN1 : 1 ≤ N) (hN : (T.faces.ncard : ℝ) ≤ N) (hR : 1 ≤ R)
    (hRN : R ≤ Real.exp N) (hc : ∀ s ∈ T.faces, Ctrl T R s) {L₁ L₂ : ℝ}
    (h₁ : Filled (Dbl ℝ) (bdConst N) L₁ K₁.space (D₁.space ∪ D.space))
    (h₂ : Filled (Dbl ℝ) (bdConst N) L₂ K₂.space (D₂.space ∪ D.space)) :
    IsRegion T (diffCx T K₁ K₂) D₁ D₂ ∧
      Filled (Dbl ℝ) (bdConst N) (thetaConst N * (L₁ * L₂)) (diffCx T K₁ K₂).space
        (D₁.space ∪ D₂.space) := by
  refine ⟨region_symmDiff hT θ r₁ r₂, ?_⟩
  rcases theta_cases hT θ r₁ r₂ with h | h | h
  · exact theta_union hT θ r₁ r₂ hN1 hN hR hRN hc h₁ h₂ h
  · exact theta_remove hT θ r₁ r₂ hN1 hN hR hRN hc h₁ h₂ h
  · rw [diffCx_comm, union_comm D₁.space, mul_comm L₁]
    exact theta_remove hT θ.swap r₂ r₁ hN1 hN hR hRN hc h₂ h₁ h

/-- A region is determined by its boundary. -/
theorem IsRegion.unique (hT : T.faces.Finite) (r₁ : IsRegion T K₁ F D) (r₂ : IsRegion T K₂ F D) :
    K₁.faces = K₂.faces := by
  have hint : tetraSp T {s | ¬ (s ∈ K₁.faces ↔ s ∈ K₂.faces)} ⊆ interior T.space := by
    rintro x ⟨s, -, -, hs, hx⟩
    by_cases h1 : s ∈ K₁.faces
    · exact r₁.int (SimplicialComplex.mem_space_iff.2 ⟨s, h1, hx⟩)
    · exact r₂.int (SimplicialComplex.mem_space_iff.2
        ⟨s, by by_contra h2; exact hs (iff_of_false h1 h2), hx⟩)
  have key := closed_empty hT hint fun τ hτ h3 u hu hu4 hτu huQ u' hu' hu4' hτu' => by
    have hc := hint ⟨u, hu, hu4, huQ, hull_mono hτu (bar_mem (T.nonempty_of_mem_faces hτ))⟩
    obtain ⟨v, v', -, hv, hsep⟩ := sep_iff hT hτ h3 hc
    have a : (v ∈ K₁.faces ↔ v' ∉ K₁.faces) ↔ (v ∈ K₂.faces ↔ v' ∉ K₂.faces) := by
      rw [← hsep, ← hsep, ← bdryTri_iff_sep hT r₁.sub r₁.int h3,
        ← bdryTri_iff_sep hT r₂.sub r₂.int h3, r₁.bd τ h3, r₂.bd τ h3]
    rw [mem_ofPred_eq] at huQ ⊢
    rcases (hv u).1 ⟨hu, hu4, hτu⟩ with rfl | rfl <;>
      rcases (hv u').1 ⟨hu', hu4', hτu'⟩ with rfl | rfl <;> tauto
  have h4 : ∀ s ∈ T.faces, s.card = 4 → (s ∈ K₁.faces ↔ s ∈ K₂.faces) := fun s hs h =>
    not_not.1 (key s hs h)
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, ht4, hst⟩ := r₁.pure s hs
    exact K₂.down_closed ((h4 t (r₁.sub ht) ht4).1 ht) hst (K₁.nonempty_of_mem_faces hs)
  · intro hs
    obtain ⟨t, ht, ht4, hst⟩ := r₂.pure s hs
    exact K₁.down_closed ((h4 t (r₂.sub ht) ht4).2 ht) hst (K₂.nonempty_of_mem_faces hs)

end DetCofPos.Alexander
