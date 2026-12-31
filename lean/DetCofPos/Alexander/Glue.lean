import DetCofPos.Alexander.Model

/-!
# Union and removal of balls

Lemmas 2.2, 2.3 and 2.5 of [Alex]. The model ball is `closedBall 0 1` in `Dbl W`.

* `Filled Pb L A S`: `A` has a chart of distortion at most `L` that sends `S` onto the sphere, and
  the restriction to `S` has distortion at most `Pb`. This replaces `λ(A) ≤ log L`.
* `Filled.refill`: Lemma 2.2, the values on `S` can be prescribed.
* `IsDiscChart P c F δ`: `δ` is a chart of the disc `F` with boundary `c`.
* `fill_union`: Lemma 2.3.
* `fill_remove`: Lemma 2.5. If `X = A ∪ N`, where `A` and `N` meet in a disc of their boundaries,
  then `A` has a chart of distortion at most `C L_X L_N`. The factors `L_X` and `L_N` have
  exponent one, and `C` does not depend on them. This is the additivity of the logarithms.

What is not proved here: the existence of the disc charts (Lemma 2.1) and of the collar `V` of
`A ∩ N` in `A` (Lemma 2.4). They are hypotheses of `fill_remove`, on the sets at hand.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- `A` has a chart onto the model ball, with the given bounds inside and on `S`. -/
def Filled (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] (Pb L : ℝ) (A S : Set E) : Prop :=
  S ⊆ A ∧ ∃ f : E → Dbl W, IsDist L f A (closedBall 0 1) ∧ IsDist Pb f S (sphere 0 1)

/-- **Lemma 2.2 of [Alex].** The values on the boundary can be prescribed. -/
theorem Filled.refill {Pb L P : ℝ} {A S : Set E} (h : Filled W Pb L A S) {θ : E → Dbl W}
    (hθ : IsDist P θ S (sphere 0 1)) :
    ∃ f : E → Dbl W, IsDist (3 * (P * Pb) * L) f A (closedBall 0 1) ∧ EqOn f θ S := by
  obtain ⟨hS, f, hf, hfS⟩ := h
  obtain ⟨g, hg, hgf, -⟩ := hfS.symm
  obtain ⟨hc, hcs⟩ := (hθ.comp hg).cone
  refine ⟨_, hc.comp hf, fun x hx => ?_⟩
  change coneMap (θ ∘ g) (f x) = θ x
  rw [hcs (hfS.mapsTo hx)]
  exact congrArg θ (hgf hx)

/-- `δ` is a chart of `F` onto the unit ball of `W`, which sends `c` onto the unit sphere. -/
structure IsDiscChart (P : ℝ) (c F : Set E) (δ : E → W) : Prop where
  sub : c ⊆ F
  dist : IsDist P δ F (closedBall 0 1)
  bdry : δ '' c = sphere 0 1

theorem IsDiscChart.norm_eq {P : ℝ} {c F : Set E} {δ : E → W} (h : IsDiscChart P c F δ) {x : E}
    (hx : x ∈ c) : ‖δ x‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (h.bdry ▸ mem_image_of_mem δ hx)

variable {κ P : ℝ} {c F F₁ F₂ : Set E} {δ δ₁ δ₂ : E → W}

/-- Two discs with the same boundary form a sphere. -/
theorem exists_sphereChart (hW : IsPolyNorm κ W) (h₁ : IsDiscChart P c F₁ δ₁)
    (h₂ : IsDiscChart P c F₂ δ₂) (hc : F₁ ∩ F₂ = c) (he : EqOn δ₁ δ₂ c) :
    ∃ θ : E → Dbl W, IsDist (2 * κ * P) θ (F₁ ∪ F₂) (sphere 0 1) ∧
      EqOn θ (lift 1 ∘ δ₁) F₁ ∧ EqOn θ (lift (-1) ∘ δ₂) F₂ := by
  have g₁ := (lift_isDist hW (σ := 1) (by norm_num)).comp h₁.dist
  have g₂ := (lift_isDist hW (σ := -1) (by norm_num)).comp h₂.dist
  have agree : EqOn (lift 1 ∘ δ₁) (lift (-1) ∘ δ₂) (F₁ ∩ F₂) := by
    intro x hx
    rw [hc] at hx
    change lift 1 (δ₁ x) = lift (-1) (δ₂ x)
    rw [← he hx]
    exact lift_eq_of_norm (h₁.norm_eq hx) _ _
  obtain ⟨θ, hθ, e₁, e₂⟩ := g₁.glue g₂ agree
    (by rw [hc, image_comp, h₁.bdry, graph_inter])
  rw [graph_union] at hθ
  exact ⟨θ, hθ.mono (by linarith), e₁, e₂⟩

/-- A chart of `A` onto a half ball, with prescribed values on the two discs of its boundary. -/
theorem Filled.half {Pb L : ℝ} {A : Set E} (hW : IsPolyNorm κ W) (h : Filled W Pb L A (F₁ ∪ F₂))
    {θ : E → Dbl W} (hθ : IsDist P θ (F₁ ∪ F₂) (sphere 0 1)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (e₁ : EqOn θ (lift s ∘ δ₁) F₁) (e₂ : EqOn θ (lift (-s) ∘ δ₂) F₂)
    (m₁ : MapsTo δ₁ F₁ (closedBall 0 1)) (m₂ : MapsTo δ₂ F₂ (closedBall 0 1)) :
    ∃ f : E → Dbl W, IsDist (κ * (3 * (P * Pb) * L)) f A (Alexander.half W s) ∧
      EqOn f (lift s ∘ δ₁) F₁ ∧ EqOn f (lift 0 ∘ δ₂) F₂ := by
  obtain ⟨f, hf, hfθ⟩ := h.refill hθ
  obtain ⟨k, hk, hks, -⟩ := (shear_isDist hW hs).symm
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  refine ⟨k ∘ f, hk.comp hf, fun x hx => ?_, fun x hx => ?_⟩
  · have hw := mem_closedBall_zero_iff.1 (m₁ hx)
    change k (f x) = lift s (δ₁ x)
    rw [hfθ (Or.inl hx), e₁ hx]
    change k (lift s (δ₁ x)) = _
    conv_lhs => rw [← shear_lift_self s (δ₁ x)]
    refine hks ⟨?_, ?_⟩
    · change ‖δ₁ x‖ + |s * (1 - ‖δ₁ x‖)| ≤ 1
      rw [abs_mul, hs1, abs_of_nonneg (by linarith)]; linarith
    · change 0 ≤ s * (s * (1 - ‖δ₁ x‖))
      rw [← mul_assoc, hs2]; linarith
  · have hw := mem_closedBall_zero_iff.1 (m₂ hx)
    change k (f x) = lift 0 (δ₂ x)
    rw [hfθ (Or.inr hx), e₂ hx]
    change k (lift (-s) (δ₂ x)) = _
    rw [← shear_lift_zero s (δ₂ x)]
    refine hks ⟨?_, ?_⟩
    · change ‖δ₂ x‖ + |0 * (1 - ‖δ₂ x‖)| ≤ 1
      rw [zero_mul, abs_zero]; linarith
    · change 0 ≤ s * (0 * (1 - ‖δ₂ x‖))
      rw [zero_mul, mul_zero]

/-- **Lemma 2.3 of [Alex].** `A₁` and `A₂` meet in the disc `F`, and `F₁`, `F₂` are the other discs
of their boundaries. The values on `F₁` and `F₂` are prescribed. -/
theorem fill_union (hW : IsPolyNorm κ W) {Pb L₁ L₂ : ℝ} {A₁ A₂ : Set E}
    (h₁ : Filled W Pb L₁ A₁ (F₁ ∪ F)) (h₂ : Filled W Pb L₂ A₂ (F₂ ∪ F)) (hA : A₁ ∩ A₂ = F)
    (d : IsDiscChart P c F δ) (d₁ : IsDiscChart P c F₁ δ₁) (d₂ : IsDiscChart P c F₂ δ₂)
    (hc₁ : F₁ ∩ F = c) (hc₂ : F₂ ∩ F = c) (e₁ : EqOn δ₁ δ c) (e₂ : EqOn δ₂ δ c) :
    ∃ f : E → Dbl W,
      IsDist (6 * κ ^ 2 * P * Pb * (L₁ + L₂)) f (A₁ ∪ A₂) (closedBall 0 1) ∧
      EqOn f (lift 1 ∘ δ₁) F₁ ∧ EqOn f (lift (-1) ∘ δ₂) F₂ := by
  obtain ⟨θ₁, hθ₁, a₁, b₁⟩ := exists_sphereChart hW d₁ d hc₁ e₁
  obtain ⟨θ₂, hθ₂, a₂, b₂⟩ := exists_sphereChart hW d d₂ (by rw [inter_comm, hc₂]) e₂.symm
  rw [union_comm] at hθ₂
  obtain ⟨f₁, hf₁, p₁, q₁⟩ := h₁.half hW hθ₁ (Or.inl rfl) a₁ b₁ d₁.dist.mapsTo d.dist.mapsTo
  obtain ⟨f₂, hf₂, p₂, q₂⟩ := h₂.half hW hθ₂ (Or.inr rfl) b₂ (by rwa [neg_neg]) d₂.dist.mapsTo
    d.dist.mapsTo
  obtain ⟨f, hf, r₁, r₂⟩ := hf₁.glue hf₂ (by rw [hA]; exact q₁.trans q₂.symm) (by
    rw [hA, half_inter, q₁.image_eq, image_comp, d.dist.image,
      (lift_isDist hW (σ := 0) (by norm_num)).image])
  rw [half_union] at hf
  exact ⟨f, hf.mono (le_of_eq (by ring)), (r₁.mono (subset_union_left.trans h₁.1)).trans p₁,
    (r₂.mono (subset_union_left.trans h₂.1)).trans p₂⟩

/-- The constant of `fill_remove`. It does not depend on the distortions of the charts of `X` and
`N`. -/
def removeConst (κ P Pb Lv K : ℝ) : ℝ :=
  6 * κ * P * Pb * (P ^ 2 + P) * (36 * κ ^ 3 * P ^ 2 * Pb ^ 2 * Lv * (1 + Lv) + K)

/-- **Lemma 2.5 of [Alex].** `A` and `N` meet in the disc `F`. The boundary of `A` is `F ∪ D₁`, that
of `N` is `N₁ ∪ F`, and that of `A ∪ N` is `N₁ ∪ D₁`. The set `V` is a collar of `F` in `A`, with
boundary `V₁ ∪ F`, and `Y` is the rest of `A`. -/
theorem fill_remove (hW : IsPolyNorm κ W) {Pb Lx Ln Lv K : ℝ} {A N V Y D₁ N₁ V₁ : Set E}
    {δD δN δV : E → W}
    (hX : Filled W Pb Lx (A ∪ N) (N₁ ∪ D₁)) (hN : Filled W Pb Ln N (N₁ ∪ F))
    (hV : Filled W Pb Lv V (V₁ ∪ F)) (hAN : A ∩ N = F)
    (hVY : V ∪ Y = A) (hVY₁ : V ∩ Y ⊆ V₁) (hY : IsCells K Y)
    (hD : D₁ ⊆ A) (hDV : D₁ ∩ V ⊆ V₁)
    (d : IsDiscChart P c F δ) (dD : IsDiscChart P c D₁ δD) (dN : IsDiscChart P c N₁ δN)
    (dV : IsDiscChart P c V₁ δV) (cD : F ∩ D₁ = c) (cN : N₁ ∩ F = c) (cV : V₁ ∩ F = c)
    (cND : N₁ ∩ D₁ = c)
    (eD : EqOn δ δD c) (eN : EqOn δN δ c) (eV : EqOn δV δ c) (hK : 1 ≤ K) :
    Filled W (2 * κ * P) (removeConst κ P Pb Lv K * (Lx * Ln)) A (F ∪ D₁) := by
  have hFV : F ⊆ V := subset_union_right.trans hV.1
  have hVA : V ⊆ A := hVY ▸ subset_union_left
  have hNV : N ∩ V = F := by
    refine Subset.antisymm (fun x hx => hAN ▸ ⟨hVA hx.2, hx.1⟩) fun x hx => ⟨?_, hFV hx⟩
    exact (hAN.symm ▸ hx : x ∈ A ∩ N).2
  have hκ : 2 ≤ κ := hW.1
  have hP := d.dist.one_le
  obtain ⟨-, g, hg, hgS⟩ := hX
  have hPb := hgS.one_le
  have hLx := hg.one_le
  have hLn : 1 ≤ Ln := hN.2.choose_spec.1.one_le
  have hLv : 1 ≤ Lv := hV.2.choose_spec.1.one_le
  -- the charts of `V ∪ N` and of `V`, with the same values on `V₁`
  obtain ⟨Φ', hΦ', p₁, p₂⟩ := fill_union hW hN hV hNV d dN dV cN cV eN eV
  obtain ⟨θ, hθ, q₁, q₂⟩ := exists_sphereChart hW d dV (by rw [inter_comm, cV]) eV.symm
  rw [union_comm] at hθ
  obtain ⟨Φ, hΦ, hΦθ⟩ := hV.refill hθ
  obtain ⟨Ψ, hΨ, hΨl, -⟩ := hΦ'.symm
  have hψ := hΨ.comp hΦ
  have hV₁ : V₁ ⊆ V := subset_union_left.trans hV.1
  have hN₁ : N₁ ⊆ N := subset_union_left.trans hN.1
  have fix : ∀ x ∈ V₁, (Ψ ∘ Φ) x = x := by
    intro x hx
    change Ψ (Φ x) = x
    rw [hΦθ (Or.inl hx), q₂ hx, ← p₂ hx]
    exact hΨl (Or.inr (hV₁ hx))
  -- extension by the identity
  obtain ⟨ψ, hψ, r₁, r₂⟩ := hψ.glue (hY.id hK) (fun x hx => fix x (hVY₁ hx)) (by
    rintro x ⟨hx, hxY⟩
    have hxV : x ∈ V := by
      rcases hx with hx | hx
      · exact hFV (hAN ▸ ⟨hVY ▸ Or.inr hxY, hx⟩)
      · exact hx
    exact ⟨x, ⟨hxV, hxY⟩, fix x (hVY₁ ⟨hxV, hxY⟩)⟩)
  have hXY : N ∪ V ∪ Y = A ∪ N := by rw [union_assoc, hVY, union_comm]
  rw [hVY, hXY] at hψ
  -- `ψ` on the boundary of `A` does not see the chart of `N`
  have ψD : EqOn id ψ D₁ := by
    intro x hx
    rcases (hVY.symm ▸ hD hx : x ∈ V ∪ Y) with h | h
    · rw [r₁ h, fix x (hDV ⟨hx, h⟩)]; rfl
    · rw [r₂ h]
  obtain ⟨ν, hν, -, hνr⟩ := dN.dist.symm
  have ψF : EqOn (ν ∘ δ) ψ F := by
    intro x hx
    have h1 := d.dist.mapsTo hx
    have h2 : ν (δ x) ∈ N₁ := hν.mapsTo h1
    rw [r₁ (hFV hx)]
    change ν (δ x) = Ψ (Φ x)
    rw [hΦθ (Or.inr hx), q₁ hx]
    change ν (δ x) = Ψ (lift 1 (δ x))
    have h3 : Φ' (ν (δ x)) = lift 1 (δ x) := by
      rw [p₁ h2]; exact congrArg (lift 1) (hνr h1)
    rw [← h3]
    exact (hΨl (Or.inl (hN₁ h2))).symm
  have hψS := ((hν.comp d.dist).congr ψF).union ((dD.dist.isCells.id hP).congr ψD) (by
    rw [cND, cD]
    intro x hx
    exact ⟨x, hx, (ψD (dD.sub hx)).symm⟩)
  have hFA : F ⊆ A := hFV.trans hVA
  have fillA : Filled W (Pb * (P * P + P)) _ A (F ∪ D₁) :=
    ⟨union_subset hFA hD, g ∘ ψ, hg.comp hψ, hgS.comp hψS⟩
  -- back to prescribed values on the boundary
  obtain ⟨θA, hθA, -, -⟩ := exists_sphereChart hW d dD cD eD
  obtain ⟨f, hf, hfθ⟩ := fillA.refill hθA
  refine ⟨union_subset hFA hD, f, hf.mono ?_, hθA.congr hfθ.symm⟩
  have h0 : Ln + Lv ≤ Ln * (1 + Lv) := by nlinarith
  have h1 : 6 * κ ^ 2 * P * Pb * (Ln + Lv) * (3 * (2 * κ * P * Pb) * Lv) + K ≤
      (36 * κ ^ 3 * P ^ 2 * Pb ^ 2 * Lv * (1 + Lv) + K) * Ln := by
    have : 36 * κ ^ 3 * P ^ 2 * Pb ^ 2 * Lv * (Ln + Lv) ≤
        36 * κ ^ 3 * P ^ 2 * Pb ^ 2 * Lv * (Ln * (1 + Lv)) :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    nlinarith
  have h2 : 0 ≤ 6 * κ * P * Pb * (P ^ 2 + P) * Lx := by positivity
  calc _ = 6 * κ * P * Pb * (P ^ 2 + P) * Lx *
        (6 * κ ^ 2 * P * Pb * (Ln + Lv) * (3 * (2 * κ * P * Pb) * Lv) + K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by rw [removeConst]; ring

/-- The union, in the same form as `fill_remove`. -/
theorem fill_union' (hW : IsPolyNorm κ W) {Pb L₁ L₂ : ℝ} {A₁ A₂ : Set E}
    (h₁ : Filled W Pb L₁ A₁ (F₁ ∪ F)) (h₂ : Filled W Pb L₂ A₂ (F₂ ∪ F)) (hA : A₁ ∩ A₂ = F)
    (d : IsDiscChart P c F δ) (d₁ : IsDiscChart P c F₁ δ₁) (d₂ : IsDiscChart P c F₂ δ₂)
    (hc₁ : F₁ ∩ F = c) (hc₂ : F₂ ∩ F = c) (hc : F₁ ∩ F₂ = c) (e₁ : EqOn δ₁ δ c)
    (e₂ : EqOn δ₂ δ c) :
    Filled W (2 * κ * P) (12 * κ ^ 2 * P * Pb * (L₁ * L₂)) (A₁ ∪ A₂) (F₁ ∪ F₂) := by
  obtain ⟨f, hf, p₁, p₂⟩ := fill_union hW h₁ h₂ hA d d₁ d₂ hc₁ hc₂ e₁ e₂
  obtain ⟨θ, hθ, q₁, q₂⟩ := exists_sphereChart hW d₁ d₂ hc (e₁.trans e₂.symm)
  have hP := d.dist.one_le
  have hκ : 2 ≤ κ := hW.1
  have hPb := h₁.2.choose_spec.2.one_le
  have l₁ := h₁.2.choose_spec.1.one_le
  have l₂ := h₂.2.choose_spec.1.one_le
  refine ⟨union_subset_union (subset_union_left.trans h₁.1) (subset_union_left.trans h₂.1), f,
    hf.mono ?_, hθ.congr ?_⟩
  · have h : L₁ + L₂ ≤ 2 * (L₁ * L₂) := by nlinarith
    calc _ ≤ 6 * κ ^ 2 * P * Pb * (2 * (L₁ * L₂)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · rintro x (hx | hx)
    · rw [q₁ hx, p₁ hx]
    · rw [q₂ hx, p₂ hx]

/-- If all the auxiliary distortions are at most `M`, the constant of `fill_remove` is at most
`876 M ^ 14`. With `M = exp (C m ^ 2)` this is the term `C m ^ 2` of Lemma 2.5. -/
theorem removeConst_le {κ P Pb Lv K M : ℝ} (h0 : 1 ≤ κ) (h1 : 1 ≤ P) (h2 : 1 ≤ Pb) (h3 : 1 ≤ Lv)
    (h4 : 1 ≤ K) (hκ : κ ≤ M) (hP : P ≤ M) (hPb : Pb ≤ M) (hLv : Lv ≤ M) (hK : K ≤ M) :
    removeConst κ P Pb Lv K ≤ 876 * M ^ 14 := by
  have hM : 1 ≤ M := h0.trans hκ
  have a1 : P ^ 2 + P ≤ 2 * M ^ 2 := by nlinarith
  have a2 : 1 + Lv ≤ 2 * M := by linarith
  have a3 : K ≤ M ^ 9 := hK.trans (le_self_pow₀ hM (by norm_num))
  calc removeConst κ P Pb Lv K
      ≤ 6 * M * M * M * (2 * M ^ 2) * (36 * M ^ 3 * M ^ 2 * M ^ 2 * M * (2 * M) + M ^ 9) := by
        rw [removeConst]; gcongr
    _ = 876 * M ^ 14 := by ring

end DetCofPos.Alexander
