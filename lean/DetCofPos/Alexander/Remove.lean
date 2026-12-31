import DetCofPos.Alexander.Collar
import DetCofPos.Alexander.LinkDisc

/-!
# Removal of a ball, for a triangulated region

* `fill_remove_complex`: Lemma 2.5 of [Alex] for the space of a simplicial complex. The collar is
  built by `exists_collar`, it is not a hypothesis. The charts of the links are a hypothesis.
* `fill_remove_region`: the same lemma for a union `K` of tetrahedra of a complex `T` of `ℝ³`, with
  `K.space` in the interior of `T.space`. The charts of the links are given by `exists_linkChart`.
  The boundary of `K` is the union of two subcomplexes `F` and `D` that meet in `B`.
* `regionConst_le`: its constant is at most `exp (C N ^ 2 + 16 A)`, with an explicit `C`, if `K`
  has at most `N` simplices.

`K.space` is not supposed to be a ball. In `fill_remove_region` the disc `F` is a hypothesis
(`SqChart F.space` and `IsDiscChart`), and so are the fillings of `N` and of the union.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [DecidableEq E]

variable {K F B : SimplicialComplex ℝ E} {R : ℝ}

/-! ### Lemma 2.5 -/

omit [DecidableEq E] in
theorem IsDiscChart.mono {P P' : ℝ} {c D : Set E} {δ : E → W} (h : IsDiscChart P c D δ)
    (hP : P ≤ P') : IsDiscChart P' c D δ := ⟨h.sub, h.dist.mono hP, h.bdry⟩

omit [DecidableEq E] in
/-- **Lemma 2.5 of [Alex] for a simplicial complex.** `K.space` and `N` meet in the disc `F.space`.
The boundary of `K.space` is `F.space ∪ D₁`, that of `N` is `N₁ ∪ F.space`, and that of the union is
`N₁ ∪ D₁`. If the union and `N` are filled, with bounds `Lx` and `Ln`, then `K.space` is filled,
with a bound linear in `Lx * Ln`. -/
theorem fill_remove_complex [Nontrivial W] {S : Finset (Finset E)} {P n κ₀ Pb Lx Ln M : ℝ}
    {Pl : Finset E → ℝ}
    {δ δD δN : E → W} {D₁ N N₁ : Set E} (hW : IsPolyNorm κ₀ W) (hK : K.faces.Finite)
    (h4 : ∀ s ∈ K.faces, s.card ≤ 4) (hF : F.faces ⊆ K.faces) (hB : B.faces ⊆ F.faces) (hR : 1 ≤ R)
    (hc : ∀ s ∈ K.faces, Ctrl K R s) (hn : (K.faces.ncard : ℝ) ≤ n) (hn1 : 1 ≤ n)
    (hS : ∀ σ, σ ∈ S ↔ σ ∈ F.faces ∧ σ ∉ B.faces)
    (h : ∀ σ ∈ S, ∃ κ : E → W, LinkChart K F σ (Pl σ) κ)
    (hX : Filled W Pb Lx (K.space ∪ N) (N₁ ∪ D₁)) (hN : Filled W Pb Ln N (N₁ ∪ F.space))
    (hAN : K.space ∩ N = F.space) (hD : D₁ ⊆ K.space)
    (hDS : ∀ x ∈ D₁, ∀ σ ∈ S, beta K σ x = 0)
    (d : IsDiscChart P B.space F.space δ) (dD : IsDiscChart P B.space D₁ δD)
    (dN : IsDiscChart P B.space N₁ δN) (cD : F.space ∩ D₁ = B.space)
    (cN : N₁ ∩ F.space = B.space) (cND : N₁ ∩ D₁ = B.space) (eD : EqOn δ δD B.space)
    (eN : EqOn δN δ B.space) (hM : collarConst κ₀ P (4 * n * R) (65536 * n) S Pl ≤ M)
    (hPM : P ≤ M) (hPb : Pb ≤ M) (hκM : κ₀ ≤ M) :
    Filled W (2 * κ₀ * M) (876 * M ^ 14 * (Lx * Ln)) K.space (F.space ∪ D₁) := by
  obtain ⟨V, Y, V₁, δV, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_collar hW hK h4 hF hB hR hc hn hn1 hS d h
  have hM1 : 1 ≤ M := d.dist.one_le.trans hPM
  have hκ : 1 ≤ κ₀ := by linarith [hW.1]
  have hY : IsCells M Y := by
    obtain ⟨ι, i, Q, c, u, p⟩ := h3
    exact ⟨ι, i, Q, c.trans hM, u, p⟩
  have hLx : 1 ≤ Lx := hX.2.choose_spec.1.one_le
  have hLn : 1 ≤ Ln := hN.2.choose_spec.1.one_le
  refine (fill_remove hW (hX.mono hPb le_rfl) (hN.mono hPb le_rfl) (h4.mono hM hM) hAN h1 h2.le hY
    hD
    (fun x hx => h8 x hx.2 (hDS x hx.1)) (d.mono hPM) (dD.mono hPM) (dN.mono hPM) (h5.mono hM)
    cD cN h7 cND eD eN h6 hM1).mono le_rfl ?_
  exact mul_le_mul_of_nonneg_right
    (removeConst_le hκ hM1 hM1 hM1 hM1 hκM le_rfl le_rfl le_rfl le_rfl) (by positivity)

/-! ### The region in space -/

/-- The bound for the chart of the link of `σ`: `discConst R m`, where `m` is the number of
triangles of the link of `σ` in `K`. -/
noncomputable def linkBound {K : SimplicialComplex ℝ (Sp 3)} (hK : K.faces.Finite) (R : ℝ)
    (σ : Finset (Sp 3)) : ℝ := discConst R (triSet (linkCx_finite (σ := σ) hK)).card

omit [DecidableEq E] in
/-- Two subcomplexes meet in the space of their common faces. -/
theorem space_inter {T F D B : SimplicialComplex ℝ E} (hF : F.faces ⊆ T.faces)
    (hD : D.faces ⊆ T.faces) (hB : ∀ s, s ∈ B.faces ↔ s ∈ F.faces ∧ s ∈ D.faces) :
    F.space ∩ D.space = B.space := by
  classical
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 h1
    obtain ⟨t, ht, hy⟩ := SimplicialComplex.mem_space_iff.1 h2
    have h3 : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
      rw [Finset.coe_inter]; exact T.inter_subset_convexHull (hF hs) (hD ht) ⟨hx, hy⟩
    have hne : (s ∩ t).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro h; rw [h] at h3; simp at h3
    exact SimplicialComplex.mem_space_iff.2 ⟨s ∩ t, (hB _).2
      ⟨F.down_closed hs Finset.inter_subset_left hne,
        D.down_closed ht Finset.inter_subset_right hne⟩, h3⟩
  · intro h
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 h
    exact ⟨SimplicialComplex.mem_space_iff.2 ⟨s, ((hB s).1 hs).1, hx⟩,
      SimplicialComplex.mem_space_iff.2 ⟨s, ((hB s).1 hs).2, hx⟩⟩

/-- **Lemma 2.5 of [Alex] for a union of tetrahedra of `ℝ³`.** The links are not a hypothesis. -/
theorem fill_remove_region {T K F D B : SimplicialComplex ℝ (Sp 3)} {S : Finset (Finset (Sp 3))}
    {R P n Pb Lx Ln M : ℝ} {δ δD δN : Sp 3 → Dbl ℝ} {N N₁ : Set (Sp 3)} (hT : T.faces.Finite)
    (hKT : K.faces ⊆ T.faces) (hint : K.space ⊆ interior T.space)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t)
    (hF : F.faces ⊆ K.faces) (hD : D.faces ⊆ K.faces)
    (hB : ∀ s, s ∈ B.faces ↔ s ∈ F.faces ∧ s ∈ D.faces)
    (hbd : ∀ τ : Finset (Sp 3), τ.card = 3 → (τ ∈ bdryTri K ↔ τ ∈ F.faces ∨ τ ∈ D.faces))
    (hS : ∀ σ, σ ∈ S ↔ σ ∈ F.faces ∧ σ ∉ B.faces) (CF : SqChart F.space)
    (hR : 1 ≤ R) (hc : ∀ s ∈ T.faces, Ctrl T R s) (hn : (K.faces.ncard : ℝ) ≤ n) (hn1 : 1 ≤ n)
    (hX : Filled (Dbl ℝ) Pb Lx (K.space ∪ N) (N₁ ∪ D.space))
    (hN : Filled (Dbl ℝ) Pb Ln N (N₁ ∪ F.space)) (hAN : K.space ∩ N = F.space)
    (d : IsDiscChart P B.space F.space δ) (dD : IsDiscChart P B.space D.space δD)
    (dN : IsDiscChart P B.space N₁ δN) (cN : N₁ ∩ F.space = B.space)
    (cND : N₁ ∩ D.space = B.space) (eD : EqOn δ δD B.space) (eN : EqOn δN δ B.space)
    (hM : collarConst 4 P (4 * n * R) (65536 * n) S (linkBound (hT.subset hKT) R) ≤ M)
    (hPM : P ≤ M) (hPb : Pb ≤ M) (hκM : 4 ≤ M) :
    Filled (Dbl ℝ) (2 * 4 * M) (876 * M ^ 14 * (Lx * Ln)) K.space (F.space ∪ D.space) := by
  have hKfin := hT.subset hKT
  -- a simplex of `S` is not in `D`
  have hSD : ∀ σ ∈ S, σ ∉ D.faces := fun σ hσ h =>
    ((hS σ).1 hσ).2 ((hB σ).2 ⟨((hS σ).1 hσ).1, h⟩)
  refine fill_remove_complex (S := S) isPolyNorm_dbl hKfin (fun s hs => card_le_four hs)
    hF (fun s hs => ((hB s).1 hs).1) hR (fun s hs => Ctrl.sub hKT hs (hc s (hKT hs))) hn hn1 hS
    (fun σ hσ => ?_) hX hN hAN ?_ ?_ d dD dN (space_inter hF hD hB) cN cND eD eN hM hPM hPb hκM
  · have hσF := ((hS σ).1 hσ).1
    refine exists_linkChart hT hKT hF hR hc (hKfin.subset hF) CF hpure hσF
      (hint (SimplicialComplex.mem_space_iff.2
        ⟨σ, hF hσF, bar_mem (F.nonempty_of_mem_faces hσF)⟩)) fun τ hτ h3 => ?_
    rw [hbd τ h3]
    exact ⟨Or.inl, fun h => h.resolve_right fun h' =>
      hSD σ hσ (D.down_closed h' hτ (F.nonempty_of_mem_faces hσF))⟩
  · intro x hx
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact SimplicialComplex.mem_space_iff.2 ⟨s, hD hs, hx⟩
  · intro x hx σ hσ
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact beta_zero_of_not_subset (hD hs) hx fun h =>
      hSD σ hσ (D.down_closed hs h (F.nonempty_of_mem_faces ((hS σ).1 hσ).1))

/-! ### The size of the constant -/

/-- The links have at most `256 N` triangles in all, where `N` is the number of simplices. -/
theorem sum_link_le {K : SimplicialComplex ℝ (Sp 3)} (hK : K.faces.Finite)
    (S : Finset (Finset (Sp 3))) :
    ∑ σ ∈ S, (triSet (linkCx_finite (σ := σ) hK)).card ≤ 256 * K.faces.ncard := by
  classical
  rw [← Finset.card_sigma]
  have h1 : (hK.toFinset.sigma fun s => s.powerset ×ˢ s.powerset).card ≤
      256 * K.faces.ncard := by
    rw [Finset.card_sigma, ncard_eq_toFinset_card _ hK, mul_comm, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun s hs => ?_
    have h2 := card_le_four ((hK.mem_toFinset).1 hs)
    rw [Finset.card_product, Finset.card_powerset]
    calc 2 ^ s.card * 2 ^ s.card ≤ 2 ^ 4 * 2 ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h2)
            (Nat.pow_le_pow_right (by norm_num) h2)
      _ = 256 := by norm_num
  refine le_trans (Finset.card_le_card_of_injOn (fun p => ⟨p.1 ∪ p.2, (p.1, p.2)⟩) ?_ ?_) h1
  · rintro ⟨σ, t⟩ hp
    obtain ⟨-, ht⟩ := Finset.mem_sigma.1 hp
    obtain ⟨⟨h2, -, s, hs, h3, h4⟩, -⟩ := (mem_triSet _).1 ht
    refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hK.mem_toFinset.2 (K.down_closed hs
      (Finset.union_subset h3 h4) ((K.nonempty_of_mem_faces h2).mono
        Finset.subset_union_right)), Finset.mem_product.2 ⟨?_, ?_⟩⟩)
    exacts [Finset.mem_powerset.2 Finset.subset_union_left,
      Finset.mem_powerset.2 Finset.subset_union_right]
  · rintro ⟨σ, t⟩ - ⟨σ', t'⟩ - h
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl

/-- **The constant of Lemma 2.5** is at most `exp (C N ^ 2 + 16 A)`, with an explicit `C`, if `K`
has at most `N` simplices, `R ≤ exp N` and `P ≤ exp A`. -/
theorem regionConst_le {K F : SimplicialComplex ℝ (Sp 3)} (hK : K.faces.Finite)
    (hF : F.faces ⊆ K.faces) {S : Finset (Finset (Sp 3))} (hS : ∀ σ ∈ S, σ ∈ F.faces)
    {R P A N : ℝ} (hKN : (K.faces.ncard : ℝ) ≤ N) (hN1 : 1 ≤ N) (hR : 1 ≤ R)
    (hRN : R ≤ Real.exp N)
    (hP : 0 ≤ P) (hPA : P ≤ Real.exp A) :
    collarConst 4 P (4 * N * R) (65536 * N) S (linkBound hK R) ≤
      Real.exp (2000000 * N ^ 2 + 16 * A) := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) ≤ 2.7 ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h12 : (65536 : ℝ) ≤ Real.exp 12 := by
    calc (65536 : ℝ) ≤ 2.7 ^ 12 := by norm_num
      _ ≤ Real.exp 1 ^ 12 := by gcongr
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have hNe : N ≤ Real.exp N := by linarith [Real.add_one_le_exp N]
  have hSN : (S.card : ℝ) ≤ N := by
    refine le_trans ?_ hKN
    rw [← ncard_coe_finset S]
    exact_mod_cast ncard_le_ncard (fun σ hσ => hF (hS σ hσ)) hK
  have hsum : ∑ σ ∈ S, ((triSet (linkCx_finite (σ := σ) hK)).card : ℝ) ≤ 256 * N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hKN (by norm_num))
    exact_mod_cast sum_link_le hK S
  have hsq : ∑ σ ∈ S, ((triSet (linkCx_finite (σ := σ) hK)).card : ℝ) ^ 2 ≤ (256 * N) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hsum 2)
  refine (collarConst_le (m := 14 * N) (A := A)
    (a := fun σ => 16 * N * ((triSet (linkCx_finite (σ := σ) hK)).card : ℝ) +
      4 * ((triSet (linkCx_finite (σ := σ) hK)).card : ℝ) ^ 2)
    (by norm_num) hP (by positivity) (by positivity) (by linarith)
    (h4.trans (Real.exp_le_exp.2 (by linarith))) ?_ ?_ (by linarith) hPA fun σ _ => ?_).trans
    (Real.exp_le_exp.2 ?_)
  · calc 4 * N * R ≤ Real.exp 2 * Real.exp N * Real.exp N := by gcongr
      _ = Real.exp (2 + N + N) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · calc 65536 * N ≤ Real.exp 12 * Real.exp N := by gcongr
      _ = Real.exp (12 + N) := by rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · refine ⟨by unfold linkBound discConst; positivity, ?_⟩
    unfold linkBound discConst
    set q := (triSet (linkCx_finite (σ := σ) hK)).card with hq
    have h9 : (4608 : ℝ) ≤ Real.exp 9 := by
      calc (4608 : ℝ) ≤ 2.7 ^ 9 := by norm_num
        _ ≤ Real.exp 1 ^ 9 := by gcongr
        _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
    have hq2 : (q : ℝ) + 2 ≤ Real.exp (q + 1) := by linarith [Real.add_one_le_exp ((q : ℝ) + 1)]
    have hb : 4608 * R ^ 3 * ((q : ℝ) + 2) ^ 4 ≤ Real.exp (16 * N + 4 * q) := by
      calc 4608 * R ^ 3 * ((q : ℝ) + 2) ^ 4
          ≤ Real.exp 9 * Real.exp N ^ 3 * Real.exp (q + 1) ^ 4 := by gcongr
        _ = Real.exp (9 + 3 * N + 4 * (q + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_add, Real.exp_add]; norm_num
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    calc (4608 * R ^ 3 * ((q : ℝ) + 2) ^ 4) ^ q ≤ Real.exp (16 * N + 4 * q) ^ q := by gcongr
      _ = Real.exp (16 * N * q + 4 * (q : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; ring_nf
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 16 * N)
    nlinarith [sq_nonneg N]

end DetCofPos.Alexander
