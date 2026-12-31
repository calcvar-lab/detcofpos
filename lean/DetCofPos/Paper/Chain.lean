import DetCofPos.RT.Chain

/-!
# The chain of local changes

`exists_chain` is `lem:chain` of the article. `Adm B` is the class `𝒫_B`.
-/

open Set Function Metric Filter Topology
open scoped ContDiff

namespace DetCofPos.Paper

open DetCofPos

/-- The set outside the discs is in the closure of the set outside the closed discs. -/
theorem eqOn_of_closed {f g : Sp 2 → Tgt 3} (hf : Continuous f) (hg : Continuous g) {c : Sp 2}
    {r : ℝ} (h0 : 0 < r) (hr : r ≤ 1 / 4) (h : ∀ y, (∀ v, r < ‖y - (c + iv v)‖) → f y = g y)
    {y : Sp 2} (hy : ∀ v, r ≤ ‖y - (c + iv v)‖) : f y = g y := by
  by_cases hs : ∀ v, r < ‖y - (c + iv v)‖
  · exact h y hs
  push Not at hs
  obtain ⟨v₀, hv₀⟩ := hs
  set d := y - (c + iv v₀) with hd
  have hdr : ‖d‖ = r := le_antisymm hv₀ (hy v₀)
  obtain ⟨i, hi⟩ : ∃ i, |d i| = r := by
    by_contra hne
    push Not at hne
    refine absurd hdr ((pi_norm_lt_iff h0).2 fun i => ?_).ne
    exact lt_of_le_of_ne ((norm_le_pi_norm d i).trans hdr.le) (hne i)
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, f (y + t • d) = g (y + t • d) := fun t ht => h _ fun v => by
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ i)
    have e : (y + t • d - (c + iv v)) i = (1 + t) * d i + ((v₀ i - v i : ℤ) : ℝ) := by
      simp only [hd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, iv]
      push_cast; ring
    rw [e, Real.norm_eq_abs]
    have a1 : |(1 + t) * d i| = (1 + t) * r := by
      rw [abs_mul, hi, abs_of_pos (by linarith [ht.1])]
    by_cases hv : v₀ i - v i = 0
    · rw [hv, Int.cast_zero, add_zero, a1]; nlinarith [ht.1]
    · have h2 : (1 : ℝ) ≤ |((v₀ i - v i : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hv
      have h3 := abs_sub_abs_le_abs_sub ((v₀ i - v i : ℤ) : ℝ) (-((1 + t) * d i))
      rw [abs_neg, a1, sub_neg_eq_add, add_comm ((v₀ i - v i : ℤ) : ℝ)] at h3
      nlinarith [ht.2]
  have hlim : ∀ {k : Sp 2 → Tgt 3}, Continuous k →
      Tendsto (fun t : ℝ => k (y + t • d)) (𝓝[>] 0) (𝓝 (k y)) := fun {k} hk => by
    have h1 : Continuous fun t : ℝ => k (y + t • d) := hk.comp (by fun_prop)
    have h2 := h1.tendsto 0
    simp only [zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (hlim hf) (hlim hg) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using key t ht

/-- **`lem:chain`.** The centers `c i`, for `i < ℓ²`, are the points `k / ℓ` with
`k ∈ {0, …, ℓ - 1}²`, in any order. The homotopy `H` is only used for `t ∈ [0, 1]`. -/
theorem exists_chain {B : Mat 3 2} {S P : Sp 2 → Tgt 3} (hS : Adm B S) (hP : Adm B P)
    {H : ℝ → Sp 2 → Mat 3 2} (hH : ContDiff ℝ ∞ (uncurry H))
    (hrank : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, Injective (H t y))
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (v : Fin 2 → ℤ) y, H t (y + iv v) = H t y)
    (hH0 : ∀ y, H 0 y = fderiv ℝ S y) (hH1 : ∀ y, H 1 y = fderiv ℝ P y)
    {l : ℕ} (hl : 4 ≤ l) {c : ℕ → Sp 2}
    (hc : BijOn c (Iio (l ^ 2)) {x | ∃ k : Fin 2 → ℕ, (∀ i, k i < l) ∧ ∀ i, x i = (k i : ℝ) / l}) :
    ∃ Z : ℕ → Sp 2 → Tgt 3, (∀ i ≤ l ^ 2, Adm B (Z i)) ∧ Z 0 = S ∧ Z (l ^ 2) = P ∧
      ∀ i < l ^ 2, ∀ y, (∀ v, y ∉ ball (c i + iv v) (1 / (l : ℝ))) → Z (i + 1) y = Z i y := by
  have hn' : (4 : ℝ) ≤ l := by exact_mod_cast hl
  have hr0 : (0 : ℝ) < 1 / l := by positivity
  have hr4 : (1 : ℝ) / l ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn'
  have hr : (1 : ℝ) / l < 1 / 3 := by linarith
  -- the change of time
  have hG : FHtpy (fderiv ℝ S) (fderiv ℝ P) fun t => H (Real.smoothTransition t) := by
    have hI : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    refine ⟨?_, fun t => hrank _ (hI t), fun t => hper _ (hI t), fun t ht => ?_, fun t ht => ?_⟩
    · exact hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    · funext y; simp only [Real.smoothTransition.zero_of_nonpos ht, hH0]
    · funext y; simp only [Real.smoothTransition.one_of_one_le ht, hH1]
  -- the discs cover the plane
  have hcov : ∀ y, ∃ j < l ^ 2, y ∈ disc (c j) (Real.cos (2 * Real.pi * (1 / l / 2))) := fun y => by
    obtain ⟨j, hj, hy⟩ := exists_ctr (show 0 < l by omega) y
    obtain ⟨i, hi, e⟩ := hc.surjOn (show ctr l j ∈ _ from ⟨![j % l, j / l], fun i => by
      fin_cases i
      · exact Nat.mod_lt _ (by omega)
      · exact Nat.div_lt_of_lt_mul (by rw [← sq]; exact hj), fun i => by
      fin_cases i <;> simp [ctr]⟩)
    exact ⟨i, hi, e ▸ hy⟩
  let A : ℕ → Set (Sp 2) := fun j =>
    ⋃ i ∈ Finset.range j, disc (c i) (Real.cos (2 * Real.pi * (1 / l / 2)))
  have hA : ∀ j, IsClosed (A j) := fun j =>
    isClosed_biUnion_finset fun i _ => isClosed_disc _ _
  have hAp : ∀ j v y, y + iv v ∈ A j ↔ y ∈ A j := fun j v y => by
    simp only [A, mem_iUnion, disc_add]
  have hAs : ∀ j, A (j + 1) = A j ∪ disc (c j) (Real.cos (2 * Real.pi * (1 / l / 2))) := by
    intro j
    simp only [A, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
  let Good : ℕ → (Sp 2 → Tgt 3) → Prop := fun j S => Adm B S ∧ ∃ G : ℝ → Sp 2 → Mat 3 2,
    FHtpy (fderiv ℝ S) (fderiv ℝ P) G ∧
      ∀ y ∈ A j, ∀ᶠ z in 𝓝 y, S z = P z ∧ ∀ t, G t z = fderiv ℝ P z
  have step : ∀ j (S : {S // Good j S}), ∃ S' : {S // Good (j + 1) S},
      ∀ y ∉ disc (c j) (Real.cos (2 * Real.pi * (1 / l))), S'.1 y = S.1 y := by
    rintro j ⟨S, hS, G, hG, hAG⟩
    obtain ⟨S', G', k1, k2, k3, k4⟩ := chain_step hP hS hG (hA j) (hAp j) hAG (c j) hr0 hr
    exact ⟨⟨S', k1, G', k2, by rw [hAs]; exact k4⟩, k3⟩
  choose next hnext using step
  let T : ∀ j, {S // Good j S} := fun j => Nat.rec ⟨S, hS, _, hG, by simp [A]⟩ next j
  refine ⟨fun j => (T j).1, fun j _ => (T j).2.1, rfl, ?_, fun j _ y hy => ?_⟩
  · funext y
    obtain ⟨i, hi, hyi⟩ := hcov y
    obtain ⟨-, G', -, h⟩ := (T (l ^ 2)).2
    exact (h y (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, hyi⟩)).self_of_nhds.1
  · refine eqOn_of_closed (T (j + 1)).2.1.smooth.continuous (T j).2.1.smooth.continuous hr0 hr4
      (c := c j) (fun y hy => hnext j (T j) y fun h => ?_) fun v => ?_
    · refine absurd (hy (rd (c j) y)) (not_lt.2 ?_)
      have h1 := mem_closedBall_of_disc hr0.le h
      rw [mem_closedBall, dist_eq_norm] at h1
      rwa [show y - (c j + iv (rd (c j) y)) = rep (c j) y - c j by rw [rep]; abel]
    · have := hy v
      rwa [mem_ball, dist_eq_norm, not_lt] at this

end DetCofPos.Paper
