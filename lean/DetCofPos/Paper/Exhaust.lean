import DetCofPos.Paper.Trace

/-!
# Exhaustion of an open set by compact sets

`Filled f φ η K` says that there is a map `ζ`, zero outside `K` and bounded by `η`, such that
`∫_K f (x, Dζ) ≤ ∫_K φ`. If the small cubes centered at almost every point contain such a set with
a fixed proportion of the volume, then there are such compact sets whose complement has an
arbitrarily small measure.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

/-- The compact set `K` carries a perturbation with the energy bound. -/
def Filled (p : ℝ) (f : Sp 3 → Mat 3 3 → ℝ≥0∞) (φ : Sp 3 → ℝ≥0∞) (η : ℝ) (K : Set (Sp 3)) : Prop :=
  IsCompact K ∧ ∃ ζ g, ZeroMap p K ζ g ∧ (∀ x, ‖ζ x‖ ≤ η) ∧ ∫⁻ x in K, f x (g x) ≤ ∫⁻ x in K, φ x

variable {p η : ℝ} {f : Sp 3 → Mat 3 3 → ℝ≥0∞} {φ : Sp 3 → ℝ≥0∞} {K K' Ω : Set (Sp 3)}

theorem Filled.empty (hη : 0 ≤ η) : Filled p f φ η ∅ :=
  ⟨isCompact_empty, _, _, ZeroMap.empty p, fun _ => by simpa using hη, by simp⟩

theorem Filled.union (hp : 1 < p) (h : Filled p f φ η K) (h' : Filled p f φ η K')
    (hd : Disjoint K K') : Filled p f φ η (K ∪ K') := by
  obtain ⟨hK, ζ, g, h1, h2, h3⟩ := h
  obtain ⟨hK', ζ', g', h1', h2', h3'⟩ := h'
  have hd1 : ∀ x ∈ K, x ∉ K' := fun x hx hx' => disjoint_left.1 hd hx hx'
  refine ⟨hK.union hK', _, _, (h1.mono subset_union_left).add hp (h1'.mono subset_union_right),
    fun x => ?_, ?_⟩
  · by_cases hx : x ∈ K
    · rw [h1'.zero x (hd1 x hx), add_zero]; exact h2 x
    · rw [h1.zero x hx, zero_add]; exact h2' x
  · rw [lintegral_union hK'.measurableSet hd, lintegral_union hK'.measurableSet hd]
    refine add_le_add (le_trans (le_of_eq ?_) h3) (le_trans (le_of_eq ?_) h3')
    · refine setLIntegral_congr_fun hK.measurableSet fun x hx => ?_
      simp only [h1'.gzero x (hd1 x hx), add_zero]
    · refine setLIntegral_congr_fun hK'.measurableSet fun x hx => ?_
      simp only [h1.gzero x fun h => hd1 x h hx, zero_add]

/-- One step of the exhaustion. -/
theorem Filled.step (hp : 1 < p) (hΩ : IsOpen Ω) (hv : volume Ω ≠ ⊤) {τ : ℝ≥0∞}
    (hloc : ∀ᵐ x, x ∈ Ω → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ S ⊆ closedBall x ρ,
      τ * volume (closedBall x ρ) ≤ volume S ∧ Filled p f φ η S)
    (hK : Filled p f φ η K) (hKΩ : K ⊆ Ω) :
    ∃ K' ⊆ Ω, Filled p f φ η K' ∧ volume (Ω \ K') ≤ (1 - τ / 2) * volume (Ω \ K) := by
  set O := Ω \ K with hO
  have hOo : IsOpen O := hΩ.sdiff hK.1.isClosed
  have hOv : volume O ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hv.lt_top).ne
  by_cases hO0 : volume O = 0
  · exact ⟨K, hKΩ, hK, by rw [← hO, hO0]; exact zero_le⟩
  set fam : Sp 3 → Set ℝ := fun x => {ρ | closedBall x ρ ⊆ O ∧ ∃ S ⊆ closedBall x ρ,
    τ * volume (closedBall x ρ) ≤ volume S ∧ Filled p f φ η S} with hfam
  set G : Set (Sp 3) := {x | x ∈ O ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ fam x} with hG
  have hGv : volume (O \ G) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hloc)
    intro h
    refine hx.2 ⟨hx.1, ?_⟩
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hOo x hx.1
    filter_upwards [h hx.1.1, nhdsWithin_le_nhds (eventually_lt_nhds hR)] with ρ h1 h2
    exact ⟨(closedBall_subset_ball h2).trans hball, h1⟩
  obtain ⟨T, r, hTc, hTG, hTr, hTv, hTd⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae
    (volume : Measure (Sp 3)) fam G (fun x hx δ hδ => by
      obtain ⟨ρ, h1, h2⟩ := (hx.2.and (Ioo_mem_nhdsGT hδ)).exists
      exact ⟨ρ, h1, h2⟩) (fun _ => 1) fun _ _ => one_pos
  have hcov : volume O ≤ ∑' x : T, volume (closedBall (x : Sp 3) (r x)) := by
    rw [← measure_biUnion hTc hTd fun _ _ => isClosed_closedBall.measurableSet]
    refine (measure_mono (t := (⋃ x ∈ T, closedBall x (r x)) ∪ ((O \ G) ∪
      (G \ ⋃ x ∈ T, closedBall x (r x)))) fun x hx => ?_).trans ((measure_union_le _ _).trans ?_)
    · by_cases h1 : x ∈ ⋃ x ∈ T, closedBall x (r x)
      · exact Or.inl h1
      · by_cases h2 : x ∈ G
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨hx, h2⟩)
    · rw [measure_union_null hGv hTv, add_zero]
  obtain ⟨s, hs⟩ : ∃ s : Finset T,
      volume O / 2 < ∑ x ∈ s, volume (closedBall (x : Sp 3) (r x)) := by
    rw [ENNReal.tsum_eq_iSup_sum] at hcov
    exact lt_iSup_iff.1 ((ENNReal.half_lt_self hO0 hOv).trans_le hcov)
  choose S hS1 hS2 hS3 using fun x : T => (hTr x x.2).1.2
  have hSO : ∀ x, S x ⊆ O := fun x => (hS1 x).trans (hTr x x.2).1.1
  have hSd : ∀ x y : T, x ≠ y → Disjoint (S x) (S y) := fun x y hxy =>
    (hTd x.2 y.2 fun h => hxy (Subtype.ext h)).mono (hS1 x) (hS1 y)
  -- the finite unions
  have hfin : ∀ s : Finset T, Filled p f φ η (K ∪ ⋃ x ∈ s, S x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hK
    | insert a s ha ih =>
      have e : K ∪ ⋃ x ∈ insert a s, S x = (K ∪ ⋃ x ∈ s, S x) ∪ S a := by
        rw [Finset.set_biUnion_insert, union_comm (S a), union_assoc]
      rw [e]
      refine ih.union hp (hS3 a) (disjoint_union_left.2 ⟨?_, ?_⟩)
      · exact disjoint_left.2 fun x hx hx' => (hSO a hx').2 hx
      · refine disjoint_iUnion₂_left.2 fun x hx => hSd x a ?_
        rintro rfl; exact ha hx
  have hUO : ⋃ x ∈ s, S x ⊆ O := iUnion₂_subset fun x _ => hSO x
  have hUm : MeasurableSet (⋃ x ∈ s, S x) :=
    s.measurableSet_biUnion fun x _ => (hS3 x).1.measurableSet
  refine ⟨K ∪ ⋃ x ∈ s, S x, union_subset hKΩ (hUO.trans sdiff_subset), hfin s, ?_⟩
  have h1 : τ / 2 * volume O ≤ volume (⋃ x ∈ s, S x) := by
    rw [measure_biUnion_finset (fun x _ y _ hxy => hSd x y hxy)
      fun x _ => (hS3 x).1.measurableSet]
    calc τ / 2 * volume O = τ * (volume O / 2) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ ≤ τ * ∑ x ∈ s, volume (closedBall (x : Sp 3) (r x)) := by gcongr
      _ = ∑ x ∈ s, τ * volume (closedBall (x : Sp 3) (r x)) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum fun x _ => hS2 x
  rw [← sdiff_sdiff, ← hO, measure_sdiff hUO hUm.nullMeasurableSet
    ((measure_mono hUO).trans_lt hOv.lt_top).ne, ENNReal.sub_mul fun _ _ => hOv, one_mul]
  exact tsub_le_tsub_left h1 _

/-- **The exhaustion.** -/
theorem exists_filled (hp : 1 < p) (hΩ : IsOpen Ω) (hv : volume Ω ≠ ⊤) (hη : 0 ≤ η) {τ : ℝ≥0∞}
    (hτ : τ ≠ 0)
    (hloc : ∀ᵐ x, x ∈ Ω → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ S ⊆ closedBall x ρ,
      τ * volume (closedBall x ρ) ≤ volume S ∧ Filled p f φ η S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K ⊆ Ω, Filled p f φ η K ∧ volume (Ω \ K) < ε := by
  have h1 : ∀ k : ℕ, ∃ K ⊆ Ω, Filled p f φ η K ∧ volume (Ω \ K) ≤ (1 - τ / 2) ^ k * volume Ω := by
    intro k
    induction k with
    | zero => exact ⟨∅, empty_subset _, Filled.empty hη, by simp⟩
    | succ k ih =>
      obtain ⟨K, h1, h2, h3⟩ := ih
      obtain ⟨K', h1', h2', h3'⟩ := h2.step hp hΩ hv hloc h1
      refine ⟨K', h1', h2', h3'.trans ?_⟩
      rw [pow_succ', mul_assoc]
      gcongr
  have h2 : 1 - τ / 2 < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (ENNReal.div_pos hτ (by norm_num)).ne'
  have h3 : Tendsto (fun k : ℕ => (1 - τ / 2) ^ k * volume Ω) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (b := volume Ω)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h2) (Or.inr hv)
  obtain ⟨k, hk⟩ := (h3.eventually_lt_const hε).exists
  obtain ⟨K, h4, h5, h6⟩ := h1 k
  exact ⟨K, h4, h5, h6.trans_lt hk⟩

end DetCofPos.Paper
