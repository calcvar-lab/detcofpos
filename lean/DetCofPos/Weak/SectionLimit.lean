import DetCofPos.Weak.WeakInverse
import DetCofPos.Sel.FineCover

/-!
# Continuous limit on a sphere

Let `s > 2`. Maps of class `C¹` with uniformly bounded energies in the six charts, which converge
almost everywhere in these charts, converge uniformly on the sphere.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

/-- Every set of full measure is dense in the closed square. -/
theorem box_subset_closure {G : Set (Sp 2)} (hG : ∀ᵐ a : Sp 2, (∀ l, |a l| ≤ 1) → a ∈ G) :
    {a : Sp 2 | ∀ l, |a l| ≤ 1} ⊆ closure {a : Sp 2 | (∀ l, |a l| ≤ 1) ∧ a ∈ G} := by
  set O : Set (Sp 2) := univ.pi fun _ => Ioo (-1 : ℝ) 1 with hO
  have hOo : IsOpen O := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hd : Dense {a : Sp 2 | (∀ l, |a l| ≤ 1) → a ∈ G} := Measure.dense_of_ae hG
  have h1 : O ⊆ closure {a : Sp 2 | (∀ l, |a l| ≤ 1) ∧ a ∈ G} := by
    refine (hd.open_subset_closure_inter hOo).trans (closure_mono ?_)
    rintro a ⟨ha, hb⟩
    have hbox : ∀ l, |a l| ≤ 1 := fun l =>
      abs_le.2 ⟨(ha l (mem_univ l)).1.le, (ha l (mem_univ l)).2.le⟩
    exact ⟨hbox, hb hbox⟩
  intro a ha
  refine closure_minimal h1 isClosed_closure ?_
  rw [hO, closure_pi_set]
  intro l _
  change a l ∈ closure (Ioo (-1 : ℝ) 1)
  rw [closure_Ioo (by norm_num)]
  exact abs_le.1 (ha l)

/-- The small open squares are contained in the large square. -/
theorem cube_sqCtr_sub {m : ℕ} (hm : 0 < m) (j : Fin 2 → Fin m) {a : Sp 2}
    (ha : a ∈ cube (2 / m) (sqCtr m j)) :
    (∀ i, |a i - sqCtr m j i| ≤ 1 / m) ∧ ∀ i, |a i| ≤ 1 := by
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (2 / m : ℝ) / 2 = 1 / m := by ring
  have h1 : ∀ i, |a i - sqCtr m j i| ≤ 1 / m := fun i => by
    have h := ha i (mem_univ i)
    simp only [e, mem_Ioo] at h
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨h1, fun i => ?_⟩
  obtain ⟨k1, k2⟩ := abs_le.1 (h1 i)
  have hj : (j i : ℝ) + 1 ≤ m := by exact_mod_cast (j i).2
  have h3 : (2 * (j i : ℝ) + 1) / m + 1 / m ≤ 2 := by
    rw [← add_div, div_le_iff₀ h0]; linarith
  have h4 : 1 / (m : ℝ) ≤ (2 * (j i : ℝ) + 1) / m :=
    div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg (j i : ℕ) : (0 : ℝ) ≤ _)]) h0.le
  simp only [sqCtr] at k1 k2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Uniform convergence in the square**, by Morrey's inequality in dimension two and a finite
net. -/
theorem uniformCauchy_box {s : ℝ} (hs : 2 < s) {f : ℕ → Sp 2 → Tgt 3}
    (hf : ∀ n, ContDiff ℝ 1 (f n)) {E : ℝ} (hE : 0 ≤ E)
    (hfE : ∀ n, ∫⁻ a in {a : Sp 2 | ∀ i, |a i| ≤ 1}, ‖fderiv ℝ (f n) a‖ₑ ^ s ≤ ENNReal.ofReal E)
    (hae : ∀ᵐ a : Sp 2, (∀ l, |a l| ≤ 1) → ∃ y, Tendsto (fun n => f n a) atTop (𝓝 y)) :
    UniformCauchySeqOn f atTop {a : Sp 2 | ∀ l, |a l| ≤ 1} := by
  have hs0 : 0 < s := by linarith
  have h2s : 2 / s < 1 := (div_lt_one hs0).2 hs
  have hq : 0 < 1 - 2 / s := by linarith
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨m, hm0, hmε⟩ : ∃ m : ℕ, 0 < m ∧
      2 / (1 - 2 / s) * (2 / m) ^ (1 - 2 / s) * E ^ (1 / s) ≤ ε / 8 := by
    have t1 : Tendsto (fun m : ℕ => (2 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have t2 := ((t1.rpow_const (p := 1 - 2 / s) (Or.inr hq.le)).const_mul
      (2 / (1 - 2 / s))).mul_const (E ^ (1 / s))
    rw [Real.zero_rpow hq.ne', mul_zero, zero_mul] at t2
    obtain ⟨m, h1, h2⟩ := ((t2.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 8 by linarith))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨m, h2, h1⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  -- the oscillation in every small square, uniform in `n`
  have hosc : ∀ n j (a : Sp 2), (∀ i, |a i - sqCtr m j i| ≤ 1 / m) →
      dist (f n a) (f n (sqCtr m j)) ≤ ε / 8 := by
    intro n j a ha
    obtain ⟨d, -, hd1, -, hd3⟩ := exists_square_cover hs (hf n) hE (hfE n) hm0
    rw [dist_eq_norm]
    exact (hd1 j a ha).trans ((hd3 j).trans hmε)
  -- a point of convergence in every small square
  have hpt : ∀ j : Fin 2 → Fin m, ∃ b : Sp 2, (∀ i, |b i - sqCtr m j i| ≤ 1 / m) ∧
      ∃ M : ℕ, ∀ k ≥ M, ∀ n ≥ M, dist (f k b) (f n b) < ε / 4 := by
    intro j
    have hℓ : (0 : ℝ) < 2 / m / 2 := by positivity
    have hne : (cube (2 / m) (sqCtr m j)).Nonempty :=
      ⟨sqCtr m j, fun i _ => ⟨by linarith, by linarith⟩⟩
    obtain ⟨b, hb', hb⟩ := (Measure.dense_of_ae hae).exists_mem_open (isOpen_cube _ _) hne
    obtain ⟨b1, b2⟩ := cube_sqCtr_sub hm0 j hb
    obtain ⟨y, hy⟩ := hb' b2
    exact ⟨b, b1, Metric.cauchySeq_iff.1 hy.cauchySeq (ε / 4) (by linarith)⟩
  choose b hb M hM using hpt
  refine ⟨Finset.univ.sup M, fun k hk n hn a ha => ?_⟩
  obtain ⟨j, hj⟩ := exists_mem_square hm0 ha
  have hMj : M j ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ j)
  have k1 := hosc k j a hj
  have k2 := hosc k j (b j) (hb j)
  have k3 := hM j k (hMj.trans hk) n (hMj.trans hn)
  have k4 := hosc n j (b j) (hb j)
  have k5 := hosc n j a hj
  have t1 := dist_triangle4 (f k a) (f k (sqCtr m j)) (f k (b j)) (f n (b j))
  have t2 := dist_triangle4 (f k a) (f n (b j)) (f n (sqCtr m j)) (f n a)
  rw [dist_comm] at k2 k5
  linarith

/-- **Continuous limit on the sphere.** -/
theorem exists_sphere_limit {s : ℝ} (hs : 2 < s) {v : ℕ → Sp 3 → Tgt 3}
    (hv : ∀ n, ContDiff ℝ 1 (v n)) {E ρ : ℝ} (hE : 0 ≤ E) (hρ : 0 < ρ)
    (hvE : ∀ n (i : Fin 3) (b : Bool), ∫⁻ a in {a : Sp 2 | ∀ l, |a l| ≤ 1},
      ‖fderiv ℝ (fun a => v n (sphChart i (sgnB b) ρ a)) a‖ₑ ^ s ≤ ENNReal.ofReal E)
    (hae : ∀ (i : Fin 3) (b : Bool), ∀ᵐ a : Sp 2, (∀ l, |a l| ≤ 1) →
      ∃ y, Tendsto (fun n => v n (sphChart i (sgnB b) ρ a)) atTop (𝓝 y)) :
    ∃ f : Sp 3 → Tgt 3, TendstoUniformlyOn v f atTop (sph ρ) ∧ ContinuousOn f (sph ρ) := by
  have hU : UniformCauchySeqOn v atTop (sph ρ) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have h1 := fun z : Fin 3 × Bool => Metric.uniformCauchySeqOn_iff.1
      (uniformCauchy_box hs (f := fun n a => v n (sphChart z.1 (sgnB z.2) ρ a))
        (fun n => (hv n).comp (contDiff_sphChart (abs_sgnB z.2) ρ)) hE
        (fun n => hvE n z.1 z.2) (hae z.1 z.2)) ε hε
    choose M hM using h1
    refine ⟨Finset.univ.sup M, fun k hk n hn x hx => ?_⟩
    have hx' : eN x = ρ := hx
    obtain ⟨i, ε', a, hε', ha, hax⟩ := exists_chart_eq (x := x) (by rw [hx']; exact hρ)
    obtain ⟨b, rfl⟩ : ∃ b, ε' = sgnB b := by
      rcases hε' with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
    rw [hx'] at hax
    have hMz : M (i, b) ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ (i, b))
    have := hM (i, b) k (hMz.trans hk) n (hMz.trans hn) a ha
    rwa [hax] at this
  have hlim : ∀ x, ∃ y, x ∈ sph ρ → Tendsto (fun n => v n x) atTop (𝓝 y) := by
    intro x
    by_cases hx : x ∈ sph ρ
    · have hc : CauchySeq fun n => v n x := Metric.cauchySeq_iff.2 fun ε hε => by
        obtain ⟨M, hM⟩ := Metric.uniformCauchySeqOn_iff.1 hU ε hε
        exact ⟨M, fun k hk n hn => hM k hk n hn x hx⟩
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose f hf using hlim
  have ht : TendstoUniformlyOn v f atTop (sph ρ) := hU.tendstoUniformlyOn_of_tendsto hf
  exact ⟨f, ht, ht.continuousOn (Eventually.of_forall fun n =>
    (hv n).continuous.continuousOn).frequently⟩

end DetCofPos.ReverseFilling
