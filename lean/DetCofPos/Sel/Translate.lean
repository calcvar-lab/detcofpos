import DetCofPos.Common.Sobolev

/-!
# Translations with few intersections (Lemma 2.2 of [v2], first step)

Let `F` be a set with fine covers: for every `η > 0` it is covered by finitely many closed balls of
radii `d ≤ η` with `∑ d² ≤ A`. Let `Dir` be a finite set of nonzero integer vectors. For every `n`
there is a translation `u ∈ [0, 1/n]³` such that `F + u` contains no point of the lattice
`(1/n) ℤ³` and meets the lines of the lattice with directions in `Dir` in at most `C n² A` points.

The proof is that of [v2]: the mean over `u` of the number of balls that meet a line, and Fatou's
lemma. The approximation by a polyhedral surface (Bing) is not in this file.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos

/-- The numbers `t` such that `a t + c` is at distance at most `r` from `(1/n) ℤ`. -/
def nearLat (n : ℕ) (a : ℤ) (c r : ℝ) : Set ℝ := {t | ∃ z : ℤ, |a * t + c - z / n| ≤ r}

theorem isClosed_nearLat_aux (n : ℕ) (a : ℤ) (r : ℝ) :
    MeasurableSet {y : ℝ × ℝ | ∃ z : ℤ, |a * y.1 + y.2 - z / n| ≤ r} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun z =>
    (isClosed_le (by fun_prop) continuous_const).measurableSet

/-- **Dimension one.** -/
theorem volume_nearLat_le {n : ℕ} (hn : 0 < n) {a : ℤ} (ha : a ≠ 0) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Icc (0 : ℝ) (1 / n) ∩ nearLat n a c r) ≤ ENNReal.ofReal ((4 * |(a : ℝ)| + 6) * r) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  by_cases hrn : 1 / (n : ℝ) ≤ r
  · refine (measure_mono inter_subset_left).trans ?_
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  push Not at hrn
  set x : ℝ := c * n - |(a : ℝ)| - 1 with hx
  set y : ℝ := c * n + |(a : ℝ)| + 1 with hy
  -- the relevant lattice points
  have hsub : Icc (0 : ℝ) (1 / n) ∩ nearLat n a c r ⊆
      ⋃ z ∈ Finset.Icc ⌈x⌉ ⌊y⌋, {t : ℝ | |a * t + c - z / n| ≤ r} := by
    rintro t ⟨⟨t0, t1⟩, z, hz⟩
    refine mem_biUnion (x := z) ?_ hz
    have h1 : |a * t| ≤ |(a : ℝ)| * (1 / n) := by
      rw [abs_mul, abs_of_nonneg t0]; gcongr
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    obtain ⟨h4, h5⟩ := abs_le.1 hz
    have h6 : (z : ℝ) / n ≤ c + |(a : ℝ)| * (1 / n) + 1 / n := by linarith
    have h7 : c - |(a : ℝ)| * (1 / n) - 1 / n ≤ (z : ℝ) / n := by linarith
    rw [Finset.coe_Icc]
    refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩
    · have := (le_div_iff₀ h0).1 h7
      rw [hx]; refine le_trans (le_of_eq ?_) this; field_simp
    · have := (div_le_iff₀ h0).1 h6
      rw [hy]; refine le_trans this (le_of_eq ?_); field_simp
  have hone : ∀ z : ℤ, volume {t : ℝ | |a * t + c - z / n| ≤ r} ≤ ENNReal.ofReal (2 * r) := by
    intro z
    have hs : {t : ℝ | |a * t + c - z / n| ≤ r} ⊆ closedBall ((z / n - c) / a) r := by
      intro t ht
      have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have e : a * t + c - z / n = a * (t - (z / n - c) / a) := by field_simp; ring
      have ht' : |a * t + c - z / n| ≤ r := ht
      rw [e, abs_mul] at ht'
      rw [mem_closedBall, Real.dist_eq]
      nlinarith [abs_nonneg (t - (z / n - c) / a)]
    exact (measure_mono hs).trans (by rw [Real.volume_closedBall])
  have hcard : ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) ≤ 2 * |(a : ℝ)| + 3 := by
    rw [Int.card_Icc]
    have h1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    have h2 : x ≤ ⌈x⌉ := Int.le_ceil x
    have h3 : (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℤ) : ℝ) ≤ max ((⌊y⌋ : ℝ) + 1 - ⌈x⌉) 0 := by
      rw [Int.toNat_eq_max]; push_cast; rfl
    rw [Int.cast_natCast] at h3
    refine h3.trans (max_le ?_ (by positivity))
    rw [hx] at h2; rw [hy] at h1; linarith
  calc volume (Icc (0 : ℝ) (1 / n) ∩ nearLat n a c r)
      ≤ ∑ z ∈ Finset.Icc ⌈x⌉ ⌊y⌋, volume {t : ℝ | |a * t + c - z / n| ≤ r} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _z ∈ Finset.Icc ⌈x⌉ ⌊y⌋, ENNReal.ofReal (2 * r) := Finset.sum_le_sum fun z _ => hone z
    _ = ENNReal.ofReal ((Finset.Icc ⌈x⌉ ⌊y⌋).card * (2 * r)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The translations `u` that bring `y` near a line of direction `v`: the two coordinates of the
projection along `v` are at distance at most `r` from the lattice. The index `i` satisfies
`v i ≠ 0`. -/
def nearLine (n : ℕ) (v : Fin 3 → ℤ) (i : Fin 3) (y : Sp 3) (r : ℝ) : Set (Sp 3) :=
  {u | ∀ l : Fin 2, ∃ z : ℤ, |v i * (u + y) (i.succAbove l) - v (i.succAbove l) * (u + y) i - z / n|
    ≤ r}

/-- The box of the translations. -/
def boxT (n : ℕ) : Set (Sp 3) := {u | ∀ i, u i ∈ Icc (0 : ℝ) (1 / n)}

theorem measurableSet_nearLine (n : ℕ) (v : Fin 3 → ℤ) (i : Fin 3) (y : Sp 3) (r : ℝ) :
    MeasurableSet (nearLine n v i y r) := by
  rw [nearLine, ofPred_forall]
  refine MeasurableSet.iInter fun l => ?_
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun z =>
    (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem measurableSet_boxT (n : ℕ) : MeasurableSet (boxT n) := by
  rw [boxT, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (measurable_pi_apply i)

theorem volume_boxT {n : ℕ} : volume (boxT n) = ENNReal.ofReal (1 / n) ^ 3 := by
  have e : boxT n = univ.pi fun _ : Fin 3 => Icc (0 : ℝ) (1 / n) := by
    ext; simp only [boxT, mem_ofPred_eq, mem_univ_pi]
  rw [e, volume_pi_pi]; simp [Real.volume_Icc]

/-- **Dimension three.** -/
theorem volume_nearLine_le {n : ℕ} (hn : 0 < n) {v : Fin 3 → ℤ} {i : Fin 3} (hv : v i ≠ 0)
    (y : Sp 3) {r : ℝ} (hr : 0 ≤ r) : volume (boxT n ∩ nearLine n v i y r) ≤
      ENNReal.ofReal (1 / n * ((4 * |(v i : ℝ)| + 6) * r) ^ 2) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i with he
  have hvp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hm : MeasurableSet (boxT n ∩ nearLine n v i y r) :=
    (measurableSet_boxT n).inter (measurableSet_nearLine n v i y r)
  have hm' : MeasurableSet (e.symm ⁻¹' (boxT n ∩ nearLine n v i y r)) := e.symm.measurable hm
  rw [← hvp.symm.measure_preimage hm.nullMeasurableSet, Measure.prod_apply hm']
  set c : ℝ → Fin 2 → ℝ := fun s l =>
    v i * y (i.succAbove l) - v (i.succAbove l) * (s + y i) with hc
  have hsl : ∀ s : ℝ, volume (Prod.mk s ⁻¹' (e.symm ⁻¹' (boxT n ∩ nearLine n v i y r))) ≤
      (Icc (0 : ℝ) (1 / n)).indicator
        (fun _ => ENNReal.ofReal ((4 * |(v i : ℝ)| + 6) * r) ^ 2) s := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) (1 / n)
    · rw [indicator_of_mem hs]
      have hsub : Prod.mk s ⁻¹' (e.symm ⁻¹' (boxT n ∩ nearLine n v i y r)) ⊆
          univ.pi fun l : Fin 2 => Icc (0 : ℝ) (1 / n) ∩ nearLat n (v i) (c s l) r := by
        rintro a ⟨ha1, ha2⟩ l -
        have e1 : e.symm (s, a) i = s := Fin.insertNth_apply_same (α := fun _ => ℝ) i s a
        have e2 : e.symm (s, a) (i.succAbove l) = a l :=
          Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i s a l
        refine ⟨by have := ha1 (i.succAbove l); rwa [e2] at this, ?_⟩
        obtain ⟨z, hz⟩ := ha2 l
        refine ⟨z, ?_⟩
        rw [Pi.add_apply, Pi.add_apply, e1, e2] at hz
        rw [hc]; refine le_trans (le_of_eq ?_) hz; congr 1; ring
      refine (measure_mono hsub).trans ?_
      rw [volume_pi_pi, Fin.prod_univ_two, sq]
      exact mul_le_mul' (volume_nearLat_le hn hv _ hr) (volume_nearLat_le hn hv _ hr)
    · rw [indicator_of_notMem hs]
      refine le_of_eq (measure_mono_null (t := ∅) (fun a ha => hs ?_) measure_empty)
      have e1 : e.symm (s, a) i = s := Fin.insertNth_apply_same (α := fun _ => ℝ) i s a
      have := ha.1 i
      rwa [e1] at this
  refine (lintegral_mono hsl).trans ?_
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_mul (p := 1 / (n : ℝ)) (by positivity), ENNReal.ofReal_pow (by positivity),
    mul_comm]

/-- The lines through the points of the lattice `(1/n) ℤ³` with directions in `Dir`. -/
def latLines (n : ℕ) (Dir : Finset (Fin 3 → ℤ)) : Set (Sp 3) :=
  {x | ∃ v ∈ Dir, ∃ (z : Fin 3 → ℤ) (t : ℝ), ∀ i, x i = z i / n + t * v i}

/-- A set with fine covers: for every `η > 0`, balls of radii `d ≤ η` with `∑ d² ≤ A`. -/
def FineCovers (F : Set (Sp 3)) (A : ℝ) : Prop :=
  ∀ η > 0, ∃ (ι : Type) (_ : Fintype ι) (y : ι → Sp 3) (d : ι → ℝ),
    (∀ j, 0 < d j ∧ d j ≤ η) ∧ F ⊆ ⋃ j, closedBall (y j) (d j) ∧ ∑ j, d j ^ 2 ≤ A

theorem FineCovers.volume_eq_zero {F : Set (Sp 3)} {A : ℝ} (hF : FineCovers F A) :
    volume F = 0 := by
  have hA : 0 ≤ A := by
    obtain ⟨ι, _, y, d, -, -, h⟩ := hF 1 one_pos
    exact (Finset.sum_nonneg fun j _ => sq_nonneg (d j)).trans h
  have key : ∀ η > 0, volume F ≤ ENNReal.ofReal (8 * A * η) := by
    intro η hη
    obtain ⟨ι, _, y, d, hd, hc, hs⟩ := hF η hη
    calc volume F ≤ ∑ j, volume (closedBall (y j) (d j)) :=
          (measure_mono hc).trans (measure_iUnion_fintype_le _ _)
      _ = ∑ j, ENNReal.ofReal ((2 * d j) ^ 3) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.volume_pi_closedBall _ (hd j).1.le]; simp
      _ = ENNReal.ofReal (∑ j, (2 * d j) ^ 3) :=
          (ENNReal.ofReal_sum_of_nonneg fun j _ => by have := (hd j).1; positivity).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ∑ j, (2 * d j) ^ 3 ≤ ∑ j, 8 * η * d j ^ 2 := Finset.sum_le_sum fun j _ => by
                nlinarith [mul_le_mul_of_nonneg_right (hd j).2 (sq_nonneg (d j))]
            _ = 8 * η * ∑ j, d j ^ 2 := by rw [Finset.mul_sum]
            _ ≤ 8 * η * A := by gcongr
            _ = _ := by ring
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  refine (key (ε / (8 * A + 1)) (by positivity)).trans ?_
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hε' : (0 : ℝ) < ε := hε
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **The translation.** -/
theorem exists_translation (Dir : Finset (Fin 3 → ℤ)) (hDir : ∀ v ∈ Dir, v ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : Set (Sp 3)) (A : ℝ), FineCovers F A → ∀ n : ℕ, 0 < n →
      ∃ u ∈ boxT n, (∀ x ∈ F, ∀ z : Fin 3 → ℤ, x + u ≠ fun i => (z i : ℝ) / n) ∧
        ((fun x => x + u) '' F ∩ latLines n Dir).Finite ∧
        (((fun x => x + u) '' F ∩ latLines n Dir).ncard : ℝ) ≤ C * n ^ 2 * A := by
  choose! i hi using fun v (hv : v ∈ Dir) => Function.ne_iff.1 (hDir v hv)
  -- the size of a direction
  set R : (Fin 3 → ℤ) → ℝ := fun v => 2 * ∑ l, |(v l : ℝ)| with hR
  have hR0 : ∀ v, 0 ≤ R v := fun v => by positivity
  set c : (Fin 3 → ℤ) → ℝ := fun v => ((4 * |(v (i v) : ℝ)| + 6) * R v) ^ 2 with hc
  have hc0 : ∀ v, 0 ≤ c v := fun v => by positivity
  refine ⟨∑ v ∈ Dir, c v + 1, by linarith [Finset.sum_nonneg fun v (_ : v ∈ Dir) => hc0 v],
    fun F A hF n hn => ?_⟩
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 ≤ A := by
    obtain ⟨ι, _, y, d, -, -, h⟩ := hF 1 one_pos
    exact (Finset.sum_nonneg fun j _ => sq_nonneg (d j)).trans h
  choose ι fι y d hd hcov hsum using fun m : ℕ => hF (1 / ((m : ℝ) + 1)) (by positivity)
  -- the number of pairs (direction, ball) that meet
  set g : ℕ → Sp 3 → ℝ≥0∞ := fun m u => ∑ v ∈ Dir, ∑ j,
    (nearLine n v (i v) (y m j) (R v * d m j)).indicator 1 u with hg
  have hgm : ∀ m, Measurable (g m) := fun m => Finset.measurable_sum _ fun v _ =>
    Finset.measurable_sum _ fun j _ =>
      measurable_one.indicator (measurableSet_nearLine _ _ _ _ _)
  have hgi : ∀ m, ∫⁻ u in boxT n, g m u ≤ ENNReal.ofReal ((∑ v ∈ Dir, c v) * A * (1 / n)) := by
    intro m
    calc ∫⁻ u in boxT n, g m u
        = ∑ v ∈ Dir, ∑ j, volume (boxT n ∩ nearLine n v (i v) (y m j) (R v * d m j)) := by
          rw [hg, lintegral_finsetSum _ fun v _ => Finset.measurable_sum _ fun j _ =>
            measurable_one.indicator (measurableSet_nearLine _ _ _ _ _)]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [lintegral_finsetSum _ fun j _ =>
            measurable_one.indicator (measurableSet_nearLine _ _ _ _ _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_indicator_one (measurableSet_nearLine _ _ _ _ _),
            Measure.restrict_apply (measurableSet_nearLine _ _ _ _ _), inter_comm]
      _ ≤ ∑ v ∈ Dir, ∑ j, ENNReal.ofReal (1 / n * c v * d m j ^ 2) := by
          refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun j _ => ?_
          refine (volume_nearLine_le hn (hi v hv) _
            (mul_nonneg (hR0 v) (hd m j).1.le)).trans (le_of_eq ?_)
          congr 1; rw [hc]; ring
      _ = ENNReal.ofReal (∑ v ∈ Dir, ∑ j, 1 / n * c v * d m j ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun v _ => Finset.sum_nonneg fun j _ => by
            have := hc0 v; positivity]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by have := hc0 v; positivity]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          have h1 : 0 ≤ ∑ v ∈ Dir, c v := Finset.sum_nonneg fun v _ => hc0 v
          calc 1 / (n : ℝ) * (∑ v ∈ Dir, c v) * ∑ j, d m j ^ 2
              ≤ 1 / (n : ℝ) * (∑ v ∈ Dir, c v) * A := by gcongr; exact hsum m
            _ = _ := by ring
  have hFat : ∫⁻ u in boxT n, liminf (fun m => g m u) atTop ≤
      ENNReal.ofReal ((∑ v ∈ Dir, c v) * A * (1 / n)) :=
    (lintegral_liminf_le hgm).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hgi).frequently)
  -- the translations that send a point of `F` to the lattice form a null set
  have hbad : volume {u : Sp 3 | ∃ x ∈ F, ∃ z : Fin 3 → ℤ, x + u = fun i => (z i : ℝ) / n} = 0 := by
    refine measure_mono_null (t := ⋃ z : Fin 3 → ℤ,
      (fun u : Sp 3 => (fun i => (z i : ℝ) / n) - u) ⁻¹' F) ?_ (measure_iUnion_null fun z => ?_)
    · rintro u ⟨x, hx, z, hz⟩
      refine mem_iUnion.2 ⟨z, ?_⟩
      rw [mem_preimage, ← hz, add_sub_cancel_right]; exact hx
    · exact (quasiMeasurePreserving_sub_left volume _).preimage_null hF.volume_eq_zero
  have hboxpos : (volume.restrict (boxT n)) univ = ENNReal.ofReal (1 / n) ^ 3 := by
    rw [Measure.restrict_apply_univ, volume_boxT]
  have hpos : (0 : ℝ) < 1 / n := by positivity
  have hfm : IsFiniteMeasure (volume.restrict (boxT n)) :=
    ⟨by rw [hboxpos]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  obtain ⟨u, huN, hu⟩ := exists_notMem_null_le_laverage (μ := volume.restrict (boxT n))
    (f := fun u => liminf (fun m => g m u) atTop)
    (N := (boxT n)ᶜ ∪ {u : Sp 3 | ∃ x ∈ F, ∃ z : Fin 3 → ℤ, x + u = fun i => (z i : ℝ) / n})
    (fun h => by
      rw [h, Measure.coe_zero, Pi.zero_apply] at hboxpos
      exact pow_ne_zero 3 (ENNReal.ofReal_pos.2 hpos).ne' hboxpos.symm)
    (Measurable.liminf hgm).aemeasurable
    (measure_union_null (by
      rw [Measure.restrict_apply (measurableSet_boxT n).compl, compl_inter_self, measure_empty])
      (le_antisymm ((Measure.restrict_apply_le _ _).trans hbad.le) zero_le))
  rw [mem_union, not_or, notMem_compl_iff] at huN
  set B : ℝ := (∑ v ∈ Dir, c v) * n ^ 2 * A with hB
  have hs0 : 0 ≤ ∑ v ∈ Dir, c v := Finset.sum_nonneg fun v _ => hc0 v
  have hB0 : 0 ≤ B := by positivity
  have huB : liminf (fun m => g m u) atTop ≤ ENNReal.ofReal B := by
    refine hu.trans ?_
    rw [laverage_eq, hboxpos, ← ENNReal.ofReal_pow hpos.le]
    refine (ENNReal.div_le_div_right hFat _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hB]; field_simp
  -- finite subsets of the intersection
  set X : Set (Sp 3) := (fun x => x + u) '' F ∩ latLines n Dir with hX
  have hfin : ∀ P : Finset (Sp 3), (P : Set (Sp 3)) ⊆ X → (P.card : ℝ) ≤ B := by
    intro P hP
    have h1 : (P.card : ℝ≥0∞) ≤ liminf (fun m => g m u) atTop := by
      refine le_liminf_of_le (by isBoundedDefault) ?_
      have hsep : ∀ᶠ m : ℕ in atTop, ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
          2 * (1 / ((m : ℝ) + 1)) < dist a b := by
        refine (Filter.eventually_all_finset P).2 fun a _ => (Filter.eventually_all_finset P).2
          fun b _ => ?_
        by_cases hab : a = b
        · exact Eventually.of_forall fun m h => absurd hab h
        have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
        rw [mul_zero] at t
        filter_upwards [t.eventually (gt_mem_nhds (dist_pos.2 hab))] with m hm _ using hm
      filter_upwards [hsep] with m hm
      classical
      have hpt : ∀ a ∈ P, ∃ w : (Fin 3 → ℤ) × ι m, w.1 ∈ Dir ∧
          a - u ∈ closedBall (y m w.2) (d m w.2) ∧
          u ∈ nearLine n w.1 (i w.1) (y m w.2) (R w.1 * d m w.2) := by
        intro a ha
        obtain ⟨⟨x, hx, rfl⟩, v, hv, z, t, hzt⟩ := hP ha
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov m hx)
        refine ⟨(v, j), hv, by simpa using hj, fun l => ?_⟩
        refine ⟨v (i v) * z ((i v).succAbove l) - v ((i v).succAbove l) * z (i v), ?_⟩
        have hxy : ∀ s, |y m j s - x s| ≤ d m j := fun s => by
          have h2 := (dist_le_pi_dist x (y m j) s).trans (mem_closedBall.1 hj)
          rwa [dist_comm, Real.dist_eq] at h2
        have e1 := hzt ((i v).succAbove l)
        have e2 := hzt (i v)
        simp only [Pi.add_apply] at e1 e2 ⊢
        have e : v (i v) * (u ((i v).succAbove l) + y m j ((i v).succAbove l)) -
            v ((i v).succAbove l) * (u (i v) + y m j (i v)) -
            ((v (i v) * z ((i v).succAbove l) - v ((i v).succAbove l) * z (i v) : ℤ) : ℝ) / n =
            v (i v) * (y m j ((i v).succAbove l) - x ((i v).succAbove l)) -
              v ((i v).succAbove l) * (y m j (i v) - x (i v)) := by
          have e3 : u ((i v).succAbove l) = z ((i v).succAbove l) / n + t * v ((i v).succAbove l) -
            x ((i v).succAbove l) := by linarith
          have e4 : u (i v) = z (i v) / n + t * v (i v) - x (i v) := by linarith
          rw [e3, e4]; push_cast; ring
        rw [e]
        have hd0 := (hd m j).1.le
        have hle : ∀ s, |(v s : ℝ)| ≤ ∑ l, |(v l : ℝ)| := fun s =>
          Finset.single_le_sum (f := fun l => |(v l : ℝ)|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ s)
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc |(v (i v) : ℝ)| * |y m j ((i v).succAbove l) - x ((i v).succAbove l)| +
              |(v ((i v).succAbove l) : ℝ)| * |y m j (i v) - x (i v)|
            ≤ (∑ l, |(v l : ℝ)|) * d m j + (∑ l, |(v l : ℝ)|) * d m j := by
              gcongr
              · exact hle _
              · exact hxy _
              · exact hle _
              · exact hxy _
          _ = R v * d m j := by rw [hR]; ring
      rcases P.eq_empty_or_nonempty with hP0 | ⟨a₀, ha₀⟩
      · rw [hP0, Finset.card_empty, Nat.cast_zero]; exact zero_le
      have hne : Nonempty (ι m) := ⟨(hpt a₀ ha₀).choose.2⟩
      choose! W hW1 hW2 hW3 using hpt
      have hinj : InjOn W (P : Set (Sp 3)) := by
        intro a ha b hb hab
        by_contra hne
        have h2 := hm a ha b hb hne
        have h3 := mem_closedBall.1 (hW2 a ha)
        have h4 := mem_closedBall.1 (hW2 b hb)
        rw [← hab] at h4
        have h5 := dist_triangle_right (a - u) (b - u) (y m (W a).2)
        rw [dist_sub_right] at h5
        linarith [(hd m (W a).2).2]
      calc (P.card : ℝ≥0∞) = ∑ w ∈ P.image W, (1 : ℝ≥0∞) := by
            rw [Finset.sum_const, Finset.card_image_of_injOn hinj]; simp
        _ = ∑ w ∈ P.image W,
              (nearLine n w.1 (i w.1) (y m w.2) (R w.1 * d m w.2)).indicator 1 u := by
            refine Finset.sum_congr rfl fun w hw => ?_
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
            rw [indicator_of_mem (hW3 a ha)]; rfl
        _ ≤ ∑ w ∈ Dir ×ˢ Finset.univ,
              (nearLine n w.1 (i w.1) (y m w.2) (R w.1 * d m w.2)).indicator 1 u := by
            refine Finset.sum_le_sum_of_subset fun w hw => ?_
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
            exact Finset.mem_product.2 ⟨hW1 a ha, Finset.mem_univ _⟩
        _ = g m u := by rw [Finset.sum_product]
    have h2 := h1.trans huB
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hB0] at h2
    exact h2
  have hXf : X.Finite := by
    by_contra hinf
    obtain ⟨P, hP, hPc⟩ := (show X.Infinite from hinf).exists_subset_card_eq (⌊B⌋₊ + 1)
    have h1 := hfin P hP
    rw [hPc] at h1
    push_cast at h1
    linarith [Nat.lt_floor_add_one B]
  refine ⟨u, huN.1, fun x hx z hz => huN.2 ⟨x, hx, z, hz⟩, hXf, ?_⟩
  rw [ncard_eq_toFinset_card X hXf]
  refine (hfin _ (by simp)).trans ?_
  rw [hB]
  gcongr
  linarith

end DetCofPos
