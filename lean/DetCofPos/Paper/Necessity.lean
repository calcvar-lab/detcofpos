import DetCofPos.Paper.Relax

/-!
# The quasiconvexity inequality is necessary

`cellZ_eq_of_lsc` is the converse in part (iii) of `th:mainBall`: if the energy is sequentially
weakly lower semicontinuous on the unit cube, then `Z_p W = W`. The proof is the direct one of the
article. A map of `W^{1,p}_0(Q)` is extended by periodicity and rescaled. The growth condition and
the condition on the exponents are not used. `lsc_iff` is the equivalence.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal ContDiff

namespace DetCofPos.Paper

variable {p : ℝ} {sc : CofExp} {q : ℝ} {W : M3 → ℝ≥0∞}

/-- The center of the cube `(k + Q) / n`. -/
noncomputable def ctr (n : ℕ) (k : Fin 3 → Fin n) : Sp 3 := fun i => ((k i : ℝ) + 1 / 2) / n

/-- The cube `(k + Q) / n`. -/
def cell (n : ℕ) (k : Fin 3 → Fin n) : Set (Sp 3) := unscale (ctr n k) (1 / n) ⁻¹' unitQ

theorem mem_cell {n : ℕ} (hn : 0 < n) {k : Fin 3 → Fin n} {x : Sp 3} :
    x ∈ cell n k ↔ ∀ i, (k i : ℝ) < n * x i ∧ n * x i < k i + 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  simp only [cell, unitQ, mem_preimage, mem_univ_pi, mem_Ioo]
  refine forall_congr' fun i => ?_
  have e : unscale (ctr n k) (1 / n) x i = n * x i - k i := by
    simp only [unscale, ctr, cQ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem isOpen_cell (n : ℕ) (k : Fin 3 → Fin n) : IsOpen (cell n k) :=
  isOpen_unitQ.preimage (by unfold unscale; fun_prop)

theorem cell_subset {n : ℕ} (hn : 0 < n) (k : Fin 3 → Fin n) : cell n k ⊆ unitQ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  intro x hx i _
  obtain ⟨h1, h2⟩ := (mem_cell hn).1 hx i
  have h3 : ((k i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (k i).2
  have h4 : (0 : ℝ) ≤ (k i : ℕ) := Nat.cast_nonneg _
  exact ⟨by by_contra h; nlinarith [not_lt.1 h], by by_contra h; nlinarith [not_lt.1 h]⟩

theorem cell_disjoint {n : ℕ} (hn : 0 < n) {k l : Fin 3 → Fin n} (h : k ≠ l) :
    Disjoint (cell n k) (cell n l) := by
  refine disjoint_left.2 fun x hx hy => h (funext fun i => Fin.ext ?_)
  obtain ⟨h1, h2⟩ := (mem_cell hn).1 hx i
  obtain ⟨h3, h4⟩ := (mem_cell hn).1 hy i
  have a : ((k i : ℕ) : ℝ) < (l i : ℕ) + 1 := by linarith
  have b : ((l i : ℕ) : ℝ) < (k i : ℕ) + 1 := by linarith
  have a' : (k i : ℕ) < l i + 1 := by exact_mod_cast a
  have b' : (l i : ℕ) < k i + 1 := by exact_mod_cast b
  omega

theorem volume_cell {n : ℕ} (hn : 0 < n) (k : Fin 3 → Fin n) :
    volume (cell n k) = ENNReal.ofReal ((1 / (n : ℝ)) ^ 3) := by
  rw [cell, volume_unscale _ (by positivity) isOpen_unitQ.measurableSet, volume_unitQ, mul_one]

theorem card_mul {n : ℕ} (hn : 0 < n) (a : ℝ≥0∞) :
    ∑ _k : Fin 3 → Fin n, ENNReal.ofReal ((1 / (n : ℝ)) ^ 3) * a = a := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have : ((n ^ 3 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 3 = 1 := by push_cast; field_simp
  rw [this, ENNReal.ofReal_one, one_mul]

/-- The small cubes cover the unit cube up to a null set. -/
theorem restrict_iUnion_cell {n : ℕ} (hn : 0 < n) :
    (volume.restrict (⋃ k, cell n k) : Measure (Sp 3)) = volume.restrict unitQ := by
  have hm : MeasurableSet (⋃ k, cell n k) :=
    MeasurableSet.iUnion fun k => (isOpen_cell n k).measurableSet
  refine Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge
    (iUnion_subset fun k => cell_subset hn k) (le_of_eq ?_) hm.nullMeasurableSet
    (by rw [volume_unitQ]; exact ENNReal.one_ne_top))
  rw [measure_iUnion (fun _ _ h => cell_disjoint hn h) fun k => (isOpen_cell n k).measurableSet,
    tsum_fintype, volume_unitQ]
  simp_rw [volume_cell hn]
  simpa using (card_mul hn 1).symm

/-- The map `x ↦ ψ (n x) / n`, where `ψ` is the periodic extension of `ζ`. -/
noncomputable def per (n : ℕ) (ζ : Sp 3 → Sp 3) (x : Sp 3) : Sp 3 :=
  ∑ k : Fin 3 → Fin n, (1 / (n : ℝ)) • ζ (unscale (ctr n k) (1 / n) x)

/-- The gradient of `per n ζ`. -/
noncomputable def perG (n : ℕ) (g : Sp 3 → Mat 3 3) (x : Sp 3) : Mat 3 3 :=
  ∑ k : Fin 3 → Fin n, g (unscale (ctr n k) (1 / n) x)

theorem ZeroMap.sum {J : Type*} (hp : 1 < p) {A : Set (Sp 3)} {ζ : J → Sp 3 → Sp 3}
    {g : J → Sp 3 → Mat 3 3} (h : ∀ i, ZeroMap p A (ζ i) (g i)) (s : Finset J) :
    ZeroMap p A (fun x => ∑ i ∈ s, ζ i x) fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ZeroMap.empty p).mono (empty_subset A)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add hp ih

variable {ζ : Sp 3 → Sp 3} {g : Sp 3 → Mat 3 3}

theorem zeroMap_per (hp : 1 < p) (h : ZeroMap p unitQ ζ g) {n : ℕ} (hn : 0 < n) :
    ZeroMap p unitQ (per n ζ) (perG n g) :=
  ZeroMap.sum hp (fun k => (h.scaled hp (ctr n k) (s := 1 / n) (by positivity)).mono
    (cell_subset hn k)) Finset.univ

theorem perG_eq (h : ZeroMap p unitQ ζ g) {n : ℕ} (hn : 0 < n) {k : Fin 3 → Fin n} {x : Sp 3}
    (hx : x ∈ cell n k) : perG n g x = g (unscale (ctr n k) (1 / n) x) :=
  Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun _ _ hl =>
    h.gzero _ fun h' => disjoint_left.1 (cell_disjoint hn hl) h' hx

theorem norm_per_le (h : ZeroMap p unitQ ζ g) {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : ∀ x, ‖ζ x‖ ≤ M)
    (x : Sp 3) : ‖per n ζ x‖ ≤ 1 / n * M := by
  have hM0 := (norm_nonneg _).trans (hM 0)
  by_cases hx : ∃ k, x ∈ cell n k
  · obtain ⟨k, hk⟩ := hx
    have e : per n ζ x = (1 / (n : ℝ)) • ζ (unscale (ctr n k) (1 / n) x) :=
      Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun l _ hl => by
        rw [h.zero _ fun h' => disjoint_left.1 (cell_disjoint hn hl) h' hk, smul_zero]
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _) (by positivity)
  · have e : per n ζ x = 0 := Finset.sum_eq_zero fun l _ => by
      rw [h.zero _ fun h' => hx ⟨l, h'⟩, smul_zero]
    rw [e, norm_zero]; positivity

/-- **The energy of the periodic map.** -/
theorem lintegral_perG (h : ZeroMap p unitQ ζ g) {n : ℕ} (hn : 0 < n) (f : Mat 3 3 → ℝ≥0∞) :
    ∫⁻ x in unitQ, f (perG n g x) = ∫⁻ y in unitQ, f (g y) := by
  rw [← card_mul hn (∫⁻ y in unitQ, f (g y)), ← restrict_iUnion_cell hn,
    lintegral_iUnion (fun k => (isOpen_cell n k).measurableSet)
      (fun _ _ h => cell_disjoint hn h), tsum_fintype, restrict_iUnion_cell hn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setLIntegral_congr_fun (isOpen_cell n k).measurableSet fun x hx => by rw [perG_eq h hn hx]]
  exact lintegral_comp_unscale (ctr n k) (by positivity) isOpen_unitQ.measurableSet fun y => f (g y)

/-- **The converse in part (iii) of `th:mainBall`.** If the energy is sequentially weakly lower
semicontinuous on the unit cube, then `Z_p W = W`. There is no hypothesis on `W`. -/
theorem cellZ_eq_of_lsc (hp : 3 < p) (h : WeaklyLsc p W unitQ) (F : M3) : cellZ p W F = W F := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hv : volume unitQ ≠ ⊤ := by rw [volume_unitQ]; exact ENNReal.one_ne_top
  have f1 := (fact_one_lt hp1).out.le
  refine le_antisymm (cellZ_le p W F) (le_iInf₂ fun Z hZ => ?_)
  obtain ⟨ζ, hζ, -⟩ := exists_zeroMap hp isOpen_unitQ.measurableSet hZ
  set g := unitQ.indicator Z.grad with hg
  obtain ⟨M, hM0, hM⟩ := hζ.exists_bound isBounded_unitQ
  set Y : ℕ → W1p 3 3 (ENNReal.ofReal p) unitQ := fun j =>
    (zeroMap_per hp1 hζ j.succ_pos).toW1p isBounded_unitQ unitQ with hY
  set Y₀ := (ZeroMap.empty p).toW1p Bornology.isBounded_empty unitQ with hY₀
  -- the energies
  have hE : ∀ j, energy W (affW hp1 F (Y j)) = cellEnergy W F Z := fun j => by
    simp only [energy, gradM_affW]
    refine (lintegral_perG hζ j.succ_pos fun A => W (F * (1 + mt A))).trans ?_
    refine setLIntegral_congr_fun isOpen_unitQ.measurableSet fun y hy => ?_
    simp only [hg, indicator_of_mem hy, gradM_eq_mt]
  have hE₀ : energy W (affW hp1 F Y₀) = W F := by
    have e : ∀ x, gradM (affW hp1 F Y₀) x = F := fun x => by
      rw [gradM_affW, gradM_eq_mt]
      change F * (1 + mt 0) = F
      rw [mt_zero', add_zero, mul_one]
    simp only [energy, e]
    rw [setLIntegral_const, volume_unitQ, mul_one]
  -- the weak convergence
  have hG : ∀ j, eLpNorm (affW hp1 F (Y j)).grad (ENNReal.ofReal p) (volume.restrict unitQ) =
      eLpNorm (affW hp1 F (hζ.toW1p isBounded_unitQ unitQ)).grad (ENNReal.ofReal p)
        (volume.restrict unitQ) := fun j => by
    refine ENNReal.rpow_left_injective hp0.ne' ?_
    change _ ^ p = _ ^ p
    rw [eLpNorm_ofReal_rpow hp1, eLpNorm_ofReal_rpow hp1]
    exact lintegral_perG hζ j.succ_pos fun A =>
      ‖(toL F).comp (ContinuousLinearMap.id ℝ (Sp 3) + A)‖ₑ ^ p
  have hconv : Tendsto (fun j => eLpNorm (fun y => (affW hp1 F (Y j)).toFun y -
      (affW hp1 F Y₀).toFun y) (ENNReal.ofReal p) (volume.restrict unitQ)) atTop (𝓝 0) := by
    have hb : ∀ j : ℕ, eLpNorm (fun y => (affW hp1 F (Y j)).toFun y - (affW hp1 F Y₀).toFun y)
        (ENNReal.ofReal p) (volume.restrict unitQ) ≤
          ENNReal.ofReal (‖toL F‖ * (1 / ((j : ℝ) + 1) * M)) := fun j => by
      refine (eLpNorm_le_of_ae_bound (C := ‖toL F‖ * (1 / ((j : ℝ) + 1) * M))
        (Eventually.of_forall fun y => ?_)).trans (le_of_eq ?_)
      · change ‖toL F (y + per (j + 1) ζ y) - toL F (y + 0)‖ ≤ _
        rw [← map_sub, add_sub_add_left_eq_sub, sub_zero]
        refine ((toL F).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        have := norm_per_le hζ j.succ_pos hM y
        push_cast at this; exact this
      · rw [Measure.restrict_apply_univ, volume_unitQ, ENNReal.one_rpow, one_mul]
    have hl : Tendsto (fun j : ℕ => ENNReal.ofReal (‖toL F‖ * (1 / ((j : ℝ) + 1) * M))) atTop
        (𝓝 0) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const M).const_mul ‖toL F‖
      simpa using ENNReal.tendsto_ofReal this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) hb
  have hw := weakW1p_of_tendsto hp1 isOpen_unitQ hv hconv
    (affW hp1 F (hζ.toW1p isBounded_unitQ unitQ)).memLp_grad.2.ne fun j => (hG j).le
  have key := h _ _ hw
  rw [hE₀] at key
  simpa only [hE, liminf_const] using key

/-- **Part (iii) of the main theorem** (`th:mainBall`). -/
theorem lsc_iff (hreg : WeakRegime p sc q) (hW : Bounds p sc q W) :
    (∀ Ω : Set (Sp 3), IsOpen Ω → Bornology.IsBounded Ω → WeaklyLsc p W Ω) ↔
      ∀ F : M3, 0 < F.det → cellZ p W F = W F :=
  ⟨fun h F _ => cellZ_eq_of_lsc hreg.three_lt (h unitQ isOpen_unitQ isBounded_unitQ) F,
    fun h _ hΩ hb _ _ hv => corollary_lsc hreg hW h hΩ hb hv⟩

end DetCofPos.Paper
