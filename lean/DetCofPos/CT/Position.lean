import DetCofPos.CT.Injectivity

/-!
# Lemma 2.2 of [CT]: position of the spheres

Let `Z` be a system of spheres for a map `h` with `|h - id| ≤ 10⁻³`, continuous on the shell and
injective on `shellO h`. Write `I_k = inner (Σ_k)` and `E_k = gap (Σ_k) (Σ_{k+1})`.

* `SphereSystem.image_subset_inner`: `h ({4/5 ≤ |x| ≤ r_k - w_k}) ⊆ I_k`.
* `SphereSystem.image_disjoint_inner`: `h ({r_k + w_k ≤ |x| < 1})` does not meet `I_k ∪ Σ_k`.
* `SphereSystem.sphere_succ_subset`, `SphereSystem.inner_succ_subset`: `I_{k+1} ∪ Σ_{k+1} ⊆ I_k`.
* `SphereSystem.mem_layers`: for `r_{k+1} ≤ |x| ≤ r_k`, the point `h x` is in
  `E_{k-1} ∪ E_k ∪ E_{k+1}`.

The note uses the Jordan–Brouwer theorem. Here it is replaced by the charts: every point of `Σ_k`
is a limit of points of the unbounded side, because the chart `ψ_{k-1}` sends `Σ_k` to `S_1` and the
rest of `E_{k-1}` to `{1 < |z| ≤ 2}`.
-/

open Filter Topology Set Function Metric

namespace DetCofPos

/-! ### Connected sets of radii -/

theorem isPreconnected_radii {J : Set ℝ} (hJ : IsPreconnected J) (hpos : J ⊆ Ioi 0) :
    IsPreconnected {y : Sp 3 | eN y ∈ J} := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  have h1 : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ J) :=
    (isPreconnected_sphere hrank 0 1).prod hJ
  have h2 := h1.image (fun z => toE.symm (z.2 • z.1))
    (toE.symm.continuous.comp (continuous_snd.smul continuous_fst)).continuousOn
  convert h2 using 1
  ext y
  constructor
  · intro hy
    have hy0 : 0 < eN y := hpos hy
    refine ⟨((eN y)⁻¹ • toE y, eN y), ⟨?_, hy⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_toE, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hy0), inv_mul_cancel₀ hy0.ne']
    · simp only [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul, Homeomorph.symm_apply_apply]
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have ht' : t ∈ J := ht
    change eN _ ∈ J
    rwa [← norm_toE, Homeomorph.apply_symm_apply, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
      Real.norm_eq_abs, abs_of_pos (hpos ht')]

theorem exists_eN_eq {t : ℝ} (ht : 0 ≤ t) : ∃ x : Sp 3, eN x = t := by
  refine ⟨t • (Pi.single 0 1 : Sp 3), ?_⟩
  have h1 : eN (Pi.single 0 1 : Sp 3) = 1 := by
    have h2 := eN_sq (Pi.single 0 1 : Sp 3)
    have h3 := eN_nonneg (Pi.single 0 1 : Sp 3)
    have h4 : eN (Pi.single 0 1 : Sp 3) ^ 2 = 1 := by rw [h2]; simp
    nlinarith
  rw [eN_smul, h1, mul_one, abs_of_nonneg ht]

/-! ### Sides of a closed set -/

theorem compl_inner_union (S : Set (Sp 3)) : (inner S ∪ S)ᶜ = outer S := by
  ext x
  simp only [mem_compl_iff, mem_union, inner, outer, mem_ofPred_eq]
  tauto

theorem isOpen_outer {S : Set (Sp 3)} (hS : IsClosed S) : IsOpen (outer S) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 : connectedComponentIn Sᶜ x ∈ 𝓝 x :=
    (hS.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hx.1)
  filter_upwards [h1] with y hy
  exact ⟨connectedComponentIn_subset _ _ hy, by rw [← connectedComponentIn_eq hy]; exact hx.2⟩

theorem isClosed_inner_union {S : Set (Sp 3)} (hS : IsClosed S) : IsClosed (inner S ∪ S) := by
  rw [← isOpen_compl_iff, compl_inner_union]; exact isOpen_outer hS

/-- A connected set disjoint from `S` that meets `inner S` is contained in `inner S`. -/
theorem subset_inner_of_isPreconnected {S Y : Set (Sp 3)} (hY : IsPreconnected Y)
    (hYS : ∀ y ∈ Y, y ∉ S) {y : Sp 3} (hy : y ∈ Y) (hyS : y ∈ inner S) : Y ⊆ inner S := by
  intro z hz
  have h1 : z ∈ connectedComponentIn Sᶜ y := hY.subset_connectedComponentIn hy hYS hz
  exact ⟨hYS z hz, by rw [← connectedComponentIn_eq h1]; exact hyS.2⟩

namespace SphereSystem

variable {h : Sp 3 → Sp 3} {b M : ℝ}

/-! ### The radii -/

theorem lt_r (Z : SphereSystem h b M) (k : ℕ) : 4 / 5 < Z.r k :=
  (Z.r_anti.antitone.le_of_tendsto Z.r_lim (k + 1)).trans_lt (Z.r_anti (Nat.lt_succ_self k))

theorem lt_r_sub (Z : SphereSystem h b M) (k : ℕ) : 4 / 5 < Z.r k - Z.w k := by
  have := Z.w_add k; have := Z.w_pos (k + 1); have := Z.lt_r (k + 1); linarith

theorem r_le (Z : SphereSystem h b M) (k : ℕ) : Z.r k ≤ 7 / 8 := by
  rw [← Z.r_zero]; exact Z.r_anti.antitone (Nat.zero_le k)

theorem r_add_le (Z : SphereSystem h b M) (k : ℕ) : Z.r k + Z.w k ≤ 885 / 1000 := by
  rcases k with - | k
  · rw [Z.r_zero]; linarith [Z.w_zero]
  · have := Z.w_add k; have := Z.w_pos k; have := Z.r_le k; linarith

theorem succ_add_le (Z : SphereSystem h b M) (k : ℕ) :
    Z.r (k + 1) + Z.w (k + 1) ≤ Z.r k - Z.w k := by linarith [Z.w_add k]

theorem mem_band {Z : SphereSystem h b M} {k : ℕ} {x : Sp 3} (hx : x ∈ band (Z.r k) (Z.w k)) :
    Z.r k - Z.w k < eN x ∧ eN x < Z.r k + Z.w k := by
  have := abs_lt.1 (show |eN x - Z.r k| < Z.w k from hx)
  constructor <;> linarith [this.1, this.2]

/-! ### The spheres -/

theorem isCompact_S (Z : SphereSystem h b M) (k : ℕ) : IsCompact (Z.S k) := by
  obtain ⟨e⟩ := Z.S_sphere k
  have h1 : IsCompact (sph 1) := by
    have : sph 1 = annulus 1 1 := by
      ext x; exact ⟨fun hx => ⟨le_of_eq (Eq.symm hx), le_of_eq hx⟩, fun hx => le_antisymm hx.2 hx.1⟩
    rw [this]; exact isCompact_annulus 1 1
  have h2 : CompactSpace (sph 1) := isCompact_iff_compactSpace.1 h1
  exact isCompact_iff_compactSpace.2 e.symm.compactSpace

theorem isClosed_S (Z : SphereSystem h b M) (k : ℕ) : IsClosed (Z.S k) := (Z.isCompact_S k).isClosed

theorem eN_S (Z : SphereSystem h b M) (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) {k : ℕ}
    {y : Sp 3} (hy : y ∈ Z.S k) : 799 / 1000 < eN y ∧ eN y < 886 / 1000 := by
  obtain ⟨x, hx, rfl⟩ := Z.S_subset k hy
  have h1 := mem_band hx
  have h2 := Z.lt_r_sub k
  have h3 := Z.r_add_le k
  have h4 := near_id (hh x ⟨by linarith, by linarith⟩)
  constructor <;> linarith [h4.1, h4.2, h1.1, h1.2]

section Images

variable (Z : SphereSystem h b M) (hc : ContinuousOn h shellC)
  (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) (hi : InjOn h (shellO h))

include hh hi in
/-- The image of a set of radii outside the band `Π_k` does not meet `Σ_k`. -/
theorem image_notMem_S {k : ℕ} {x : Sp 3} (h1 : 4 / 5 ≤ eN x) (h2 : eN x < 1)
    (h3 : x ∉ band (Z.r k) (Z.w k)) : h x ∉ Z.S k := by
  intro hx
  have hxC : x ∈ shellC := ⟨by linarith, h2⟩
  have h4 := Z.eN_S hh hx
  have hxO : x ∈ shellO h := ⟨hxC, by constructor <;> linarith [h4.1, h4.2]⟩
  obtain ⟨x', hx', he⟩ := Z.S_subset k hx
  have h5 := mem_band hx'
  have h6 := Z.lt_r_sub k
  have h7 := Z.r_add_le k
  have hxO' : x' ∈ shellO h := mem_shellO hh (by linarith) (by linarith)
  exact h3 (hi hxO' hxO he ▸ hx')

include hc hh hi in
/-- `h ({4/5 ≤ |x| ≤ r_k - w_k}) ⊆ I_k`. -/
theorem image_subset_inner {k : ℕ} {x : Sp 3} (h1 : 4 / 5 ≤ eN x) (h2 : eN x ≤ Z.r k - Z.w k) :
    h x ∈ inner (Z.S k) := by
  have h3 := Z.r_add_le k
  have h4 := Z.w_pos k
  have hsub : {y : Sp 3 | eN y ∈ Icc (4 / 5) (Z.r k - Z.w k)} ⊆ shellC := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hp : IsPreconnected (h '' {y : Sp 3 | eN y ∈ Icc (4 / 5) (Z.r k - Z.w k)}) :=
    (isPreconnected_radii isPreconnected_Icc fun t ht => by
      have := ht.1; rw [mem_Ioi]; linarith).image h (hc.mono hsub)
  obtain ⟨x₀, hx₀⟩ := exists_eN_eq (show (0 : ℝ) ≤ 4 / 5 by norm_num)
  refine subset_inner_of_isPreconnected hp ?_ (y := h x₀)
    ⟨x₀, ⟨hx₀.ge, hx₀.le.trans (Z.lt_r_sub k).le⟩, rfl⟩ (Z.h_inner k ⟨x₀, hx₀, rfl⟩)
    ⟨x, ⟨h1, h2⟩, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  refine Z.image_notMem_S hh hi hy.1 (hsub hy).2 fun hb => ?_
  linarith [hy.2, (mem_band hb).1]

include hc hh hi in
/-- `h ({r_k + w_k ≤ |x| < 1})` does not meet `I_k ∪ Σ_k`. -/
theorem image_disjoint_inner {k : ℕ} {x : Sp 3} (h1 : Z.r k + Z.w k ≤ eN x) (h2 : eN x < 1) :
    h x ∈ outer (Z.S k) := by
  have h3 := Z.r_add_le k
  have h4 := Z.lt_r k
  have h5 := Z.w_pos k
  have hsub : {y : Sp 3 | eN y ∈ Ico (Z.r k + Z.w k) 1} ⊆ shellC := fun y hy =>
    ⟨by linarith [hy.1], hy.2⟩
  have hp : IsPreconnected (h '' {y : Sp 3 | eN y ∈ Ico (Z.r k + Z.w k) 1}) :=
    (isPreconnected_radii isPreconnected_Ico fun t ht => by
      have := ht.1; rw [mem_Ioi]; linarith).image h (hc.mono hsub)
  have hd : ∀ y ∈ h '' {y : Sp 3 | eN y ∈ Ico (Z.r k + Z.w k) 1}, y ∉ Z.S k := by
    rintro _ ⟨y, hy, rfl⟩
    refine Z.image_notMem_S hh hi (by linarith [hy.1]) hy.2 fun hb => ?_
    linarith [hy.1, (mem_band hb).2]
  rw [← compl_inner_union, mem_compl_iff, mem_union, not_or]
  refine ⟨fun hx => ?_, hd _ ⟨x, ⟨h1, h2⟩, rfl⟩⟩
  obtain ⟨x₀, hx₀⟩ := exists_eN_eq (show (0 : ℝ) ≤ 95 / 100 by norm_num)
  have h6 : h x₀ ∈ inner (Z.S k) := subset_inner_of_isPreconnected hp hd ⟨x, ⟨h1, h2⟩, rfl⟩ hx
    ⟨x₀, ⟨by rw [hx₀]; linarith, by rw [hx₀]; norm_num⟩, rfl⟩
  have h7 := near_id (hh x₀ ⟨by rw [hx₀]; norm_num, by rw [hx₀]; norm_num⟩)
  rw [hx₀] at h7
  exact not_mem_inner_of_far (ρ := 9 / 10) (by norm_num) (fun y hy => by
    linarith [(Z.eN_S hh hy).2]) (by linarith [h7.1]) h6

include hc hh hi in
theorem sphere_succ_subset (k : ℕ) : Z.S (k + 1) ⊆ inner (Z.S k) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Z.S_subset (k + 1) hy
  have h1 := mem_band hx
  exact Z.image_subset_inner hc hh hi (by linarith [Z.lt_r_sub (k + 1)])
    (by linarith [Z.succ_add_le k])

end Images

/-! ### Every point of a sphere is a limit of points of the unbounded side -/

theorem ψs_injOn (Z : SphereSystem h b M) : InjOn Z.ψs (inner (Z.S 0))ᶜ := Z.ψs_lip.injOn Z.Ds_one

theorem ψ_injOn (Z : SphereSystem h b M) (k : ℕ) :
    InjOn (Z.ψ k) (gap (Z.S k) (Z.S (k + 1))) := (Z.ψ_lip k).injOn (Z.D_one k)

/-- A bi-Lipschitz map whose image contains points arbitrarily close to `f y`. -/
theorem mem_closure_of_biLip {D : ℝ} (hD : 1 ≤ D) {f : Sp 3 → Sp 3} {E V : Set (Sp 3)}
    (hf : BiLip D f E) {y : Sp 3} (hy : y ∈ E)
    (hV : ∀ ε > 0, ∃ z ∈ E, z ∈ V ∧ eN (f z - f y) < ε) : y ∈ closure V := by
  have hc : ∀ ε > 0, ∃ z ∈ V, eN (z - y) < ε := by
    intro ε hε
    have hD0 : 0 < D := by linarith
    obtain ⟨z, hz, hzV, hze⟩ := hV (D⁻¹ * ε) (by positivity)
    refine ⟨z, hzV, ?_⟩
    have h1 := (hf z hz y hy).1
    have h2 : 0 < D⁻¹ := inv_pos.2 hD0
    exact lt_of_mul_lt_mul_left (h1.trans_lt hze) h2.le
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hz, hze⟩ := hc ε hε
  refine ⟨z, hz, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ hze
  exact (pi_norm_le_iff_of_nonneg (eN_nonneg _)).2 fun i => abs_apply_le_eN (z - y) i

/-- Near a point of the round sphere `S_ρ`, there are points `t z` with `t > 1`. -/
theorem exists_scaled {ρ : ℝ} (hρ : 0 < ρ) {z : Sp 3} (hz : eN z = ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo (1 : ℝ) 2, eN (t • z - z) < ε := by
  refine ⟨1 + min (1 / 2) (ε / (2 * ρ)), ⟨by
    have : 0 < min (1 / 2) (ε / (2 * ρ)) := lt_min (by norm_num) (by positivity)
    linarith, by linarith [min_le_left (1 / 2) (ε / (2 * ρ))]⟩, ?_⟩
  have h0 : 0 < min (1 / 2) (ε / (2 * ρ)) := lt_min (by norm_num) (by positivity)
  have e : (1 + min (1 / 2) (ε / (2 * ρ))) • z - z = min (1 / 2) (ε / (2 * ρ)) • z := by
    rw [add_smul, one_smul, add_sub_cancel_left]
  rw [e, eN_smul, abs_of_pos h0, hz]
  calc min (1 / 2) (ε / (2 * ρ)) * ρ ≤ ε / (2 * ρ) * ρ := by gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

theorem eN_ψs_S (Z : SphereSystem h b M) {y : Sp 3} (hy : y ∈ Z.S 0) : eN (Z.ψs y) = 1 / 2 := by
  have h1 : Z.ψ 0 y ∈ sph 2 := by rw [← Z.ψ_out 0]; exact ⟨y, hy, rfl⟩
  have h2 : eN (Z.ψ 0 y) = 2 := h1
  rw [Z.ψ_zero y hy, eN_smul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h2
  linarith

theorem S_subset_closure_outer (Z : SphereSystem h b M) (hS : ∀ k, Z.S (k + 1) ⊆ inner (Z.S k))
    (k : ℕ) : Z.S k ⊆ closure (outer (Z.S k)) := by
  intro y hy
  rcases k with - | k
  · have hyE : y ∈ (inner (Z.S 0))ᶜ := fun h' => h'.1 hy
    refine mem_closure_of_biLip Z.Ds_one Z.ψs_lip hyE fun ε hε => ?_
    have h1 := Z.eN_ψs_S hy
    obtain ⟨t, ht, hte⟩ := exists_scaled (by norm_num) h1 hε
    have h2 : t • Z.ψs y ∈ Z.ψs '' (inner (Z.S 0))ᶜ := by
      rw [Z.ψs_image]
      change 1 / 2 ≤ eN _
      rw [eN_smul, h1, abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    obtain ⟨z, hz, hze⟩ := h2
    refine ⟨z, hz, ?_, by rwa [hze]⟩
    rw [← compl_inner_union, mem_compl_iff, mem_union, not_or]
    refine ⟨hz, fun hzS => ?_⟩
    have h3 := Z.eN_ψs_S hzS
    rw [hze, eN_smul, h1, abs_of_pos (by linarith [ht.1])] at h3
    linarith [ht.1]
  · have hyE : y ∈ gap (Z.S k) (Z.S (k + 1)) := ⟨Or.inl (hS k hy), fun h' => h'.1 hy⟩
    refine mem_closure_of_biLip (Z.D_one k) (Z.ψ_lip k) hyE fun ε hε => ?_
    have h1 : eN (Z.ψ k y) = 1 := by
      have : Z.ψ k y ∈ sph 1 := by rw [← Z.ψ_in k]; exact ⟨y, hy, rfl⟩
      exact this
    obtain ⟨t, ht, hte⟩ := exists_scaled one_pos h1 hε
    have h2 : t • Z.ψ k y ∈ Z.ψ k '' gap (Z.S k) (Z.S (k + 1)) := by
      rw [Z.ψ_image]
      change 1 ≤ eN _ ∧ eN _ ≤ 2
      rw [eN_smul, h1, abs_of_pos (by linarith [ht.1])]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨z, hz, hze⟩ := h2
    refine ⟨z, hz, ?_, by rwa [hze]⟩
    rw [← compl_inner_union, mem_compl_iff, mem_union, not_or]
    refine ⟨hz.2, fun hzS => ?_⟩
    have h3 : eN (Z.ψ k z) = 1 := by
      have : Z.ψ k z ∈ sph 1 := by rw [← Z.ψ_in k]; exact ⟨z, hzS, rfl⟩
      exact this
    rw [hze, eN_smul, h1, abs_of_pos (by linarith [ht.1])] at h3
    linarith [ht.1]

/-- `I_{k+1} ⊆ I_k`. -/
theorem inner_succ_subset (Z : SphereSystem h b M) (hS : ∀ k, Z.S (k + 1) ⊆ inner (Z.S k)) (k : ℕ) :
    inner (Z.S (k + 1)) ⊆ inner (Z.S k) := by
  intro y hy
  by_contra hne
  have h1 : ∀ z ∈ outer (Z.S k), z ∉ inner (Z.S (k + 1)) := fun z hz =>
    not_mem_inner_of_outer (hS k) hz
  by_cases hyS : y ∈ Z.S k
  · have h2 := Z.S_subset_closure_outer hS k hyS
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 h2 _ (isOpen_inner (Z.isClosed_S (k + 1))) hy
    exact h1 z hz2 hz1
  · have h3 : y ∈ outer (Z.S k) := by
      rw [← compl_inner_union, mem_compl_iff, mem_union, not_or]; exact ⟨hne, hyS⟩
    exact h1 y h3 hy

/-! ### The pieces -/

/-- The closed pieces: `ℝ³ \ I_0`, then `E_0`, `E_1`, … -/
def piece (Z : SphereSystem h b M) : ℕ → Set (Sp 3)
  | 0 => (inner (Z.S 0))ᶜ
  | k + 1 => gap (Z.S k) (Z.S (k + 1))

theorem isClosed_piece (Z : SphereSystem h b M) (j : ℕ) : IsClosed (Z.piece j) := by
  rcases j with - | k
  · exact (isOpen_inner (Z.isClosed_S 0)).isClosed_compl
  · exact (isClosed_inner_union (Z.isClosed_S k)).sdiff (isOpen_inner (Z.isClosed_S (k + 1)))

theorem mem_piece_succ {Z : SphereSystem h b M} {k : ℕ} {y : Sp 3} (h1 : y ∈ inner (Z.S k))
    (h2 : y ∉ inner (Z.S (k + 1))) : y ∈ Z.piece (k + 1) := ⟨Or.inl h1, h2⟩

section Layers

variable (Z : SphereSystem h b M) (hc : ContinuousOn h shellC)
  (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) (hi : InjOn h (shellO h))

include hc hh hi in
/-- For `r_{k+1} ≤ |x| ≤ r_k`, the point `h x` is in one of three consecutive pieces. -/
theorem mem_layers {k : ℕ} {x : Sp 3} (h1 : Z.r (k + 1) ≤ eN x) (h2 : eN x ≤ Z.r k) :
    h x ∈ Z.piece k ∪ Z.piece (k + 1) ∪ Z.piece (k + 2) := by
  have a1 := Z.lt_r (k + 1)
  have a2 := Z.r_le k
  have h3 : h x ∉ inner (Z.S (k + 2)) := by
    have := Z.image_disjoint_inner hc hh hi (k := k + 2) (x := x)
      (by linarith [Z.succ_add_le (k + 1), Z.w_pos (k + 1)]) (by linarith)
    rw [← compl_inner_union] at this
    exact fun h' => this (Or.inl h')
  by_cases h4 : h x ∈ inner (Z.S (k + 1))
  · exact Or.inr (mem_piece_succ h4 h3)
  · by_cases h5 : h x ∈ inner (Z.S k)
    · exact Or.inl (Or.inr (mem_piece_succ h5 h4))
    · refine Or.inl (Or.inl ?_)
      rcases k with - | k
      · exact h5
      · refine mem_piece_succ (Z.image_subset_inner hc hh hi (by linarith) ?_) h5
        linarith [Z.succ_add_le k, Z.w_pos (k + 1)]

include hc hh hi in
/-- For `|x| ≥ r_0`, the point `h x` is in one of the first two pieces. -/
theorem mem_layers_zero {x : Sp 3} (h1 : Z.r 0 ≤ eN x) (h2 : eN x < 1) :
    h x ∈ Z.piece 0 ∪ Z.piece 1 := by
  have h3 : h x ∉ inner (Z.S 1) := by
    have := Z.image_disjoint_inner hc hh hi (k := 1) (x := x)
      (by linarith [Z.succ_add_le 0, Z.w_pos 0]) h2
    rw [← compl_inner_union] at this
    exact fun h' => this (Or.inl h')
  by_cases h5 : h x ∈ inner (Z.S 0)
  · exact Or.inr (mem_piece_succ h5 h3)
  · exact Or.inl h5

end Layers

end SphereSystem

end DetCofPos
