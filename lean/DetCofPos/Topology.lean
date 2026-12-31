import DetCofPos.Statements
import DetCofPos.Compat

/-!
# Topological interfaces: condition (S2) and position of the spheres

Everything here is proved.

* `IsPLSphere.nonempty_homeomorph`: a polyhedral sphere is homeomorphic to the round sphere.
* `Selection.S_subset_gap`, `Selection.S_succ_subset_gap`: the spheres `Σ_k` and `Σ_{k+1}` are
  contained in the closed region `E_k` between them. The proof uses the bicollar of `Σ_k`, and not
  the Jordan–Brouwer theorem.
* `not_mem_inner_of_far`: `{|y| ≥ ρ}` does not meet the bounded side of a sphere contained in
  `{|y| < ρ}`.
-/

open Filter Topology Set Geometry

namespace DetCofPos

/-! ## The bounded side of a set -/

/-- An unbounded connected set disjoint from `S` does not meet `inner S`. -/
theorem not_mem_inner_of_unbounded {S Y : Set (Sp 3)} (hY : IsPreconnected Y)
    (hYS : ∀ y ∈ Y, y ∉ S) (hYu : ¬ Bornology.IsBounded Y) {y : Sp 3} (hy : y ∈ Y) :
    y ∉ inner S := fun h =>
  hYu (h.2.subset (hY.subset_connectedComponentIn hy hYS))

theorem isOpen_inner {S : Set (Sp 3)} (hS : IsClosed S) : IsOpen (inner S) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 : connectedComponentIn Sᶜ x ∈ 𝓝 x :=
    (hS.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hx.1)
  filter_upwards [h1] with y hy
  exact ⟨connectedComponentIn_subset _ _ hy, by rw [← connectedComponentIn_eq hy]; exact hx.2⟩

/-- A point of `outer S` is not in `inner S'` if `S' ⊆ inner S`. -/
theorem not_mem_inner_of_outer {S S' : Set (Sp 3)} (hSS' : S' ⊆ inner S) {y : Sp 3}
    (hy : y ∈ outer S) : y ∉ inner S' := by
  refine not_mem_inner_of_unbounded (Y := connectedComponentIn Sᶜ y)
    isPreconnected_connectedComponentIn (fun z hz hzS => ?_) hy.2 (mem_connectedComponentIn hy.1)
  have := (hSS' hzS).2
  rw [← connectedComponentIn_eq hz] at this
  exact hy.2 this

/-- `Sp 3` with the Euclidean norm. -/
noncomputable def toE : Sp 3 ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph

theorem norm_toE (x : Sp 3) : ‖toE x‖ = eN x := rfl

theorem isPreconnected_far {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected {y : Sp 3 | ρ ≤ eN y} := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp)
  have h1 : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Ici ρ) :=
    (isPreconnected_sphere hrank 0 1).prod isPreconnected_Ici
  have h2 := h1.image (fun z => toE.symm (z.2 • z.1))
    (toE.symm.continuous.comp (continuous_snd.smul continuous_fst)).continuousOn
  convert h2 using 1
  ext y
  constructor
  · intro hy
    have hy0 : 0 < eN y := lt_of_lt_of_le hρ hy
    refine ⟨((eN y)⁻¹ • toE y, eN y), ⟨?_, hy⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_toE, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hy0), inv_mul_cancel₀ hy0.ne']
    · simp only [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul, Homeomorph.symm_apply_apply]
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have ht' : ρ ≤ t := ht
    change ρ ≤ eN _
    rw [← norm_toE, Homeomorph.apply_symm_apply, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
      Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hρ ht')]
    exact ht'

theorem not_isBounded_far (ρ : ℝ) : ¬ Bornology.IsBounded {y : Sp 3 | ρ ≤ eN y} := by
  intro h
  obtain ⟨R, hR⟩ := h.exists_norm_le
  set c : ℝ := max (|ρ|) (|R| + 1) with hc
  have hc0 : 0 ≤ c := le_max_of_le_left (abs_nonneg _)
  have h1 : eN (c • (Pi.single 0 1 : Sp 3)) = c := by
    rw [eN_smul, abs_of_nonneg hc0]
    have : eN (Pi.single 0 1 : Sp 3) = 1 := by
      have h2 := eN_sq (Pi.single 0 1 : Sp 3)
      have h3 := eN_nonneg (Pi.single 0 1 : Sp 3)
      have h4 : eN (Pi.single 0 1 : Sp 3) ^ 2 = 1 := by rw [h2]; simp
      nlinarith
    rw [this, mul_one]
  have h2 : ρ ≤ eN (c • (Pi.single 0 1 : Sp 3)) := by
    rw [h1]; exact (le_abs_self ρ).trans (le_max_left _ _)
  have h3 := hR _ h2
  have h4 : |c| ≤ ‖c • (Pi.single 0 1 : Sp 3)‖ := by
    have := norm_le_pi_norm (c • (Pi.single 0 1 : Sp 3)) 0
    simpa using this
  have h5 : |R| + 1 ≤ c := le_max_right _ _
  rw [abs_of_nonneg hc0] at h4
  linarith [le_abs_self R]

/-- The set `{|y| ≥ ρ}` does not meet the bounded side of a set contained in `{|y| < ρ}`. -/
theorem not_mem_inner_of_far {ρ : ℝ} (hρ : 0 < ρ) {S : Set (Sp 3)} (hS : ∀ y ∈ S, eN y < ρ)
    {y : Sp 3} (hy : ρ ≤ eN y) : y ∉ inner S :=
  not_mem_inner_of_unbounded (isPreconnected_far hρ) (fun z hz hzS => not_lt.2 hz (hS z hzS))
    (not_isBounded_far ρ) hy

/-! ## Polyhedral spheres -/

theorem PLOn.isCompact {f : Sp 3 → Sp 3} {P : Set (Sp 3)} (h : PLOn f P) : IsCompact P := by
  obtain ⟨𝒬, hP, -⟩ := h
  rw [hP]
  exact 𝒬.finite_toSet.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

theorem PLOn.continuousOn {f : Sp 3 → Sp 3} {P : Set (Sp 3)} (h : PLOn f P) :
    ContinuousOn f P := by
  obtain ⟨𝒬, hP, hA⟩ := h
  have hP' : P = ⋃ s : 𝒬, convexHull ℝ (s.1 : Set (Sp 3)) := by rw [hP]; ext; simp
  rw [hP']
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun s => (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed) fun s => ?_
  obtain ⟨A, hA⟩ := hA s.1 s.2
  exact (A.continuous_of_finiteDimensional.continuousOn).congr hA

theorem interior_tetD_nonempty : (interior tetD).Nonempty := by
  -- the open tetrahedron given by the four strict inequalities
  set U : Set (Sp 3) := {x | 0 < x 0 + x 1 - x 2 ∧ 0 < x 0 + x 2 - x 1 ∧ 0 < x 1 + x 2 - x 0 ∧
    x 0 + x 1 + x 2 < 2} with hU
  have c1 : IsOpen {x : Sp 3 | 0 < x 0 + x 1 - x 2} := isOpen_lt continuous_const (by fun_prop)
  have c2 : IsOpen {x : Sp 3 | 0 < x 0 + x 2 - x 1} := isOpen_lt continuous_const (by fun_prop)
  have c3 : IsOpen {x : Sp 3 | 0 < x 1 + x 2 - x 0} := isOpen_lt continuous_const (by fun_prop)
  have c4 : IsOpen {x : Sp 3 | x 0 + x 1 + x 2 < 2} := isOpen_lt (by fun_prop) continuous_const
  have hUo : IsOpen U := c1.inter (c2.inter (c3.inter c4))
  refine ⟨fun _ => 1 / 2, interior_maximal ?_ hUo ?_⟩
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    have hc : Convex ℝ tetD := convex_convexHull ℝ _
    have m0 : (0 : Sp 3) ∈ tetD := subset_convexHull ℝ _ (by simp)
    have m1 : (![1, 1, 0] : Sp 3) ∈ tetD := subset_convexHull ℝ _ (by simp)
    have m2 : (![1, 0, 1] : Sp 3) ∈ tetD := subset_convexHull ℝ _ (by simp)
    have m3 : (![0, 1, 1] : Sp 3) ∈ tetD := subset_convexHull ℝ _ (by simp)
    have key := hc.sum_mem (t := Finset.univ) (ι := Fin 4)
      (w := ![1 - (x 0 + x 1 + x 2) / 2, (x 0 + x 1 - x 2) / 2, (x 0 + x 2 - x 1) / 2,
        (x 1 + x 2 - x 0) / 2])
      (z := ![0, ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_four]; ring)
      (by intro i _; fin_cases i <;> simp [m0, m1, m2, m3])
    convert key using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  · rw [hU]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem frontier_eN_le : frontier {x : Sp 3 | eN x ≤ 1} = sph 1 := by
  have h1 : {x : Sp 3 | eN x ≤ 1} = toE ⁻¹' Metric.closedBall 0 1 := by
    ext x; simp [norm_toE]
  have h2 : sph 1 = toE ⁻¹' Metric.sphere 0 1 := by
    ext x; simp [norm_toE, sph]
  rw [h1, h2, ← toE.preimage_frontier, frontier_closedBall _ one_ne_zero]

/-- **From polyhedral spheres to (S2).** A polyhedral sphere is homeomorphic to `S₁`. -/
theorem IsPLSphere.nonempty_homeomorph {S : Set (Sp 3)} (hS : IsPLSphere S) :
    Nonempty (S ≃ₜ sph 1) := by
  obtain ⟨f, hf, hinj, himg⟩ := hS
  have : CompactSpace S := isCompact_iff_compactSpace.1 hf.isCompact
  have hb : BijOn f S (frontier tetD) :=
    ⟨fun x hx => himg.subset (mem_image_of_mem f hx), hinj, himg.symm.subset⟩
  have hc : Continuous (hb.equiv f) :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hf.continuousOn) _
  have e1 : S ≃ₜ frontier tetD := hc.homeoOfEquivCompactToT2
  -- the boundary of a convex body is a sphere
  have ht : IsCompact tetD :=
    (by simp : ({(0 : Sp 3), ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} : Set (Sp 3)).Finite
      ).isCompact_convexHull (𝕜 := ℝ)
  have hB : {x : Sp 3 | eN x ≤ 1} = toE ⁻¹' Metric.closedBall 0 1 := by ext x; simp [norm_toE]
  have hBc : IsCompact {x : Sp 3 | eN x ≤ 1} := by
    rw [hB, ← toE.isCompact_image, toE.image_preimage]; exact isCompact_closedBall _ _
  have hBconv : Convex ℝ {x : Sp 3 | eN x ≤ 1} := by
    intro x hx y hy a b ha hb hab
    change eN _ ≤ 1
    have h1 := eN_add_le (a • x) (b • y)
    rw [eN_smul, eN_smul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
    have hx' : eN x ≤ 1 := hx
    have hy' : eN y ≤ 1 := hy
    nlinarith
  have hBi : (interior {x : Sp 3 | eN x ≤ 1}).Nonempty := by
    refine ⟨0, interior_maximal (fun x (hx : eN x < 1) => hx.le)
      (isOpen_lt continuous_eN continuous_const) ?_⟩
    change eN 0 < 1
    rw [eN_eq_zero.2 rfl]; exact one_pos
  obtain ⟨e, -, -, he⟩ := exists_homeomorph_image_eq (convex_convexHull ℝ _)
    interior_tetD_nonempty ((NormedSpace.isVonNBounded_iff ℝ).2 ht.isBounded) hBconv hBi
    ((NormedSpace.isVonNBounded_iff ℝ).2 hBc.isBounded)
  rw [frontier_eN_le] at he
  exact ⟨e1.trans ((e.image (frontier tetD)).trans (Homeomorph.setCongr he))⟩

/-! ## The selected spheres -/

namespace Selection

variable {p : ℝ} {sc : CofExp} {q C : ℝ} {h : Sp 3 → Sp 3}

theorem S_subset_image (Z : Selection p sc q C h) (k : ℕ) : Z.S k ⊆ h '' band (rr k) (ww k) :=
  (Z.S_subset k).trans (interior_subset.trans (Z.K_subset k))

theorem image_subset_inner (Z : Selection p sc q C h) (k : ℕ) : h '' sph (4 / 5) ⊆ inner (Z.S k) :=
  (subset_union_left.trans (Z.nested k)).trans (Z.separates k)

theorem S_succ_subset_inner (Z : Selection p sc q C h) (k : ℕ) : Z.S (k + 1) ⊆ inner (Z.S k) :=
  ((Z.S_subset (k + 1)).trans (interior_subset.trans (subset_union_right.trans (Z.nested k)))).trans
    (Z.separates k)

theorem S_isClosed (Z : Selection p sc q C h) (k : ℕ) : IsClosed (Z.S k) := by
  obtain ⟨f, hf, -⟩ := Z.sphere k
  exact hf.isCompact.isClosed

/-- `Σ_{k+1} ⊆ E_k`. -/
theorem S_succ_subset_gap (Z : Selection p sc q C h) (k : ℕ) :
    Z.S (k + 1) ⊆ gap (Z.S k) (Z.S (k + 1)) := fun _ hx =>
  ⟨Or.inl (Z.S_succ_subset_inner k hx), fun hx' => hx'.1 hx⟩

/-- `Σ_k ⊆ E_k`. A point of `Σ_k` is a limit of points on the outer side of `Σ_k`, given by the
bicollar. These points are on the outer side of `Σ_{k+1}`. -/
theorem S_subset_gap (Z : Selection p sc q C h) (k : ℕ) : Z.S k ⊆ gap (Z.S k) (Z.S (k + 1)) := by
  refine fun x hx => ⟨Or.inr hx, fun hxi => ?_⟩
  have hJ := Z.bicollar k
  set Λ := C * ((4 * Z.n k : ℝ) ^ 3) ^ 14 with hΛ
  have hlim : Tendsto (fun s : ℝ => Z.J k (x, s)) (𝓝[>] 0) (𝓝 x) := by
    have h1 : Tendsto (fun s : ℝ => eN (Z.J k (x, s) - x)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun s : ℝ => Λ * |s|) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun s : ℝ => Λ * |s|) (𝓝 0) (𝓝 (Λ * |(0 : ℝ)|)) :=
          (continuous_const.mul continuous_abs).tendsto 0
        rw [abs_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun s => eN_nonneg _) ?_
      filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with s hs
      have h3 := (hJ.lip x hx x hx s ⟨by linarith [hs.1], hs.2⟩ 0 ⟨by norm_num, by norm_num⟩).2
      rwa [hJ.zero x hx, sub_self, eN_eq_zero.2 rfl, zero_add, sub_zero] at h3
    have h2 : Tendsto (fun s : ℝ => toE (Z.J k (x, s))) (𝓝[>] 0) (𝓝 (toE x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]; exact h1
    have h3 := (toE.symm.continuous.tendsto _).comp h2
    simpa [Function.comp_def] using h3
  have hev := hlim.eventually ((isOpen_inner (Z.S_isClosed (k + 1))).mem_nhds hxi)
  obtain ⟨s, hs, hs'⟩ := (hev.and (Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  exact not_mem_inner_of_outer (Z.S_succ_subset_inner k) (hJ.pos x hx s hs') hs

/-- `Σ₀ ⊆ {|y| < 0.93}`. -/
theorem S_zero_lt (Z : Selection p sc q C h) (hh : ∀ x ∈ shellC, eN (h x - x) ≤ 1 / 1000) :
    ∀ y ∈ Z.S 0, eN y < 93 / 100 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Z.S_subset_image 0 hy
  have hx' : |eN x - rr 0| < ww 0 := hx
  rw [rr, ww] at hx'
  norm_num at hx'
  rw [abs_lt] at hx'
  have h1 := hh x ⟨by linarith, by linarith⟩
  have h2 := eN_add_le (h x - x) x
  rw [sub_add_cancel] at h2
  linarith

end Selection

end DetCofPos
