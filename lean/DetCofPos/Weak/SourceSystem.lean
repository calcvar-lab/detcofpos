import DetCofPos.Weak.SourceAtlas

/-!
# The system of charts in the source

The charts of the regions between the spheres are those of `DetCofPos.Sel.ChartSel`. The map `u` in
`SphereSystem` only parametrizes the spheres. The properties of the deformation `h` come from
`Placed`.
-/
open Set MeasureTheory Filter Topology Function
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

/-- Every sphere is parametrized on the sphere of radius `rr k` by the inverse of its chart. No
Sobolev property and no continuity of `u` is used. -/
theorem parametrise {S : ℕ → Set (Sp 3)} {ψ : ℕ → Sp 3 → Sp 3}
    (hi : ∀ k, InjOn (ψ k) (S k)) (him : ∀ k, ψ k '' S k = sph 2) :
    ∃ u : Sp 3 → Sp 3, (∀ k, S k ⊆ u '' band (rr k) (ww k)) ∧
      ∀ x ∈ sph (4/5), u x = 0 := by
  classical
  let u : Sp 3 → Sp 3 := fun x =>
    if h : ∃ k, eN x = rr k then
      invFunOn (ψ h.choose) (S h.choose) ((2 / eN x) • x)
    else 0
  refine ⟨u,fun k y hy => ?_,fun x hx => ?_⟩
  · have hr : 0 < rr k := by linarith [(rr_mem k).1]
    have hψ : eN (ψ k y) = 2 := (him k).subset (mem_image_of_mem _ hy)
    let x := (rr k / 2) • ψ k y
    have hex : eN x = rr k := by
      unfold x
      rw [eN_smul,abs_of_pos (by positivity),hψ]
      ring
    have hx : ∃ j, eN x = rr j := ⟨k,hex⟩
    have hj : hx.choose = k := rr_strictAnti.injective (hx.choose_spec.symm.trans hex)
    refine ⟨x,show |eN x - rr k| < ww k by rw [hex,sub_self,abs_zero]; exact ww_pos k,?_⟩
    unfold u
    rw [dif_pos hx,hj,hex,show x = (rr k / 2) • ψ k y from rfl,smul_smul]
    rw [show 2 / rr k * (rr k / 2) = 1 by field_simp,one_smul]
    exact (hi k).leftInvOn_invFunOn hy
  · have hn : ¬∃ k, eN x = rr k := by
      rintro ⟨k,hk⟩
      have hx' : eN x = 4/5 := hx
      linarith [(rr_mem k).1]
    exact dif_neg hn

/-- The system of charts in the source, with a bound which is uniform for a given `T`. -/
theorem systems {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 3 < p) (hq : 0 < q) (hs : 2 < sigmaC p sc q) (T : ℝ≥0) :
    ∃ b ∈ Ioo 1 (bStar p sc q), ∃ M : ℝ, 1 ≤ M ∧ ∀ h ∈ VClass p sc q T (1/1000),
      ∃ (u : Sp 3 → Sp 3) (Z : SphereSystem u b M), Z.r = rr ∧
        ∀ k, Placed h.toFun k (Z.S k) := by
  obtain ⟨b,hb⟩ := exists_mem_Ioo_bStar (show 0 < p by linarith) hq
  obtain ⟨C,e,hC,H⟩ := charts_of_grid hp (grid_of_sections hp (sectionBound_of_two_lt hp hq hs T))
  have hl : 0 ≤ Real.log (6 * 10 ^ 12) := Real.log_nonneg (by norm_num)
  obtain ⟨M,hM,hgrowth⟩ := growth_of_pow e
    (by linarith : 0 < Real.log (6 * 10 ^ 12) + 25 * C) hb.1
  refine ⟨b,hb,M,hM,fun h hh => ?_⟩
  obtain ⟨Z⟩ := H h hh
  have hK0 : ∀ y ∈ sourceBand h.toFun 0, eN y < 93/100 :=
    fun y hy => (band_near hh hy).2.trans (by norm_num)
  obtain ⟨A,hA,hAs⟩ := Z.exists_annulusCharts (by linarith) hK0
  have hS0 : ∀ y ∈ Z.S 0, eN y < 93 / 100 := fun y hy => hK0 y ((Z.placed 0).band hy)
  obtain ⟨ψ, ψs, D, Ds, hD, hψ, hψi, hψin, hψout, hDs, hψs, hψsi, hψsid, hψ0, hψk, hDsA, hDA⟩ :=
    exists_compatible_charts A Z.S_subset_gap Z.S_succ_subset_gap (fun y hy => (hS0 y hy).le)
      (fun y hy hy' => hy'.1 hy) (fun y hy => not_mem_inner_of_far (by norm_num) hS0 hy)
  obtain ⟨hlogs, hlog⟩ := hgrowth A.D A.Ds D Ds A.D_one hA hAs hDs hD hDsA hDA
  obtain ⟨u,hparam,hzero⟩ := parametrise (S := Z.S) (ψ := ψ)
    (fun k => ((hψ k).subset (Z.S_subset_gap k)).injOn (hD k)) hψout
  refine ⟨u,{
    r := rr
    w := ww
    S := Z.S
    ψ := ψ
    ψs := ψs
    D := D
    Ds := Ds
    r_anti := rr_strictAnti
    r_lim := tendsto_rr
    r_zero := rr_zero
    w_pos := ww_pos
    w_zero := ww_zero_le
    w_add := ww_add_le
    S_subset := hparam
    S_sphere := fun k => nonempty_homeomorph_of_biLip (hD k)
      ((Z.chart k).compact.of_isClosed_subset (Z.closed k)
        (subset_union_left.trans (Z.chart k).sub)) ((hψ k).subset (Z.S_subset_gap k)) (hψout k)
    h_inner := fun k => ?_
    D_one := hD
    ψ_lip := hψ
    ψ_image := hψi
    ψ_in := hψin
    ψ_out := hψout
    Ds_one := hDs
    ψs_lip := hψs
    ψs_image := hψsi
    ψs_id := hψsid
    ψ_zero := hψ0
    ψ_succ := hψk
    log_Ds := hlogs
    log_D := hlog },rfl,Z.placed⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [hzero x hx]
  exact (Z.placed k).surrounds

end DetCofPos.ReverseFilling
