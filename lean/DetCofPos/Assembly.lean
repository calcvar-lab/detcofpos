import DetCofPos.Topology
import DetCofPos.Growth
import DetCofPos.Lsc

/-!
# From the systems of spheres to the free cell value

* `HypG`: the geometric property `(G)`, the existence of a system of spheres of type `(b, M)` for
  every map of the class `V(T)`, with `b` and `M` independent of the map.
* `hypG_of_annulus`: `(G)` follows from charts of the regions between the spheres whose costs have
  logarithms bounded by a power of the numbers of cubes.
* `exists_fillJ_le`: under `(G)`, the filling value `J` is bounded on `V(T)`.
* `relB_eq_of_hypG`: under `(G)`, `Z_p W (F) = W (F)` implies `B W (F) = W (F)`.

`(G)` is proved in `DetCofPos/Sel/HypGFinal.lean` for `3/s + 2/q < 1`. The theorems `rtFilling` and
`ctFilling` prove the hypotheses `RTFillingStatement` and `CTFillingStatement` used here. The
theorems without these hypotheses are in `DetCofPos/Final.lean`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DetCofPos

/-- **The geometric hypothesis `(G)` of [CT].** For every `T > 0` there are `b ∈ ]1, b_*[` and
`M ≥ 1` such that every `h ∈ V(T)` has a system of spheres of type `(b, M)`. -/
def HypG (p : ℝ) (sc : CofExp) (q : ℝ) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∃ b ∈ Ioo 1 (bStar p sc q), ∃ M : ℝ, 1 ≤ M ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), Nonempty (SphereSystem h.toFun b M)

/-- **From the charts of the regions between the spheres to the hypothesis `(G)`.** The logarithms
of the costs are bounded by a power of the numbers of cubes, with an arbitrary exponent `m`. -/
theorem hypG_of_annulus {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : Regime p sc q)
    (H : ∀ T : ℝ≥0, 1 ≤ T → ∃ C₁ C₃ : ℝ, ∃ m : ℕ, 1 ≤ C₁ ∧ 1 ≤ C₃ ∧
      ∀ h ∈ VClass p sc q T (1 / 1000), ∃ (Z : Selection p sc q C₁ h.toFun) (A : AnnulusCharts Z.S),
        (∀ k, Real.log (A.D k) ≤ C₃ * (1 + Z.N k + Z.N (k + 1)) ^ m) ∧
        Real.log A.Ds ≤ C₃ * (1 + Z.N 0) ^ m) : HypG p sc q := by
  intro T _
  obtain ⟨b, hb⟩ := exists_mem_Ioo_bStar hreg.p_pos hreg.2.1
  -- the constants, chosen before `h`
  obtain ⟨C₁, C₃, m, hC₁, hC₃, H⟩ := H (max T 1) (le_max_right _ _)
  obtain ⟨M, hM, hgrowth⟩ := exists_growth_bound_pow m hreg hC₁ hC₃ hb.1
  refine ⟨b, hb, M, hM, fun h hh => ?_⟩
  have hh' : h ∈ VClass p sc q (max T 1 : ℝ≥0) (1 / 1000) :=
    VClass_mono (ENNReal.coe_le_coe.2 (le_max_left _ _)) _ hh
  obtain ⟨Z, A, hA, hAs⟩ := H h hh'
  have hS0 := Z.S_zero_lt hh.2.1
  obtain ⟨ψ, ψs, D, Ds, hD, hψ, hψi, hψin, hψout, hDs, hψs, hψsi, hψsid, hψ0, hψk, hDsA, hDA⟩ :=
    exists_compatible_charts A Z.S_subset_gap Z.S_succ_subset_gap (fun y hy => (hS0 y hy).le)
      (fun y hy hy' => hy'.1 hy) (fun y hy => not_mem_inner_of_far (by norm_num) hS0 hy)
  obtain ⟨hlogs, hlog⟩ := hgrowth h.toFun Z A D Ds hA hAs hDs hD hDsA hDA
  exact ⟨{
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
    S_subset := Z.S_subset_image
    S_sphere := fun k => (Z.sphere k).nonempty_homeomorph
    h_inner := Z.image_subset_inner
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
    log_D := hlog }⟩

/-- Under `(G)`, the filling value `J` is bounded on `V(T)` for every `T > 0`. -/
theorem exists_fillJ_le (hCT : CTFillingStatement) {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : Regime p sc q) (hG : HypG p sc q)
    {T : ℝ≥0} (hT : 0 < T) :
    ∃ C : ℝ≥0, ∀ h ∈ VClass p sc q T (1 / 1000), fillJ p sc q h ≤ C * T := by
  obtain ⟨b, hb, M, hM, hsys⟩ := hG T hT
  obtain ⟨C, -, hC⟩ := hCT p sc q hreg b hb M hM
  exact ⟨C, fun h hh => hC T hT h hh (hsys h hh)⟩

/-- **Corollary 1.3 of [CT]**, under Theorem 1.1 of [RT] and Theorem 1.2 of [CT]. If `(G)` holds and
`Z_p W (F) = W (F)`, then `B W (F) = W (F)`. -/
theorem relB_eq_of_hypG (hRT : RTFillingStatement) (hCT : CTFillingStatement) {p : ℝ} {sc : CofExp} {q : ℝ}
    (hreg : Regime p sc q) (hG : HypG p sc q) {W : M3 → ℝ≥0∞} (hW : Bounds p sc q W) {F : M3}
    (hF : 0 < F.det) (hZ : cellZ p W F = W F) : relB p W F = W F := by
  obtain ⟨CF, hCF, hCFW⟩ := hW.at_matrix hreg.p_pos.le hF
  obtain ⟨Cs, hCs, hRT⟩ := hRT p sc q hreg.three_lt hreg.2.1
  refine hRT W F CF hW.1 hF hCF hCFW (le_cellEnergy_of_cellZ_eq hZ) ⟨1, le_rfl, 1 / 1000,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  -- the value `T = C_* C_F (2 + b)` is finite and positive
  have hb : relB p W F < ⊤ := (relB_le p W F).trans_lt (hW.lt_top hF)
  set β : ℝ≥0 := (relB p W F).toNNReal
  have hβ : (β : ℝ≥0∞) = relB p W F := ENNReal.coe_toNNReal hb.ne
  have hT : (Cs : ℝ≥0∞) * CF * (2 + relB p W F) = ((Cs * CF * (2 + β) : ℝ≥0) : ℝ≥0∞) := by
    rw [← hβ]; push_cast; rfl
  have hT0 : 0 < Cs * CF * (2 + β) := by positivity
  obtain ⟨C, hC⟩ := exists_fillJ_le hCT hreg hG hT0
  rw [hT, PhiN, VNClass_one]
  exact (iSup₂_le hC).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)

end DetCofPos
