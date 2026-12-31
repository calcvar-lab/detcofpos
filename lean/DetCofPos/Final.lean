import DetCofPos.Assembly
import DetCofPos.CT.Theorem
import DetCofPos.RT.Theorem
import DetCofPos.Sel.HypGFinal
import DetCofPos.Weak.Fill

/-!
# The main theorems of the article

Let `p > 3`, `q > 0` and `2/s + 1/q < 1`, and let `W` be Borel with
`c₀ (1 + H) ≤ 1 + W ≤ C₀ (1 + H)`. This condition on the exponents is `WeakRegime`. The
condition `3/s + 2/q < 1` (`Regime`) implies it (`Regime.weak`).

* `corollary_relB` is part (i) of the main theorem (`th:mainBall`): if `Z_p W (F) = W (F)`, then
  `B W (F) = W (F)`.
* `corollary_lsc` is part (ii): if `Z_p W = W` on `GL⁺(3)`, the energy is sequentially weakly lower
  semicontinuous in `W^{1,p}` on every bounded open set.
* `corollary_iSup` is the extension theorem (`th:fill`): the filling value `J` is bounded on `V(T)`.

They concern densities with this two-sided bound and with `Z_p W = W`, in this range of exponents.
They do not answer Ball's question in general. The constants are not computed.

The extension theorem has two proofs. The proof of the article, for `2/s + 1/q < 1`, is in
`DetCofPos/Weak`: it uses the inverse map almost everywhere and its continuity on almost every
sphere. The proof of an earlier version of the article is for `3/s + 2/q < 1`, where the inverse map is continuous: `fillJ_le_of_hypG`, with the property
`(G)`, the existence of systems of spheres in the target, which is proved in
`hypG_of_regime` (`DetCofPos/Sel/HypGFinal.lean`). The contraction estimate is `ctFilling`, and the
reduction to the extension estimate is `rtFilling`.
-/

open Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace DetCofPos

/-- Under `(G)`, the filling value `J` is bounded on `V(T)`. -/
theorem fillJ_le_of_hypG {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : Regime p sc q) (hG : HypG p sc q) {T : ℝ≥0} (hT : 0 < T) :
    ∃ C : ℝ≥0, ∀ h ∈ VClass p sc q T (1 / 1000), fillJ p sc q h ≤ C * T :=
  exists_fillJ_le ctFilling hreg hG hT

/-- If `(G)` holds and `Z_p W (F) = W (F)`, then `B W (F) = W (F)`.
The property `(G)` is a hypothesis of this statement. It is proved for
`3/s + 2/q < 1` in `hypG_of_regime`. -/
theorem corollary_hypG {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : Regime p sc q) (hG : HypG p sc q) {W : M3 → ℝ≥0∞}
    (hW : Bounds p sc q W) {F : M3} (hF : 0 < F.det) (hZ : cellZ p W F = W F) : relB p W F = W F :=
  relB_eq_of_hypG rtFilling ctFilling hreg hG hW hF hZ

/-- **Weak lower semicontinuity under `(G)`.** If `(G)` holds and `Z_p W = W` on `GL⁺(3)`, the
energy is weakly lower semicontinuous in `W^{1,p}` on every bounded open set. -/
theorem corollary_hypG_lsc {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : Regime p sc q) (hG : HypG p sc q) {W : M3 → ℝ≥0∞}
    (hW : Bounds p sc q W) (hZ : ∀ F : M3, 0 < F.det → cellZ p W F = W F) {Ω : Set (Sp 3)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}
    {φ : W1p 3 3 (ENNReal.ofReal p) Ω} (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) :
    ∫⁻ x in Ω, W (gradM φ x) ≤ liminf (fun j => ∫⁻ x in Ω, W (gradM (u j) x)) atTop :=
  lsc_of_relB_eq hreg.three_lt hreg.2.1 hW (fun _ hF => corollary_hypG hreg hG hW hF (hZ _ hF))
    hΩ hb hw

/-- **The extension theorem** (`th:fill`), for `2/s + 1/q < 1`: `sup J < ∞` on `V(T)`. -/
theorem corollary_iSup {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : WeakRegime p sc q) {T : ℝ≥0}
    (_hT : 0 < T) : ⨆ h ∈ VClass p sc q T (1 / 1000), fillJ p sc q h < ⊤ := by
  obtain ⟨C, hC⟩ := exists_fillJ_le_weak hreg T
  exact (iSup₂_le hC).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)

/-- **The main theorem, part (i)** (`th:mainBall`), for `2/s + 1/q < 1`: if `Z_p W (F) = W (F)`,
then `B W (F) = W (F)`. -/
theorem corollary_relB {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : WeakRegime p sc q) {W : M3 → ℝ≥0∞}
    (hW : Bounds p sc q W) {F : M3} (hF : 0 < F.det) (hZ : cellZ p W F = W F) :
    relB p W F = W F := by
  obtain ⟨CF, hCF, hCFW⟩ := hW.at_matrix (by linarith [hreg.three_lt]) hF
  obtain ⟨Cs, hCs, hRT⟩ := rtFilling p sc q hreg.three_lt hreg.q_pos
  refine hRT W F CF hW.1 hF hCF hCFW (le_cellEnergy_of_cellZ_eq hZ) ⟨1, le_rfl, 1 / 1000,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  -- the value `T = C_* C_F (2 + b)` is finite and positive
  have hb : relB p W F < ⊤ := (relB_le p W F).trans_lt (hW.lt_top hF)
  set β : ℝ≥0 := (relB p W F).toNNReal
  have hβ : (β : ℝ≥0∞) = relB p W F := ENNReal.coe_toNNReal hb.ne
  have hT : (Cs : ℝ≥0∞) * CF * (2 + relB p W F) = ((Cs * CF * (2 + β) : ℝ≥0) : ℝ≥0∞) := by
    rw [← hβ]; push_cast; rfl
  have hT0 : 0 < Cs * CF * (2 + β) := by positivity
  rw [hT, PhiN, VNClass_one]
  exact corollary_iSup hreg hT0

/-- **The main theorem, part (ii)** (`th:mainBall`), for `2/s + 1/q < 1`: if `Z_p W = W` on
`GL⁺(3)`, the energy is weakly lower semicontinuous in `W^{1,p}` on every bounded open set. -/
theorem corollary_lsc {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : WeakRegime p sc q) {W : M3 → ℝ≥0∞}
    (hW : Bounds p sc q W) (hZ : ∀ F : M3, 0 < F.det → cellZ p W F = W F) {Ω : Set (Sp 3)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : ℕ → W1p 3 3 (ENNReal.ofReal p) Ω}
    {φ : W1p 3 3 (ENNReal.ofReal p) Ω} (hw : WeakW1pTendsto (ENNReal.ofReal p) Ω u φ) :
    ∫⁻ x in Ω, W (gradM φ x) ≤ liminf (fun j => ∫⁻ x in Ω, W (gradM (u j) x)) atTop :=
  lsc_of_relB_eq hreg.three_lt hreg.q_pos hW (fun _ hF => corollary_relB hreg hW hF (hZ _ hF))
    hΩ hb hw

end DetCofPos
