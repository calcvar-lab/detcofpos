import DetCofPos.Weak.SourcePosition
import DetCofPos.CT.Theorem

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal

namespace DetCofPos.ReverseFilling

/-- The image of the polyhedral layer `i` meets only the radial layers `j` with `i ≤ j ≤ i + 2`.
The map `u` parametrizes the spheres. It is not the deformation. -/
def ReverseBudget (p : ℝ) (sc : CofExp) (q b M c C : ℝ) {u : Sp 3 → Sp 3} (Z : SphereSystem u b M) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ i + 2 →
    gam p sc q (2 * srcL Z.r (Rk c b) j) (2 / srcℓ (Rk c b) j)
      (2 * Z.tgtL (Rk c b) i) (2 / Z.tgtℓ (Rk c b) i) ≤ C

/-- The hypotheses of the change of variables with polyhedra in the source. -/
structure ReverseSetup (p : ℝ) (sc : CofExp) (q b M c C : ℝ) (T : ℝ≥0)
    (h : W1p 3 3 (ENNReal.ofReal p) shellC) {u : Sp 3 → Sp 3} (Z : SphereSystem u b M) : Prop where
  hp : 3 < p
  hq : 0 < q
  hb : 1 < b
  hM : 1 ≤ M
  hc : 0 < c
  hc2 : Real.log 2 ≤ c * (b - 1)
  hh : h ∈ VClass p sc q T (1 / 1000)
  hr : Z.r = rr
  pos : ∀ k, Placed h.toFun k (Z.S k)
  budget : ReverseBudget p sc q b M c C Z

end DetCofPos.ReverseFilling
