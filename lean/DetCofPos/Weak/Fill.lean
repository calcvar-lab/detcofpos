import DetCofPos.Weak.SourceSystem
import DetCofPos.Weak.ReverseBudget
import DetCofPos.Weak.SectionFinish

/-!
# The extension estimate for `2/s + 1/q < 1`
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DetCofPos

/-- **The extension estimate for `2/s + 1/q < 1`.** The constant depends only on `p, s, q, T`. -/
theorem exists_fillJ_le_weak {p : ℝ} {sc : CofExp} {q : ℝ} (hreg : WeakRegime p sc q) (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ h ∈ VClass p sc q T (1 / 1000), fillJ p sc q h ≤ C * T := by
  have hp := hreg.three_lt
  have hq := hreg.q_pos
  obtain ⟨b, hb, M, hM, H⟩ := ReverseFilling.systems hp hq hreg.two_lt_sigma T
  obtain ⟨c, C, hc, hc2, hB⟩ := ReverseFilling.exists_budget (by linarith) hq hb hM
  refine ⟨C.toNNReal, fun h hh => ?_⟩
  obtain ⟨u, Z, hr, hpos⟩ := H h hh
  exact ReverseFilling.fillJ_reverse ⟨hp, hq, hb.1, hM, hc, hc2, hh, hr, hpos, hB u Z⟩

end DetCofPos
