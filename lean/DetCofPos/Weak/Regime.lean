import DetCofPos.Density

/-!
# The condition `2/s + 1/q < 1`

* `WeakRegime p sc q` is the condition of the article: `p > 3`, `q > 0`, `2/s + 1/q < 1`.
* `Regime.weak`: it follows from the condition `3/s + 2/q < 1`.
-/

namespace DetCofPos

/-- The condition `p > 3`, `q > 0` and `2/s + 1/q < 1`. -/
def WeakRegime (p : ℝ) (sc : CofExp) (q : ℝ) : Prop := 3 < p ∧ 0 < q ∧ 2 / (sc : ℝ) + 1 / q < 1

variable {p : ℝ} {sc : CofExp} {q : ℝ}

theorem WeakRegime.three_lt (h : WeakRegime p sc q) : 3 < p := h.1

theorem WeakRegime.q_pos (h : WeakRegime p sc q) : 0 < q := h.2.1

theorem WeakRegime.two_lt_sc (h : WeakRegime p sc q) : 2 < (sc : ℝ) := by
  obtain ⟨-, hq, h⟩ := h
  have h2 : 0 < 1 / q := by positivity
  have h1 : 2 / (sc : ℝ) < 1 := by linarith
  rwa [div_lt_one sc.pos] at h1

/-- The condition `3/s + 2/q < 1` implies `2/s + 1/q < 1`. -/
theorem Regime.weak (h : Regime p sc q) : WeakRegime p sc q := by
  obtain ⟨hp, hq, h⟩ := h
  have h1 : 0 < 1 / (sc : ℝ) := div_pos one_pos sc.pos
  have h2 : 0 < 1 / q := by positivity
  have e : 3 / (sc : ℝ) + 2 / q = (2 / (sc : ℝ) + 1 / q) + 1 / (sc : ℝ) + 1 / q := by ring
  exact ⟨hp, hq, by linarith⟩

end DetCofPos
