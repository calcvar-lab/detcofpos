import Mathlib

/-!
# Two rank inequalities modulo two

These are the two pieces of linear algebra of step (B5) of the proof of Theorem 2.1 of [v2] without
the theorem of Bing. The matrices are incidence matrices over `ZMod 2`.

* `solid_count`: for a finite complex of dimension three, nonempty, without cohomology in degree one
  and without cycle in degree three, `V - E + T - Q ≥ 1`.
* `surface_exact`: for a connected closed surface with `V - E + F ≥ 2`, every cycle bounds.
-/

open Module

namespace DetCofPos

variable {V E T Q F : Type*} [Fintype V] [Fintype E] [Fintype T] [Fintype Q] [Fintype F]

theorem rank_add_ker {m n : Type*} [Fintype n] (M : Matrix m n (ZMod 2)) :
    M.rank + finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = Fintype.card n := by
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rwa [finrank_fintype_fun_eq_card] at this

theorem finrank_le_one_of {n : Type*} [Finite n] (W : Submodule (ZMod 2) (n → ZMod 2))
    (h : ∀ f ∈ W, f = 0 ∨ f = 1) : finrank (ZMod 2) W ≤ 1 := by
  have h1 : W ≤ Submodule.span (ZMod 2) {(1 : n → ZMod 2)} := fun f hf => by
    rcases h f hf with rfl | rfl
    · exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton_self _
  exact (Submodule.finrank_mono h1).trans (by
    simpa using finrank_span_le_card (R := ZMod 2) ({(1 : n → ZMod 2)} : Set (n → ZMod 2)))

/-- **The count for the solid.** -/
theorem solid_count [Nonempty V] (D₀ : Matrix E V (ZMod 2)) (D₁ : Matrix T E (ZMod 2))
    (D₂ : Matrix Q T (ZMod 2)) (h0 : D₀.mulVec 1 = 0)
    (h1 : ∀ c, D₁.mulVec c = 0 → ∃ s, D₀.mulVec s = c) (h2 : D₂ * D₁ = 0)
    (h3 : ∀ y, D₂.transpose.mulVec y = 0 → y = 0) :
    Fintype.card E + Fintype.card Q + 1 ≤ Fintype.card V + Fintype.card T := by
  have k0 := rank_add_ker D₀
  have k1 := rank_add_ker D₁
  have k2 := rank_add_ker D₂
  have k3 := rank_add_ker D₂.transpose
  have e3 : LinearMap.ker D₂.transpose.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun y hy => h3 y hy
  rw [e3, finrank_bot, Matrix.rank_transpose] at k3
  have p0 : 1 ≤ finrank (ZMod 2) (LinearMap.ker D₀.mulVecLin) := by
    have hm : (1 : V → ZMod 2) ∈ LinearMap.ker D₀.mulVecLin := h0
    have : Nontrivial (LinearMap.ker D₀.mulVecLin) :=
      ⟨⟨⟨1, hm⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
    exact finrank_pos
  have p1 : finrank (ZMod 2) (LinearMap.ker D₁.mulVecLin) ≤ D₀.rank :=
    Submodule.finrank_mono fun c hc => h1 c hc
  have p2 : D₁.rank ≤ finrank (ZMod 2) (LinearMap.ker D₂.mulVecLin) := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨c, rfl⟩
    change D₂.mulVec (D₁.mulVec c) = 0
    rw [Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]
  omega

/-- **The surface.** -/
theorem surface_exact (P : Matrix V E (ZMod 2)) (R : Matrix E F (ZMod 2)) (h : P * R = 0)
    (hF : ∀ f, R.mulVec f = 0 → f = 0 ∨ f = 1) (hV : ∀ g, P.transpose.mulVec g = 0 → g = 0 ∨ g = 1)
    (hχ : Fintype.card E + 2 ≤ Fintype.card V + Fintype.card F) {z : E → ZMod 2}
    (hz : P.mulVec z = 0) : ∃ f, R.mulVec f = z := by
  have k1 := rank_add_ker P
  have k2 := rank_add_ker P.transpose
  have k3 := rank_add_ker R
  have p2 := finrank_le_one_of (LinearMap.ker P.transpose.mulVecLin) fun g hg => hV g hg
  have p3 := finrank_le_one_of (LinearMap.ker R.mulVecLin) fun g hg => hF g hg
  rw [Matrix.rank_transpose] at k2
  have hle : LinearMap.range R.mulVecLin ≤ LinearMap.ker P.mulVecLin := by
    rintro _ ⟨c, rfl⟩
    change P.mulVec (R.mulVec c) = 0
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  have e := Submodule.eq_of_le_of_finrank_le hle (by
    change _ ≤ R.rank
    omega)
  have : z ∈ LinearMap.range R.mulVecLin := e ▸ hz
  exact this

end DetCofPos
