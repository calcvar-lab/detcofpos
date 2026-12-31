import DetCofPos.Alexander.Event

/-!
# The chart of a triangulated sphere

A triangulated sphere of a controlled triangulation has a chart onto the unit sphere with a
distortion at most `bdConst N`. A bound for `B(S)` with any bound on the boundary gives therefore
a bound of the form used in Proposition 2.6 of [Alex].
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T S : SimplicialComplex ℝ (Sp 3)} {N R₀ : ℝ}

/-- **The chart of a triangulated sphere.** -/
theorem IsSphCx.exists_bdChart (σ : IsSphCx T S) (g : Good T N R₀) :
    ∃ θ : Sp 3 → Dbl (Dbl ℝ), IsDist (bdConst N) θ S.space (sphere 0 1) := by
  obtain ⟨F, D, B, dF, dD, hFD, hS⟩ := σ.discs
  obtain ⟨δ, h1, h2⟩ := dF.exists_chart g.fin g.one_le g.card g.one_le' g.le_exp g.ctrl
  obtain ⟨δ', h3, h4⟩ := dD.exists_chart_ext g.fin g.one_le g.card g.one_le' g.le_exp g.ctrl h2
  have hi : F.space ∩ D.space = B.space := space_inter dF.sub dD.sub fun s =>
    ⟨fun hs => ⟨dF.bdSub hs, dD.bdSub hs⟩, fun hs => hFD s hs.1 hs.2⟩
  obtain ⟨θ, hθ, -, -⟩ := exists_sphereChart isPolyNorm_dbl h1 h3 hi fun x hx => (h4 hx).symm
  rw [space_of_iff hS]
  exact ⟨θ, hθ⟩

/-- The bound on the boundary can be replaced by `bdConst N`. -/
theorem Filled.to_bdConst {Pb L : ℝ} {A : Set (Sp 3)} (h : Filled (Dbl ℝ) Pb L A S.space)
    (σ : IsSphCx T S) (g : Good T N R₀) :
    Filled (Dbl ℝ) (bdConst N) (3 * (bdConst N * Pb) * L) A S.space := by
  obtain ⟨θ, hθ⟩ := σ.exists_bdChart g
  exact h.rebound hθ

end DetCofPos.Alexander
