import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Copied from the repository `leanprover-community/sphere-eversion` (Apache License 2.0),
commit b914ed3c4c32, file
`SphereEversion/Notations.lean`,
with other import names and with scoped notations. See `NOTICE`. -/

open scoped Topology ContDiff

namespace SphereEversion

scoped notation "𝒞" => ContDiff ℝ

scoped notation "hull" => convexHull ℝ

scoped notation "D" => fderiv ℝ

-- `∀ᶠ x near s, p x` means property `p` holds at every point in a neighborhood of the set `s`.
scoped notation3 (prettyPrint := false)
  "∀ᶠ " (...)" near "s", "r:(scoped p => Filter.Eventually p <| 𝓝ˢ s) => r

scoped notation:70 u " ⬝ " φ:65 =>
  ContinuousLinearMap.comp (ContinuousLinearMap.toSpanSingleton ℝ u) φ

end SphereEversion
