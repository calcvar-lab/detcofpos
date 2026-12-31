import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Copied from the repository `leanprover-community/sphere-eversion` (Apache License 2.0),
commit b914ed3c4c32, file
`SphereEversion/ToMathlib/MeasureTheory/BorelSpace.lean`,
with other import names and with scoped notations. See `NOTICE`. -/

variable (X : Type*) [TopologicalSpace X]

scoped[Borelize] attribute [instance] borel

theorem borelSpace_borel : @BorelSpace X _ (borel X) :=
  letI := borel X; ⟨rfl⟩

scoped[Borelize] attribute [instance] borelSpace_borel
