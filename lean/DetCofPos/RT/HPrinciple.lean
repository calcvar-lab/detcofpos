import DetCofPos.Common.Sobolev
import DetCofPos.External.SphereEversion.Local.HPrinciple

/-!
# Extension of immersed surfaces of `ℝ³`

`immersion_extend`: let `f : ℝ² → ℝ³` and `φ : ℝ² → Hom (ℝ², ℝ³)` be smooth, with `φ (y)` injective
for every `y`, and with `Df = φ` near a closed set `C`. Then `f` can be changed, away from `C` and
inside a compact set `K₁`, into a map `f'` that is an immersion near a compact set
`K₀ ⊆ int K₁`. The derivative of `f'` is joined to `φ` by a smooth family of injective maps, which
does not move near `C`.

The note [RT] cites Theorem 4.1 of M. W. Hirsch, *Immersions of manifolds*, Trans. Amer. Math. Soc.
93 (1959). Here nothing is cited. The statement follows from the local `h`-principle for open and
ample relations, proved in Lean by P. Massot, F. van Doorn and O. Nash in the project
`sphere-eversion`. The files used are copied in `DetCofPos/External/SphereEversion/`.
-/

open Set Function Filter Topology
open scoped ContDiff SphereEversion

namespace DetCofPos

/-- The relation of immersions of the plane in `ℝ³`. -/
def immRel : RelLoc (Sp 2) (Tgt 3) := {w | Injective w.2.2}

theorem isOpen_immRel : IsOpen immRel :=
  ContinuousLinearMap.isOpen_injective.preimage continuous_snd.snd

theorem isAmple_immRel : immRel.IsAmple := by
  rw [RelLoc.isAmple_iff]
  rintro ⟨x, y, φ⟩ p (hφ : Injective φ)
  have h1 : immRel.slice p (x, y, φ)
      = (((p.π.ker).map (φ : Sp 2 →ₛₗ[.id ℝ] Tgt 3) : Submodule ℝ (Tgt 3)) : Set (Tgt 3))ᶜ := by
    ext w
    exact p.injective_update_iff hφ
  rw [h1]
  apply AmpleSet.of_one_lt_codim
  rw [← Module.finrank_eq_rank]
  have h2 := Submodule.finrank_quotient_add_finrank ((p.π.ker).map (φ : Sp 2 →ₛₗ[.id ℝ] Tgt 3))
  have h3 := Submodule.finrank_map_le (φ : Sp 2 →ₛₗ[.id ℝ] Tgt 3) p.π.ker
  have h4 : Module.finrank ℝ p.π.ker < 2 := by
    have h5 := Submodule.finrank_lt (s := p.π.ker) p.ker_pi_ne_top
    simpa using h5
  have h6 : Module.finrank ℝ (Tgt 3) = 3 := by simp
  have h7 : 1 < Module.finrank ℝ (Tgt 3 ⧸ (p.π.ker).map (φ : Sp 2 →ₛₗ[.id ℝ] Tgt 3)) := by omega
  exact_mod_cast h7

/-- **Extension of immersions.** See the header of the file. -/
theorem immersion_extend {f : Sp 2 → Tgt 3} {φ : Sp 2 → Mat 3 2} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (hinj : ∀ y, Injective (φ y)) {C K₀ K₁ : Set (Sp 2)} (hC : IsClosed C)
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (h01 : K₀ ⊆ interior K₁)
    (hol : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, fderiv ℝ f z = φ z) :
    ∃ (f' : Sp 2 → Tgt 3) (Φ : ℝ → Sp 2 → Mat 3 2),
      ContDiff ℝ ∞ f' ∧ ContDiff ℝ ∞ (uncurry Φ) ∧ (∀ t y, Injective (Φ t y)) ∧
      (∀ t ≤ 0, Φ t = φ) ∧ (∀ t, 1 ≤ t → Φ t = Φ 1) ∧
      (∀ y ∈ C, ∀ᶠ z in 𝓝 y, f' z = f z ∧ ∀ t, Φ t z = φ z) ∧
      (∀ y ∉ K₁, f' y = f y ∧ ∀ t, Φ t y = φ y) ∧
      ∀ y ∈ K₀, ∀ᶠ z in 𝓝 y, fderiv ℝ f' z = Φ 1 z := by
  let L : Landscape (Sp 2) := ⟨C, K₀, K₁, hC, hK₀, hK₁, h01⟩
  let 𝓕 : RelLoc.FormalSol immRel := ⟨⟨f, hf, φ, hφ⟩, hinj⟩
  obtain ⟨H, h1, h2, h3, h4, -, h6⟩ := 𝓕.improve_htpy' isOpen_immRel isAmple_immRel L one_pos
    (eventually_nhdsSet_iff_forall.2 hol)
  have e1 : ∀ {t z}, H t z = 𝓕 z → (H t).f z = f z ∧ (H t).φ z = φ z := fun h =>
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨(H 1).f, fun t => (H t).φ, (H 1).f_diff, H.φ_diff, fun t y => H.is_sol t y,
    fun t ht => ?_, fun t ht => ?_, fun y hy => ?_, fun y hy => ⟨(e1 (h4 y hy 1)).1, fun t =>
      (e1 (h4 y hy t)).2⟩, fun y hy => eventually_nhdsSet_iff_forall.1 h6 y hy⟩
  · have h7 := h1.self_of_nhdsSet t ht
    change (H t).φ = φ
    rw [h7]
  · have h7 := h2.self_of_nhdsSet t ht
    change (H t).φ = (H 1).φ
    rw [h7]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 h3 y hy] with z hz
    exact ⟨(e1 (hz 1)).1, fun t => (e1 (hz t)).2⟩

end DetCofPos
