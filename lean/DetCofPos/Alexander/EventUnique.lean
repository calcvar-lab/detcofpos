import DetCofPos.Alexander.Staged
import DetCofPos.Alexander.PlaneCurve

/-!
# The height of an event

The definition of a staged sphere allows any description of a stage as an event. The heights of the
events must be known before a triangulation is chosen, because the triangulation contains the
horizontal plane of each event.

* `IsEventAt.height_eq`: two descriptions of the same part of the surface as an event have the same
  height.
* `IsMove.not_event`: a displacement is not an event, if the curve has an empty interior.
* `interior_curve_eq_empty`, `IsSides.interior_eq_empty`: the curves of a sphere have an empty
  interior.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {Γ Γ' : Set (Sp 2)} {S : Set (Sp 3)} {α β s s' : ℝ} {Q Q' : Set (Sp 2)}

theorem IsPlate.interior_nonempty (h : IsPlate Q) : (interior Q).Nonempty := by
  obtain ⟨x, hx⟩ := h.nonempty
  have hc := h.regular hx
  by_contra k
  rw [not_nonempty_iff_eq_empty] at k
  rw [k, closure_empty] at hc
  exact hc

/-- **The height of an event is unique.** -/
theorem IsEventAt.height_eq (h : IsEventAt Γ Γ' S α β s Q) (h' : IsEventAt Γ Γ' S α β s' Q') :
    s = s' := by
  obtain ⟨-, pl, eq, dj, -⟩ := h
  obtain ⟨-, -, eq', -, -⟩ := h'
  obtain ⟨p, hp⟩ := pl.interior_nonempty
  have hx : lifted s p ∈ {x ∈ S | α ≤ x 2 ∧ x 2 ≤ β} := by
    rw [eq]
    exact Or.inl (Or.inr ⟨by rw [hor_lifted]; exact interior_subset hp, lifted_two p⟩)
  rw [eq'] at hx
  have np : p ∉ Γ ∪ Γ' := fun k => Set.disjoint_left.1 dj hp k
  rcases hx with (hx | hx) | hx
  · have := hx.1
    rw [hor_lifted] at this
    exact absurd (Or.inl this) np
  · exact hx.2
  · have := hx.1
    rw [hor_lifted] at this
    exact absurd (Or.inr this) np

/-- **A displacement is not an event**, if the curve has an empty interior. -/
theorem IsMove.not_event {N : ℝ} {C : Set (Sp 2)} (m : IsMove N C Γ S α β) (hΓC : Γ ⊆ C)
    (hC : C ⊆ closure (interior C)) (hΓ : interior Γ = ∅) (e : IsEventAt Γ Γ' S α β s Q) :
    False := by
  obtain ⟨G, g1, g2, -, g4⟩ := m
  obtain ⟨hs, pl, eq, -, -⟩ := e
  obtain ⟨p₀, hp₀⟩ := pl.interior_nonempty
  -- the plate is in the image of the level `s` of the wall
  have plate : ∀ p ∈ Q, ∃ γ ∈ Γ, G (lifted s γ) = lifted s p := by
    intro p hp
    have hx : lifted s p ∈ {x ∈ S | α ≤ x 2 ∧ x 2 ≤ β} := by
      rw [eq]
      exact Or.inl (Or.inr ⟨by rwa [hor_lifted], lifted_two p⟩)
    rw [g4] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hyC : y ∈ wall C α β := ⟨hΓC hy.1, hy.2⟩
    have y2 : y 2 = s := by rw [← g2 y hyC, hyx, lifted_two]
    exact ⟨hor y, hy.1, by rw [lifted_hor y2, hyx]⟩
  have memC : ∀ γ ∈ C, lifted s γ ∈ wall C α β := fun γ hγ =>
    ⟨by rwa [hor_lifted], hs.1.le, hs.2.le⟩
  have cψ : ContinuousOn (fun γ : Sp 2 => hor (G (lifted s γ))) C :=
    hor.continuous.comp_continuousOn (g1.contOn.comp continuous_lifted.continuousOn memC)
  obtain ⟨V, oV, eV⟩ := (_root_.continuousOn_iff'.1 cψ) (interior Q) isOpen_interior
  obtain ⟨γ₀, hγ₀, e₀⟩ := plate p₀ (interior_subset hp₀)
  have hγ₀C := hΓC hγ₀
  have hV : γ₀ ∈ V := by
    have : γ₀ ∈ (fun γ : Sp 2 => hor (G (lifted s γ))) ⁻¹' interior Q ∩ C :=
      ⟨by change hor (G (lifted s γ₀)) ∈ interior Q; rw [e₀, hor_lifted]; exact hp₀, hγ₀C⟩
    rw [eV] at this
    exact this.1
  obtain ⟨c, hcV, hcC⟩ := mem_closure_iff.1 (hC hγ₀C) V oV hV
  have sub : V ∩ interior C ⊆ Γ := by
    rintro γ ⟨hγV, hγC⟩
    have hγC' := interior_subset hγC
    have mem : γ ∈ (fun γ : Sp 2 => hor (G (lifted s γ))) ⁻¹' interior Q ∩ C := by
      rw [eV]; exact ⟨hγV, hγC'⟩
    have hq : hor (G (lifted s γ)) ∈ interior Q := mem.1
    obtain ⟨γ', hγ', e'⟩ := plate _ (interior_subset hq)
    have h2 : G (lifted s γ) 2 = s := by rw [g2 _ (memC γ hγC'), lifted_two]
    have e2 : G (lifted s γ') = G (lifted s γ) := by rw [e', lifted_hor h2]
    have e3 := lifted_inj (g1.inj (memC γ' (hΓC hγ')) (memC γ hγC') e2)
    exact e3 ▸ hγ'
  have : c ∈ interior Γ := interior_maximal sub (oV.inter isOpen_interior) ⟨hcV, hcC⟩
  rw [hΓ] at this
  exact this

/-- The curve of a vertical part of a set with an empty interior has an empty interior. -/
theorem interior_curve_eq_empty {X : Set (Sp 3)} {a b : ℝ} (hX : interior X = ∅) (hab : a < b)
    (h : ∀ x : Sp 3, a < x 2 → x 2 < b → (x ∈ X ↔ hor x ∈ Γ)) : interior Γ = ∅ := by
  by_contra k
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 k
  have o : IsOpen {x : Sp 3 | hor x ∈ interior Γ ∧ a < x 2 ∧ x 2 < b} :=
    (isOpen_interior.preimage hor.continuous).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt (continuous_apply 2) continuous_const))
  have sub : {x : Sp 3 | hor x ∈ interior Γ ∧ a < x 2 ∧ x 2 < b} ⊆ X := fun x hx =>
    (h x hx.2.1 hx.2.2).2 (interior_subset hx.1)
  have mem : lifted ((a + b) / 2) p ∈ interior X :=
    interior_maximal sub o ⟨by rwa [hor_lifted], by rw [lifted_two]; linarith,
      by rw [lifted_two]; linarith⟩
  rw [hX] at mem
  exact mem

/-- A sphere has an empty interior. -/
theorem IsSides.interior_eq_empty {V : Set (Sp 3)} (h : IsSides S V) : interior S = ∅ := by
  by_contra k
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 k
  obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 (h.near_out (interior_subset hx)) _ isOpen_interior hx
  exact hyV (h.sub (interior_subset hy))

end DetCofPos.Alexander
