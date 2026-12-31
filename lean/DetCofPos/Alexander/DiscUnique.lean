import DetCofPos.Alexander.Event

/-!
# The discs bounded by a family of curves are unique

A polygonal disc of the plane is determined by its frontier, and a finite family of discs with
disjoint frontiers is determined by the union of the frontiers. The discs of a level of a staged
sphere, found at two different heights, are therefore the same.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- A polygonal disc is determined by its frontier. -/
theorem IsPlaneDisc.eq_of_frontier {P Q : Set (Sp 2)} (hP : IsPlaneDisc P) (hQ : IsPlaneDisc Q)
    (h : frontier P = frontier Q) : P = Q :=
  Subset.antisymm (hQ.sub_of_frontier hP.isCompact (h ▸ hQ.frontier_sub))
    (hP.sub_of_frontier hQ.isCompact (h ▸ hP.frontier_sub))

theorem discs_subset {F F' : Finset (Set (Sp 2))} (hF : ∀ P ∈ F, IsPlaneDisc P)
    (hF' : ∀ P ∈ F', IsPlaneDisc P)
    (dF : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (frontier P) (frontier Q))
    (dF' : ∀ P ∈ F', ∀ Q ∈ F', P ≠ Q → Disjoint (frontier P) (frontier Q))
    (e : {p | ∃ P ∈ F, p ∈ frontier P} = {p | ∃ P ∈ F', p ∈ frontier P}) : F ⊆ F' := by
  intro P hP
  have fw : ∀ y, ∀ R ∈ F, y ∈ frontier R → ∃ R' ∈ F', y ∈ frontier R' := fun y R hR hy => by
    have : y ∈ {p | ∃ P ∈ F', p ∈ frontier P} := by rw [← e]; exact ⟨R, hR, hy⟩
    exact this
  have bw : ∀ y, ∀ R ∈ F', y ∈ frontier R → ∃ R' ∈ F, y ∈ frontier R' := fun y R hR hy => by
    have : y ∈ {p | ∃ P ∈ F, p ∈ frontier P} := by rw [e]; exact ⟨R, hR, hy⟩
    exact this
  obtain ⟨x, hx⟩ := (hF P hP).frontier_nonempty
  obtain ⟨P', hP', hxP'⟩ := fw x P hP hx
  have h1 : frontier P ⊆ frontier P' := conn_in_one (F := F') (f := frontier)
    (fun _ _ => isClosed_frontier) dF' (hF P hP).curve (fun y hy => fw y P hP hy) hx hP' hxP'
  have h2 : frontier P' ⊆ frontier P := conn_in_one (F := F) (f := frontier)
    (fun _ _ => isClosed_frontier) dF (hF' P' hP').curve (fun y hy => bw y P' hP' hy) hxP' hP
    hx
  rw [(hF P hP).eq_of_frontier (hF' P' hP') (Subset.antisymm h1 h2)]
  exact hP'

/-- **The discs bounded by a family of curves are unique.** -/
theorem discs_unique {F F' : Finset (Set (Sp 2))} (hF : ∀ P ∈ F, IsPlaneDisc P)
    (hF' : ∀ P ∈ F', IsPlaneDisc P)
    (dF : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (frontier P) (frontier Q))
    (dF' : ∀ P ∈ F', ∀ Q ∈ F', P ≠ Q → Disjoint (frontier P) (frontier Q))
    (e : {p | ∃ P ∈ F, p ∈ frontier P} = {p | ∃ P ∈ F', p ∈ frontier P}) : F = F' :=
  Finset.Subset.antisymm (discs_subset hF hF' dF dF' e) (discs_subset hF' hF dF' dF e.symm)

end DetCofPos.Alexander
