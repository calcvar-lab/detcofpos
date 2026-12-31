import DetCofPos.Sel.SurfCx
import DetCofPos.Sel.SurfSide

/-!
# Chains of cliques in a cube

`IsFlag n c`: `c` is a chain of cliques of the cube `[-n, n]³`. The barycentres of its members are
the vertices of a simplex of the subdivided Kuhn triangulation.
-/

open Set Metric Geometry

namespace DetCofPos

/-- A chain of cliques in the cube `[-n, n]³`. -/
def IsFlag (n : ℕ) (c : Finset (Finset Lat)) : Prop :=
  Alexander.IsChainF c ∧ ∀ s ∈ c, s.Nonempty ∧ Clq s ∧ ∀ x ∈ s, Alexander.InBox n x

variable {n : ℕ}

theorem IsFlag.mono {c d : Finset (Finset Lat)} (h : IsFlag n c) (hd : d ⊆ c) : IsFlag n d :=
  ⟨h.1.mono hd, fun s hs => h.2 s (hd hs)⟩

theorem IsFlag.succ {c : Finset (Finset Lat)} (h : IsFlag n c) : IsFlag (n + 1) c :=
  ⟨h.1, fun s hs => ⟨(h.2 s hs).1, (h.2 s hs).2.1, fun x hx i => by
    have := (h.2 s hs).2.2 x hx i; push_cast; omega⟩⟩

theorem IsFlag.cpt_mem {c : Finset (Finset Lat)} (h : IsFlag n c) {s : Finset Lat} (hs : s ∈ c) :
    cpt s ∈ (Alexander.boxCx n).faces :=
  Alexander.mem_boxCx.2 ⟨s, (h.2 s hs).1, (h.2 s hs).2.1, (h.2 s hs).2.2, rfl⟩

theorem IsFlag.bpt_eq {c d : Finset (Finset Lat)} (hc : IsFlag n c) (hd : IsFlag n d)
    {s t : Finset Lat} (hs : s ∈ c) (ht : t ∈ d) (h : bpt s = bpt t) : s = t :=
  cpt_inj (Alexander.bar_inj (hc.cpt_mem hs) (hd.cpt_mem ht) h)

theorem IsFlag.subset_of_image [DecidableEq (Sp 3)] {c d : Finset (Finset Lat)} (hc : IsFlag n c)
    (hd : IsFlag n d) (h : c.image bpt ⊆ d.image bpt) : c ⊆ d := fun s hs => by
  obtain ⟨t, ht, e⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem _ hs))
  rwa [hc.bpt_eq hd hs ht e.symm]

theorem IsFlag.card_image [DecidableEq (Sp 3)] {c : Finset (Finset Lat)} (hc : IsFlag n c) :
    (c.image bpt).card = c.card :=
  Finset.card_image_of_injOn fun _ hs _ ht h => hc.bpt_eq hc hs ht h

theorem IsFlag.hull [DecidableEq (Sp 3)] {c : Finset (Finset Lat)} (hc : IsFlag n c)
    (hne : c.Nonempty) :
    convexHull ℝ ((c.image bpt : Finset (Sp 3)) : Set (Sp 3)) ⊆ closedBall 0 n := by
  refine fun x hx => ?_
  have h1 : c.image bpt ∈ (cubeCx n).faces := by
    convert chain_mem hne (fun s hs => hc.cpt_mem hs) hc.1
  have h2 : x ∈ (cubeCx n).space := Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, h1, hx⟩
  rw [cubeCx, Alexander.sdCx_space] at h2
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 h2
  obtain ⟨d, -, -, d3, rfl⟩ := Alexander.mem_boxCx.1 hs
  refine convexHull_min (fun y hy => ?_) (convex_closedBall _ _) hxs
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
  have := d3 z hz i
  change |((z i : ℤ) : ℝ)| ≤ n
  exact_mod_cast this

theorem cubeCx_space_eq (hn : 0 < n) : (cubeCx n).space = closedBall 0 n := by
  rw [cubeCx, Alexander.sdCx_space]
  ext x
  rw [boxCx_space' hn, mem_closedBall_zero_iff]

end DetCofPos
