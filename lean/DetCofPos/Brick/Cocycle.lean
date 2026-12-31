import DetCofPos.Brick.Solid
import DetCofPos.Sel.SphereCocycle

/-!
# If the boundary is a sphere, then the cocycles on `A` are trivial

Let `c` be a cocycle on `A`. On the boundary, covered by the bricks of `A`, there are locally
constant functions `σ x` with `σ x + σ y = c x y`, because the boundary is a sphere:
`solvable_sphere`. The values of `σ x` on the faces of the brick of `x` extend `c` to a
cocycle on the whole lattice, which is trivial by `lattice_trivial`.
-/

open Set Topology

namespace DetCofPos.Brick

variable {A : Finset Lat}

theorem coc_aux1 : ∀ a b c : ZMod 2, a + b = c → c + b = a := by decide
theorem coc_aux2 : ∀ a b c : ZMod 2, a + b = c → b + c = a := by decide
theorem coc_aux3 : ∀ a b c : ZMod 2, a + b = c → a + c = b := by decide
theorem coc_aux4 : ∀ a : ZMod 2, a + a = 0 := by decide

/-- Local functions on the boundary give a potential. -/
theorem isCob_of_local {c : Lat → Lat → ZMod 2} (hc : IsCoc (A : Set Lat) c)
    {σ : Lat → Sp 3 → ZMod 2} (h1 : ∀ x ∈ A, ContinuousOn (σ x) (brk x ∩ bdy A))
    (h2 : ∀ x ∈ A, ∀ y ∈ A, ∀ p ∈ bdy A, p ∈ brk x → p ∈ brk y → σ x p + σ y p = c x y) :
    IsCob (A : Set Lat) c := by
  classical
  -- the value on a face
  let e : Lat → Lat → ZMod 2 := fun x y => σ x (qpt {x, y})
  have he : ∀ x ∈ A, ∀ y ∉ A, ∀ s, Mixed A s → x ∈ s → y ∈ s → σ x (qpt s) = e x y := by
    intro x hx y hy s hs hxs hys
    have hm := mixed_pair (hs.1 x hxs y hys) hx hy
    have hsub : segment ℝ (qpt s) (qpt {x, y}) ⊆ brk x ∩ bdy A := by
      have key : ∀ z ∈ ({x, y} : Finset Lat), segment ℝ (qpt s) (qpt {x, y}) ⊆ brk z := by
        intro z hz
        refine (convex_brk z).segment_subset (qpt_mem hs.1 ?_) (qpt_mem hm.1 hz)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      exact fun p hp => ⟨key x (by simp) hp, mem_bdy.2 ⟨idx_clq p,
        ⟨x, mem_idx.2 (key x (by simp) hp), hx⟩, y, mem_idx.2 (key y (by simp) hp), hy⟩⟩
    exact (convex_segment (𝕜 := ℝ) (qpt s) (qpt {x, y})).isPreconnected.constant
      ((h1 x hx).mono hsub) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  -- the extension
  let d : Lat → Lat → ZMod 2 := fun x y =>
    if x ∈ A then if y ∈ A then c x y else e x y else if y ∈ A then e y x else 0
  have hd : IsCoc univ d := by
    intro x _ y _ z _ hxy hyz hxz
    have hcl : Clq {x, y, z} := fun a ha b hb => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact Adj.refl' _ | assumption | exact Adj.symm ‹_›
    have hx' : x ∈ ({x, y, z} : Finset Lat) := by simp
    have hy' : y ∈ ({x, y, z} : Finset Lat) := by simp
    have hz' : z ∈ ({x, y, z} : Finset Lat) := by simp
    have mx : ∀ a ∈ ({x, y, z} : Finset Lat), ∀ b ∈ ({x, y, z} : Finset Lat), a ∈ A → b ∉ A →
        Mixed A {x, y, z} := fun a ha b hb h h' => ⟨hcl, ⟨a, ha, h⟩, b, hb, h'⟩
    have two : ∀ a ∈ ({x, y, z} : Finset Lat), ∀ b ∈ ({x, y, z} : Finset Lat),
        ∀ o ∈ ({x, y, z} : Finset Lat), a ∈ A → b ∈ A → o ∉ A → e a o + e b o = c a b := by
      intro a ha b hb o ho haA hbA hoA
      have hm := mx a ha o ho haA hoA
      rw [← he a haA o hoA _ hm ha ho, ← he b hbA o hoA _ hm hb ho]
      exact h2 a haA b hbA _ (qpt_mem_bdy hm) (qpt_mem hcl ha) (qpt_mem hcl hb)
    have one : ∀ a ∈ ({x, y, z} : Finset Lat), ∀ o ∈ ({x, y, z} : Finset Lat),
        ∀ o' ∈ ({x, y, z} : Finset Lat), a ∈ A → o ∉ A → o' ∉ A → e a o = e a o' := by
      intro a ha o ho o' ho' haA hoA hoA'
      have hm := mx a ha o ho haA hoA
      rw [← he a haA o hoA _ hm ha ho, ← he a haA o' hoA' _ hm ha ho']
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A <;>
      simp only [d, hx, hy, hz, if_true, if_false]
    · exact hc x hx y hy z hz hxy hyz hxz
    · exact coc_aux1 _ _ _ (two x hx' y hy' z hz' hx hy hz)
    · exact two x hx' z hz' y hy' hx hz hy
    · rw [add_zero]; exact one x hx' y hy' z hz' hx hy hz
    · exact coc_aux3 _ _ _ (two y hy' z hz' x hx' hy hz hx)
    · rw [one y hy' x hx' z hz' hy hx hz]; exact coc_aux4 _
    · rw [zero_add]; exact one z hz' y hy' x hx' hz hy hx
    · exact add_zero 0
  obtain ⟨s, hs⟩ := lattice_trivial hd
  refine ⟨s, fun x hx y hy h => ?_⟩
  have := hs x (mem_univ _) y (mem_univ _) h
  simpa only [d, Finset.mem_coe.1 hx, Finset.mem_coe.1 hy, if_true] using this

/-- **If the boundary is a sphere, then the cocycles on `A` are trivial.** -/
theorem coc_of_sphere {f : Sp 3 → Sp 3} (hf : ContinuousOn f (sph 1)) (hi : InjOn f (sph 1))
    (him : f '' sph 1 = bdy A) : ∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c := by
  classical
  intro c hc
  rcases (bdy A).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · refine isCob_of_local (σ := fun _ _ => 0) hc (fun _ _ => continuousOn_const) ?_
    intro x _ y _ p hp; rw [h0] at hp; exact absurd hp (notMem_empty p)
  -- the boundary as a space
  let F : Sp 3 → bdy A := fun x => if h : f x ∈ bdy A then ⟨f x, h⟩ else ⟨p₀, hp₀⟩
  have hF : ∀ x ∈ sph 1, (F x : Sp 3) = f x := fun x hx => by
    have : f x ∈ bdy A := him ▸ mem_image_of_mem f hx
    simp only [F, dif_pos this]
  have hFc : ContinuousOn F (sph 1) := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hf.congr fun x hx => hF x hx)
  have hFi : InjOn F (sph 1) := fun x hx y hy h => hi hx hy (by rw [← hF x hx, ← hF y hy, h])
  have hFu : F '' sph 1 = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨x, hx, e⟩ := him.symm.subset p.2
    exact ⟨x, hx, Subtype.ext ((hF x hx).trans e)⟩
  let B : A → Set (bdy A) := fun x => {p | (p : Sp 3) ∈ brk x.1}
  have hB : Detects B := detects_of_isClosed
    (fun x => (isClosed_brk x.1).preimage continuous_subtype_val) fun p => by
      obtain ⟨-, ⟨x, hx, hxA⟩, -⟩ := mem_bdy.1 p.2
      exact ⟨⟨x, hxA⟩, mem_idx.1 hx⟩
  have sol := solvable_sphere (g := fun x y _ => c x.1 y.1) hB one_pos hFc hFi (by
    intro p _
    obtain ⟨-, ⟨x₀, hx₀, hxA₀⟩, -⟩ := mem_bdy.1 p.2
    refine ⟨{q | idx (q : Sp 3) ⊆ idx (p : Sp 3)},
      (continuous_subtype_val.tendsto p).eventually (idx_near (p : Sp 3)),
      fun x _ => c x.1 x₀, fun _ => continuousOn_const, fun x y q hq hx hy => ?_⟩
    have hx' : x.1 ∈ idx (p : Sp 3) := hq.1 (mem_idx.2 hx)
    have hy' : y.1 ∈ idx (p : Sp 3) := hq.1 (mem_idx.2 hy)
    have cl := idx_clq (p : Sp 3)
    exact coc_aux1 _ _ _ (hc x.1 x.2 y.1 y.2 x₀ hxA₀ (cl _ hx' _ hy') (cl _ hy' _ hx₀)
      (cl _ hx' _ hx₀)))
  rw [hFu] at sol
  obtain ⟨σ, s1, s2⟩ := sol
  refine isCob_of_local (σ := fun x p => if h : x ∈ A ∧ p ∈ bdy A then σ ⟨x, h.1⟩ ⟨p, h.2⟩ else 0)
    hc (fun x hx => ?_) fun x hx y hy p hp hpx hpy => ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have h1 := continuousOn_iff_continuous_domRestrict.1 (s1 ⟨x, hx⟩)
    let j : ↥(brk x ∩ bdy A) → ↥(B ⟨x, hx⟩ ∩ univ) := fun p => ⟨⟨p.1, p.2.2⟩, p.2.1, mem_univ _⟩
    have hj : Continuous j := by fun_prop
    refine (h1.comp hj).congr fun p => ?_
    simp only [domRestrict_apply, Function.comp, j,
      dif_pos (show x ∈ A ∧ p.1 ∈ bdy A from ⟨hx, p.2.2⟩)]
  · rw [dif_pos ⟨hx, hp⟩, dif_pos ⟨hy, hp⟩]
    exact s2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨p, hp⟩ (mem_univ _) hpx hpy

end DetCofPos.Brick
