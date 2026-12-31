import DetCofPos.Alexander.ConeFill
import DetCofPos.Alexander.Event
import DetCofPos.Alexander.Window

/-!
# The vertices are removed

Step 4 of Section 4 of [Alex]. Let `S` be a sphere, and let `b` be a box whose part of `S` is a cone
`C`, with vertex `v` and with boundary curve `B` on the boundary of `b`.

* `IsVtxBox`: these assumptions.
* `vertex_cut`: if `D` is a disc of the boundary of `b` with boundary `B`, then `C` can be replaced
  by `D`. The ball between them is the cone over `D`.
* `exists_trace_disc`: the ball bounded by `S` meets the boundary of `b` in a disc with boundary
  `B`.
* `remove_vertices`: all the vertices are removed. The factors are multiplied, so the logarithm of
  the bound is linear in the number of vertices.
* `IsWinMap.trace_cone`: the windows of Step 3 give cones of this form.

The two cases of the note, `k = 0` and `k ≥ 1`, are treated together. The triangulation, in which
the surfaces are subcomplexes, is an assumption. The disc `C` is also given.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T S S' C D D' B Q : SimplicialComplex ℝ (Sp 3)} {N R₀ : ℝ} {v o ρ : Sp 3}

/-- The boundary of the box with centre `o` and half-sides `ρ`. -/
def boxBd (o ρ : Sp 3) : Set (Sp 3) := {x | ∃ k ε, x ∈ side o ρ k ε}

/-- The part of the sphere `S` in a box is a cone with vertex `v`. This cone is a disc `C` of the
triangulation, whose boundary curve `B` is on the boundary of the box. -/
structure IsVtxBox (T S C B : SimplicialComplex ℝ (Sp 3)) (N : ℝ) (v o ρ : Sp 3) : Prop where
  margin : ∀ k, |v k - o k| + Real.exp (-N) ≤ ρ k
  size : ∀ k, ρ k ≤ Real.exp N
  int : box o ρ Finset.univ ⊆ interior T.space
  disc : IsDiscCx T C B
  trace : C.space = S.space ∩ box o ρ Finset.univ
  cone : C.space = coneOver v B.space
  bd : B.space ⊆ boxBd o ρ

namespace IsVtxBox

variable (h : IsVtxBox T S C B N v o ρ)
include h

theorem shell : shellOf (box o ρ Finset.univ) (offFam o ρ v) = boxBd o ρ := by
  have F := face_off (Real.exp_pos _) h.margin
  ext x
  constructor
  · rintro ⟨hx, i, hi⟩; exact ⟨i.1, i.2, (F i).subset ⟨hx, hi⟩⟩
  · rintro ⟨k, ε, hx⟩; exact face_sub_shell (k, ε) ((F (k, ε)).symm.subset hx)

theorem body : ConeBody (box o ρ Finset.univ) v (offFam o ρ v) (Real.exp N) (2 * Real.exp N) :=
  coneBody_off (Real.exp_pos _) h.margin (by rw [Real.exp_neg, one_div, inv_inv])
    fun k => by linarith [h.size k]

theorem bd_sub : boxBd o ρ ⊆ box o ρ Finset.univ := h.shell ▸ fun _ hx => hx.1

/-- The cone meets the boundary of the box in the curve `B`. -/
theorem cone_bd {x : Sp 3} (hx : x ∈ C.space) (hb : x ∈ boxBd o ρ) : x ∈ B.space := by
  rw [← h.shell] at hb
  exact h.body.coneOver_shell (h.shell ▸ h.bd) (h.cone ▸ hx) hb

theorem surf_bd {x : Sp 3} (hx : x ∈ S.space) (hb : x ∈ boxBd o ρ) : x ∈ B.space :=
  h.cone_bd (h.trace.symm ▸ ⟨hx, h.bd_sub hb⟩) hb

theorem sub_sphere (σ : IsSphCx T S) : C.faces ⊆ S.faces := fun _ hs =>
  mem_of_bar σ.sub (h.disc.sub hs) (h.trace.subset (bar_mem_space hs)).1

end IsVtxBox

/-- The bound for the removal of one vertex. -/
noncomputable def vtxConst (N : ℝ) : ℝ := thetaConst N * Real.exp (200 * N ^ 2)

theorem vtxConst_eq (N : ℝ) : vtxConst N = Real.exp (40000200 * N ^ 2) := by
  unfold vtxConst thetaConst; rw [← Real.exp_add]; ring_nf

/-- **The ball between the cone and a disc of the boundary of the box.** -/
theorem cone_ball (g : Good T N R₀) (h : IsVtxBox T S C B N v o ρ) (d : IsDiscCx T D B)
    (hD : D.space ⊆ boxBd o ρ) :
    Filled (Dbl ℝ) (bdConst N) (Real.exp (200 * N ^ 2)) (inside (C.space ∪ D.space))
      (C.space ∪ D.space) := by
  have hN1 := g.one_le
  obtain ⟨δ, h1, h2⟩ := d.exists_chart g.fin g.one_le g.card g.one_le' g.le_exp g.ctrl
  obtain ⟨δ', h3, h4⟩ := h.disc.exists_chart_ext g.fin g.one_le g.card g.one_le' g.le_exp g.ctrl h2
  have hCD : ∀ s ∈ C.faces, s ∈ D.faces → s ∈ B.faces := fun s hs hs' =>
    mem_of_bar (h.disc.bdSub.trans h.disc.sub) (h.disc.sub hs)
      (h.cone_bd (bar_mem_space hs) (hD (bar_mem_space hs')))
  have hint : C.space ∩ D.space = B.space := space_inter h.disc.sub d.sub fun s =>
    ⟨fun k => ⟨h.disc.bdSub k, d.bdSub k⟩, fun k => hCD s k.1 k.2⟩
  obtain ⟨θ, hθ, -⟩ := exists_sphereChart isPolyNorm_dbl h3 h1 hint h4
  have hDs : D.space ⊆ shellOf (box o ρ Finset.univ) (offFam o ρ v) := h.shell ▸ hD
  -- the region
  have σ : IsSphCx T (joinCx T C D) := ⟨fun _ k => k.1, C, D, B, h.disc, d, hCD, fun _ =>
    mem_joinCx h.disc.sub d.sub⟩
  have e : (joinCx T C D).space = C.space ∪ D.space :=
    space_of_iff fun _ => mem_joinCx h.disc.sub d.sub
  obtain ⟨V, -, hV, sides⟩ := σ.exists_region g.fin g.compl (by
    rw [e]
    exact (union_subset (h.trace ▸ inter_subset_right) (hD.trans h.bd_sub)).trans h.int)
  rw [e] at hV sides
  have hVc : V.space = coneOver v D.space := by
    rw [h.cone] at sides
    exact cone_inside h.body h1 hDs sides
  rw [← hV, hVc]
  -- the chart
  set P := Real.exp (38 * N ^ 2) with hP
  have hP1 : 1 ≤ P := Real.one_le_exp (by positivity)
  have e3 : (8 : ℝ) ≤ Real.exp 3 := exp_three
  have e4 : (24 : ℝ) ≤ Real.exp 5 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [show (5 : ℝ) = 3 + 2 by norm_num, Real.exp_add]; nlinarith
  set X := Real.exp (2 * N) with hX
  have hX1 : 1 ≤ X := Real.one_le_exp (by linarith)
  have eX : Real.exp N * (2 * Real.exp N) = 2 * X := by
    rw [hX, two_mul N, Real.exp_add]; ring
  have hNN : N ≤ N ^ 2 := by nlinarith
  have F := cone_filled h.body (Real.one_le_exp (by linarith)) (by
      linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ N)]) h1 hDs
    (K := Real.exp (45 * N ^ 2)) (by
      rw [eX]
      calc P * 4 * (1 + 2 * X) + 2 * X ≤ 24 * (P * X) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hP1) (sub_nonneg.2 hX1)]
        _ ≤ Real.exp 5 * (P * X) := by gcongr
        _ = Real.exp (5 + (38 * N ^ 2 + 2 * N)) := by rw [Real.exp_add, Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)) (by
      have c : (Fintype.card (Fin 3 × Bool) : ℝ) = 6 := by rw [Fintype.card_prod]; norm_num
      rw [c]
      calc 6 * (P * 4) = 24 * P := by ring
        _ ≤ Real.exp 5 * P := by gcongr
        _ = Real.exp (5 + 38 * N ^ 2) := by rw [Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith))
  rw [← h.cone] at F
  refine (F.rebound hθ).mono le_rfl ?_
  calc 3 * (2 * 4 * P * (4 * Real.exp (45 * N ^ 2) * 8)) * (4 * Real.exp (45 * N ^ 2))
      = 3072 * (P * Real.exp (45 * N ^ 2) ^ 2) := by ring
    _ ≤ Real.exp 3 ^ 4 * (P * Real.exp (45 * N ^ 2) ^ 2) := by
        gcongr
        calc (3072 : ℝ) ≤ 8 ^ 4 := by norm_num
          _ ≤ _ := by gcongr
    _ = Real.exp (12 + (38 * N ^ 2 + 2 * (45 * N ^ 2))) := by
        rw [hP, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-- **A vertex is removed.** The cone `C` is replaced by a disc `D` of the boundary of the box. -/
theorem vertex_cut (g : Good T N R₀) (σ : IsSphCx T S) (hS : S.space ⊆ interior T.space)
    (h : IsVtxBox T S C B N v o ρ) (d : IsDiscCx T D B) (hD : D.space ⊆ boxBd o ρ) :
    ∃ S', IsSphCx T S' ∧ S'.space = (S.space \ box o ρ Finset.univ) ∪ D.space ∧
      S'.space ⊆ interior T.space ∧
      ∀ L : ℝ, Filled (Dbl ℝ) (bdConst N) L (inside S'.space) S'.space →
        Filled (Dbl ℝ) (bdConst N) (vtxConst N * L) (inside S.space) S.space := by
  have hBT := h.disc.bdSub.trans h.disc.sub
  obtain ⟨E, dE, hEC, hSE⟩ := σ.compl_disc g.fin h.disc (h.sub_sphere σ)
  have eS : S.space = E.space ∪ C.space := space_of_iff hSE
  have hCD : ∀ s ∈ C.faces, s ∈ D.faces → s ∈ B.faces := fun s hs hs' =>
    mem_of_bar hBT (h.disc.sub hs) (h.cone_bd (bar_mem_space hs) (hD (bar_mem_space hs')))
  have hED : ∀ s ∈ E.faces, s ∈ D.faces → s ∈ B.faces := fun s hs hs' =>
    mem_of_bar hBT (dE.sub hs)
      (h.surf_bd (eS ▸ Or.inl (bar_mem_space hs)) (hD (bar_mem_space hs')))
  have θ : IsTheta T D C E B := ⟨d, h.disc, dE, hCD, hED, fun s hs hs' => hEC s hs' hs⟩
  have hj : ∀ s, s ∈ (joinCx T E D).faces ↔ s ∈ E.faces ∨ s ∈ D.faces := fun _ =>
    mem_joinCx dE.sub d.sub
  have e : (joinCx T E D).space = E.space ∪ D.space := space_of_iff hj
  have hDi : D.space ⊆ interior T.space := (hD.trans h.bd_sub).trans h.int
  have hE : E.space ⊆ interior T.space := (eS ▸ subset_union_left).trans hS
  have hEC' : E.space ∩ C.space = B.space := space_inter dE.sub h.disc.sub fun s =>
    ⟨fun k => ⟨dE.bdSub k, h.disc.bdSub k⟩, fun k => hEC s k.1 k.2⟩
  refine ⟨joinCx T E D, ⟨fun _ k => k.1, E, D, B, dE, d, hED, hj⟩, ?_, by
    rw [e]; exact union_subset hE hDi, fun L hL => ?_⟩
  · rw [e]
    ext x
    constructor
    · rintro (hx | hx)
      · by_cases hb : x ∈ box o ρ Finset.univ
        · have hxS : x ∈ S.space := eS ▸ Or.inl hx
          have hxC : x ∈ C.space := h.trace.symm ▸ ⟨hxS, hb⟩
          exact Or.inr (space_mono d.bdSub (hEC'.subset ⟨hx, hxC⟩))
        · exact Or.inl ⟨eS ▸ Or.inl hx, hb⟩
      · exact Or.inr hx
    · rintro (⟨hx, hb⟩ | hx)
      · rcases eS.subset hx with k | k
        · exact Or.inl k
        · exact absurd (h.trace.subset k).2 hb
      · exact Or.inr hx
  · rw [e] at hL
    have := theta_fill_sphere g.fin g.compl θ hDi
      ((h.trace ▸ inter_subset_right : C.space ⊆ _).trans h.int) hE g.one_le g.card g.one_le'
      g.le_exp g.ctrl (cone_ball g h d hD) hL
    rw [union_comm C.space, ← eS] at this
    unfold vtxConst
    rwa [mul_assoc]

/-- **The trace of the ball on the boundary of the box is a disc.** The curve `B` cuts the boundary
of the box into two discs. One of them is in the ball, and the other one is outside. -/
theorem exists_trace_disc (g : Good T N R₀) (σ : IsSphCx T S) (hS : S.space ⊆ interior T.space)
    (h : IsVtxBox T S C B N v o ρ) (hQ : IsSphCx T Q) (hQs : Q.space = boxBd o ρ) :
    ∃ D, IsDiscCx T D B ∧ D.space = inside S.space ∩ boxBd o ρ := by
  have hBT := h.disc.bdSub.trans h.disc.sub
  have hb := h.body
  have hsh := h.shell
  obtain ⟨D₁, D₂, θ, hQD⟩ := sphere_split g.fin hQ h.disc
    (fun s hs => mem_of_bar hQ.sub (hBT hs) (hQs ▸ h.bd (bar_mem_space hs)))
    (fun s hs hs' => mem_of_bar hBT (h.disc.sub hs)
      (h.cone_bd (bar_mem_space hs) (hQs ▸ bar_mem_space hs')))
  have eQ : D₁.space ∪ D₂.space = boxBd o ρ := (space_of_iff hQD).symm.trans hQs
  obtain ⟨V, -, hV, sides⟩ := σ.exists_region g.fin g.compl hS
  rw [← hV]
  -- the open cones over the two discs
  let O : Set (Sp 3) → Set (Sp 3) := fun A =>
    (fun c : ℝ × Sp 3 => v + c.1 • (c.2 - v)) '' (Ioc (0 : ℝ) 1 ×ˢ (A \ B.space))
  have conn : ∀ {A}, IsDiscCx T A B → IsPreconnected (O A.space) := fun d => by
    obtain ⟨δ, h1, -⟩ := d.exists_chart g.fin g.one_le g.card g.one_le' g.le_exp g.ctrl
    exact ((convex_Ioc (0 : ℝ) 1).isPreconnected.prod h1.isPreconnected).image _ (by fun_prop)
  have ray : ∀ {t : ℝ} {y : Sp 3}, 0 < t → t ≤ 1 → y ∈ boxBd o ρ → y ∉ B.space →
      v + t • (y - v) ∉ S.space := by
    intro t y t0 t1 hy hyB k
    have k' : v + t • (y - v) ∈ C.space :=
      h.trace.symm ▸ ⟨k, hb.ray_mem (h.bd_sub hy) t0.le t1⟩
    rw [h.cone] at k'
    exact hyB (hb.coneOver_ray (hsh ▸ h.bd) (hsh ▸ hy) t0 t1 k')
  have dis : ∀ {A : Set (Sp 3)}, A ⊆ boxBd o ρ → Disjoint (O A) S.space := fun hA =>
    disjoint_left.2 (by
      rintro _ ⟨⟨t, y⟩, ⟨ht, hy, hyB⟩, rfl⟩
      exact ray ht.1 ht.2 (hA hy) hyB)
  have end_mem : ∀ {A : Set (Sp 3)} {y : Sp 3}, y ∈ A → y ∉ B.space → y ∈ O A := fun hy hyB =>
    ⟨(1, _), ⟨⟨one_pos, le_rfl⟩, hy, hyB⟩, by simp⟩
  -- each point near `v` outside the sphere is in one of the open cones
  have hvS : v ∈ S.space := by
    obtain ⟨δ, h1, -⟩ := h.disc.exists_chart g.fin g.one_le g.card g.one_le' g.le_exp g.ctrl
    have : v ∈ C.space := h.cone ▸ vertex_mem h1.nonempty_bdry
    exact (h.trace.subset this).1
  have near : ∀ z ∈ ball v (Real.exp (-N)), z ∉ S.space → z ∈ O D₁.space ∨ z ∈ O D₂.space := by
    intro z hz hzS
    have hzb : z ∈ box o ρ Finset.univ := by
      refine ⟨fun k _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk⟩
      have h1 : |z k - v k| ≤ ‖z - v‖ := norm_le_pi_norm (z - v) k
      have h2 := mem_ball_iff_norm.1 hz
      have h3 := h.margin k
      have h4 := abs_add_le (z k - v k) (v k - o k)
      rw [sub_add_sub_cancel] at h4
      linarith
    obtain ⟨t, t0, t1, y, hy, hi, e⟩ := hb.exit z hzb fun k => hzS (k ▸ hvS)
    have hy' : y ∈ boxBd o ρ := hsh ▸ ⟨hy, hi⟩
    have hyB : y ∉ B.space := fun k => hzS (by
      have : z ∈ C.space := by
        rw [h.cone]; exact mem_coneOver.2 ⟨t, t0.le, t1, y, k, e⟩
      exact (h.trace.subset this).1)
    exact (eQ.symm.subset hy').imp (fun k => ⟨(t, y), ⟨⟨t0, t1⟩, k, hyB⟩, e.symm⟩)
      fun k => ⟨(t, y), ⟨⟨t0, t1⟩, k, hyB⟩, e.symm⟩
  obtain ⟨z, hz, hzb⟩ := mem_closure_iff.1 (sides.near_in hvS) _ isOpen_ball
    (mem_ball_self (Real.exp_pos (-N)))
  obtain ⟨z', hz', hzb'⟩ := mem_closure_iff.1 (sides.near_out hvS) _ isOpen_ball
    (mem_ball_self (Real.exp_pos (-N)))
  -- the conclusion, if the first disc is inside and the second one is outside
  have concl : ∀ {A A' : SimplicialComplex ℝ (Sp 3)}, IsDiscCx T A B →
      A.space ∪ A'.space = boxBd o ρ → O A.space ⊆ V.space → O A'.space ⊆ V.spaceᶜ →
        A.space = V.space ∩ boxBd o ρ := by
    intro A A' dA eA h1 h2
    have hBV : B.space ⊆ V.space := fun x hx =>
      sides.sub (h.trace.subset (space_mono h.disc.bdSub hx)).1
    ext x
    constructor
    · intro hx
      refine ⟨?_, eA ▸ Or.inl hx⟩
      by_cases k : x ∈ B.space
      exacts [hBV k, h1 (end_mem hx k)]
    · rintro ⟨hx, hx'⟩
      rcases eA.symm.subset hx' with k | k
      · exact k
      · by_cases k' : x ∈ B.space
        · exact space_mono dA.bdSub k'
        · exact absurd hx (h2 (end_mem k k'))
  have s₁ := dis (eQ ▸ subset_union_left : D₁.space ⊆ _)
  have s₂ := dis (eQ ▸ subset_union_right : D₂.space ⊆ _)
  have out' : z' ∉ S.space := fun k => hzb' (sides.sub k)
  rcases near z hz hzb.2 with k | k
  · have i₁ := sides.inn (conn θ.d₁) s₁ k hzb.1
    rcases near z' hz' out' with k' | k'
    · exact absurd (i₁ k') hzb'
    · exact ⟨D₁, θ.d₁, concl θ.d₁ eQ i₁ (sides.out (conn θ.d₂) s₂ k' hzb')⟩
  · have i₂ := sides.inn (conn θ.d₂) s₂ k hzb.1
    rcases near z' hz' out' with k' | k'
    · exact ⟨D₂, θ.d₂, concl θ.d₂ ((union_comm _ _).trans eQ) i₂
        (sides.out (conn θ.d₁) s₁ k' hzb')⟩
    · exact absurd (i₂ k') hzb'

/-- The other boxes are not changed. -/
theorem IsVtxBox.other (h : IsVtxBox T S C B N v o ρ)
    (hS' : S'.space ∩ box o ρ Finset.univ = S.space ∩ box o ρ Finset.univ) :
    IsVtxBox T S' C B N v o ρ :=
  ⟨h.margin, h.size, h.int, h.disc, h.trace.trans hS'.symm, h.cone, h.bd⟩

/-- **Several vertices are removed**, in disjoint boxes, with given discs. -/
theorem vertices_cut (g : Good T N R₀) {ι : Type*} {C B D : ι → SimplicialComplex ℝ (Sp 3)}
    {v o ρ : ι → Sp 3} (I : Finset ι)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (box (o i) (ρ i) Finset.univ) (box (o j) (ρ j) Finset.univ))
    (dD : ∀ i ∈ I, IsDiscCx T (D i) (B i)) (hD : ∀ i ∈ I, (D i).space ⊆ boxBd (o i) (ρ i)) :
    ∀ S : SimplicialComplex ℝ (Sp 3), IsSphCx T S → S.space ⊆ interior T.space →
      (∀ i ∈ I, IsVtxBox T S (C i) (B i) N (v i) (o i) (ρ i)) →
      ∃ S', IsSphCx T S' ∧ S'.space ⊆ interior T.space ∧
        S'.space = (S.space \ ⋃ i ∈ I, box (o i) (ρ i) Finset.univ) ∪ ⋃ i ∈ I, (D i).space ∧
        ∀ L : ℝ, Filled (Dbl ℝ) (bdConst N) L (inside S'.space) S'.space →
          Filled (Dbl ℝ) (bdConst N) (vtxConst N ^ I.card * L) (inside S.space) S.space := by
  classical
  induction I using Finset.induction_on with
  | empty => exact fun S σ hS _ => ⟨S, σ, hS, by simp, fun L hL => by simpa using hL⟩
  | insert j I hj ih =>
    intro S σ hS h
    have hjI := Finset.mem_insert_self j I
    have hI : ∀ i ∈ I, i ∈ insert j I := fun i hi => Finset.mem_insert_of_mem hi
    obtain ⟨S₁, σ₁, e₁, i₁, f₁⟩ := vertex_cut g σ hS (h j hjI) (dD j hjI) (hD j hjI)
    have dj : ∀ i ∈ I, Disjoint (box (o i) (ρ i) Finset.univ) (box (o j) (ρ j) Finset.univ) :=
      fun i hi => hd i (hI i hi) j hjI fun e => hj (e ▸ hi)
    have hDj : (D j).space ⊆ box (o j) (ρ j) Finset.univ := (hD j hjI).trans (h j hjI).bd_sub
    obtain ⟨S₂, σ₂, i₂, e₂, f₂⟩ := ih (fun i hi k hk => hd i (hI i hi) k (hI k hk))
      (fun i hi => dD i (hI i hi)) (fun i hi => hD i (hI i hi)) S₁ σ₁ i₁ fun i hi =>
      (h i (hI i hi)).other (by
        ext x
        refine and_congr_left fun hx => ?_
        have hxj := disjoint_left.1 (dj i hi) hx
        rw [e₁]
        exact ⟨fun k => k.elim (fun k => k.1) fun k => absurd (hDj k) hxj,
          fun k => Or.inl ⟨k, hxj⟩⟩)
    refine ⟨S₂, σ₂, i₂, ?_, fun L hL => ?_⟩
    · rw [e₂, e₁, Finset.set_biUnion_insert, Finset.set_biUnion_insert]
      ext x
      have key : x ∈ (D j).space → x ∉ ⋃ i ∈ I, box (o i) (ρ i) Finset.univ := fun k k' => by
        obtain ⟨i, hi, k'⟩ := mem_iUnion₂.1 k'
        exact disjoint_left.1 (dj i hi) k' (hDj k)
      simp only [mem_union, mem_sdiff]
      tauto
    · have := f₁ _ (f₂ L hL)
      rwa [Finset.card_insert_of_notMem hj, pow_succ', mul_assoc]

/-- **Step 4 of Section 4 of [Alex].** In each box, the cone is replaced by the trace of the ball on
the boundary of the box. The logarithm of the bound increases by at most `40000200 N ^ 2` for each
vertex. -/
theorem remove_vertices (g : Good T N R₀) (σ : IsSphCx T S) (hS : S.space ⊆ interior T.space)
    {ι : Type*} {C B Q : ι → SimplicialComplex ℝ (Sp 3)} {v o ρ : ι → Sp 3} (I : Finset ι)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (box (o i) (ρ i) Finset.univ) (box (o j) (ρ j) Finset.univ))
    (h : ∀ i ∈ I, IsVtxBox T S (C i) (B i) N (v i) (o i) (ρ i))
    (hQ : ∀ i ∈ I, IsSphCx T (Q i) ∧ (Q i).space = boxBd (o i) (ρ i)) :
    ∃ S', IsSphCx T S' ∧ S'.space ⊆ interior T.space ∧
      S'.space = (S.space \ ⋃ i ∈ I, box (o i) (ρ i) Finset.univ) ∪
        (inside S.space ∩ ⋃ i ∈ I, boxBd (o i) (ρ i)) ∧
      ∀ L : ℝ, Filled (Dbl ℝ) (bdConst N) L (inside S'.space) S'.space →
        Filled (Dbl ℝ) (bdConst N) (Real.exp (40000200 * N ^ 2 * I.card) * L) (inside S.space)
          S.space := by
  classical
  have ex : ∀ i, ∃ D, i ∈ I → IsDiscCx T D (B i) ∧
      D.space = inside S.space ∩ boxBd (o i) (ρ i) := fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨D, h1⟩ := exists_trace_disc g σ hS (h i hi) (hQ i hi).1 (hQ i hi).2
      exact ⟨D, fun _ => h1⟩
    · exact ⟨T, fun k => absurd k hi⟩
  choose D hD using ex
  obtain ⟨S', h1, h2, h3, h4⟩ := vertices_cut g I hd (fun i hi => (hD i hi).1)
    (fun i hi => (hD i hi).2 ▸ inter_subset_right) S σ hS h
  refine ⟨S', h1, h2, ?_, fun L hL => ?_⟩
  · rw [h3, inter_iUnion₂]
    congr 1
    exact iUnion₂_congr fun i hi => (hD i hi).2
  · have := h4 L hL
    rwa [vtxConst_eq, ← Real.exp_nat_mul, mul_comm (I.card : ℝ)] at this

/-! ### The windows of Step 3 -/

/-- The boundary of the box of a window. -/
theorem mem_boxBd_iff {q : Sp 2} {r' a b : ℝ} (h0 : 0 ≤ r') {x : Sp 3} :
    x ∈ boxBd (boxO q a b) (boxR r' a b) ↔
      x ∈ wall (closedBall q r') a b ∧ (Outs q r' x ∨ x 2 = a ∨ x 2 = b) := by
  constructor
  · rintro ⟨k, ε, hx⟩
    have hw : x ∈ wall (closedBall q r') a b := box_wall h0 ▸ hx.1
    refine ⟨hw, ?_⟩
    by_cases hk : k = 2
    · subst hk
      have := ((side_level h0 ε).subset hx).2
      cases ε
      · exact Or.inr (Or.inl (by simpa using this))
      · exact Or.inr (Or.inr (by simpa using this))
    · obtain ⟨i, hi⟩ := side_lat (q := q) (r' := r') (a := a) (b := b) hk
      exact Or.inl ⟨i, ε, ((hi x ε).1 hx.2).ge⟩
  · rintro ⟨hw, ⟨i, ε, k⟩ | k | k⟩
    · obtain ⟨l, -, hl⟩ := side_lat' (q := q) (r' := r') (a := a) (b := b) i
      exact ⟨l, ε, (box_wall h0).symm ▸ hw, (hl x ε).2 (le_antisymm ((mem_sq h0).1 hw.1 i ε) k)⟩
    · exact ⟨2, false, (side_level h0 false).symm.subset ⟨hw, by simpa using k⟩⟩
    · exact ⟨2, true, (side_level h0 true).symm.subset ⟨hw, by simpa using k⟩⟩

/-- **The windows of Step 3 give cones.** The image of the surface in the box is the cone over its
trace on the boundary of the box. -/
theorem IsWinMap.trace_cone {δ r r' a b R : ℝ} {c q : Sp 2} {E : Sp 3 → Sp 3}
    (h : IsWin T N R₀ δ c r v q r' a b) (hE : IsWinMap T c r v q r' a b E)
    (hR : IsDist R E (wall (closedBall c r) a b) (wall (closedBall c r) a b))
    {K : SimplicialComplex ℝ (Sp 3)}
    (star : ∀ s ∈ K.faces,
      (convexHull ℝ (s : Set (Sp 3)) ∩ wall (closedBall q r') a b).Nonempty → v ∈ s)
    (hne : (E '' (K.space ∩ wall (closedBall q r') a b) ∩
      boxBd (boxO q a b) (boxR r' a b)).Nonempty) :
    E '' (K.space ∩ wall (closedBall q r') a b) =
      coneOver v (E '' (K.space ∩ wall (closedBall q r') a b) ∩
        boxBd (boxO q a b) (boxR r' a b)) := by
  have hδ := h.pos
  have h0 : 0 ≤ r' := hδ.le.trans h.r'_pos
  have sub : wall (closedBall q r') a b ⊆ wall (closedBall c r) a b := fun x hx =>
    ⟨h.sub_sq hx.1, hx.2⟩
  have m : ∀ k, |v k - boxO q a b k| + δ ≤ boxR r' a b k := by
    intro k
    fin_cases k
    · exact h.near 0
    · exact h.near 1
    · change |v 2 - (a + b) / 2| + δ ≤ (b - a) / 2
      have : |v 2 - (a + b) / 2| ≤ (b - a) / 2 - δ := by
        rw [abs_le]; constructor <;> linarith [h.low, h.high]
      linarith
  have body := coneBody_off (Λ := 1 / δ) (Δ := 2 * (boxR r' a b 0 + boxR r' a b 2)) hδ m le_rfl
    (by
      have h2 : 0 < (b - a) / 2 := by linarith [h.lt]
      intro k
      fin_cases k
      · change 2 * r' ≤ 2 * (r' + (b - a) / 2); linarith
      · change 2 * r' ≤ 2 * (r' + (b - a) / 2); linarith
      · change 2 * ((b - a) / 2) ≤ 2 * (r' + (b - a) / 2); linarith)
  have cone := fun {y : Sp 3} (hy : y ∈ boxBd (boxO q a b) (boxR r' a b)) {t : ℝ} (t0 : 0 < t)
    (t1 : t ≤ 1) => hE.cone_image h hR star ((mem_boxBd_iff h0).1 hy).1
      ((mem_boxBd_iff h0).1 hy).2 t0 t1
  ext x
  constructor
  · intro hx
    by_cases hxv : x = v
    · rw [hxv]; exact vertex_mem hne
    obtain ⟨z, hz, e⟩ := hx
    have hxb : x ∈ wall (closedBall q r') a b := e ▸ (hE.box z (sub hz.2)).2 hz.2
    obtain ⟨t, t0, t1, y, hy, ⟨i, hi⟩, ex⟩ := body.exit x (box_wall h0 ▸ hxb) hxv
    have hy' : y ∈ boxBd (boxO q a b) (boxR r' a b) :=
      ⟨i.1, i.2, (face_off hδ m i).subset ⟨hy, hi⟩⟩
    have hx : x ∈ E '' (K.space ∩ wall (closedBall q r') a b) := ⟨z, hz, e⟩
    rw [ex] at hx
    exact mem_coneOver.2 ⟨t, t0.le, t1, y, ⟨(cone hy' t0 t1).1 hx, hy'⟩, ex⟩
  · intro hx
    obtain ⟨t, t0, t1, y, ⟨hy, hy'⟩, rfl⟩ := mem_coneOver.1 hx
    rcases t0.eq_or_lt with rfl | t0
    · -- the vertex is in the surface
      rw [zero_smul, add_zero]
      obtain ⟨z, ⟨hzK, hzb⟩, -⟩ := hy
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.1 hzK
      have hv : v ∈ s := star s hs ⟨z, hzs, hzb⟩
      exact ⟨v, ⟨SimplicialComplex.mem_space_iff.2 ⟨s, hs, subset_convexHull ℝ _ hv⟩,
        h.centre_mem⟩, hE.centre⟩
    · exact (cone hy' t0 t1).2 hy

end DetCofPos.Alexander
