import DetCofPos.Disc.Cocycle

/-!
# Every cycle modulo two of a triangulated disc bounds

* `SqChart.exists_bounding`: every set of edges with an even number of edges at each vertex is the
  boundary, modulo two, of a set of triangles. If it were not a combination of boundaries of
  triangles, some linear form would vanish on these boundaries and not on it. Such a form is a
  cocycle, hence a coboundary by `SqChart.exists_coboundary`, and it vanishes on every cycle.

No cited result is used.
-/

open Set Geometry

namespace DetCofPos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- The two-element subsets of a set of three points. -/
theorem pair_cases {V : Type*} [DecidableEq V] {u v w : V} {e : Finset V}
    (he : e ⊆ {u, v, w}) (h2 : e.card = 2) : e = {u, v} ∨ e = {v, w} ∨ e = {u, w} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  have ha := he (Finset.mem_insert_self a {b})
  have hb := he (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (Finset.pair_comm _ _)
  · exact absurd rfl hab
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Finset.pair_comm _ _))
  · exact Or.inr (Or.inl (Finset.pair_comm _ _))
  · exact absurd rfl hab

theorem two_aux5 : ∀ a b d : ZMod 2, a + b + d = 0 → a + b = d := by decide

theorem two_aux6 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem two_aux7 : ∀ a : ZMod 2, a + a = 0 := by decide

namespace SqChart

variable (C : SqChart K.space) (hK : K.faces.Finite)

include C hK

/-- **Every cycle modulo two of a triangulated disc bounds.** -/
theorem exists_bounding [DecidableEq E] {z : Finset (Finset E)}
    (hz : ∀ e ∈ z, e ∈ K.faces ∧ e.card = 2) (heven : ∀ x, Even {e ∈ z | x ∈ e}.card) :
    ∃ A : Finset (Finset E), (∀ t ∈ A, t ∈ K.faces ∧ t.card = 3) ∧
      ∀ e ∈ K.faces, e.card = 2 → (e ∈ z ↔ Odd {t ∈ A | e ⊆ t}.card) := by
  classical
  set Ed : Finset (Finset E) := hK.toFinset.filter fun e => e.card = 2 with hEd
  set T : Finset (Finset E) := hK.toFinset.filter fun t => t.card = 3 with hT
  have memEd : ∀ e, e ∈ Ed ↔ e ∈ K.faces ∧ e.card = 2 := fun e => by simp [hEd]
  have memT : ∀ t, t ∈ T ↔ t ∈ K.faces ∧ t.card = 3 := fun t => by simp [hT]
  set bdv : Finset E → (Ed → ZMod 2) := fun t e => if e.1 ⊆ t then 1 else 0 with hbdv
  set zv : Ed → ZMod 2 := fun e => if e.1 ∈ z then 1 else 0 with hzv
  have hmem : zv ∈ Submodule.span (ZMod 2) (bdv '' (T : Set (Finset E))) := by
    by_contra hno
    obtain ⟨f, hf, hp⟩ := Submodule.exists_le_ker_of_notMem hno
    -- the cocycle defined by the linear form
    set c₀ : Finset E → ZMod 2 := fun e => if h : e ∈ Ed then f (Pi.single ⟨e, h⟩ 1) else 0
      with hc₀
    have c₀m : ∀ (e : Finset E) (h : e ∈ Ed), c₀ e = f (Pi.single ⟨e, h⟩ 1) := fun e h =>
      dif_pos h
    have hsum : ∀ w : Ed → ZMod 2, f w = ∑ e, w e * c₀ e.1 := by
      intro w
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have h1 : (Pi.single e (w e) : Ed → ZMod 2) = w e • Pi.single e 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h1, map_smul, smul_eq_mul, c₀m e.1 e.2]
    have hc : IsCocycle K fun u v => c₀ {u, v} := by
      intro s hs u hu v hv w hw
      have h1 : ∀ x : E, c₀ {x, x} = 0 := fun x => dif_neg fun h => by
        have := ((memEd _).1 h).2
        simp at this
      have hpair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x, y} : Finset E) ∈ Ed := fun x hx y hy hxy =>
        (memEd _).2 ⟨K.down_closed hs (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
          (by simp), Finset.card_pair hxy⟩
      by_cases huv : u = v
      · subst huv; simp only [h1, zero_add]
      by_cases hvw : v = w
      · subst hvw; simp only [h1, add_zero]
      by_cases huw : u = w
      · subst huw; simp only [h1]; rw [Finset.pair_comm v u]; exact two_aux7 _
      -- a triangle
      have ht : ({u, v, w} : Finset E) ∈ T := by
        refine (memT _).2 ⟨K.down_closed hs (fun x hx => ?_) (by simp),
          Finset.card_eq_three.2 ⟨u, v, w, huv, huw, hvw, rfl⟩⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [hu, hv, hw]
      have m1 := hpair u hu v hv huv
      have m2 := hpair v hv w hw hvw
      have m3 := hpair u hu w hw huw
      have d1 : ({u, v} : Finset E) ≠ {v, w} := fun h => by
        have h' : u ∈ ({v, w} : Finset E) := h ▸ Finset.mem_insert_self u {v}
        simp [huv, huw] at h'
      have d2 : ({u, v} : Finset E) ≠ {u, w} := fun h => by
        have h' : v ∈ ({u, w} : Finset E) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        simp [Ne.symm huv, hvw] at h'
      have d3 : ({v, w} : Finset E) ≠ {u, w} := fun h => by
        have h' : v ∈ ({u, w} : Finset E) := h ▸ Finset.mem_insert_self v {w}
        simp [Ne.symm huv, hvw] at h'
      have h2 : f (bdv {u, v, w}) = 0 := hp (Submodule.subset_span ⟨_, ht, rfl⟩)
      have h3 : bdv {u, v, w} = Pi.single ⟨{u, v}, m1⟩ 1 + Pi.single ⟨{v, w}, m2⟩ 1 +
          Pi.single ⟨{u, w}, m3⟩ 1 := by
        funext ⟨e, he⟩
        simp only [hbdv, Pi.add_apply, Pi.single_apply, Subtype.mk.injEq]
        by_cases h : e ⊆ {u, v, w}
        · rw [if_pos h]
          rcases pair_cases h ((memEd e).1 he).2 with rfl | rfl | rfl
          · rw [if_pos rfl, if_neg d1, if_neg d2]; rfl
          · rw [if_neg d1.symm, if_pos rfl, if_neg d3]; rfl
          · rw [if_neg d2.symm, if_neg d3.symm, if_pos rfl]; rfl
        · rw [if_neg h, if_neg, if_neg, if_neg]
          · rfl
          · rintro rfl
            exact h fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · rintro rfl
            exact h fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · rintro rfl
            exact h fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
      rw [h3, map_add, map_add, ← c₀m, ← c₀m, ← c₀m] at h2
      exact two_aux5 _ _ _ h2
    obtain ⟨s, hs⟩ := C.exists_coboundary hK hc
    have hc₀s : ∀ e ∈ Ed, c₀ e = ∑ x ∈ e, s x := by
      intro e he
      obtain ⟨h1, h2⟩ := (memEd e).1 he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h2
      rw [Finset.sum_pair huv]
      exact hs u v huv h1
    apply hf
    rw [hsum]
    have h1 : ∑ e : Ed, zv e * c₀ e.1 = ∑ e ∈ z, ∑ x ∈ e, s x := by
      have h2 := Finset.sum_coe_sort Ed fun e => (if e ∈ z then (1 : ZMod 2) else 0) * c₀ e
      refine h2.trans ?_
      have h3 : z ⊆ Ed := fun e he => (memEd e).2 (hz e he)
      rw [← Finset.sum_subset h3 fun e _ he => by rw [if_neg he, zero_mul]]
      exact Finset.sum_congr rfl fun e he => by rw [if_pos he, one_mul, hc₀s e (h3 he)]
    rw [h1, Finset.sum_comm' (t' := z.biUnion id) (s' := fun x => {e ∈ z | x ∈ e})]
    · refine Finset.sum_eq_zero fun x _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff_even).2 (heven x), zero_mul]
    · intro e x
      simp only [Finset.mem_filter, Finset.mem_biUnion, id]
      exact ⟨fun h => ⟨h, e, h⟩, fun h => h.1⟩
  -- the coefficients of the triangles
  obtain ⟨a, ha⟩ : ∃ a : Finset E → ZMod 2, ∑ t ∈ T, a t • bdv t = zv := by
    obtain ⟨a₀, ha₀⟩ := (Submodule.mem_span_image_finset_iff_exists_fun (ZMod 2)).1 hmem
    refine ⟨fun t => if h : t ∈ T then a₀ ⟨t, h⟩ else 0, ?_⟩
    rw [← ha₀, ← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun t _ => by dsimp only; rw [dif_pos t.2]
  refine ⟨T.filter fun t => a t = 1, fun t ht => (memT t).1 (Finset.mem_filter.1 ht).1,
    fun e he h2 => ?_⟩
  have heEd : e ∈ Ed := (memEd e).2 ⟨he, h2⟩
  have h3 := congrFun ha ⟨e, heEd⟩
  rw [Finset.sum_apply] at h3
  have h4 : ∑ t ∈ T, (a t • bdv t) ⟨e, heEd⟩ =
      (({t ∈ T.filter fun t => a t = 1 | e ⊆ t}.card : ℕ) : ZMod 2) := by
    rw [Finset.filter_filter, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hbdv, Pi.smul_apply, smul_eq_mul]
    rcases two_aux6 (a t) with h | h <;> rw [h] <;> by_cases h5 : e ⊆ t <;> simp [h5]
  rw [← ZMod.natCast_eq_one_iff_odd, ← h4, h3]
  simp only [hzv]
  split_ifs with h
  · exact iff_of_true h rfl
  · exact iff_of_false h (by decide)

end SqChart

end DetCofPos
