import DetCofPos.Alexander.Arc

/-!
# Simplices with controlled rational vertices

Second part of the principle of integrality in Section 4 of [Alex]. The constant of a simplex is
bounded in terms of the numerators and the denominators of its vertices.

* `IsRat Q v`: the point `v` of `ℝ³` has a common denominator and numerators that are at most `Q`.
* `det_bound`: Cramer, for an integral matrix with a nonzero determinant.
* `coeff_bound`: the same for a linearly independent family, not necessarily a basis.
* `ctrl_of_rat`: if the vertices of a simplex `s` satisfy `IsRat Q`, then `Ctrl T (96 * Q ^ 5) s`.
* `card_faces_le`: the number of simplices.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- The point `v` is `p / q`, where the integers `p` and `q` are at most `Q`. -/
def IsRat (Q : ℝ) (v : Sp 3) : Prop :=
  ∃ q : ℤ, q ≠ 0 ∧ |(q : ℝ)| ≤ Q ∧ ∃ p : Fin 3 → ℤ, ∀ k, |(p k : ℝ)| ≤ Q ∧ (q : ℝ) * v k = p k

theorem one_le_abs_int {q : ℤ} (h : q ≠ 0) : 1 ≤ |(q : ℝ)| := by
  exact_mod_cast Int.one_le_abs h

theorem IsRat.norm_le {Q : ℝ} {v : Sp 3} (h : IsRat Q v) : ‖v‖ ≤ Q := by
  obtain ⟨q, q0, q1, p, hp⟩ := h
  have hq := one_le_abs_int q0
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun k => ?_
  obtain ⟨h1, h2⟩ := hp k
  rw [Real.norm_eq_abs]
  calc |v k| ≤ |(q : ℝ)| * |v k| := le_mul_of_one_le_left (abs_nonneg _) hq
    _ = |(p k : ℝ)| := by rw [← abs_mul, h2]
    _ ≤ Q := h1

/-- Cramer. -/
theorem det_bound {W : Matrix (Fin 4) (Fin 4) ℝ} (h0 : W.det ≠ 0)
    (hz : ∀ i j, ∃ z : ℤ, W i j = z) {Q : ℝ} (hQ : 1 ≤ Q) (hW : ∀ i j, |W i j| ≤ Q)
    (c : Fin 4 → ℝ) (j : Fin 4) : |c j| ≤ 24 * Q ^ 4 * ‖∑ k, c k • W k‖ := by
  classical
  choose Z hZ using hz
  have eW : W = (Matrix.of Z).map (Int.castRingHom ℝ) := by ext i j; exact hZ i j
  have d1 : 1 ≤ |W.det| := by
    have e : W.det = (((Matrix.of Z).det : ℤ) : ℝ) := by
      rw [eW]; exact ((Int.castRingHom ℝ).map_det _).symm
    rw [e] at h0 ⊢
    exact one_le_abs_int (by exact_mod_cast h0)
  set y := ∑ k, c k • W k with hy
  have e : (W.updateRow j y).det = c j * W.det := by
    rw [hy, Matrix.det_updateRow_sum, smul_eq_mul]
  have hcy : |c j| ≤ |(W.updateRow j y).det| := by
    rw [e, abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) d1
  rcases (norm_nonneg y).eq_or_lt with h | h
  · have y0 : y = 0 := norm_eq_zero.1 h.symm
    rw [y0] at hcy ⊢
    rw [norm_zero, mul_zero]
    refine hcy.trans ?_
    rw [Matrix.det_eq_zero_of_row_eq_zero j fun k => by simp, abs_zero]
  · have e1 : W.updateRow j y = W.updateRow j (‖y‖ • (‖y‖⁻¹ • y)) := by
      rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    rw [e1, Matrix.det_updateRow_smul, abs_mul, abs_of_pos h] at hcy
    have h2 := Matrix.det_le (A := W.updateRow j (‖y‖⁻¹ • y)) (abv := AbsoluteValue.abs) (x := Q)
      fun a k => by
        by_cases haj : a = j
        · rw [haj, Matrix.updateRow_self]
          change |‖y‖⁻¹ * y k| ≤ Q
          rw [abs_mul, abs_of_pos (inv_pos.2 h)]
          refine le_trans ?_ hQ
          rw [inv_mul_le_iff₀ h, mul_one]
          exact norm_le_pi_norm y k
        · rw [Matrix.updateRow_ne haj]; exact hW a k
    have h3 : |(W.updateRow j (‖y‖⁻¹ • y)).det| ≤ 24 * Q ^ 4 := by
      refine h2.trans (le_of_eq ?_)
      simp [Nat.factorial]
    calc |c j| ≤ ‖y‖ * |(W.updateRow j (‖y‖⁻¹ • y)).det| := hcy
      _ ≤ ‖y‖ * (24 * Q ^ 4) := mul_le_mul_of_nonneg_left h3 h.le
      _ = _ := by ring

/-- The coefficients of an integral linearly independent family. -/
theorem coeff_bound {κ : Type*} [Fintype κ] {V : κ → Fin 4 → ℝ} (hV : LinearIndependent ℝ V)
    (hz : ∀ i j, ∃ z : ℤ, V i j = z) {Q : ℝ} (hQ : 1 ≤ Q) (hVQ : ∀ i j, |V i j| ≤ Q)
    (c : κ → ℝ) (i : κ) : |c i| ≤ 24 * Q ^ 4 * ‖∑ k, c k • V k‖ := by
  classical
  let e : Fin 4 → Fin 4 → ℝ := fun k => Pi.single k 1
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_linearIndepOn_extension (K := ℝ) (v := id)
    (s := range V) (t := range V ∪ range e) hV.linearIndepOn_id subset_union_left
  rw [image_id, image_id] at h3
  have top : (⊤ : Submodule ℝ (Fin 4 → ℝ)) ≤ Submodule.span ℝ (range ((↑) : B → Fin 4 → ℝ)) := by
    rw [Subtype.range_coe]
    intro x _
    have : x = ∑ k, x k • e k := by
      ext j; simp [e, Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h3 (Or.inr ⟨k, rfl⟩))
  let bas : Module.Basis B ℝ (Fin 4 → ℝ) := Module.Basis.mk h4 top
  have : Fintype B := FiniteDimensional.fintypeBasisIndex bas
  have card : Fintype.card B = Fintype.card (Fin 4) := by
    rw [← Module.finrank_eq_card_basis bas]; simp
  let g : Fin 4 ≃ B := (Fintype.equivOfCardEq card).symm
  let W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a => (g a : Fin 4 → ℝ)
  have wli : LinearIndependent ℝ W.row := by
    have : LinearIndependent ℝ ((↑) : B → Fin 4 → ℝ) := h4
    exact this.comp g g.injective
  have wd : W.det ≠ 0 := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at wli
    exact wli.ne_zero
  have ent : ∀ a k, (∃ z : ℤ, W a k = z) ∧ |W a k| ≤ Q := by
    intro a k
    rcases h1 (g a).2 with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : W a k = V m k := by change (g a : Fin 4 → ℝ) k = _; rw [← hm]
      rw [this]; exact ⟨hz m k, hVQ m k⟩
    · have : W a k = if k = m then 1 else 0 := by
        change (g a : Fin 4 → ℝ) k = _; rw [← hm]; simp [e, Pi.single_apply]
      rw [this]
      split_ifs
      · exact ⟨⟨1, by simp⟩, by simpa using hQ⟩
      · exact ⟨⟨0, by simp⟩, by simpa using by linarith⟩
  -- the positions of the vectors `V k` in the basis
  let f : κ → Fin 4 := fun k => g.symm ⟨V k, h2 ⟨k, rfl⟩⟩
  have hf : ∀ k, W (f k) = V k := fun k => by
    change (g (g.symm _) : Fin 4 → ℝ) = _; rw [Equiv.apply_symm_apply]
  have fi : Function.Injective f := fun a b h => hV.injective (by rw [← hf a, h, hf b])
  have key := det_bound wd (fun a k => (ent a k).1) hQ (fun a k => (ent a k).2)
    (fun a => ∑ k, if f k = a then c k else 0) (f i)
  have s1 : ∑ a, (∑ k, if f k = a then c k else 0) • W a = ∑ k, c k • V k := by
    simp only [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_ite_eq Finset.univ (f k) fun a => c k • W a, if_pos (Finset.mem_univ _), hf]
  have s2 : (∑ k, if f k = f i then c k else 0) = c i := by
    simp only [fi.eq_iff]
    rw [Finset.sum_ite_eq' Finset.univ i c, if_pos (Finset.mem_univ _)]
  rwa [s1, s2] at key

variable {T : SimplicialComplex ℝ (Sp 3)}

/-- **The constant of a simplex with controlled rational vertices.** -/
theorem ctrl_of_rat {s : Finset (Sp 3)} (hs : s ∈ T.faces) {Q : ℝ} (hQ : 1 ≤ Q)
    (hv : ∀ v ∈ s, IsRat Q v) : Ctrl T (96 * Q ^ 5) s := by
  classical
  choose! q q0 q1 p hp using hv
  let V : s → Fin 4 → ℝ := fun v => ![q v * v.1 0, q v * v.1 1, q v * v.1 2, q v]
  have zero : ∀ w : Sp 3 → ℝ, ∑ v ∈ s, w v = 0 → ∑ v ∈ s, w v • v = 0 → ∀ v ∈ s, w v = 0 :=
    fun w h1 h2 => weights_unique (T.indep hs) (w' := fun _ => 0) (by simpa using h1)
      (by simpa using h2)
  -- a combination of the vectors `V v`
  have comb : ∀ c : Sp 3 → ℝ, ∑ v : s, c v • V v = ![(∑ v ∈ s, (c v * q v) • v) 0,
      (∑ v ∈ s, (c v * q v) • v) 1, (∑ v ∈ s, (c v * q v) • v) 2, ∑ v ∈ s, c v * q v] := by
    intro c
    ext j
    rw [Finset.sum_apply]
    fin_cases j
    all_goals
      simp only [V, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      first
        | exact (Finset.sum_coe_sort s fun v => c v * (q v * v 0)).trans
            (Finset.sum_congr rfl fun v _ => by simp [mul_assoc])
        | exact (Finset.sum_coe_sort s fun v => c v * (q v * v 1)).trans
            (Finset.sum_congr rfl fun v _ => by simp [mul_assoc])
        | exact (Finset.sum_coe_sort s fun v => c v * (q v * v 2)).trans
            (Finset.sum_congr rfl fun v _ => by simp [mul_assoc])
        | exact Finset.sum_coe_sort s fun v => c v * (q v : ℝ)
  have li : LinearIndependent ℝ V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc v
    set C : Sp 3 → ℝ := fun x => if hx : x ∈ s then c ⟨x, hx⟩ else 0 with hC
    have eC : ∀ v : s, C v = c v := fun v => by simp only [hC, v.2, dif_pos, Subtype.coe_eta]
    have h := comb C
    simp only [eC] at h
    rw [hc] at h
    have h3 : ∑ v ∈ s, C v * q v = 0 := (congrFun h 3).symm
    have h' : ∑ v ∈ s, (C v * q v) • v = 0 := by
      ext k
      fin_cases k
      exacts [(congrFun h 0).symm, (congrFun h 1).symm, (congrFun h 2).symm]
    have := zero (fun v => C v * q v) h3 h' v v.2
    have h4 : (q v : ℝ) ≠ 0 := by exact_mod_cast q0 v v.2
    rw [← eC]
    exact (mul_eq_zero.1 this).resolve_right h4
  have ent : ∀ (v : s) j, (∃ z : ℤ, V v j = z) ∧ |V v j| ≤ Q := by
    intro v j
    have hk := fun k => hp v v.2 k
    fin_cases j
    · exact ⟨⟨_, (hk 0).2⟩, by change |(q v : ℝ) * v.1 0| ≤ Q; rw [(hk 0).2]; exact (hk 0).1⟩
    · exact ⟨⟨_, (hk 1).2⟩, by change |(q v : ℝ) * v.1 1| ≤ Q; rw [(hk 1).2]; exact (hk 1).1⟩
    · exact ⟨⟨_, (hk 2).2⟩, by change |(q v : ℝ) * v.1 2| ≤ Q; rw [(hk 2).2]; exact (hk 2).1⟩
    · exact ⟨⟨_, rfl⟩, q1 v v.2⟩
  have hcard : (s.card : ℝ) ≤ 4 := by
    have := li.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_fin_fun] at this
    exact_mod_cast this
  intro x hx y hy
  have wx := coord_weight hs hx
  have wy := coord_weight hs hy
  set u : Sp 3 → ℝ := fun v => coord T x v - coord T y v with hu
  have e0 : ∑ v ∈ s, u v = 0 := by
    simp only [hu]; rw [Finset.sum_sub_distrib, wx.sum, wy.sum, sub_self]
  have e1 : ∑ v ∈ s, u v • v = x - y := by
    simp only [hu, sub_smul]; rw [Finset.sum_sub_distrib, wx.bary, wy.bary]
  have Q5 : Q ≤ 96 * Q ^ 5 := by
    have : Q * 1 ≤ Q * Q ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hQ) (by linarith)
    have h5 : Q ^ 5 = Q * Q ^ 4 := by ring
    linarith [mul_nonneg (by linarith : 0 ≤ Q) (pow_nonneg (by linarith : 0 ≤ Q) 4)]
  have S0 : 0 ≤ ∑ v ∈ s, |u v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  constructor
  · change ‖x - y‖ ≤ _ * ∑ v ∈ s, |u v|
    refine le_trans ?_ (mul_le_mul_of_nonneg_right Q5 S0)
    rw [← e1, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (IsRat.norm_le ⟨q v, q0 v hv, q1 v hv, p v, hp v hv⟩) (abs_nonneg _)
  · change ∑ v ∈ s, |u v| ≤ _
    have e2 : ∀ v ∈ s, u v * (q v : ℝ)⁻¹ * q v = u v := fun v hv => by
      have h4 : (q v : ℝ) ≠ 0 := by exact_mod_cast q0 v hv
      rw [mul_assoc, inv_mul_cancel₀ h4, mul_one]
    have e3 : ∑ v : s, (u v * (q v : ℝ)⁻¹) • V v = ![(x - y) 0, (x - y) 1, (x - y) 2, 0] := by
      rw [comb fun v => u v * (q v : ℝ)⁻¹, Finset.sum_congr rfl e2, e0,
        Finset.sum_congr rfl fun v hv => by rw [e2 v hv], e1]
    have n3 : ‖∑ v : s, (u v * (q v : ℝ)⁻¹) • V v‖ ≤ ‖x - y‖ := by
      rw [e3, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      fin_cases j
      · exact norm_le_pi_norm (x - y) 0
      · exact norm_le_pi_norm (x - y) 1
      · exact norm_le_pi_norm (x - y) 2
      · change ‖(0 : ℝ)‖ ≤ _; rw [norm_zero]; exact norm_nonneg _
    have each : ∀ v ∈ s, |u v| ≤ 24 * Q ^ 5 * ‖x - y‖ := by
      intro v hv
      have h1 := coeff_bound li (fun v j => (ent v j).1) hQ (fun v j => (ent v j).2)
        (fun v : s => u v * (q v : ℝ)⁻¹) ⟨v, hv⟩
      have h2 : |u v| = |u v * (q v : ℝ)⁻¹| * |(q v : ℝ)| := by rw [← abs_mul, e2 v hv]
      have Q0 : 0 ≤ 24 * Q ^ 4 := by positivity
      rw [h2]
      calc _ ≤ 24 * Q ^ 4 * ‖x - y‖ * Q :=
            mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left n3 Q0)) (q1 v hv) (abs_nonneg _)
              (mul_nonneg Q0 (norm_nonneg _))
        _ = _ := by ring
    calc ∑ v ∈ s, |u v| ≤ ∑ _v ∈ s, 24 * Q ^ 5 * ‖x - y‖ := Finset.sum_le_sum each
      _ = s.card * (24 * Q ^ 5 * ‖x - y‖) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (24 * Q ^ 5 * ‖x - y‖) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring

/-- **The number of simplices**, in terms of the number of vertices. -/
theorem card_faces_le {V : Finset (Sp 3)} (hV : ∀ s ∈ T.faces, s ⊆ V) :
    T.faces.Finite ∧ T.faces.ncard ≤ (V.card + 1) ^ 4 := by
  classical
  let F : (Fin 4 → Option V) → Finset (Sp 3) := fun f =>
    Finset.univ.biUnion fun k => (f k).elim ∅ fun v => {v.1}
  have sub : T.faces ⊆ range F := by
    intro s hs
    have hc : s.card ≤ 4 := by
      have := (T.indep hs).card_le_finrank_succ
      rw [Fintype.card_coe] at this
      refine this.trans (Nat.succ_le_succ ((Submodule.finrank_le _).trans ?_))
      rw [Module.finrank_fin_fun]
    refine ⟨fun k => if h : k.1 < s.card then
      some ⟨(s.equivFin.symm ⟨k.1, h⟩).1, hV s hs (s.equivFin.symm ⟨k.1, h⟩).2⟩ else none, ?_⟩
    ext v
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      split_ifs at hk with h
      · rw [Option.elim_some, Finset.mem_singleton] at hk
        rw [hk]; exact (s.equivFin.symm ⟨k.1, h⟩).2
      · exact absurd hk (by simp)
    · intro hv
      have h1 := (s.equivFin ⟨v, hv⟩).2
      refine ⟨⟨(s.equivFin ⟨v, hv⟩).1, by omega⟩, ?_⟩
      rw [dif_pos h1]
      simp
  refine ⟨(finite_range F).subset sub, (ncard_le_ncard sub (finite_range F)).trans ?_⟩
  rw [← image_univ]
  refine (ncard_image_le (toFinite _)).trans ?_
  rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option,
    Fintype.card_coe, Fintype.card_fin]

end DetCofPos.Alexander
