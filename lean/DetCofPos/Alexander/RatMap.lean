import DetCofPos.Alexander.ImageCx

/-!
# Images of controlled triangulations

The triangulation of `exists_image_sphere` is bounded here, for a piecewise affine homeomorphism `H`
whose affine maps have controlled rational coefficients.

* `ratAff q B`: the affine map with the coefficients `B k l / q`.
* `IsRatMap Q H A`: `A` is covered by at most `Q` closed sets on which `H` is one of these maps,
  with integers at most `Q`. Nothing is assumed on the closed sets themselves.
* `exists_adapted_ctrl`: a controlled triangulation of `A` on which `H` is affine, adapted to given
  integral planes.
* `IsDist.affine_le`: if `H` is affine on a convex subset of `A`, its distortion bounds this affine
  map, even if the subset is not in one piece.
* `ctrl_image`: the constant of a simplex is multiplied at most by the distortion.
* `exists_image_good`: the image triangulation satisfies the assumptions `Good` of Section 2. The
  image of each union of closed cells is a subcomplex.

The map of Step 3 satisfies `IsRatMap` if its data are rational: see `TowerRat.lean`.
-/

open Set Metric Geometry Filter Topology

namespace DetCofPos.Alexander

/-- The affine map with the coefficients `B k l / q`. -/
noncomputable def ratAff (q : ℤ) (B : Fin 3 → Fin 4 → ℤ) (x : Sp 3) : Sp 3 := fun k =>
  (∑ l : Fin 3, (B k l.castSucc : ℝ) * x l + B k 3) / q

/-- `H` is given on `A` by at most `Q` affine maps, whose coefficients have numerators and
denominators at most `Q`. -/
def IsRatMap (Q : ℝ) (H : Sp 3 → Sp 3) (A : Set (Sp 3)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (P : κ → Set (Sp 3)) (q : κ → ℤ) (B : κ → Fin 3 → Fin 4 → ℤ),
    (Fintype.card κ : ℝ) ≤ Q ∧ A ⊆ ⋃ j, P j ∧ (∀ j, IsClosed (P j)) ∧ (∀ j, 0 < q j) ∧
    (∀ j, (q j : ℝ) ≤ Q) ∧ (∀ j k l, |(B j k l : ℝ)| ≤ Q) ∧
    ∀ j, ∀ x ∈ P j, H x = ratAff (q j) (B j) x

theorem continuous_ratAff (q : ℤ) (B : Fin 3 → Fin 4 → ℤ) : Continuous (ratAff q B) := by
  unfold ratAff; fun_prop

theorem ratAff_combo (q : ℤ) (B : Fin 3 → Fin 4 → ℤ) (x y : Sp 3) {s t : ℝ} (h : s + t = 1) :
    ratAff q B (s • x + t • y) = s • ratAff q B x + t • ratAff q B y := by
  funext k
  simp only [ratAff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  linear_combination (-(B k 3 : ℝ) / q) * h

theorem IsRatMap.mono {Q Q' : ℝ} {H : Sp 3 → Sp 3} {A A' : Set (Sp 3)} (h : IsRatMap Q H A)
    (hQ : Q ≤ Q') (hA : A' ⊆ A) : IsRatMap Q' H A' := by
  obtain ⟨κ, i, P, q, B, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨κ, i, P, q, B, h1.trans hQ, hA.trans h2, h3, h4, fun j => (h5 j).trans hQ,
    fun j k l => (h6 j k l).trans hQ, h7⟩

/-- A test of the definition: the identity. -/
theorem isRatMap_id (A : Set (Sp 3)) : IsRatMap 1 id A := by
  refine ⟨Unit, inferInstance, fun _ => univ, fun _ => 1,
    fun _ => ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]], by simp, fun _ _ => by simp,
    fun _ => isClosed_univ, fun _ => one_pos, fun _ => by simp, fun _ k l => ?_, fun _ x _ => ?_⟩
  · fin_cases k <;> fin_cases l <;> simp
  · funext k
    fin_cases k <;> simp [ratAff, Fin.sum_univ_three]

/-- A simplex on which each function has a constant weak sign is in one closed cell. -/
theorem fc_bar_of_weak {ι : Type*} {L : ι → Sp 3 →L[ℝ] ℝ} {b : ι → ℝ} {s : Finset (Sp 3)}
    (hs : s.Nonempty) (h : ∀ i, (∀ v ∈ s, ff L b i v ≤ 0) ∨ ∀ v ∈ s, 0 ≤ ff L b i v) :
    ∀ y ∈ convexHull ℝ (s : Set (Sp 3)), Fc L b y (bar s) := by
  have hn : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hs.card_pos)
  have comp : Compat L b s := fun v hv w hw i => (h i).elim
    (fun k => mul_nonneg_of_nonpos_of_nonpos (k v hv) (k w hw))
    fun k => mul_nonneg (k v hv) (k w hw)
  have h1 := (comp.relint (w := fun _ => (s.card : ℝ)⁻¹) (fun v _ => hn) (by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast hs.card_pos.ne')).1
  exact fun y hy => convexHull_min (t := {y | Fc L b y (bar s)}) h1
    (fun y hy z hz _ _ hs ht hst => Fc.combo hy hz hs ht hst) hy

/-- The image of a rational point by a rational affine map. -/
theorem IsRat.map_ratAff {D Q : ℝ} {v : Sp 3} (h : IsRat D v) (hQ : 0 ≤ Q) {q : ℤ}
    {B : Fin 3 → Fin 4 → ℤ} (q0 : 0 < q) (hq : (q : ℝ) ≤ Q) (hB : ∀ k l, |(B k l : ℝ)| ≤ Q) :
    IsRat (4 * Q * D) (ratAff q B v) := by
  obtain ⟨d, d0, dD, p, hp⟩ := h
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  have D0 : 0 ≤ D := (abs_nonneg _).trans dD
  refine ⟨q * d, mul_ne_zero q0.ne' d0, ?_,
    fun k => ∑ l : Fin 3, B k l.castSucc * p l + B k 3 * d, fun k => ⟨?_, ?_⟩⟩
  · push_cast
    rw [abs_mul, abs_of_pos qr]
    nlinarith [mul_le_mul hq dD (abs_nonneg (d : ℝ)) hQ, mul_nonneg hQ D0]
  · push_cast
    have t : ∀ l : Fin 3, |(B k l.castSucc : ℝ) * p l| ≤ Q * D := fun l => by
      rw [abs_mul]; exact mul_le_mul (hB k _) (hp l).1 (abs_nonneg _) hQ
    have t3 : |(B k 3 : ℝ) * d| ≤ Q * D := by
      rw [abs_mul]; exact mul_le_mul (hB k 3) dD (abs_nonneg _) hQ
    rw [Fin.sum_univ_three]
    have a1 := abs_add_le ((B k (0 : Fin 3).castSucc : ℝ) * p 0 + B k (1 : Fin 3).castSucc * p 1 +
      B k (2 : Fin 3).castSucc * p 2) ((B k 3 : ℝ) * d)
    have a2 := abs_add_le ((B k (0 : Fin 3).castSucc : ℝ) * p 0 + B k (1 : Fin 3).castSucc * p 1)
      ((B k (2 : Fin 3).castSucc : ℝ) * p 2)
    have a3 := abs_add_le ((B k (0 : Fin 3).castSucc : ℝ) * p 0)
      ((B k (1 : Fin 3).castSucc : ℝ) * p 1)
    linarith [t 0, t 1, t 2]
  · have e0 := (hp 0).2
    have e1 := (hp 1).2
    have e2 := (hp 2).2
    push_cast
    simp only [ratAff, Fin.sum_univ_three]
    field_simp
    linear_combination (B k (0 : Fin 3).castSucc : ℝ) * e0 + (B k (1 : Fin 3).castSucc : ℝ) * e1 +
      (B k (2 : Fin 3).castSucc : ℝ) * e2

/-- **A controlled triangulation adapted to `H`** and to the integral planes `C`. The vertices are
rational. -/
theorem exists_adapted_ctrl {Q : ℝ} (hQ : 1 ≤ Q) {H : Sp 3 → Sp 3} {A : Set (Sp 3)}
    (hr : IsRatMap Q H A) (hH : ContinuousOn H A) (kA : IsCompact A) (vA : Convex ℝ A)
    {σ : Type} [Fintype σ] {C : σ → Fin 4 → ℤ} (hC : ∀ i l, |(C i l : ℝ)| ≤ Q)
    (hσ : (Fintype.card σ : ℝ) ≤ Q) (hA : ∀ x ∈ A, ∀ y, Fc (lin C) (con C) y x → y ∈ A) :
    ∃ T : SimplicialComplex ℝ (Sp 3), T.faces.Finite ∧ T.space = A ∧
      (T.faces.ncard : ℝ) ≤ (65 * Q ^ 6) ^ 4 ∧
      (∀ s ∈ T.faces, Ctrl T (96 * (48 * Q ^ 6) ^ 5) s) ∧
      (∀ s ∈ T.faces, AffOn H (convexHull ℝ (s : Set (Sp 3)))) ∧
      (∀ s ∈ T.faces, ∀ v ∈ s, IsRat (48 * Q ^ 6) v) ∧
      ∀ Y ⊆ A, (∀ x ∈ Y, ∀ y, Fc (lin C) (con C) y x → y ∈ Y) →
        ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧ K.space = Y := by
  obtain ⟨κ, _, P, q, B, c1, c2, c3, c4, c5, c6, c7⟩ := hr
  let D : (κ × κ × Fin 3) ⊕ σ → Fin 4 → ℤ := Sum.elim
    (fun p l => q p.2.1 * B p.1 p.2.2 l - q p.1 * B p.2.1 p.2.2 l) C
  have Q0 : 0 ≤ Q := by linarith
  have hD : ∀ i l, |(D i l : ℝ)| ≤ 2 * Q ^ 2 := by
    rintro (⟨j, j', k⟩ | i) l
    · change |((q j' * B j k l - q j * B j' k l : ℤ) : ℝ)| ≤ _
      push_cast
      have aq : ∀ j, |(q j : ℝ)| ≤ Q := fun j => by
        rw [abs_of_pos (by exact_mod_cast c4 j)]; exact c5 j
      have m1 := mul_le_mul (aq j') (c6 j k l) (abs_nonneg _) Q0
      have m2 := mul_le_mul (aq j) (c6 j' k l) (abs_nonneg _) Q0
      rw [← abs_mul] at m1 m2
      refine (abs_sub _ _).trans ?_
      rw [pow_two]; linarith
    · exact (hC i l).trans (by nlinarith)
  have toC : ∀ {y x}, Fc (lin D) (con D) y x → Fc (lin C) (con C) y x := fun h i => h (Sum.inr i)
  have hX : ∀ x ∈ A, ∀ y, Fc (lin D) (con D) y x → y ∈ A := fun x hx y h => hA x hx y (toC h)
  obtain ⟨T, t1, t2, t3, t4, t5, t6, t7⟩ := exists_arrangement (A := D) (M := 2 * Q ^ 2)
    (by nlinarith) hD kA vA hX
  refine ⟨T, t2, t1, ?_, fun s hs => ?_, fun s hs => ?_, fun s hs v hv => ?_, fun Y hY h => ?_⟩
  · refine (Nat.cast_le.2 t3).trans ?_
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have e : (Fintype.card ((κ × κ × Fin 3) ⊕ σ) : ℝ) =
        Fintype.card κ * (Fintype.card κ * 3) + Fintype.card σ := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    have k0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
    have le : (Fintype.card ((κ × κ × Fin 3) ⊕ σ) : ℝ) ≤ 4 * Q ^ 2 := by
      rw [e]; nlinarith [mul_le_mul c1 c1 k0 Q0]
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) le 3
    have h1 : 1 ≤ Q ^ 6 := one_le_pow₀ hQ
    calc _ ≤ (4 * Q ^ 2) ^ 3 + 1 := by linarith
      _ ≤ 65 * Q ^ 6 := by nlinarith
  · have := t4 s hs
    rwa [show 6 * (2 * Q ^ 2) ^ 3 = 48 * Q ^ 6 by ring] at this
  · have hne := T.nonempty_of_mem_faces hs
    have h2 := fc_bar_of_weak hne (t5 s hs)
    have hbA : bar s ∈ A := t1 ▸ T.convexHull_subset_space hs (bar_mem hne)
    obtain ⟨j, hj⟩ := cell_affine (L := lin D) (b := con D) hH c3 c2
      (g := fun j => ratAff (q j) (B j)) (fun j => continuous_ratAff _ _) c7
      (fun j j' k => ⟨Sum.inl (j, j', k), fun x => by
        have p : (q j : ℝ) ≠ 0 := by exact_mod_cast (c4 j).ne'
        have p' : (q j' : ℝ) ≠ 0 := by exact_mod_cast (c4 j').ne'
        unfold ff ratAff
        rw [lin_apply, div_eq_div_iff p p', ← sub_eq_zero (b := (_ : ℝ) * (q j : ℝ))]
        refine Eq.congr_left ?_
        simp only [D, con, Sum.elim_inl, Fin.sum_univ_three]
        push_cast; ring⟩) (hX _ hbA)
    intro x hx y hy t u ht hu htu
    rw [hj _ (h2 _ (convex_convexHull ℝ _ hx hy ht hu htu)), hj _ (h2 _ hx), hj _ (h2 _ hy)]
    exact ratAff_combo _ _ x y htu
  · have := (t6 s hs v hv).isRat hD
    rwa [show 6 * (2 * Q ^ 2) ^ 3 = 48 * Q ^ 6 by ring] at this
  · obtain ⟨K, k1, k2⟩ := t7 Y hY fun x hx y k => h x hx y (toC k)
    exact ⟨K, fun s hs => ((k1 s).1 hs).1, k2⟩

/-- **The distortion bounds the affine maps**, also on a set that is not in one piece. -/
theorem IsDist.affine_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ℝ} {H : E → F} {A : Set E} {A' : Set F}
    (hH : IsDist R H A A') {X : Set E} (hX : Convex ℝ X) (hXA : X ⊆ A) (ha : AffOn H X) {x y : E}
    (hx : x ∈ X) (hy : y ∈ X) : ‖H x - H y‖ ≤ R * ‖x - y‖ ∧ ‖x - y‖ ≤ R * ‖H x - H y‖ := by
  obtain ⟨κ, _, Q, -, hQ, hp⟩ := hH.pieces
  let p : ℕ → E := fun n => (1 - (1 : ℝ) / (n + 1)) • x + ((1 : ℝ) / (n + 1)) • y
  have t0 : ∀ n : ℕ, 0 ≤ (1 : ℝ) / (n + 1) := fun n => by positivity
  have t1 : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have pX : ∀ n, p n ∈ X := fun n => hX hx hy (sub_nonneg.2 (t1 n)) (t0 n) (by ring)
  choose i hi using fun n => mem_iUnion.1 (hQ.symm.subset (hXA (pX n)))
  -- two points of the segment are in the same piece
  obtain ⟨n, m, hnm, e⟩ := Finite.exists_ne_map_eq_of_infinite i
  have hn := hi n
  have hm := hi m
  rw [← e] at hm
  set d : ℝ := 1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) with hd
  have d0 : 0 < |d| := by
    refine abs_pos.2 fun k => hnm ?_
    have k1 : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := sub_eq_zero.1 k
    rw [one_div, one_div] at k1
    exact_mod_cast (add_right_cancel (inv_injective k1)).symm
  have e1 : p n - p m = d • (x - y) := by
    simp only [p, hd, sub_smul, smul_sub, one_smul]; abel
  have e2 : H (p n) - H (p m) = d • (H x - H y) := by
    have h1 : ∀ n, H (p n) = (1 - (1 : ℝ) / (n + 1)) • H x + ((1 : ℝ) / (n + 1)) • H y := fun n =>
      ha x hx y hy _ _ (sub_nonneg.2 (t1 n)) (t0 n) (by ring)
    rw [h1, h1]; simp only [hd, sub_smul, smul_sub, one_smul]; abel
  have k1 := (hp (i n)).le _ hn _ hm
  have k2 := (hp (i n)).ge _ hn _ hm
  rw [e1, e2, norm_smul, norm_smul, Real.norm_eq_abs, mul_left_comm] at k1 k2
  exact ⟨le_of_mul_le_mul_left k1 d0, le_of_mul_le_mul_left k2 d0⟩

/-- **The constant of the image of a simplex.** -/
theorem ctrl_image {T : SimplicialComplex ℝ (Sp 3)} {H : Sp 3 → Sp 3} {R R₀ : ℝ}
    {A A' : Set (Sp 3)} (hH : IsDist R H A A') (hA : T.space = A) {hi : InjOn H T.space}
    {ha : ∀ s ∈ T.faces, AffOn H (convexHull ℝ (s : Set (Sp 3)))} {s : Finset (Sp 3)}
    (hs : s ∈ T.faces) (hc : Ctrl T R₀ s) [DecidableEq (Sp 3)] :
    Ctrl (imgCx T H hi ha) (R * R₀) (s.image H) := by
  obtain ⟨G, -, hGH, -⟩ := hH.symm
  have R0 := hH.pos
  have sub : convexHull ℝ (s : Set (Sp 3)) ⊆ A := hA ▸ T.convexHull_subset_space hs
  have hV : ∀ v ∈ s, v ∈ convexHull ℝ (s : Set (Sp 3)) := fun v hv => subset_convexHull ℝ _ hv
  have injs : ∀ x ∈ s, ∀ y ∈ s, H x = H y → x = y := fun x hx y hy e =>
    hH.inj (sub (hV x hx)) (sub (hV y hy)) e
  have hs' : s.image H ∈ (imgCx T H hi ha).faces := ⟨s, hs, by congr!⟩
  -- the coordinates of the image
  have co : ∀ x ∈ convexHull ℝ (s : Set (Sp 3)), ∀ v ∈ s,
      coord (imgCx T H hi ha) (H x) (H v) = coord T x v := by
    intro x hx v hv
    have w := coord_weight hs hx
    obtain ⟨M, b, hM⟩ := (ha s hs).exists_linear (convex_convexHull ℝ _)
    have w' : IsWeight (s.image H) (fun u => if u ∈ s.image H then coord T x (G u) else 0)
        (H x) := by
      have val : ∀ v ∈ s, (if H v ∈ s.image H then coord T x (G (H v)) else 0) = coord T x v :=
        fun v hv => by rw [if_pos (Finset.mem_image_of_mem H hv), hGH (sub (hV v hv))]
      refine ⟨fun u => ?_, fun u hu => if_neg hu, ?_, ?_⟩
      · split_ifs
        exacts [w.nonneg _, le_rfl]
      · rw [Finset.sum_image injs, Finset.sum_congr rfl val, w.sum]
      · rw [Finset.sum_image injs, Finset.sum_congr rfl fun v hv => by
          rw [val v hv, hM v (hV v hv), smul_add, ← map_smul], Finset.sum_add_distrib, ← map_sum,
          w.bary, ← Finset.sum_smul, w.sum, one_smul, hM x hx]
    rw [coord_eq hs' w']
    simp only
    rw [if_pos (Finset.mem_image_of_mem H hv), hGH (sub (hV v hv))]
  intro x' hx' y' hy'
  have hull : convexHull ℝ ((s.image H : Finset (Sp 3)) : Set (Sp 3)) =
      H '' convexHull ℝ (s : Set (Sp 3)) := by
    rw [← (ha s hs).hull_image]; congr!
  rw [hull] at hx' hy'
  obtain ⟨x, hx, rfl⟩ := hx'
  obtain ⟨y, hy, rfl⟩ := hy'
  rw [Finset.sum_image injs, Finset.sum_congr rfl fun v hv => by rw [co x hx v hv, co y hy v hv]]
  obtain ⟨h1, h2⟩ := hc x hx y hy
  obtain ⟨k1, k2⟩ := hH.affine_le (convex_convexHull ℝ _) sub (ha s hs) hx hy
  have R₀0 : 0 ≤ R₀ ∨ x = y := by
    by_contra! k
    have a := norm_pos_iff.2 (sub_ne_zero.2 k.2)
    have b := Finset.sum_nonneg fun v (_ : v ∈ s) => abs_nonneg (coord T x v - coord T y v)
    nlinarith
  rcases R₀0 with R₀0 | rfl
  · constructor
    · calc _ ≤ R * ‖x - y‖ := k1
        _ ≤ R * (R₀ * _) := mul_le_mul_of_nonneg_left h1 R0.le
        _ = _ := by ring
    · calc _ ≤ R₀ * ‖x - y‖ := h2
        _ ≤ R₀ * (R * ‖H x - H y‖) := mul_le_mul_of_nonneg_left k2 R₀0
        _ = _ := by ring
  · simp

theorem mul_le_exp_add {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) : x * y ≤ Real.exp (x + y) := by
  rw [Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp x]) (by linarith [Real.add_one_le_exp y]) hy
    (Real.exp_pos _).le

/-- The bound for the number of simplices of the image triangulation. -/
noncomputable def imgN (Q R : ℝ) : ℝ := (65 * Q ^ 6) ^ 4 + 96 * (48 * Q ^ 6) ^ 5 + R

/-- **The image of a controlled triangulation.** The map `H` has controlled coefficients, and `A` is
a union of closed cells of the integral planes `C`. The image of each union of closed cells is a
subcomplex of a triangulation of `A'` that satisfies `Good`. The logarithm of the constant is
at most `imgN Q R`. -/
theorem exists_image_good {Q R : ℝ} (hQ : 1 ≤ Q) {H : Sp 3 → Sp 3} {A A' : Set (Sp 3)}
    (hr : IsRatMap Q H A) (hH : IsDist R H A A') (kA : IsCompact A) (vA : Convex ℝ A)
    (vA' : Convex ℝ A') {σ : Type} [Fintype σ] {C : σ → Fin 4 → ℤ}
    (hC : ∀ i l, |(C i l : ℝ)| ≤ Q) (hσ : (Fintype.card σ : ℝ) ≤ Q)
    (hA : ∀ x ∈ A, ∀ y, Fc (lin C) (con C) y x → y ∈ A) :
    ∃ T₀ T₁ : SimplicialComplex ℝ (Sp 3), T₀.faces.Finite ∧ T₀.space = A ∧ T₁.space = A' ∧
      Good T₁ (imgN Q R) (R * (96 * (48 * Q ^ 6) ^ 5)) ∧
      (∀ s ∈ T₁.faces, ∀ w ∈ s, IsRat (192 * Q ^ 7) w) ∧
      (∀ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T₀.faces →
        ∃ K' : SimplicialComplex ℝ (Sp 3), K'.faces ⊆ T₁.faces ∧ K'.space = H '' K.space) ∧
      ∀ Y ⊆ A, (∀ x ∈ Y, ∀ y, Fc (lin C) (con C) y x → y ∈ Y) →
        ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T₀.faces ∧ K.space = Y := by
  classical
  obtain ⟨T, t1, t2, t3, t4, t5, tr, t6⟩ := exists_adapted_ctrl hQ hr hH.contOn kA vA hC hσ hA
  have inj : InjOn H T.space := t2 ▸ hH.inj
  have sp : (imgCx T H inj t5).space = A' := by rw [imgCx_space, t2, hH.image]
  have R1 := hH.one_le
  have q6 : 1 ≤ Q ^ 6 := one_le_pow₀ hQ
  have b1 : 1 ≤ (65 * Q ^ 6) ^ 4 := one_le_pow₀ (by linarith)
  have b2 : 1 ≤ 96 * (48 * Q ^ 6) ^ 5 := by
    have := one_le_pow₀ (n := 5) (show 1 ≤ 48 * Q ^ 6 by linarith); linarith
  refine ⟨T, imgCx T H inj t5, t1, t2, sp, ⟨imgCx_finite t1, ?_, by unfold imgN; linarith, ?_,
    one_le_mul_of_one_le_of_one_le R1 b2, ?_, ?_⟩, ?_, fun K hK => ?_, t6⟩
  · rw [sp]
    exact isPreconnected_compl_of_convex (hH.image ▸ kA.image_of_continuousOn hH.contOn) vA'
  · have h2 := (Nat.cast_le (α := ℝ)).2 (imgCx_ncard (hi := inj) (ha := t5) t1)
    refine (h2.trans t3).trans ?_
    unfold imgN; linarith
  · exact (mul_le_exp_add (by linarith) (by linarith)).trans
      (Real.exp_le_exp.2 (by unfold imgN; linarith))
  · rintro _ ⟨s, hs, rfl⟩
    have := ctrl_image hH t2 (hi := inj) (ha := t5) hs (t4 s hs)
    convert this
  · rintro _ ⟨s, hs, rfl⟩ w hw
    obtain ⟨v, hv, rfl⟩ :=
      (@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b)) H s w).1 hw
    obtain ⟨κ, _, P, q, B, c1, c2, c3, c4, c5, c6, c7⟩ := hr
    have vA : v ∈ A :=
      t2 ▸ T.convexHull_subset_space hs (subset_convexHull ℝ _ (Finset.mem_coe.2 hv))
    obtain ⟨j, hj⟩ := mem_iUnion.1 (c2 vA)
    rw [c7 j v hj]
    have := (tr s hs v hv).map_ratAff (by linarith) (c4 j) (c5 j) (c6 j)
    rwa [show 4 * Q * (48 * Q ^ 6) = 192 * Q ^ 7 by ring] at this
  · refine ⟨imgCx K H (inj.mono (space_mono hK)) fun s hs => t5 s (hK hs), ?_, imgCx_space⟩
    rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hK hs, rfl⟩

end DetCofPos.Alexander
