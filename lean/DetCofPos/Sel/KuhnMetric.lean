import DetCofPos.Sel.SurfCx
import DetCofPos.Alexander.SphereCut
import DetCofPos.Alexander.Unit
import DetCofPos.Annulus.Statement

/-!
# The metric constant of the Kuhn triangulations

* `unitComparable_of_ctrl`: a control in the sense of `Ctrl` gives a control in the sense of
  `UnitComparable`.
* `UnitComparable.affine`: the effect of a homothety and of a translation.
* `cubeCx_translate`, `exists_kuhn_card`: translation to the cube `[-1, 1]³`, and the number of
  simplices.
* `exists_kuhn_metric`: one constant for all the simplices of the Kuhn triangulations of the cubes
  `[-n, n]³` and of their barycentric subdivisions. Up to a translation, there are finitely many
  simplices. The constant is not computed.

This is a part of step (B6) of the proof without the theorem of Bing.
-/

open Set Metric Geometry

namespace DetCofPos

theorem unitComparable_of_ctrl {K : SimplicialComplex ℝ (Sp 3)} {s : Finset (Sp 3)} {R : ℝ}
    (hR : 1 ≤ R) (hs : s ∈ K.faces) (h : Alexander.Ctrl K R s) : UnitComparable s (16 * R) := by
  classical
  intro w w' x x' b b'
  have wt : ∀ {w : Sp 3 → ℝ} {x : Sp 3}, IsBary s w x → ∀ v ∈ s, coord K x v = w v := by
    intro w x b v hv
    have : IsWeight s (fun v => if v ∈ s then w v else 0) x := by
      refine ⟨fun v => ?_, fun v hv => if_neg hv, ?_, ?_⟩
      · split_ifs with h
        · exact b.1 v h
        · exact le_rfl
      · rw [← b.2.1]; exact Finset.sum_congr rfl fun v hv => if_pos hv
      · rw [← b.2.2]; exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]
    rw [coord_eq hs this]; exact if_pos hv
  obtain ⟨h1, h2⟩ := h x b.mem x' b'.mem
  have e : ∑ v ∈ s, |coord K x v - coord K x' v| = ∑ v ∈ s, |w v - w' v| :=
    Finset.sum_congr rfl fun v hv => by rw [wt b v hv, wt b' v hv]
  rw [e] at h1 h2
  set D := simplexDist s w w' with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have h3 : D ≤ ∑ v ∈ s, |w v - w' v| := simplexDist_le_sum s w w'
  have h4 : ∑ v ∈ s, |w v - w' v| ≤ 8 * D := by
    calc ∑ v ∈ s, |w v - w' v| ≤ ∑ _v ∈ s, 2 * D :=
          Finset.sum_le_sum fun v hv => abs_sub_le_simplexDist hv
      _ = s.card * (2 * D) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (2 * D) := by
          have : (s.card : ℝ) ≤ 4 := by exact_mod_cast card_le_four hs
          gcongr
      _ = 8 * D := by ring
  have h5 : eN (x - x') ≤ 2 * ‖x - x'‖ := eN_le_two_of_abs fun i => norm_le_pi_norm (x - x') i
  have hE := eN_nonneg (x - x')
  constructor
  · rw [inv_mul_le_iff₀ (by linarith)]
    calc D ≤ _ := h3
      _ ≤ R * ‖x - x'‖ := h2
      _ ≤ R * eN (x - x') := by gcongr; exact norm_le_eN _
      _ ≤ _ := by nlinarith
  · calc _ ≤ _ := h5
      _ ≤ 2 * (R * ∑ v ∈ s, |w v - w' v|) := by gcongr
      _ ≤ 2 * (R * (8 * D)) := by gcongr
      _ = _ := by ring

/-- The metric constant after a homothety and a translation. -/
theorem UnitComparable.affine [DecidableEq (Sp 3)] {s : Finset (Sp 3)} {Λ Λ' c : ℝ}
    (h : UnitComparable s Λ) (hΛ : 0 < Λ) (hc : 0 < c) (h1 : Λ ≤ Λ' * c) (h2 : Λ * c ≤ Λ')
    (a : Sp 3) : UnitComparable (s.image fun x => c • x + a) Λ' := by
  have inj : Function.Injective fun x : Sp 3 => c • x + a := fun x y e =>
    smul_right_injective _ hc.ne' (add_right_cancel e)
  have hΛ' : 0 < Λ' := lt_of_lt_of_le (by positivity) h2
  have back : ∀ {w : Sp 3 → ℝ} {x : Sp 3}, IsBary (s.image fun x => c • x + a) w x →
      ∃ y, x = c • y + a ∧ IsBary s (fun v => w (c • v + a)) y := by
    rintro w x ⟨b0, b1, b2⟩
    rw [Finset.sum_image fun _ _ _ _ e => inj e] at b1 b2
    refine ⟨∑ v ∈ s, w (c • v + a) • v, ?_, fun v hv => b0 _ (Finset.mem_image_of_mem _ hv), b1,
      rfl⟩
    rw [← b2, Finset.smul_sum]
    simp only [smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, b1, one_smul]
    congr 1
    exact Finset.sum_congr rfl fun v _ => smul_comm _ _ _
  intro w w' x x' b b'
  obtain ⟨y, rfl, hy⟩ := back b
  obtain ⟨y', rfl, hy'⟩ := back b'
  have e : simplexDist (s.image fun x => c • x + a) w w' =
      simplexDist s (fun v => w (c • v + a)) fun v => w' (c • v + a) := by
    unfold simplexDist
    rw [Finset.sum_image fun _ _ _ _ e => inj e]
  obtain ⟨k1, k2⟩ := h _ _ y y' hy hy'
  rw [e, show c • y + a - (c • y' + a) = c • (y - y') by module, eN_smul, abs_of_pos hc]
  set D := simplexDist s (fun v => w (c • v + a)) fun v => w' (c • v + a) with hD
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hE := eN_nonneg (y - y')
  rw [inv_mul_le_iff₀ hΛ] at k1
  rw [inv_mul_le_iff₀ hΛ']
  constructor
  · calc D ≤ Λ * eN (y - y') := k1
      _ ≤ Λ' * c * eN (y - y') := by gcongr
      _ = _ := by ring
  · calc _ ≤ c * (Λ * D) := by gcongr
      _ = Λ * c * D := by ring
      _ ≤ _ := by gcongr

/-- The translate of a clique. -/
theorem cpt_translate [DecidableEq (Sp 3)] (s : Finset Lat) (p : Lat) :
    cpt s = (cpt (s.image fun x => x - p)).image fun x => (1 : ℝ) • x + Alexander.latPt p := by
  ext v
  simp only [cpt, Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk, one_smul]
  have e : ∀ x : Lat, Alexander.latPt (x - p) + Alexander.latPt p = Alexander.latPt x := fun x => by
    funext i; simp [Alexander.latPt]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, e x⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, (e x).symm⟩

theorem bpt_translate {s : Finset Lat} (hs : s.Nonempty) (p : Lat) :
    bpt s = (1 : ℝ) • bpt (s.image fun x => x - p) + Alexander.latPt p := by
  classical
  have inj : Function.Injective fun x : Sp 3 => (1 : ℝ) • x + Alexander.latPt p := fun x y e => by
    simpa using e
  have hc : (cpt (s.image fun x => x - p)).Nonempty := (hs.image _).map
  have h0 : ((cpt (s.image fun x => x - p)).card : ℝ) ≠ 0 := by exact_mod_cast hc.card_pos.ne'
  rw [bpt, cpt_translate s p, Alexander.bar, Finset.card_image_of_injective _ inj,
    Finset.sum_image fun _ _ _ _ e => inj e, bpt, Alexander.bar]
  simp only [one_smul, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- A clique has a translate in the cube `[-1, 1]³`. -/
theorem exists_base {s : Finset Lat} (hs : s.Nonempty) (hc : Clq s) :
    ∃ p : Lat, (∀ i, ∃ x ∈ s, p i = x i) ∧ ∀ x ∈ s, ∀ i, 0 ≤ (x - p) i ∧ (x - p) i ≤ 1 := by
  refine ⟨fun i => s.inf' hs fun x => x i, fun i => Finset.exists_mem_eq_inf' hs fun x : Lat => x i,
    fun x hx i => ?_⟩
  obtain ⟨y, hy, e⟩ := Finset.exists_mem_eq_inf' hs fun x : Lat => x i
  have h1 := Finset.inf'_le (fun x : Lat => x i) hx
  have h2 : x i ≤ y i + 1 := by
    rcases hc x hx y hy with h | h <;> rcases h i with h | h <;> omega
  simp only [Pi.sub_apply]
  rw [e] at h1 ⊢
  constructor <;> omega

theorem Clq.translate {s : Finset Lat} (hc : Clq s) (p : Lat) : Clq (s.image fun x => x - p) := by
  intro x hx y hy
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
  have key : ∀ {x y : Lat}, Step x y → Step (x - p) (y - p) := fun h k => by
    have := h k
    simp only [Pi.sub_apply]; omega
  exact (hc x hx' y hy').imp key key

theorem cpt_translate_mem {s : Finset Lat} {p : Lat} (hne : s.Nonempty) (hc : Clq s)
    (hp : ∀ x ∈ s, ∀ i, 0 ≤ (x - p) i ∧ (x - p) i ≤ 1) :
    cpt (s.image fun x => x - p) ∈ (Alexander.boxCx 1).faces :=
  Alexander.mem_boxCx.2 ⟨_, hne.image _, hc.translate p, fun z hz i => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have := hp x hx i
    rw [abs_le]; push_cast; constructor <;> omega, rfl⟩

/-- **Up to a translation, a simplex of the subdivision is in the cube `[-1, 1]³`.** -/
theorem cubeCx_translate [DecidableEq (Sp 3)] {n : ℕ} {t : Finset (Sp 3)}
    (ht : t ∈ (cubeCx n).faces) : ∃ p : Lat, Alexander.InBox n p ∧ ∃ t' ∈ (cubeCx 1).faces,
      t = t'.image fun x => (1 : ℝ) • x + Alexander.latPt p := by
  obtain ⟨c, c1, c2, c3, rfl⟩ := Alexander.mem_sdCx.1 ht
  obtain ⟨m, hm, hmax⟩ := c3.exists_max c1
  have h3 : ∀ u ∈ c, ∃ d : Finset Lat, d.Nonempty ∧ Clq d ∧ u = cpt d ∧
      ∀ z ∈ d, Alexander.InBox n z := fun u hu => by
    obtain ⟨d, d1, d2, d3, e⟩ := Alexander.mem_boxCx.1 (c2 u hu); exact ⟨d, d1, d2, e, d3⟩
  choose! g g1 g2 g3 g4 using h3
  obtain ⟨p, hp0, hp⟩ := exists_base (g1 m hm) (g2 m hm)
  have hsub : ∀ u ∈ c, g u ⊆ g m := fun u hu => by
    rw [← cpt_subset, ← g3 u hu, ← g3 m hm]; exact hmax u hu
  refine ⟨p, fun i => ?_, c.image fun u => bpt ((g u).image fun x => x - p), ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := hp0 i
    rw [e]; exact g4 m hm x hx i
  · have e : (c.image fun u => bpt ((g u).image fun x => x - p)) =
        (c.image fun u => (g u).image fun x => x - p).image bpt := by
      rw [Finset.image_image]; rfl
    rw [e]
    convert chain_mem (n := 1) (c := c.image fun u => (g u).image fun x => x - p) (c1.image _)
      (fun s hs => ?_) fun s hs t ht => ?_ using 1
    · congr!
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
      exact cpt_translate_mem (g1 u hu) (g2 u hu) fun x hx => hp x (hsub u hu hx)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      refine (c3 u hu v hv).imp (fun h => Finset.image_subset_image ?_)
        fun h => Finset.image_subset_image ?_
      · rw [← cpt_subset, ← g3 u hu, ← g3 v hv]; exact h
      · rw [← cpt_subset, ← g3 u hu, ← g3 v hv]; exact h
  · rw [Finset.image_image]
    refine Finset.image_congr fun u hu => ?_
    rw [Function.comp, ← bpt_translate (g1 u hu), bpt, ← g3 u hu]

/-- **The number of simplices is at most cubic.** -/
theorem exists_kuhn_card : ∃ c : ℕ, ∀ n : ℕ, (cubeCx n).faces.ncard ≤ c * (2 * n + 1) ^ 3 := by
  classical
  have h1 := Alexander.sdCx_finite (Alexander.boxCx_finite 1)
  refine ⟨(cubeCx 1).faces.ncard, fun n => ?_⟩
  let B : Finset Lat := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n
  have hB : B.card = (2 * n + 1) ^ 3 := by
    simp only [B, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1; omega
  have sub : (cubeCx n).faces ⊆ ↑((h1.toFinset ×ˢ B).image fun q =>
      q.1.image fun x => (1 : ℝ) • x + Alexander.latPt q.2) := fun t ht => by
    obtain ⟨p, hp, t', ht', e⟩ := cubeCx_translate ht
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(t', p), Finset.mem_product.2
      ⟨h1.mem_toFinset.2 ht', Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hp i))⟩,
      e.symm⟩)
  refine (ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [ncard_coe_finset]
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, hB, ncard_eq_toFinset_card _ h1]

/-- **One metric constant for all the Kuhn triangulations and their subdivisions.** -/
theorem exists_kuhn_metric : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ n : ℕ,
    (∀ s ∈ (Alexander.boxCx n).faces, UnitComparable s Λ) ∧
      ∀ s ∈ (cubeCx n).faces, UnitComparable s Λ := by
  classical
  obtain ⟨R, hR, h1⟩ := Alexander.exists_ctrl (Alexander.boxCx_finite 1)
  obtain ⟨R', hR', h2⟩ := Alexander.exists_ctrl (Alexander.sdCx_finite (Alexander.boxCx_finite 1))
  have hΛ : 1 ≤ 16 * max R R' := by linarith [le_max_left R R']
  have k1 : ∀ s ∈ (Alexander.boxCx 1).faces, UnitComparable s (16 * max R R') := fun s hs =>
    UnitComparable.mono (by linarith) (unitComparable_of_ctrl hR hs (h1 s hs))
      (by gcongr; exact le_max_left _ _)
  have k2 : ∀ s ∈ (cubeCx 1).faces, UnitComparable s (16 * max R R') := fun s hs =>
    UnitComparable.mono (by linarith) (unitComparable_of_ctrl hR' hs (h2 s hs))
      (by gcongr; exact le_max_right _ _)
  have mv : ∀ {s : Finset (Sp 3)}, UnitComparable s (16 * max R R') → ∀ a : Sp 3,
      UnitComparable (s.image fun x => (1 : ℝ) • x + a) (16 * max R R') := fun h a =>
    h.affine (by linarith) one_pos (by rw [mul_one]) (by rw [mul_one]) a
  refine ⟨16 * max R R', hΛ, fun n => ⟨fun s hs => ?_, fun t ht => ?_⟩⟩
  · obtain ⟨c, c1, c2, -, rfl⟩ := Alexander.mem_boxCx.1 hs
    obtain ⟨p, -, hp⟩ := exists_base c1 c2
    have := mv (k1 _ (cpt_translate_mem c1 c2 hp)) (Alexander.latPt p)
    rwa [← cpt_translate] at this
  · obtain ⟨p, -, t', ht', rfl⟩ := cubeCx_translate ht
    exact mv (k2 _ ht') (Alexander.latPt p)

end DetCofPos
