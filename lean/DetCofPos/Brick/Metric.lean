import DetCofPos.Brick.Rep
import DetCofPos.Sel.Flag

/-!
# The bricks and the Kuhn triangulation: the constant

A chain of cliques gives a simplex of the subdivided paving, of vertices `qpt s`, and a simplex of
the subdivided Kuhn triangulation, of vertices `bpt s`. The affine map from one onto the other is
bi-Lipschitz with an absolute constant, because there are finitely many chains up to translation.
-/

open Set

namespace DetCofPos.Brick

open Alexander (IsChainF latPt)

/-- A chain of nonempty cliques. -/
def IsCh (c : Finset (Finset Lat)) : Prop := IsChainF c ∧ ∀ s ∈ c, Clq s ∧ s.Nonempty

theorem IsCh.mono {c d : Finset (Finset Lat)} (h : IsCh c) (hd : d ⊆ c) : IsCh d :=
  ⟨h.1.mono hd, fun s hs => h.2 s (hd hs)⟩

theorem IsRep.isCh {c : Finset (Finset Lat)} {a : Finset Lat → ℝ} {p : Sp 3} (h : IsRep c a p) :
    IsCh c := ⟨h.chain, h.clq⟩

theorem exists_inBox (F : Finset Lat) : ∃ n : ℕ, 0 < n ∧ ∀ x ∈ F, Alexander.InBox n x := by
  refine ⟨(F.sup fun x => Finset.univ.sup fun i => (x i).natAbs) + 1, by omega, fun x hx i => ?_⟩
  have h1 := Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)
  have h2 := Finset.le_sup (f := fun x : Lat => Finset.univ.sup fun i => (x i).natAbs) hx
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (h1.trans h2).trans (Nat.le_succ _)

theorem IsCh.exists_flag {c : Finset (Finset Lat)} (h : IsCh c) : ∃ n, 0 < n ∧ IsFlag n c := by
  classical
  obtain ⟨n, hn, H⟩ := exists_inBox (c.biUnion id)
  exact ⟨n, hn, h.1, fun s hs => ⟨(h.2 s hs).2, (h.2 s hs).1, fun x hx =>
    H x (Finset.mem_biUnion.2 ⟨s, hs, hx⟩)⟩⟩

/-! ### Affine independence -/

theorem IsCh.qpt_indep {c : Finset (Finset Lat)} (h : IsCh c) {w : Finset Lat → ℝ}
    (h0 : ∑ s ∈ c, w s = 0) (h1 : ∑ s ∈ c, w s • qpt s = 0) : ∀ s ∈ c, w s = 0 := by
  intro s hs
  have hn : (0 : ℝ) < c.card := by exact_mod_cast Finset.card_pos.2 ⟨s, hs⟩
  set B : ℝ := ∑ s ∈ c, |w s| + 1 with hB
  have hB0 : 0 < B := by
    have := Finset.sum_nonneg fun s (_ : s ∈ c) => abs_nonneg (w s); linarith
  have hw : ∀ t ∈ c, |w t| < B := fun t ht => by
    have := Finset.single_le_sum (f := fun s => |w s|) (fun s _ => abs_nonneg (w s)) ht
    linarith
  set δ : ℝ := (c.card * B)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have e : δ * B = (c.card : ℝ)⁻¹ := by rw [hδ]; field_simp
  have r1 : IsRep c (fun _ => (c.card : ℝ)⁻¹) (∑ s ∈ c, (c.card : ℝ)⁻¹ • qpt s) :=
    ⟨h.1, h.2, fun _ _ => inv_pos.2 hn, by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'], rfl⟩
  have r2 : IsRep c (fun s => (c.card : ℝ)⁻¹ + δ * w s) (∑ s ∈ c, (c.card : ℝ)⁻¹ • qpt s) := by
    refine ⟨h.1, h.2, fun t ht => ?_, ?_, ?_⟩
    · have h2 := (abs_lt.1 (hw t ht)).1
      have := mul_lt_mul_of_pos_left h2 hδ0
      rw [mul_neg, e] at this
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero, r1.sum]
    · rw [Finset.sum_congr rfl fun s _ => by rw [add_smul, mul_smul], Finset.sum_add_distrib,
        ← Finset.smul_sum (r := δ), h1, smul_zero, add_zero]
  have := (r1.unique r2).2 s hs
  have : δ * w s = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left hδ0.ne'

theorem IsCh.bpt_indep {c : Finset (Finset Lat)} (h : IsCh c) {w : Finset Lat → ℝ}
    (h0 : ∑ s ∈ c, w s = 0) (h1 : ∑ s ∈ c, w s • bpt s = 0) : ∀ s ∈ c, w s = 0 := by
  classical
  obtain ⟨n, -, hn⟩ := h.exists_flag
  have inj : ∀ s ∈ c, ∀ t ∈ c, cpt s = cpt t → s = t := fun s _ t _ e => cpt_inj e
  have hw : ∀ s, w (Function.invFun cpt (cpt s)) = w s := fun s => by
    rw [Function.leftInverse_invFun cpt_inj s]
  have key := Alexander.bar_indep (K := Alexander.boxCx n) (c := c.image cpt)
    (fun s hs => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs; exact hn.cpt_mem hu)
    (fun s hs t ht => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ht
      rw [cpt_subset, cpt_subset]; exact h.1 u hu v hv)
    (a := fun s => w (Function.invFun cpt s))
    (by rw [Finset.sum_image inj]; simp only [hw]; exact h0)
    (by rw [Finset.sum_image inj]; simp only [hw]; exact h1)
  intro s hs
  have := key _ (Finset.mem_image_of_mem cpt hs)
  simp only [hw] at this; exact this

/-- A combination with sum `0` is controlled by the same combination of independent points. -/
theorem exists_lin {κ : Type*} (c : Finset κ) (u v : κ → Sp 3)
    (hv : ∀ w : κ → ℝ, ∑ e ∈ c, w e = 0 → ∑ e ∈ c, w e • v e = 0 → ∀ e ∈ c, w e = 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ w : κ → ℝ, ∑ e ∈ c, w e = 0 →
      ‖∑ e ∈ c, w e • u e‖ ≤ R * ‖∑ e ∈ c, w e • v e‖ := by
  classical
  let L : (c → ℝ) →ₗ[ℝ] Sp 3 × ℝ := (Fintype.linearCombination ℝ (fun e : c => v e)).prod
    (Fintype.linearCombination ℝ (fun _ : c => (1 : ℝ)))
  have hL : ∀ w, L w = (∑ e : c, w e • v e, ∑ e : c, w e) := fun w => by
    simp [L, Fintype.linearCombination_apply]
  have hker : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    rw [hL, Prod.mk_eq_zero] at hw
    let w' : κ → ℝ := fun e => if h : e ∈ c then w ⟨e, h⟩ else 0
    have e1 : ∀ e : c, w' e = w e := fun e => by simp [w']
    have := hv w'
      (by rw [← Finset.sum_coe_sort, ← hw.2]; exact Finset.sum_congr rfl fun e _ => e1 e)
      (by rw [← Finset.sum_coe_sort c fun e => w' e • v e, ← hw.1]
          exact Finset.sum_congr rfl fun e _ => by rw [e1])
    funext e
    rw [← e1]; exact this e e.2
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith hker
  refine ⟨(∑ e ∈ c, ‖u e‖) * K, by positivity, fun w h0 => ?_⟩
  have h1 := hK.le_mul_dist (fun e : c => w e) 0
  rw [map_zero, dist_zero_right, dist_zero_right, hL, Finset.sum_coe_sort c w,
    Finset.sum_coe_sort c fun e => w e • v e, h0, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg _)] at h1
  calc ‖∑ e ∈ c, w e • u e‖ ≤ ∑ e ∈ c, ‖w e • u e‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ c, ‖u e‖ * (K * ‖∑ e ∈ c, w e • v e‖) := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (fun e : c => w e) ⟨e, he⟩).trans h1) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-! ### Translations -/

theorem hiC_translate {s : Finset Lat} (h : s.Nonempty) (x : Lat) (i : Fin 3) :
    hiC (s.image (x + ·)) i = hiC s i + ctr x i := by
  obtain ⟨⟨a, ha, ea⟩, h1⟩ := exists_hi h i
  obtain ⟨⟨b, hb, eb⟩, h2⟩ := exists_hi (h.image (x + ·)) i
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
  have k1 := h2 _ (Finset.mem_image_of_mem _ ha)
  have k2 := h1 _ hb'
  simp only [ctr_add] at k1 k2 eb
  omega

theorem loC_translate {s : Finset Lat} (h : s.Nonempty) (x : Lat) (i : Fin 3) :
    loC (s.image (x + ·)) i = loC s i + ctr x i := by
  obtain ⟨⟨a, ha, ea⟩, h1⟩ := exists_lo h i
  obtain ⟨⟨b, hb, eb⟩, h2⟩ := exists_lo (h.image (x + ·)) i
  obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
  have k1 := h2 _ (Finset.mem_image_of_mem _ ha)
  have k2 := h1 _ hb'
  simp only [ctr_add] at k1 k2 eb
  omega

theorem qpt_translate {s : Finset Lat} (h : s.Nonempty) (x : Lat) :
    qpt (s.image (x + ·)) = qpt s + fun i => (ctr x i : ℝ) := by
  funext i
  simp only [qpt, Pi.add_apply, hiC_translate h, loC_translate h]
  push_cast; ring

theorem bpt_eq_sum (s : Finset Lat) : bpt s = ∑ z ∈ s, (s.card : ℝ)⁻¹ • latPt z := by
  rw [bpt, Alexander.bar, cpt, Finset.sum_map, Finset.card_map]; rfl

theorem bpt_translate {s : Finset Lat} (h : s.Nonempty) (x : Lat) :
    bpt (s.image (x + ·)) = bpt s + latPt x := by
  have h0 : (s.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  have e : ∀ z, latPt (x + z) = latPt z + latPt x := fun z => by
    funext i; simp only [latPt, Pi.add_apply]; push_cast; ring
  rw [bpt_eq_sum, bpt_eq_sum, Finset.sum_image fun a _ b _ h => add_left_cancel h,
    Finset.card_image_of_injective _ (add_right_injective x)]
  simp only [e, smul_add]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ h0, one_smul]

theorem corS_eq (x : Lat) (e : Finset (Fin 8)) : corS x e = (corS 0 e).image (x + ·) := by
  simp only [corS, Finset.image_image, zero_add]; rfl

/-- A chain of cliques is a translate of a chain of sets of corners. -/
theorem IsCh.exists_cor {c : Finset (Finset Lat)} (h : IsCh c) :
    ∃ (x : Lat) (k : Finset (Finset (Fin 8))), c = k.image (corS x) := by
  classical
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ∅, by simp⟩
  obtain ⟨m, hm, hmax⟩ := h.1.exists_max hne
  obtain ⟨x, e, -, he, -⟩ := (h.2 m hm).1.exists_corS (h.2 m hm).2
  have key : ∀ s ∈ c, corS x (Finset.univ.filter fun i => x + cor i ∈ s) = s := by
    intro s hs
    ext y
    simp only [corS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hy
      have h1 := hmax s hs hy
      rw [he] at h1
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
      exact ⟨i, hy, rfl⟩
  refine ⟨x, c.image fun s => Finset.univ.filter fun i => x + cor i ∈ s, ?_⟩
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := c)]
  exact Finset.image_congr fun s hs => (key s hs).symm

theorem corS_injective (x : Lat) : Function.Injective (corS x) := fun c d h => by
  ext i; rw [← mem_corS (x := x), h, mem_corS]

/-- **The constant.** -/
theorem exists_const : ∃ R : ℝ, 1 ≤ R ∧ ∀ c, IsCh c → ∀ w : Finset Lat → ℝ, ∑ s ∈ c, w s = 0 →
    ‖∑ s ∈ c, w s • bpt s‖ ≤ R * ‖∑ s ∈ c, w s • qpt s‖ ∧
    ‖∑ s ∈ c, w s • qpt s‖ ≤ R * ‖∑ s ∈ c, w s • bpt s‖ := by
  classical
  have one : ∀ k : Finset (Finset (Fin 8)), ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Lat, IsCh (k.image (corS x)) →
      ∀ w : Finset Lat → ℝ, ∑ s ∈ k.image (corS x), w s = 0 →
      ‖∑ s ∈ k.image (corS x), w s • bpt s‖ ≤ R * ‖∑ s ∈ k.image (corS x), w s • qpt s‖ ∧
      ‖∑ s ∈ k.image (corS x), w s • qpt s‖ ≤ R * ‖∑ s ∈ k.image (corS x), w s • bpt s‖ := by
    intro k
    by_cases hk : ∃ y, IsCh (k.image (corS y))
    swap
    · exact ⟨0, le_rfl, fun x hx => absurd ⟨x, hx⟩ hk⟩
    obtain ⟨y, hy⟩ := hk
    have ne : ∀ e ∈ k, (corS 0 e).Nonempty := fun e he => by
      have := (hy.2 _ (Finset.mem_image_of_mem _ he)).2
      rw [corS_eq] at this; exact Finset.image_nonempty.1 this
    have sm : ∀ (x : Lat) (w : Finset Lat → ℝ),
        ∑ s ∈ k.image (corS x), w s = ∑ e ∈ k, w (corS x e) :=
      fun x w => Finset.sum_image fun a _ b _ h => corS_injective x h
    have sq : ∀ (x : Lat) (w : Finset Lat → ℝ), ∑ s ∈ k.image (corS x), w s = 0 →
        ∑ s ∈ k.image (corS x), w s • qpt s = ∑ e ∈ k, w (corS x e) • qpt (corS 0 e) := by
      intro x w h0
      rw [sm] at h0
      rw [Finset.sum_image fun a _ b _ h => corS_injective x h]
      rw [Finset.sum_congr rfl fun e he => by rw [corS_eq x e, qpt_translate (ne e he), smul_add,
        ← corS_eq], Finset.sum_add_distrib, ← Finset.sum_smul, h0, zero_smul, add_zero]
    have sb : ∀ (x : Lat) (w : Finset Lat → ℝ), ∑ s ∈ k.image (corS x), w s = 0 →
        ∑ s ∈ k.image (corS x), w s • bpt s = ∑ e ∈ k, w (corS x e) • bpt (corS 0 e) := by
      intro x w h0
      rw [sm] at h0
      rw [Finset.sum_image fun a _ b _ h => corS_injective x h]
      rw [Finset.sum_congr rfl fun e he => by rw [corS_eq x e, bpt_translate (ne e he), smul_add,
        ← corS_eq], Finset.sum_add_distrib, ← Finset.sum_smul, h0, zero_smul, add_zero]
    -- weights on the types
    have back : ∀ w : Finset (Fin 8) → ℝ, ∀ e, (w ∘ Function.invFun (corS y)) (corS y e) = w e :=
      fun w e => congrArg w (Function.leftInverse_invFun (corS_injective y) e)
    obtain ⟨R₁, r1, h1⟩ := exists_lin k (fun e => bpt (corS 0 e)) (fun e => qpt (corS 0 e))
      (fun w h0 h1 e he => by
        have h0' : ∑ s ∈ k.image (corS y), (w ∘ Function.invFun (corS y)) s = 0 := by
          rw [sm]; simp only [back]; exact h0
        rw [← back w e]
        refine hy.qpt_indep h0' ?_ _ (Finset.mem_image_of_mem _ he)
        rw [sq y _ h0']; simp only [back]; exact h1)
    obtain ⟨R₂, r2, h2⟩ := exists_lin k (fun e => qpt (corS 0 e)) (fun e => bpt (corS 0 e))
      (fun w h0 h1 e he => by
        have h0' : ∑ s ∈ k.image (corS y), (w ∘ Function.invFun (corS y)) s = 0 := by
          rw [sm]; simp only [back]; exact h0
        rw [← back w e]
        refine hy.bpt_indep h0' ?_ _ (Finset.mem_image_of_mem _ he)
        rw [sb y _ h0']; simp only [back]; exact h1)
    refine ⟨max R₁ R₂, r1.trans (le_max_left _ _), fun x _ w h0 => ?_⟩
    rw [sq x w h0, sb x w h0]
    rw [sm] at h0
    exact ⟨(h1 _ h0).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      (h2 _ h0).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  choose R hR H using one
  obtain ⟨B, hB⟩ := (Set.finite_range R).bddAbove
  refine ⟨max 1 B, le_max_left _ _, fun c hc w h0 => ?_⟩
  obtain ⟨x, k, rfl⟩ := hc.exists_cor
  obtain ⟨h1, h2⟩ := H k x hc w h0
  have h3 : R k ≤ max 1 B := (hB ⟨k, rfl⟩).trans (le_max_right _ _)
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))⟩

end DetCofPos.Brick
