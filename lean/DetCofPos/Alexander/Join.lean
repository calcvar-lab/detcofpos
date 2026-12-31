import DetCofPos.Alexander.RatWt

/-!
# Joining two homeomorphisms of a square

Lemma 4.2 of [Alex]. Let `u` and `v` be two piecewise affine homeomorphisms of a square `C` that
preserve each side. There is a homeomorphism of `C × [a, b]` that preserves the height and is equal
to `u` at the height `a` and to `v` at the height `b`.

* `box`: the points with `|x k - p k| ≤ ρ k` for `k` in `I`, and `x k = p k` for the other `k`.
* `coneBody_box`: a box is a cone body, seen from its centre.
* `join_lemma`: the lemma. The distortion is at most `36 * M ^ 2 * D`, where `M` bounds the two
  ratios of the half-side of `C` and the half-height.

Differences with the note. The map is a cone on each lateral face, then on `C × [a, b]`. The
rectangles are not triangulated. The bound is linear in `D`. The corners are not in the assumptions:
they are fixed because the sides are preserved.
-/

open Set Metric

namespace DetCofPos.Alexander

variable {p o ρ : Sp 3} {I : Finset (Fin 3)} {Λ Δ : ℝ}

/-- The box with centre `p`, half-sides `ρ k` and free coordinates `I`. -/
def box (p ρ : Sp 3) (I : Finset (Fin 3)) : Set (Sp 3) :=
  {x | (∀ k ∈ I, |x k - p k| ≤ ρ k) ∧ ∀ k ∉ I, x k = p k}

/-- The affine functions that define the faces of a box. -/
noncomputable def boxFam (p ρ : Sp 3) (I : Finset (Fin 3)) (i : {k // k ∈ I} × Bool) (x : Sp 3) :
    ℝ := sg i.2 * (x i.1 - p i.1) / ρ i.1

/-- The functions of a box have rational coefficients. -/
theorem boxFam_rat {Q : ℝ} (hQ : 1 ≤ Q) {kp kρ : ℕ} (hp : ∀ l, Wt Q kp (p l))
    (hρ' : ∀ l, Wt Q kρ (ρ l)) (i : {k // k ∈ I} × Bool) :
    ∃ c : Fin 4 → ℝ, (∀ l, Wt Q (kp + kρ + 1) (c l)) ∧
      ∀ x : Sp 3, boxFam p ρ I i x = affFn c x := by
  obtain ⟨c, hc, e⟩ := exists_affFn_coord hQ (k := kp + kρ + 1) i.1.1 (α := sg i.2 / ρ i.1)
    (β := -(sg i.2 * p i.1 / ρ i.1)) (((Wt.sg hQ i.2).div (hρ' i.1)).mono hQ (by omega))
    ((((Wt.sg hQ i.2).mul (hp i.1)).div (hρ' i.1)).neg.mono hQ (by omega))
  refine ⟨c, hc, fun x => ?_⟩
  rw [← e]
  unfold boxFam
  ring

theorem face_box (hρ : ∀ k, 0 < ρ k) (i : {k // k ∈ I} × Bool) :
    faceOf (box p ρ I) (boxFam p ρ I) i = {x ∈ box p ρ I | x i.1 = p i.1 + sg i.2 * ρ i.1} := by
  ext x
  refine and_congr_right fun _ => ?_
  unfold boxFam
  rw [div_eq_one_iff_eq (hρ _).ne']
  rcases sg_cases i.2 with h | h <;> rw [h] <;> constructor <;> intro h <;> linarith

theorem isCompact_box (p ρ : Sp 3) (I : Finset (Fin 3)) : IsCompact (box p ρ I) := by
  refine (isCompact_Icc (a := fun k => p k - |ρ k|) (b := fun k => p k + |ρ k|)).of_isClosed_subset
    ?_ fun x hx => ?_
  · have e : box p ρ I = (⋂ k ∈ I, {x : Sp 3 | |x k - p k| ≤ ρ k}) ∩ ⋂ k ∉ I, {x | x k = p k} := by
      ext x; simp only [box, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact (isClosed_biInter fun k _ => isClosed_le ((continuous_apply k).sub
      continuous_const).abs continuous_const).inter (isClosed_biInter fun k _ =>
        isClosed_eq (continuous_apply k) continuous_const)
  · have h : ∀ k, |x k - p k| ≤ |ρ k| := fun k => by
      by_cases hk : k ∈ I
      · exact (hx.1 k hk).trans (le_abs_self _)
      · rw [hx.2 k hk, sub_self, abs_zero]; exact abs_nonneg _
    exact ⟨fun k => by linarith [(abs_le.1 (h k)).1], fun k => by linarith [(abs_le.1 (h k)).2]⟩

theorem convex_box (p ρ : Sp 3) (I : Finset (Fin 3)) : Convex ℝ (box p ρ I) := by
  rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ α β hα hβ hαβ
  obtain rfl : β = 1 - α := by linarith
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · change |α * x k + (1 - α) * y k - p k| ≤ _
    have a1 := abs_le.1 (h1 k hk)
    have a2 := abs_le.1 (h3 k hk)
    rw [abs_le]; constructor <;> nlinarith
  · change α * x k + (1 - α) * y k = p k
    rw [h2 k hk, h4 k hk]; ring

/-- **A box, seen from its centre.** -/
theorem coneBody_box (hρ : ∀ k, 0 < ρ k) (hΛ : ∀ k, 1 / ρ k ≤ Λ) (hΔ : ∀ k, ρ k ≤ Δ) :
    ConeBody (box p ρ I) p (boxFam p ρ I) Λ Δ := by
  have hΔ0 : 0 ≤ Δ := (hρ 0).le.trans (hΔ 0)
  have le1 : ∀ i, ∀ x ∈ box p ρ I, boxFam p ρ I i x ≤ 1 := by
    rintro ⟨⟨k, hk⟩, ε⟩ x hx
    have h := abs_le.1 (hx.1 k hk)
    change sg ε * (x k - p k) / ρ k ≤ 1
    rw [div_le_one (hρ k)]
    rcases sg_cases ε with e | e <;> rw [e] <;> linarith
  refine ⟨isCompact_box _ _ _, convex_box _ _ _, ⟨fun k _ => ?_, fun _ _ => rfl⟩, fun x hx => ?_,
    fun i => ?_, le1, ?_, ?_, ?_⟩
  · rw [sub_self, abs_zero]; exact (hρ k).le
  · rw [pi_norm_le_iff_of_nonneg hΔ0]
    intro k
    by_cases hk : k ∈ I
    · exact (hx.1 k hk).trans (hΔ k)
    · rw [Pi.sub_apply, hx.2 k hk, sub_self, norm_zero]; exact hΔ0
  · unfold boxFam; rw [sub_self, mul_zero, zero_div]
  · rintro ⟨⟨k, hk⟩, ε⟩ x _ y _ α β _ _ hαβ
    obtain rfl : β = 1 - α := by linarith
    change sg ε * (α * x k + (1 - α) * y k - p k) / ρ k =
      α * (sg ε * (x k - p k) / ρ k) + (1 - α) * (sg ε * (y k - p k) / ρ k)
    ring
  · rintro ⟨⟨k, hk⟩, ε⟩ x _ y _
    change |sg ε * (x k - p k) / ρ k - sg ε * (y k - p k) / ρ k| ≤ _
    have e : sg ε * (x k - p k) / ρ k - sg ε * (y k - p k) / ρ k =
      sg ε * (1 / ρ k * (x k - y k)) := by ring
    have h1 : |sg ε| = 1 := by rcases sg_cases ε with e | e <;> rw [e] <;> norm_num
    rw [e, abs_mul, h1, one_mul, abs_mul, abs_of_pos (one_div_pos.2 (hρ k))]
    exact mul_le_mul (hΛ k) (norm_le_pi_norm (x - y) k) (abs_nonneg _)
      ((one_div_pos.2 (hρ k)).le.trans (hΛ k))
  · intro x hx hxp
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hxp
    have hkI : k ∈ I := by by_contra h; exact hk (hx.2 k h)
    have : Nonempty ({k // k ∈ I} × Bool) := ⟨(⟨k, hkI⟩, true)⟩
    obtain ⟨i, -, hi⟩ := (Finset.univ : Finset ({k // k ∈ I} × Bool)).exists_max_image
      (fun i => boxFam p ρ I i x) Finset.univ_nonempty
    set t := boxFam p ρ I i x with ht
    have hi : ∀ (l) (hl : l ∈ I) (ε), sg ε * (x l - p l) ≤ t * ρ l := fun l hl ε => by
      have : sg ε * (x l - p l) / ρ l ≤ t := hi (⟨l, hl⟩, ε) (Finset.mem_univ _)
      rwa [div_le_iff₀ (hρ l)] at this
    have habs : ∀ l ∈ I, |x l - p l| ≤ t * ρ l := fun l hl => by
      have h1 := hi l hl true
      have h2 := hi l hl false
      simp only [sg, if_true, one_mul, Bool.false_eq_true, if_false] at h1 h2
      rw [abs_le]; constructor <;> linarith
    have t0 : 0 < t := by
      have h1 := (abs_pos.2 (sub_ne_zero.2 hk)).trans_le (habs k hkI)
      exact pos_of_mul_pos_left h1 (hρ k).le
    have hy : ∀ l, (p + t⁻¹ • (x - p)) l - p l = t⁻¹ * (x l - p l) := fun l => by
      change p l + t⁻¹ * (x l - p l) - p l = _; ring
    refine ⟨t, t0, le1 i x hx, p + t⁻¹ • (x - p), ⟨fun l hl => ?_, fun l hl => ?_⟩, ⟨i, ?_⟩, ?_⟩
    · rw [hy, abs_mul, abs_of_pos (inv_pos.2 t0), inv_mul_le_iff₀ t0]; exact habs l hl
    · have := hy l
      rw [hx.2 l hl, sub_self, mul_zero] at this
      linarith
    · have e : sg i.2 * (x i.1 - p i.1) / ρ i.1 = t := rfl
      change sg i.2 * ((p + t⁻¹ • (x - p)) i.1 - p i.1) / ρ i.1 = 1
      rw [hy]
      calc _ = t⁻¹ * (sg i.2 * (x i.1 - p i.1) / ρ i.1) := by ring
        _ = 1 := by rw [e, inv_mul_cancel₀ t0.ne']
    · rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ t0.ne', one_smul, add_sub_cancel]

/-- The face `x k = o k ± ρ k` of the box with centre `o`. -/
def side (o ρ : Sp 3) (k : Fin 3) (ε : Bool) : Set (Sp 3) :=
  {x ∈ box o ρ Finset.univ | x k = o k + sg ε * ρ k}

theorem side_eq (hρ : ∀ k, 0 < ρ k) (k : Fin 3) (ε : Bool) :
    side o ρ k ε = box (Function.update o k (o k + sg ε * ρ k)) ρ (Finset.univ.erase k) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_⟩
    · rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]; exact h1.1 l (Finset.mem_univ l)
    · obtain rfl : l = k := by
        by_contra h; exact hl (Finset.mem_erase.2 ⟨h, Finset.mem_univ l⟩)
      rw [Function.update_self]; exact h2
  · rintro ⟨h1, h2⟩
    have hk : x k = o k + sg ε * ρ k := by
      rw [h2 k (Finset.notMem_erase _ _), Function.update_self]
    refine ⟨⟨fun l _ => ?_, fun l hl => absurd (Finset.mem_univ l) hl⟩, hk⟩
    by_cases h : l = k
    · subst h
      rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos (hρ l)]
      rcases sg_cases ε with e | e <;> rw [e] <;> norm_num
    · have := h1 l (Finset.mem_erase.2 ⟨h, Finset.mem_univ l⟩)
      rwa [Function.update_of_ne h] at this

/-- What is needed of the map on the boundary: it preserves the height and each side, it is
injective, it is the identity on the vertical edges and it is controlled on the two bases. -/
structure EdgeMap (o ρ : Sp 3) (D : ℝ) (g : Sp 3 → Sp 3) : Prop where
  maps : ∀ x ∈ box o ρ Finset.univ, g x ∈ box o ρ Finset.univ
  height : ∀ x ∈ box o ρ Finset.univ, g x 2 = x 2
  sides : ∀ x ∈ box o ρ Finset.univ, ∀ k ε,
    g x k = o k + sg ε * ρ k ↔ x k = o k + sg ε * ρ k
  inj : InjOn g (box o ρ Finset.univ)
  edge : ∀ x ∈ box o ρ Finset.univ, (∃ ε, x 0 = o 0 + sg ε * ρ 0) →
    (∃ ε, x 1 = o 1 + sg ε * ρ 1) → g x = x
  base : ∀ ε, IsDist D g (side o ρ 2 ε) (side o ρ 2 ε)

theorem isClosed_level (k : Fin 3) (z : ℝ) : IsClosed {x : Sp 3 | x k = z} :=
  isClosed_eq (continuous_apply k) continuous_const

theorem convex_level (k : Fin 3) (z : ℝ) : Convex ℝ {x : Sp 3 | x k = z} := by
  intro x hx y hy α β _ _ hαβ
  have hx : x k = z := hx
  have hy : y k = z := hy
  change α * x k + β * y k = z
  rw [hx, hy, ← add_mul, hαβ, one_mul]

section

variable {D M : ℝ} {g : Sp 3 → Sp 3} (h : EdgeMap o ρ D g) (hρ : ∀ k, 0 < ρ k)
  (hΛ : ∀ k, 1 / ρ k ≤ Λ) (hΔ : ∀ k, ρ k ≤ Δ) (hM : Λ * Δ ≤ M) (hM1 : 1 ≤ M)
include h hρ hΛ hΔ hM hM1

/-- The extension to a lateral face. -/
theorem EdgeMap.lateral {k : Fin 3} (hk : k ≠ 2) (ε : Bool) : ∃ G : Sp 3 → Sp 3,
    IsDist (6 * M * D) G (side o ρ k ε) (side o ρ k ε) ∧ (∀ x ∈ side o ρ k ε, G x 2 = x 2) ∧
    (∀ x ∈ side o ρ k ε, (∃ l ≠ k, ∃ ε', x l = o l + sg ε' * ρ l) → G x = g x) ∧
    ∀ (Q : ℝ) (kd kg : ℕ) (n : ℝ), 1 ≤ Q → (∀ l, Wt Q kd (o l)) → (∀ l, Wt Q kd (ρ l)) → 1 ≤ n →
      (∀ ε', IsRatPW Q kg n g (side o ρ 2 ε')) →
      IsRatPW Q (5 * kg + 11 * kd + 12) (4 * n) G (side o ρ k ε) := by
  have hD := (h.base true).one_le
  have hΛ0 : 0 ≤ Λ := (one_div_pos.2 (hρ 0)).le.trans (hΛ 0)
  have hΔ0 : 0 ≤ Δ := (hρ 0).le.trans (hΔ 0)
  set p := Function.update o k (o k + sg ε * ρ k) with hp
  have hpl : ∀ l ≠ k, p l = o l := fun l hl => Function.update_of_ne hl _ _
  have B := coneBody_box (p := p) (I := Finset.univ.erase k) hρ hΛ hΔ
  have F : ∀ i : {l // l ∈ Finset.univ.erase k} × Bool,
      faceOf (box p ρ (Finset.univ.erase k)) (boxFam p ρ (Finset.univ.erase k)) i =
        {x ∈ side o ρ k ε | x i.1 = o i.1 + sg i.2 * ρ i.1} := fun i => by
    rw [face_box hρ, ← side_eq hρ, hpl _ (Finset.ne_of_mem_erase i.1.2)]
  have shell : ∀ {x}, x ∈ shellOf (box p ρ (Finset.univ.erase k))
      (boxFam p ρ (Finset.univ.erase k)) ↔
        x ∈ side o ρ k ε ∧ ∃ l ≠ k, ∃ ε', x l = o l + sg ε' * ρ l := by
    intro x
    constructor
    · rintro ⟨hx, i, hi⟩
      obtain ⟨h1, h2⟩ := (F i).subset ⟨hx, hi⟩
      exact ⟨h1, i.1, Finset.ne_of_mem_erase i.1.2, i.2, h2⟩
    · rintro ⟨hx, l, hl, ε', e⟩
      exact face_sub_shell (⟨l, Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩⟩, ε')
        ((F _).symm.subset ⟨hx, e⟩)
  have hg : ∀ i, IsDist D g
      (faceOf (box p ρ (Finset.univ.erase k)) (boxFam p ρ (Finset.univ.erase k)) i)
      (faceOf (box p ρ (Finset.univ.erase k)) (boxFam p ρ (Finset.univ.erase k)) i) := by
    rintro ⟨⟨l, hl⟩, ε'⟩
    have hlk := Finset.ne_of_mem_erase hl
    rw [F]
    by_cases l2 : l = 2
    · subst l2
      have e : {x ∈ side o ρ k ε | x 2 = o 2 + sg ε' * ρ 2} =
          side o ρ 2 ε' ∩ {x | x k = o k + sg ε * ρ k} := by
        ext x
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
      change IsDist D g {x ∈ side o ρ k ε | x 2 = o 2 + sg ε' * ρ 2}
        {x ∈ side o ρ k ε | x 2 = o 2 + sg ε' * ρ 2}
      rw [e]
      refine (h.base ε').restrict_closed (isClosed_level k _) (convex_level k _) ?_
      ext y
      constructor
      · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
        exact ⟨(h.base ε').mapsTo hx, (h.sides x hx.1 k ε).2 h2⟩
      · rintro ⟨hy, h2⟩
        obtain ⟨x, hx, rfl⟩ := (h.base ε').image.symm.subset hy
        exact ⟨x, ⟨hx, (h.sides x hx.1 k ε).1 h2⟩, rfl⟩
    · change IsDist D g {x ∈ side o ρ k ε | x l = o l + sg ε' * ρ l}
        {x ∈ side o ρ k ε | x l = o l + sg ε' * ρ l}
      have cells : IsCells 1 {x ∈ side o ρ k ε | x l = o l + sg ε' * ρ l} := by
        refine ⟨Unit, inferInstance, fun _ => _, by simp, iUnion_const _, fun _ => ?_⟩
        exact ⟨((isCompact_box _ _ _).inter_right (isClosed_level k _)).inter_right
          (isClosed_level l _), ((convex_box _ _ _).inter (convex_level k _)).inter
            (convex_level l _)⟩
      refine ((cells.id le_rfl).congr fun x hx => ?_).mono hD
      refine (h.edge x hx.1.1 ?_ ?_).symm
      · obtain rfl | rfl : k = 0 ∨ l = 0 := by omega
        exacts [⟨ε, hx.1.2⟩, ⟨ε', hx.2⟩]
      · obtain rfl | rfl : k = 1 ∨ l = 1 := by omega
        exacts [⟨ε, hx.1.2⟩, ⟨ε', hx.2⟩]
  have ne : (shellOf (box p ρ (Finset.univ.erase k))
      (boxFam p ρ (Finset.univ.erase k))).Nonempty := by
    have hq : Function.update p 2 (p 2 + ρ 2) ∈ box p ρ (Finset.univ.erase k) := by
      refine ⟨fun l _ => ?_, fun l hl => ?_⟩
      · by_cases l2 : l = 2
        · subst l2; rw [Function.update_self, add_sub_cancel_left, abs_of_pos (hρ 2)]
        · rw [Function.update_of_ne l2, sub_self, abs_zero]; exact (hρ l).le
      · refine Function.update_of_ne (fun l2 => hl ?_) _ _
        exact Finset.mem_erase.2 ⟨fun e => hk (e.symm.trans l2), Finset.mem_univ l⟩
    have hq' : Function.update p 2 (p 2 + ρ 2) ≠ p := fun e => by
      have := congrFun e 2
      rw [Function.update_self] at this
      linarith [hρ 2]
    obtain ⟨t, -, -, y, hy, hi, -⟩ := B.exit _ hq hq'
    exact ⟨y, hy, hi⟩
  refine ⟨_, ?_, ?_, fun x hx hx' => B.ext_shell (q := p) g (shell.2 ⟨hx, hx'⟩), ?_⟩
  · rw [side_eq hρ]
    refine cone_ext B B hΛ0 hΔ0 hD hg (fun x hx y hy e => h.inj (shell.1 hx).1.1
      (shell.1 hy).1.1 e) ne ?_ ?_
    · nlinarith [mul_nonneg hΛ0 hΔ0]
    · have h1 : (Fintype.card ({l // l ∈ Finset.univ.erase k} × Bool) : ℝ) = 4 := by
        rw [Fintype.card_prod, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k)]
        norm_num
      have h2 : (Fintype.card ({l // l ∈ Finset.univ.erase k} × Bool) : ℝ) * D ≤ 6 * M * D := by
        rw [h1]; nlinarith
      convert h2
  · intro x hx
    rw [side_eq hρ] at hx
    exact B.ext_height ne (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) rfl
      (fun y hy => h.height y (shell.1 hy).1.1) hx
  · intro Q kd kg n hQ wo wρ hn hrat
    have wp : ∀ l, Wt Q (2 * kd + 1) (p l) := by
      intro l
      by_cases e : l = k
      · subst e
        rw [hp, Function.update_self]
        exact ((wo l).add ((Wt.sg hQ ε).mul (wρ l))).mono hQ (by omega)
      · rw [hpl l e]; exact (wo l).mono hQ (by omega)
    have hf := fun i => boxFam_rat (I := Finset.univ.erase k) hQ wp wρ i
    have hgr : ∀ i, IsRatPW Q (kg + 1) n g
        (faceOf (box p ρ (Finset.univ.erase k)) (boxFam p ρ (Finset.univ.erase k)) i) := by
      rintro ⟨⟨l, hl⟩, ε'⟩
      have hlk := Finset.ne_of_mem_erase hl
      rw [F]
      by_cases l2 : l = 2
      · subst l2
        exact (hrat ε').mono hQ (by omega) le_rfl fun x hx => ⟨hx.1.1, hx.2⟩
      · refine ((isRatPW_id hQ _).congr fun x hx => ?_).mono hQ (by omega) hn subset_rfl
        refine h.edge x hx.1.1 ?_ ?_
        · obtain rfl | rfl : k = 0 ∨ l = 0 := by omega
          exacts [⟨ε, hx.1.2⟩, ⟨ε', hx.2⟩]
        · obtain rfl | rfl : k = 1 ∨ l = 1 := by omega
          exacts [⟨ε, hx.1.2⟩, ⟨ε', hx.2⟩]
    have r := B.ratPW ne (fun y hy t t0 t1 => B.ext_apply (q := p) g hy t0 t1) hQ
      (fun i => (hf i).imp fun c hc => ⟨hc.1, fun x _ => hc.2 x⟩) wp wp hgr
    have c4 : (Fintype.card ({l // l ∈ Finset.univ.erase k} × Bool) : ℝ) = 4 := by
      rw [Fintype.card_prod, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ k)]
      norm_num
    have h2 : (Fintype.card ({l // l ∈ Finset.univ.erase k} × Bool) : ℝ) * n ≤ 4 * n := by
      rw [c4]
    rw [side_eq hρ]
    refine r.mono hQ (by omega) ?_ subset_rfl
    convert h2

/-- **The extension to the box.** -/
theorem EdgeMap.extend : ∃ J : Sp 3 → Sp 3,
    IsDist (36 * M ^ 2 * D) J (box o ρ Finset.univ) (box o ρ Finset.univ) ∧
    (∀ x ∈ box o ρ Finset.univ, J x 2 = x 2) ∧
    (∀ ε, ∀ x ∈ side o ρ 2 ε, J x = g x) ∧
    ∀ (Q : ℝ) (kd kg : ℕ) (n : ℝ), 1 ≤ Q → (∀ l, Wt Q kd (o l)) → (∀ l, Wt Q kd (ρ l)) → 1 ≤ n →
      (∀ ε', IsRatPW Q kg n g (side o ρ 2 ε')) →
      IsRatPW Q (25 * kg + 65 * kd + 70) (24 * n) J (box o ρ Finset.univ) := by
  classical
  have hD := (h.base true).one_le
  have hΛ0 : 0 ≤ Λ := (one_div_pos.2 (hρ 0)).le.trans (hΛ 0)
  have hΔ0 : 0 ≤ Δ := (hρ 0).le.trans (hΔ 0)
  have L : ∀ (k : Fin 3) (ε : Bool), k ≠ 2 → _ := fun k ε hk =>
    h.lateral hρ hΛ hΔ hM hM1 hk ε
  choose! G hG1 hG2 hG3 hG4 using L
  have sgn_inj : ∀ {ε ε' : Bool} {k : Fin 3}, o k + sg ε * ρ k = o k + sg ε' * ρ k → ε = ε' := by
    intro ε ε' k e
    have := hρ k
    cases ε <;> cases ε' <;> simp only [sg, if_true, Bool.false_eq_true, if_false] at e ⊢ <;>
      linarith
  let g' : Sp 3 → Sp 3 := fun x =>
    if ∃ ε, x ∈ side o ρ 2 ε then g x
    else if H : ∃ c : Fin 3 × Bool, c.1 ≠ 2 ∧ x ∈ side o ρ c.1 c.2 then G H.choose.1 H.choose.2 x
    else x
  have e2 : ∀ ε, EqOn g g' (side o ρ 2 ε) := fun ε x hx => (if_pos ⟨ε, hx⟩).symm
  have eL : ∀ k ε, k ≠ 2 → EqOn (G k ε) g' (side o ρ k ε) := by
    intro k ε hk x hx
    change G k ε x = if _ then _ else _
    split_ifs with h1 h2
    · obtain ⟨ε', h1⟩ := h1
      exact hG3 k ε hk x hx ⟨2, hk.symm, ε', h1.2⟩
    · obtain ⟨h3, h4⟩ := h2.choose_spec
      by_cases e : h2.choose.1 = k
      · have h5 : h2.choose.2 = ε := by
          have h6 := h4.2
          rw [e] at h6
          exact sgn_inj (h6.symm.trans hx.2)
        rw [e, h5]
      · rw [hG3 k ε hk x hx ⟨_, e, _, h4.2⟩, hG3 _ _ h3 x h4 ⟨k, Ne.symm e, ε, hx.2⟩]
    · exact absurd ⟨(k, ε), hk, hx⟩ h2
  have B := coneBody_box (p := o) (I := Finset.univ) hρ hΛ hΔ
  have F : ∀ i : {l // l ∈ (Finset.univ : Finset (Fin 3))} × Bool,
      faceOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ) i = side o ρ i.1 i.2 :=
    fun i => face_box hρ i
  have hD' : D ≤ 6 * M * D := by nlinarith
  have hg : ∀ i, IsDist (6 * M * D) g' (faceOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ) i)
      (faceOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ) i) := by
    rintro ⟨⟨k, hk⟩, ε⟩
    rw [F]
    change IsDist _ g' (side o ρ k ε) (side o ρ k ε)
    by_cases k2 : k = 2
    · subst k2; exact ((h.base ε).congr (e2 ε)).mono hD'
    · exact (hG1 k ε k2).congr (eL k ε k2)
  have shell : ∀ {x}, x ∈ shellOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ) →
      (∃ ε, x ∈ side o ρ 2 ε) ∨ ∃ k ε, k ≠ 2 ∧ x ∈ side o ρ k ε := by
    rintro x ⟨hx, ⟨⟨k, hk⟩, ε⟩, hi⟩
    have h1 : x ∈ side o ρ k ε := (F _).subset ⟨hx, hi⟩
    by_cases k2 : k = 2
    · subst k2; exact Or.inl ⟨ε, h1⟩
    · exact Or.inr ⟨k, ε, k2, h1⟩
  have height : ∀ x ∈ shellOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ), g' x 2 = x 2 := by
    intro x hx
    rcases shell hx with ⟨ε, h1⟩ | ⟨k, ε, hk, h1⟩
    · rw [← e2 ε h1]; exact h.height x h1.1
    · rw [← eL k ε hk h1]; exact hG2 k ε hk x h1
  have inj : InjOn g' (shellOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ)) := by
    intro x hx y hy e
    have h2 : x 2 = y 2 := by rw [← height x hx, e, height y hy]
    have base : ∀ {x y}, x 2 = y 2 → y ∈ shellOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ) →
        g' x = g' y → ∀ ε, x ∈ side o ρ 2 ε → x = y := by
      intro x y h2 hy e ε h1
      have h3 : y ∈ side o ρ 2 ε := ⟨hy.1, h2 ▸ h1.2⟩
      rw [← e2 ε h1, ← e2 ε h3] at e
      exact h.inj h1.1 h3.1 e
    rcases shell hx with ⟨ε, h1⟩ | ⟨k, ε, hk, h1⟩
    · exact base h2 hy e ε h1
    rcases shell hy with ⟨ε', h3⟩ | ⟨k', ε', hk', h3⟩
    · exact (base h2.symm hx e.symm ε' h3).symm
    rw [← eL k ε hk h1, ← eL k' ε' hk' h3] at e
    have m1 := (hG1 k ε hk).mapsTo h1
    have m2 := (hG1 k' ε' hk').mapsTo h3
    by_cases kk : k = k'
    · subst kk
      have : ε = ε' := sgn_inj (m1.2.symm.trans ((congrFun e k).trans m2.2))
      subst this
      exact (hG1 k ε hk).inj h1 h3 e
    · -- the common image is on a vertical edge
      rw [← e] at m2
      set z := G k ε x with hz
      have fz : g z = z := by
        refine h.edge z m1.1 ?_ ?_
        · obtain rfl | rfl : k = 0 ∨ k' = 0 := by omega
          exacts [⟨ε, m1.2⟩, ⟨ε', m2.2⟩]
        · obtain rfl | rfl : k = 1 ∨ k' = 1 := by omega
          exacts [⟨ε, m1.2⟩, ⟨ε', m2.2⟩]
      have z1 := (hG3 k ε hk z m1 ⟨k', Ne.symm kk, ε', m2.2⟩).trans fz
      have z2 := (hG3 k' ε' hk' z m2 ⟨k, kk, ε, m1.2⟩).trans fz
      rw [← (hG1 k ε hk).inj m1 h1 z1, (hG1 k' ε' hk').inj m2 h3 (z2.trans e)]
  have top : ∀ ε, (Function.update o 2 (o 2 + sg ε * ρ 2)) ∈ side o ρ 2 ε := by
    intro ε
    rw [side_eq hρ]; exact (coneBody_box hρ hΛ hΔ).mem
  have sub : ∀ ε, side o ρ 2 ε ⊆ shellOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ) :=
    fun ε x hx => face_sub_shell (⟨2, Finset.mem_univ 2⟩, ε) ((F _).symm.subset hx)
  have ne : (shellOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ)).Nonempty :=
    ⟨_, sub true (top true)⟩
  refine ⟨_, cone_ext B B hΛ0 hΔ0 (hD.trans hD') hg inj ne ?_ ?_, fun x hx =>
    B.ext_height ne (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) rfl height hx,
    fun ε x hx => (B.ext_shell g' (sub ε hx)).trans (e2 ε hx).symm, ?_⟩
  · have e : 36 * M ^ 2 * D = 6 * M * (6 * M * D) := by ring
    rw [e]
    nlinarith [mul_nonneg hΛ0 hΔ0, hD.trans hD']
  · have h1 : (Fintype.card ({l // l ∈ (Finset.univ : Finset (Fin 3))} × Bool) : ℝ) = 6 := by
      rw [Fintype.card_prod, Fintype.card_coe]
      norm_num
    have e : 36 * M ^ 2 * D = 6 * M * (6 * M * D) := by ring
    rw [h1, e]
    nlinarith [hD.trans hD']
  · intro Q kd kg n hQ wo wρ hn hrat
    have hf := fun i => boxFam_rat (I := Finset.univ) hQ wo wρ i
    have hgr : ∀ i, IsRatPW Q (5 * kg + 11 * kd + 12) (4 * n) g'
        (faceOf (box o ρ Finset.univ) (boxFam o ρ Finset.univ) i) := by
      rintro ⟨⟨k, hk⟩, ε⟩
      rw [F]
      by_cases k2 : k = 2
      · subst k2
        exact ((hrat ε).congr fun x hx => (e2 ε hx).symm).mono hQ (by omega) (by linarith)
          subset_rfl
      · exact (hG4 k ε k2 Q kd kg n hQ wo wρ hn hrat).congr fun x hx => (eL k ε k2 hx).symm
    have r := B.ratPW ne (fun y hy t t0 t1 => B.ext_apply (q := o) g' hy t0 t1) hQ
      (fun i => (hf i).imp fun c hc => ⟨hc.1, fun x _ => hc.2 x⟩) wo wo hgr
    have c6 : (Fintype.card ({l // l ∈ (Finset.univ : Finset (Fin 3))} × Bool) : ℝ) = 6 := by
      rw [Fintype.card_prod, Fintype.card_coe]; norm_num
    have h2 : (Fintype.card ({l // l ∈ (Finset.univ : Finset (Fin 3))} × Bool) : ℝ) * (4 * n) ≤
        24 * n := by rw [c6]; linarith
    refine r.mono hQ (by omega) ?_ subset_rfl
    convert h2

end

/-- `u` preserves each side of the square with centre `c` and half-side `r`. -/
def PresSides (c : Sp 2) (r : ℝ) (u : Sp 2 → Sp 2) : Prop :=
  ∀ x ∈ closedBall c r, ∀ i ε, u x i = c i + sg ε * r ↔ x i = c i + sg ε * r

theorem PresSides.corner {c : Sp 2} {r : ℝ} {u : Sp 2 → Sp 2} (h : PresSides c r u) {x : Sp 2}
    (hx : x ∈ closedBall c r) (h' : ∀ i, ∃ ε, x i = c i + sg ε * r) : u x = x := by
  ext i
  obtain ⟨ε, e⟩ := h' i
  rw [(h x hx i ε).2 e, e]

/-- A map of the plane, at the height `z`. -/
theorem IsDist.level {D : ℝ} {u : Sp 2 → Sp 2} {A B : Set (Sp 2)} (h : IsDist D u A B) (z : ℝ) :
    IsDist D (fun x => emb (pt (u (hor x)) z)) {x | hor x ∈ A ∧ x 2 = z}
      {x | hor x ∈ B ∧ x 2 = z} := by
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := h.pieces
  have nrm : ∀ x y : Sp 3, x 2 = y 2 → ‖x - y‖ = ‖hor x - hor y‖ := by
    intro x y e
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      have k := fun i => norm_le_pi_norm (hor x - hor y) i
      intro i
      fin_cases i
      · exact k 0
      · exact k 1
      · change |x 2 - y 2| ≤ _; rw [e, sub_self, abs_zero]; exact norm_nonneg _
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      have k := fun i => norm_le_pi_norm (x - y) i
      intro i
      fin_cases i
      · exact k 0
      · exact k 1
  refine ⟨h.one_le, ?_, ?_, ι, i, fun j => {x | hor x ∈ Q j ∧ x 2 = z}, hn, ?_, fun j =>
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro x ⟨hx, x2⟩ y ⟨hy, y2⟩ e
    have := congrArg hor e
    rw [hor_emb, hor_emb] at this
    exact sp3_ext (h.inj hx hy this) (x2.trans y2.symm)
  · ext y
    constructor
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      exact ⟨by rw [hor_emb]; exact h.mapsTo hx, rfl⟩
    · rintro ⟨hy, y2⟩
      obtain ⟨p, hp, e⟩ := h.image.symm.subset hy
      refine ⟨emb (pt p z), ⟨by rw [hor_emb]; exact hp, rfl⟩, ?_⟩
      beta_reduce
      rw [hor_emb]
      exact sp3_ext (by rw [hor_emb]; exact e) y2.symm
  · rw [← hQ]; ext x; simp only [mem_iUnion, mem_ofPred_eq, exists_and_right]
  · have e : {x : Sp 3 | hor x ∈ Q j ∧ x 2 = z} = wall (Q j) z z := by
      ext x; exact and_congr_right fun _ => ⟨fun e => ⟨e.ge, e.le⟩, fun e => le_antisymm e.2 e.1⟩
    beta_reduce
    rw [e]; exact isCompact_wall (hp j).compact z z
  · exact ((hp j).convex.linear_preimage (hor : Sp 3 →ₗ[ℝ] Sp 2)).inter (convex_level 2 z)
  · rintro x ⟨hx, -⟩ y ⟨hy, -⟩ α β hα hβ hαβ
    beta_reduce
    refine sp3_ext ?_ ?_
    · rw [hor_emb, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hor_emb, hor_emb]
      exact (hp j).aff _ hx _ hy α β hα hβ hαβ
    · change z = α * z + β * z
      rw [← add_mul, hαβ, one_mul]
  · rintro x ⟨hx, x2⟩ y ⟨hy, y2⟩
    rw [nrm x y (x2.trans y2.symm), nrm (emb (pt (u (hor x)) z)) (emb (pt (u (hor y)) z)) rfl,
      hor_emb, hor_emb]
    exact (hp j).le _ hx _ hy
  · rintro x ⟨hx, x2⟩ y ⟨hy, y2⟩
    rw [nrm x y (x2.trans y2.symm), nrm (emb (pt (u (hor x)) z)) (emb (pt (u (hor y)) z)) rfl,
      hor_emb, hor_emb]
    exact (hp j).ge _ hx _ hy

/-- **Lemma 4.2 of [Alex].** -/
theorem join_lemma {c : Sp 2} {r a b D M : ℝ} (hr : 0 < r) (hab : a < b) {u v : Sp 2 → Sp 2}
    (hu : IsDist D u (closedBall c r) (closedBall c r))
    (hv : IsDist D v (closedBall c r) (closedBall c r)) (su : PresSides c r u)
    (sv : PresSides c r v) (hM1 : 1 ≤ M) (h1 : r ≤ M * ((b - a) / 2)) (h2 : (b - a) / 2 ≤ M * r) :
    ∃ J : Sp 3 → Sp 3,
      IsDist (36 * M ^ 2 * D) J (wall (closedBall c r) a b) (wall (closedBall c r) a b) ∧
      (∀ x ∈ wall (closedBall c r) a b, J x 2 = x 2) ∧
      (∀ p ∈ closedBall c r, J (emb (pt p a)) = emb (pt (u p) a)) ∧
      (∀ p ∈ closedBall c r, J (emb (pt p b)) = emb (pt (v p) b)) ∧
      ∀ (Q : ℝ) (k ku : ℕ) (n : ℝ), 1 ≤ Q → (∀ i, Wt Q k (c i)) → Wt Q k r → Wt Q k a →
        Wt Q k b → 1 ≤ n →
        IsRatPW Q ku n (fun x => emb (pt (u (hor x)) (x 2)))
          {x | hor x ∈ closedBall c r ∧ x 2 = a} →
        IsRatPW Q ku n (fun x => emb (pt (v (hor x)) (x 2)))
          {x | hor x ∈ closedBall c r ∧ x 2 = b} →
        IsRatPW Q (25 * ku + 130 * k + 200) (24 * n) J (wall (closedBall c r) a b) := by
  classical
  set d := (b - a) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set o : Sp 3 := ![c 0, c 1, (a + b) / 2] with ho
  set ρ : Sp 3 := ![r, r, d] with hρd
  have o2 : o 2 = (a + b) / 2 := rfl
  have ρ2 : ρ 2 = d := rfl
  have hρ : ∀ k, 0 < ρ k := by intro k; fin_cases k <;> assumption
  have memC : ∀ p : Sp 2, p ∈ closedBall c r ↔ ∀ i, |p i - c i| ≤ r := fun p => by
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr.le]; rfl
  have eB : box o ρ Finset.univ = wall (closedBall c r) a b := by
    ext x
    constructor
    · rintro ⟨h, -⟩
      have h3 := abs_le.1 (h 2 (Finset.mem_univ _))
      rw [o2, ρ2] at h3
      refine ⟨(memC _).2 fun i => ?_, by linarith, by linarith⟩
      fin_cases i
      · exact h 0 (Finset.mem_univ _)
      · exact h 1 (Finset.mem_univ _)
    · rintro ⟨h, h3, h4⟩
      have h := (memC _).1 h
      refine ⟨fun k _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk⟩
      fin_cases k
      · exact h 0
      · exact h 1
      · change |x 2 - (a + b) / 2| ≤ d
        rw [abs_le]; constructor <;> linarith
  set w : Bool → Sp 2 → Sp 2 := fun ε => if ε then v else u with hw
  set H : Bool → ℝ := fun ε => if ε then b else a with hH
  have eH : ∀ ε, o 2 + sg ε * ρ 2 = H ε := by
    rintro (_ | _)
    · change (a + b) / 2 + -1 * d = a; rw [hd]; ring
    · change (a + b) / 2 + 1 * d = b; rw [hd]; ring
  have hwd : ∀ ε, IsDist D (w ε) (closedBall c r) (closedBall c r) := by
    rintro (_ | _) <;> assumption
  have hws : ∀ ε, PresSides c r (w ε) := by rintro (_ | _) <;> assumption
  have eS : ∀ ε, side o ρ 2 ε = {x | hor x ∈ closedBall c r ∧ x 2 = H ε} := by
    intro ε
    ext x
    unfold side
    rw [eB, eH]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rw [h.2]
    cases ε
    exacts [⟨le_rfl, hab.le⟩, ⟨hab.le, le_rfl⟩]
  let g : Sp 3 → Sp 3 := fun x =>
    if x 2 = a then emb (pt (u (hor x)) a) else if x 2 = b then emb (pt (v (hor x)) b) else x
  have g1 : ∀ ε, ∀ x : Sp 3, x 2 = H ε → g x = emb (pt (w ε (hor x)) (H ε)) := by
    rintro (_ | _) x hx
    · exact if_pos hx
    · have hx : x 2 = b := hx
      change (if x 2 = a then _ else if x 2 = b then _ else _) = _
      rw [if_neg (by rw [hx]; exact hab.ne'), if_pos hx]; rfl
  have g2 : ∀ x : Sp 3, (∀ ε, x 2 ≠ H ε) → g x = x := fun x hx => by
    change (if x 2 = a then _ else if x 2 = b then _ else _) = _
    rw [if_neg (show x 2 ≠ a from hx false), if_neg (show x 2 ≠ b from hx true)]
  -- the two coordinates of the plane
  have co : ∀ (y : Sp 3) (k : Fin 3), k ≠ 2 → ∃ i : Fin 2, (∀ y : Sp 3, y k = hor y i) ∧
      o k = c i ∧ ρ k = r := by
    intro _ k hk
    fin_cases k
    · exact ⟨0, fun _ => rfl, rfl, rfl⟩
    · exact ⟨1, fun _ => rfl, rfl, rfl⟩
    · exact absurd rfl hk
  have E : EdgeMap o ρ D g := by
    have hgt : ∀ x : Sp 3, g x 2 = x 2 := by
      intro x
      by_cases k : ∃ ε, x 2 = H ε
      · obtain ⟨ε, k⟩ := k; rw [g1 ε x k, k]; rfl
      · rw [g2 x (not_exists.1 k)]
    refine ⟨?_, fun x _ => hgt x, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [eB] at hx ⊢
      refine ⟨?_, by rw [hgt]; exact hx.2⟩
      by_cases k : ∃ ε, x 2 = H ε
      · obtain ⟨ε, k⟩ := k; rw [g1 ε x k, hor_emb]; exact (hwd ε).mapsTo hx.1
      · rw [g2 x (not_exists.1 k)]; exact hx.1
    · intro x hx l ε'
      rw [eB] at hx
      by_cases l2 : l = 2
      · subst l2; rw [hgt]
      obtain ⟨i, e1, e2, e3⟩ := co x l l2
      rw [e1 (g x), e1 x, e2, e3]
      by_cases k : ∃ ε, x 2 = H ε
      · obtain ⟨ε, k⟩ := k; rw [g1 ε x k, hor_emb]; exact hws ε _ hx.1 i ε'
      · rw [g2 x (not_exists.1 k)]
    · intro x hx y hy e
      rw [eB] at hx hy
      have e2 : x 2 = y 2 := by rw [← hgt x, e, hgt y]
      by_cases k : ∃ ε, x 2 = H ε
      · obtain ⟨ε, k⟩ := k
        rw [g1 ε x k, g1 ε y (e2 ▸ k)] at e
        have := congrArg hor e
        rw [hor_emb, hor_emb] at this
        exact sp3_ext ((hwd ε).inj hx.1 hy.1 this) e2
      · rwa [g2 x (not_exists.1 k), g2 y (e2 ▸ not_exists.1 k)] at e
    · rintro x hx ⟨ε₀, h0⟩ ⟨ε₁, h3⟩
      rw [eB] at hx
      by_cases k : ∃ ε, x 2 = H ε
      · obtain ⟨ε, k⟩ := k
        rw [g1 ε x k, (hws ε).corner hx.1, ← k, emb_hor]
        intro i
        fin_cases i
        exacts [⟨ε₀, h0⟩, ⟨ε₁, h3⟩]
      · exact g2 x (not_exists.1 k)
    · intro ε
      rw [eS]
      exact ((hwd ε).level (H ε)).congr fun x hx => (g1 ε x hx.2).symm
  have hm : 0 < min r d := lt_min hr hd0
  have hΛ : ∀ k, 1 / ρ k ≤ 1 / min r d := by
    intro k
    refine one_div_le_one_div_of_le hm ?_
    fin_cases k
    exacts [min_le_left _ _, min_le_left _ _, min_le_right _ _]
  have hΔ : ∀ k, ρ k ≤ max r d := by
    intro k
    fin_cases k
    exacts [le_max_left _ _, le_max_left _ _, le_max_right _ _]
  have hM : 1 / min r d * max r d ≤ M := by
    rw [one_div, inv_mul_le_iff₀ hm]
    rcases le_total r d with k | k
    · rw [min_eq_left k, max_eq_right k]; linarith
    · rw [min_eq_right k, max_eq_left k]; linarith
  obtain ⟨J, J1, J2, J3, J4⟩ := E.extend hρ hΛ hΔ hM hM1
  rw [eB] at J1 J2
  have fin : ∀ ε, ∀ p ∈ closedBall c r, J (emb (pt p (H ε))) = emb (pt (w ε p) (H ε)) := by
    intro ε p hp
    rw [J3 ε _ (by rw [eS]; exact ⟨by rw [hor_emb]; exact hp, rfl⟩), g1 ε _ rfl, hor_emb]; rfl
  refine ⟨J, J1, J2, fin false, fin true, fun Q k ku n hQ wc wr wa wb hn hu' hv' => ?_⟩
  have w2 := Wt.two hQ
  have wo : ∀ l, Wt Q (2 * k + 2) (o l) := by
    intro l
    fin_cases l
    exacts [(wc 0).mono hQ (by omega), (wc 1).mono hQ (by omega),
      ((wa.add wb).div w2).mono hQ (by omega)]
  have wρ : ∀ l, Wt Q (2 * k + 2) (ρ l) := by
    intro l
    fin_cases l
    exacts [wr.mono hQ (by omega), wr.mono hQ (by omega),
      ((wb.sub wa).div w2).mono hQ (by omega)]
  have hrat : ∀ ε', IsRatPW Q ku n g (side o ρ 2 ε') := by
    intro ε'
    rw [eS]
    cases ε'
    · refine hu'.congr fun x hx => ?_
      have e := g1 false x hx.2
      have h2 : x 2 = a := hx.2
      change g x = emb (pt (u (hor x)) (x 2))
      rw [e, h2]; rfl
    · refine hv'.congr fun x hx => ?_
      have e := g1 true x hx.2
      have h2 : x 2 = b := hx.2
      change g x = emb (pt (v (hor x)) (x 2))
      rw [e, h2]; rfl
  have r := J4 Q (2 * k + 2) ku n hQ wo wρ hn hrat
  rw [eB] at r
  exact r.mono hQ (by omega) le_rfl subset_rfl

end DetCofPos.Alexander
