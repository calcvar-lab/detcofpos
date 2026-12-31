import DetCofPos.Alexander.Staged
import DetCofPos.Alexander.MultiLift
import DetCofPos.Alexander.PlaneCurve
import DetCofPos.Alexander.EventUnique

/-!
# A chain of cores gives a staged sphere

A surface is described by `K` cores, in the height intervals `[u k, w (k + 1)]` for `k < K`. In each
core the surface is a displacement or an event. Between two cores, and below the first core and
above the last core, the surface is vertical: the column `k` is the height interval `[w k, u k]`,
for `k ≤ K`, and the surface is the vertical wall over `Γ k` there.

* `IsCores`: the chain of cores.
* `IsCores.append`: two chains, on two adjacent height intervals, give one chain.
* `isCores_zero`, `isCores_single`: a column, and one core.
* `coreStaging`: the levels are `u k - η` and `w (k + 1) + η`. Between the levels `u k - η` and
  `w (k + 1) + η` is the core `k`. Between the levels `w k + η` and `u k - η` the surface is
  vertical, and the stage is a displacement by the identity map.
* `IsCores.isStaged`: the surface is staged, as in Definition 3.1 of [Alex], if the curves `Γ k` are
  the boundaries of discs.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {N ℓ : ℝ} {C : Set (Sp 2)} {X : Set (Sp 3)}

/-- A chain of `K` cores. The column `k` is `[w k, u k]`, and the core `k` is `[u k, w (k + 1)]`.
The columns between two cores have a height at least `ℓ`. If a core is an event, then its height is
the middle of the core: this height is known before the event is described. -/
structure IsCores (N : ℝ) (C : Set (Sp 2)) (X : Set (Sp 3)) (ℓ : ℝ) (K : ℕ) (u w : ℕ → ℝ)
    (Γ : ℕ → Set (Sp 2)) : Prop where
  col_le : ∀ k ≤ K, w k ≤ u k
  gap : ∀ k, 0 < k → k < K → w k + ℓ ≤ u k
  core_lt : ∀ k < K, u k < w (k + 1)
  col : ∀ k ≤ K, ∀ x : Sp 3, w k ≤ x 2 → x 2 ≤ u k → (x ∈ X ↔ hor x ∈ Γ k)
  core : ∀ k < K, IsMove N C (Γ k) X (u k) (w (k + 1)) ∨
    IsEvent (Γ k) (Γ (k + 1)) X (u k) (w (k + 1))
  ev : ∀ k < K, ∀ s Q, IsEventAt (Γ k) (Γ (k + 1)) X (u k) (w (k + 1)) s Q →
    2 * s = u k + w (k + 1)

/-- The curves of a column are the section of the surface at any height of the column. -/
theorem IsCores.curve_eq {K : ℕ} {u w : ℕ → ℝ} {Γ : ℕ → Set (Sp 2)}
    (h : IsCores N C X ℓ K u w Γ) {k : ℕ} (hk : k ≤ K) {s : ℝ} (h1 : w k ≤ s) (h2 : s ≤ u k) :
    Γ k = {p | lifted s p ∈ X} := by
  ext p
  have := h.col k hk (lifted s p) (by rw [lifted_two]; exact h1) (by rw [lifted_two]; exact h2)
  rw [hor_lifted] at this
  exact this.symm

/-- **Two chains on adjacent height intervals give one chain.** -/
theorem IsCores.append {K₁ K₂ : ℕ} {u₁ w₁ u₂ w₂ : ℕ → ℝ} {Γ₁ Γ₂ : ℕ → Set (Sp 2)}
    (h₁ : IsCores N C X ℓ K₁ u₁ w₁ Γ₁) (h₂ : IsCores N C X ℓ K₂ u₂ w₂ Γ₂)
    (e : u₁ K₁ = w₂ 0) (hj : w₁ K₁ + ℓ ≤ u₂ 0) :
    IsCores N C X ℓ (K₁ + K₂) (fun k => if k < K₁ then u₁ k else u₂ (k - K₁))
      (fun k => if k ≤ K₁ then w₁ k else w₂ (k - K₁))
      (fun k => if k ≤ K₁ then Γ₁ k else Γ₂ (k - K₁)) := by
  have eΓ : Γ₁ K₁ = Γ₂ 0 := by
    rw [h₁.curve_eq le_rfl (h₁.col_le K₁ le_rfl) le_rfl,
      h₂.curve_eq (Nat.zero_le _) le_rfl (h₂.col_le 0 (Nat.zero_le _)), e]
  refine ⟨fun k hk => ?_, fun k k0 hk => ?_, fun k hk => ?_, fun k hk x h1 h2 => ?_,
    fun k hk => ?_, fun k hk s Q hev => ?_⟩
  · rcases lt_trichotomy k K₁ with c | rfl | c
    · rw [if_pos c, if_pos c.le]; exact h₁.col_le k c.le
    · rw [if_neg (lt_irrefl _), if_pos le_rfl, Nat.sub_self]
      exact (h₁.col_le k le_rfl).trans (e.le.trans (h₂.col_le 0 (Nat.zero_le _)))
    · rw [if_neg (by omega), if_neg (by omega)]; exact h₂.col_le _ (by omega)
  · rcases lt_trichotomy k K₁ with c | rfl | c
    · rw [if_pos c, if_pos c.le]; exact h₁.gap k k0 c
    · rw [if_neg (lt_irrefl _), if_pos le_rfl, Nat.sub_self]; exact hj
    · rw [if_neg (by omega), if_neg (by omega)]; exact h₂.gap _ (by omega) (by omega)
  · rcases Nat.lt_or_ge k K₁ with c | c
    · rw [if_pos c, if_pos (by omega : k + 1 ≤ K₁)]; exact h₁.core_lt k c
    · rw [if_neg (by omega), if_neg (by omega), show k + 1 - K₁ = k - K₁ + 1 by omega]
      exact h₂.core_lt _ (by omega)
  · rcases lt_trichotomy k K₁ with c | rfl | c
    · rw [if_pos c] at h2
      rw [if_pos c.le] at h1 ⊢
      exact h₁.col k c.le x h1 h2
    · rw [if_neg (lt_irrefl _), Nat.sub_self] at h2
      rw [if_pos le_rfl] at h1 ⊢
      rcases le_total (x 2) (u₁ k) with c | c
      · exact h₁.col k le_rfl x h1 c
      · rw [eΓ]; exact h₂.col 0 (Nat.zero_le _) x (e ▸ c) h2
    · rw [if_neg (by omega)] at h1 h2 ⊢
      exact h₂.col _ (by omega) x h1 h2
  · rcases Nat.lt_or_ge k K₁ with c | c
    · have c2 : k + 1 ≤ K₁ := by omega
      simp only [if_pos c, if_pos c.le, if_pos c2]
      exact h₁.core k c
    · have eΓk : (if k ≤ K₁ then Γ₁ k else Γ₂ (k - K₁)) = Γ₂ (k - K₁) := by
        rcases c.eq_or_lt with rfl | c'
        · rw [if_pos le_rfl, Nat.sub_self, eΓ]
        · rw [if_neg (by omega)]
      have c1 : ¬ k < K₁ := by omega
      have c2 : ¬ k + 1 ≤ K₁ := by omega
      have e3 : k + 1 - K₁ = k - K₁ + 1 := by omega
      rw [eΓk]
      simp only [if_neg c1, if_neg c2, e3]
      exact h₂.core (k - K₁) (by omega)
  · rcases Nat.lt_or_ge k K₁ with c | c
    · have c2 : k + 1 ≤ K₁ := by omega
      simp only [if_pos c, if_pos c.le, if_pos c2] at hev ⊢
      exact h₁.ev k c s Q hev
    · have eΓk : (if k ≤ K₁ then Γ₁ k else Γ₂ (k - K₁)) = Γ₂ (k - K₁) := by
        rcases c.eq_or_lt with rfl | c'
        · rw [if_pos le_rfl, Nat.sub_self, eΓ]
        · rw [if_neg (by omega)]
      have c1 : ¬ k < K₁ := by omega
      have c2 : ¬ k + 1 ≤ K₁ := by omega
      have e3 : k + 1 - K₁ = k - K₁ + 1 := by omega
      rw [eΓk] at hev
      simp only [if_neg c1, if_neg c2, e3] at hev ⊢
      exact h₂.ev (k - K₁) (by omega) s Q hev

/-- A column is a chain without core. -/
theorem isCores_zero {lo hi : ℝ} {Γ : Set (Sp 2)} (h : lo ≤ hi)
    (col : ∀ x : Sp 3, lo ≤ x 2 → x 2 ≤ hi → (x ∈ X ↔ hor x ∈ Γ)) :
    IsCores N C X ℓ 0 (fun _ => hi) (fun _ => lo) (fun _ => Γ) :=
  ⟨fun _ _ => h, fun k k0 hk => absurd hk (by omega), fun k hk => absurd hk (by omega),
    fun _ _ x h1 h2 => col x h1 h2, fun k hk => absurd hk (by omega),
    fun k hk => absurd hk (by omega)⟩

/-- One core, with two columns of height zero. -/
theorem isCores_single {α β : ℝ} {Γ Γ' : Set (Sp 2)} (h : α < β)
    (hc : IsMove N C Γ X α β ∨ IsEvent Γ Γ' X α β)
    (hev : ∀ s Q, IsEventAt Γ Γ' X α β s Q → 2 * s = α + β)
    (col0 : ∀ x : Sp 3, x 2 = α → (x ∈ X ↔ hor x ∈ Γ))
    (col1 : ∀ x : Sp 3, x 2 = β → (x ∈ X ↔ hor x ∈ Γ')) :
    IsCores N C X ℓ 1 (fun k => if k = 0 then α else β) (fun k => if k = 0 then α else β)
      (fun k => if k = 0 then Γ else Γ') := by
  refine ⟨fun k _ => le_rfl, fun k k0 hk => absurd hk (by omega), fun k hk => ?_,
    fun k hk x h1 h2 => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain rfl : k = 0 := by omega
    simpa using h
  · by_cases k0 : k = 0
    · rw [if_pos k0] at h1 h2 ⊢; exact col0 x (le_antisymm h2 h1)
    · rw [if_neg k0] at h1 h2 ⊢; exact col1 x (le_antisymm h2 h1)
  · obtain rfl : k = 0 := by omega
    simpa using hc
  · obtain rfl : k = 0 := by omega
    simpa using hev

/-- A vertical part of the surface is a displacement by the identity map. -/
theorem isMove_id {Γ : Set (Sp 2)} {α β : ℝ} (cC : IsCompact C) (vC : Convex ℝ C)
    (h : ∀ x : Sp 3, α ≤ x 2 → x 2 ≤ β → (x ∈ X ↔ hor x ∈ Γ)) : IsMove N C Γ X α β := by
  refine ⟨id, (isDist_id_wall cC vC α β).mono (Real.one_le_exp (sq_nonneg N)), fun _ _ => rfl,
    fun _ _ _ => rfl, ?_⟩
  ext x
  rw [image_id]
  constructor
  · rintro ⟨hx, h1, h2⟩; exact ⟨(h x h1 h2).1 hx, h1, h2⟩
  · rintro ⟨hx, h1, h2⟩; exact ⟨(h x h1 h2).2 hx, h1, h2⟩

/-! ### The staging -/

/-- The staging of a chain of cores: the levels are `u k - η` and `w (k + 1) + η`, and the discs of
these two levels are `𝒟 k` and `𝒟 (k + 1)`. -/
noncomputable def coreStaging (K : ℕ) (u w : ℕ → ℝ) (η : ℝ) (𝒟 : ℕ → Finset (Set (Sp 2))) :
    Staging :=
  ⟨2 * K - 1, fun i => if i % 2 = 0 then u (i / 2) - η else w (i / 2 + 1) + η, η,
    fun i => 𝒟 ((i + 1) / 2)⟩

section

variable {K : ℕ} {u w : ℕ → ℝ} {η : ℝ} {𝒟 : ℕ → Finset (Set (Sp 2))} (k : ℕ)

theorem coreStaging_z_even : (coreStaging K u w η 𝒟).z (2 * k) = u k - η := by
  have e1 : 2 * k % 2 = 0 := by omega
  have e2 : 2 * k / 2 = k := by omega
  simp [coreStaging, e1, e2]

theorem coreStaging_z_odd : (coreStaging K u w η 𝒟).z (2 * k + 1) = w (k + 1) + η := by
  have e1 : (2 * k + 1) % 2 = 1 := by omega
  have e2 : (2 * k + 1) / 2 = k := by omega
  simp [coreStaging, e1, e2]

theorem coreStaging_discs_even : (coreStaging K u w η 𝒟).discs (2 * k) = 𝒟 k := by
  have e2 : (2 * k + 1) / 2 = k := by omega
  simp [coreStaging, e2]

theorem coreStaging_discs_odd : (coreStaging K u w η 𝒟).discs (2 * k + 1) = 𝒟 (k + 1) := by
  have e2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp [coreStaging, e2]

end

/-- **A chain of cores gives a staged sphere.** The first and the last columns have no curve. -/
theorem IsCores.isStaged {K : ℕ} {u w : ℕ → ℝ} {Γ : ℕ → Set (Sp 2)} {η : ℝ}
    (h : IsCores N C X ℓ K u w Γ) (sq : ∃ c : Sp 2, ∃ r > 0, C = closedBall c r)
    (ins : ∀ x ∈ X, hor x ∈ interior C) (η0 : 0 < η) (hη : 4 * η < ℓ)
    (e0 : w 0 + 2 * η ≤ u 0) (eK : w K + 2 * η ≤ u K) (bd : ∀ x ∈ X, w 0 ≤ x 2 ∧ x 2 ≤ u K)
    (Γ0 : Γ 0 = ∅) (ΓK : Γ K = ∅) {𝒟 : ℕ → Finset (Set (Sp 2))}
    (hd : ∀ k ≤ K, ∀ P ∈ 𝒟 k, IsPlaneDisc P)
    (hdj : ∀ k ≤ K, ∀ P ∈ 𝒟 k, ∀ Q ∈ 𝒟 k, P ≠ Q → Disjoint (frontier P) (frontier Q))
    (hΓ : ∀ k ≤ K, Γ k = {p | ∃ P ∈ 𝒟 k, p ∈ frontier P}) :
    (coreStaging K u w η 𝒟).IsStaged N C X := by
  have par : ∀ i : ℕ, ∃ k, i = 2 * k ∨ i = 2 * k + 1 := fun i => ⟨i / 2, by omega⟩
  have hn : (coreStaging K u w η 𝒟).n = 2 * K - 1 := rfl
  have hηη : (coreStaging K u w η 𝒟).η = η := rfl
  have cE : ∀ k ≤ K, (coreStaging K u w η 𝒟).curves (2 * k) = Γ k := fun k hk => by
    rw [hΓ k hk, Staging.curves, coreStaging_discs_even]
  have cO : ∀ k < K, (coreStaging K u w η 𝒟).curves (2 * k + 1) = Γ (k + 1) := fun k hk => by
    rw [hΓ (k + 1) hk, Staging.curves, coreStaging_discs_odd]
  have cC : IsCompact C := by
    obtain ⟨c, r, -, rfl⟩ := sq; exact isCompact_closedBall c r
  have vC : Convex ℝ C := by
    obtain ⟨c, r, -, rfl⟩ := sq; exact convex_closedBall c r
  have low : ∀ k ≤ K, w k + 2 * η ≤ u k := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · exact e0
    · rcases hk.eq_or_lt with rfl | hk'
      · exact eK
      · linarith [h.gap k k0 hk']
  have out0 : ∀ x ∈ X, u 0 < x 2 := fun x hx => by
    by_contra c
    have := (h.col 0 (Nat.zero_le K) x (bd x hx).1 (not_lt.1 c)).1 hx
    rw [Γ0] at this
    exact this
  have outK : ∀ x ∈ X, x 2 < w K := fun x hx => by
    by_contra c
    have := (h.col K le_rfl x (not_lt.1 c) (bd x hx).2).1 hx
    rw [ΓK] at this
    exact this
  refine ⟨sq, ins, η0, fun i hi => ?_, fun x hx => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi x h1 h2 => ?_, fun i hi => ?_⟩
  · -- the gaps
    rw [hn] at hi
    rw [hηη]
    obtain ⟨k, rfl | rfl⟩ := par i
    · rw [coreStaging_z_odd, coreStaging_z_even]
      linarith [h.core_lt k (by omega)]
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, coreStaging_z_odd, coreStaging_z_even]
      linarith [h.gap (k + 1) (by omega) (by omega)]
  · -- the heights of the surface
    rw [hn, hηη]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have := out0 x hx
      have := outK x hx
      have := h.col_le 0 le_rfl
      linarith
    · have z0 := coreStaging_z_even (K := K) (u := u) (w := w) (η := η) (𝒟 := 𝒟) 0
      rw [Nat.mul_zero] at z0
      rw [z0, show 2 * K - 1 = 2 * (K - 1) + 1 by omega, coreStaging_z_odd,
        Nat.sub_add_cancel hK]
      exact ⟨by linarith [out0 x hx], by linarith [outK x hx]⟩
  · -- the discs
    rw [hn] at hi
    exact hd ((i + 1) / 2) (by omega)
  · rw [hn] at hi
    exact hdj ((i + 1) / 2) (by omega)
  · -- the levels
    rw [hn] at hi
    rw [hηη] at h1 h2
    obtain ⟨k, rfl | rfl⟩ := par i
    · have hk : k ≤ K := by omega
      rw [coreStaging_z_even] at h1 h2
      rw [cE k hk]
      exact h.col k hk x (by linarith [low k hk]) (by linarith)
    · have hk : k < K := by omega
      rw [coreStaging_z_odd] at h1 h2
      rw [cO k hk]
      exact h.col (k + 1) hk x (by linarith) (by linarith [low (k + 1) hk])
  · -- the stages
    rw [hn] at hi
    rw [hηη]
    obtain ⟨k, rfl | rfl⟩ := par i
    · have hk : k < K := by omega
      rw [coreStaging_z_odd, coreStaging_z_even, cE k hk.le, cO k hk, sub_add_cancel,
        add_sub_cancel_right]
      exact h.core k hk
    · have hk : k + 1 < K := by omega
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, coreStaging_z_odd, coreStaging_z_even,
        cO k (by omega)]
      refine Or.inl (isMove_id cC vC fun x h1 h2 => ?_)
      exact h.col (k + 1) hk.le x (by linarith) (by linarith)

end DetCofPos.Alexander
