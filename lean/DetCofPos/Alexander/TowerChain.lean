import DetCofPos.Alexander.TowerLift
import DetCofPos.Alexander.CoreChain

/-!
# The chain of cores of the surface with separated events

`exists_tower_chain` continues `exists_tower_lift`. The image `L '' S'.space` is a chain of cores
between the heights `α 0` and `β n` (`HasCores`):

* in each half zone of an active window, the events of the floor (`IsSepFloor.hasCores`);
* in the zone of the other windows, where the surface is vertical, no core;
* between two consecutive windows, one core: the displacement of the band. It is not an event,
  because the curve of the band has an empty interior.

The columns between two cores have a height at least `2 / (2 Q₀) ^ (4 k₀ + 7)`, the heights of the
columns are rational of weight `10 k₀ + 21`, and there are at most `(n + 1) (2 ⌊Q₀⌋ + 1)` cores.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- **The chain of cores of the surface with separated events.** -/
theorem exists_tower_chain {T S' : SimplicialComplex ℝ (Sp 3)} {N R₀ Q₀ N' : ℝ} {k k₀ : ℕ}
    (g : Good T N R₀) (hQ₀ : 1 ≤ Q₀) (rc : RatCx Q₀ k T) (hS' : S'.faces ⊆ T.faces)
    (hcard : (T.faces.ncard : ℝ) + 1 ≤ Q₀) (hk : 4 * k₀ + 7 ≤ k)
    {C : Set (Sp 2)} (cC : IsCompact C) (vC : Convex ℝ C) (hC : C ⊆ closure (interior C))
    {lo hi : ℝ}
    (hT : T.space = wall C lo hi) {n : ℕ} {I : Finset ℕ} (hI : ∀ i ∈ I, i ≤ n)
    {S V : Set (Sp 3)} {D : ℕ → Set (Sp 2)} {α a b β : ℕ → ℝ}
    (ord : ∀ i ≤ n, α i < a i ∧ a i < b i ∧ b i < β i) (nx : ∀ i < n, β i < α (i + 1))
    (hlo : ∀ i ≤ n, lo ≤ α i) (hhi : ∀ i ≤ n, β i ≤ hi)
    (fl : ∀ i ∈ I, HasFloors S V (D i) (α i) (a i) (b i) (β i))
    (hS : ∀ i ∈ I, ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ β i →
      (x ∈ S'.space ↔ x ∈ removed S V (D i) (a i) (b i)))
    (wt : ∀ i ≤ n, Wt Q₀ k₀ (α i) ∧ Wt Q₀ k₀ (a i) ∧ Wt Q₀ k₀ (b i) ∧ Wt Q₀ k₀ (β i))
    (inact : ∀ i ≤ n, i ∉ I → ∃ Γ : Set (Sp 2), ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ β i →
      (x ∈ S'.space ↔ hor x ∈ Γ))
    (bands : ∀ i < n, ∃ Γ : Set (Sp 2), Γ ⊆ C ∧ interior Γ = ∅ ∧
      IsMove N' C Γ S'.space (β i) (α (i + 1))) :
    ∃ L : Sp 3 → Sp 3,
      IsDist (1 + ((2 * (n + 1) : ℕ) : ℝ) * (5 * N * R₀)) L (wall C lo hi) (wall C lo hi) ∧
      IsRatPW Q₀ (18 * k + 5) (1 + ((2 * (n + 1) : ℕ) : ℝ) * (5 * T.faces.ncard + 1)) L
        (wall C lo hi) ∧
      (∀ x, hor (L x) = hor x) ∧
      HasCores N' C (L '' S'.space) (2 / (2 * Q₀) ^ (4 * k₀ + 7)) Q₀ (10 * k₀ + 21)
        ((n + 1) * (2 * ⌊Q₀⌋₊ + 1)) (2 / (2 * Q₀) ^ (4 * k₀ + 7)) (2 / (2 * Q₀) ^ (4 * k₀ + 7))
        (α 0) (β n) := by
  obtain ⟨L, L1, L2, L3, L4, L5, L6⟩ := exists_tower_lift g hQ₀ rc hS' hcard hk cC vC hT hI ord
    (fun i hi => (nx i hi).le) hlo hhi fl hS (fun i hi => wt i (hI i hi))
  refine ⟨L, L1, L2, L3, ?_⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = 2 / (2 * Q₀) ^ (4 * k₀ + 7) := ⟨_, rfl⟩
  rw [← hℓ]
  have Q0 : (0 : ℝ) < Q₀ := by linarith
  have q2 : (1 : ℝ) ≤ 2 * Q₀ := by linarith
  have ℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have pw : ∀ j : ℕ, j ≤ 4 * k₀ + 7 → ℓ ≤ 2 / (2 * Q₀) ^ j := fun j hj => by
    rw [hℓ]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ q2 hj)
  have small : ∀ (x : ℝ) (j : ℕ), Wt Q₀ j x → 0 < x → j ≤ 4 * k₀ + 7 → ℓ ≤ x :=
    fun x j hx x0 hj => (pw j hj).trans (hx.le_of_pos x0)
  have hℓε : ∀ {ε : ℝ} {m : ℕ}, Wt Q₀ (4 * k₀ + 6) ε → 0 < ε → (m : ℝ) + 1 ≤ Q₀ →
      ℓ ≤ ε / (2 * ((m : ℝ) + 1)) := fun {ε m} hε ε0 hm => by
    have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [le_div_iff₀ (by positivity)]
    have e1 : ℓ * (2 * Q₀) = 2 / (2 * Q₀) ^ (4 * k₀ + 6) := by
      rw [hℓ, pow_succ]; field_simp
    have h1 := hε.le_of_pos ε0
    have h2 : ℓ * (2 * ((m : ℝ) + 1)) ≤ ℓ * (2 * Q₀) :=
      mul_le_mul_of_nonneg_left (by linarith) ℓ0.le
    linarith
  -- the heights are ordered
  have αβ : ∀ i ≤ n, α i < β i := fun i hi => by
    obtain ⟨o1, o2, o3⟩ := ord i hi
    linarith
  have βmono : ∀ j i, j ≤ i → i ≤ n → β j ≤ β i := by
    intro j i hji
    induction i, hji using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih =>
      exact fun h => by linarith [ih (by omega), nx i (by omega), αβ (i + 1) h]
  have αmono : ∀ j i, j ≤ i → i ≤ n → α j ≤ α i := by
    intro j i hji
    induction i, hji using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih =>
      exact fun h => by linarith [ih (by omega), nx i (by omega), αβ i (by omega)]
  -- the windows
  have hw : ∀ i ≤ n, HasCores N' C (L '' S'.space) ℓ Q₀ (10 * k₀ + 21) (2 * ⌊Q₀⌋₊) ℓ ℓ (α i)
      (β i) := by
    intro i hin
    obtain ⟨w1, w2, w3, w4⟩ := wt i hin
    have k0 := w1.pos
    by_cases hi' : i ∈ I
    · obtain ⟨mB, QB, εB, eB, sB, yB⟩ := L5 i hi'
      obtain ⟨mT, QT, εT, eT, sT, yT⟩ := L6 i hi'
      have wm : Wt Q₀ (2 * k₀ + 2) ((a i + b i) / 2) :=
        ((w2.add w3).div (Wt.two hQ₀)).mono hQ₀ (by omega)
      have cB := sB.hasCores (N := N') (C := C) (κ := 10 * k₀ + 21) yB
        (hℓε sB.wt sB.pos sB.card) hQ₀ (w1.mono hQ₀ (by omega)) (w2.mono hQ₀ (by omega)) wm
        (by omega)
      have cT := sT.hasCores (N := N') (C := C) (κ := 10 * k₀ + 21) yT
        (hℓε sT.wt sT.pos sT.card) hQ₀ wm (w3.mono hQ₀ (by omega)) (w4.mono hQ₀ (by omega))
        (by omega)
      have eB := small εB _ sB.wt sB.pos (by omega)
      have eT := small εT _ sT.wt sT.pos (by omega)
      have mB' : mB ≤ ⌊Q₀⌋₊ := Nat.le_floor (by linarith [sB.card])
      have mT' : mT ≤ ⌊Q₀⌋₊ := Nat.le_floor (by linarith [sT.card])
      exact (cB.append cT (by linarith [sT.pos]) sT.pos.le sB.pos.le).mono (by omega) eB eT
    · obtain ⟨Γ, hΓ⟩ := inact i hin hi'
      have len : α i + ℓ ≤ β i := by
        have := small (β i - α i) _ (w4.sub w1) (by linarith [αβ i hin]) (by omega)
        linarith
      refine (hasCores_col (ℓ' := ℓ) (Γ := Γ) len ℓ0.le (fun x h1 h2 => ?_) (w1.mono hQ₀ (by omega))
        (w4.mono hQ₀ (by omega))).mono (Nat.zero_le _) le_rfl le_rfl
      refine (L4 x fun j hj => ?_).trans (hΓ x h1 h2)
      have hjn := hI j hj
      rcases Nat.lt_or_ge j i with c | c
      · exact Or.inr (by linarith [nx j (by omega), αmono (j + 1) i c hin])
      · have c' : i < j := lt_of_le_of_ne c fun e => hi' (e ▸ hj)
        exact Or.inl (by linarith [nx i (by omega), αmono (i + 1) j c' hjn])
  -- the bands
  have hb : ∀ i < n, HasCores N' C (L '' S'.space) ℓ Q₀ (10 * k₀ + 21) 1 0 0 (β i)
      (α (i + 1)) := by
    intro i hin
    obtain ⟨Γ, hΓC, hΓi, G, g1, g2, g3, g4⟩ := bands i hin
    have k0 := (wt i hin.le).1.pos
    have out : ∀ y : Sp 3, β i ≤ y 2 → y 2 ≤ α (i + 1) → ∀ j ∈ I, y 2 ≤ α j ∨ β j ≤ y 2 :=
      fun y b1 b2 j hj => by
        rcases Nat.lt_or_ge i j with c | c
        · exact Or.inl (b2.trans (αmono (i + 1) j c (hI j hj)))
        · exact Or.inr ((βmono j i c hin.le).trans b1)
    have mv : IsMove N' C Γ (L '' S'.space) (β i) (α (i + 1)) := by
      refine ⟨G, g1, g2, g3, ?_⟩
      rw [← g4]
      ext y
      constructor
      · rintro ⟨hy, b1, b2⟩
        exact ⟨(L4 y (out y b1 b2)).1 hy, b1, b2⟩
      · rintro ⟨hy, b1, b2⟩
        exact ⟨(L4 y (out y b1 b2)).2 hy, b1, b2⟩
    exact mv.hasCores hΓC hC hΓi (nx i hin) ((wt i hin.le).2.2.2.mono hQ₀ (by omega))
      ((wt (i + 1) hin).1.mono hQ₀ (by omega))
  have := HasCores.tower ℓ0.le n hw hb
  exact this

end DetCofPos.Alexander
