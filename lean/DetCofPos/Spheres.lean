import DetCofPos.Density

/-!
# Systems of spheres (Definition 1.1 of [CT])

Subsets of `ℝ³` and bi-Lipschitz maps, always for the Euclidean distance `eN (x - y)`.

`inner S` is the union of the bounded connected components of `ℝ³ \ S`. If `S` is a topological
sphere, this is *the* bounded component, by the Jordan–Brouwer theorem, which is not used here.
-/

open Filter Topology Set

namespace DetCofPos

/-- The round sphere `S_r`. -/
def sph (r : ℝ) : Set (Sp 3) := {x | eN x = r}

/-- The open band `{| |x| - r | < w}`. -/
def band (r w : ℝ) : Set (Sp 3) := {x | |eN x - r| < w}

/-- The closed annulus `{r ≤ |z| ≤ s}`. -/
def annulus (r s : ℝ) : Set (Sp 3) := {z | r ≤ eN z ∧ eN z ≤ s}

/-- The union of the bounded connected components of `ℝ³ \ S`. -/
def inner (S : Set (Sp 3)) : Set (Sp 3) :=
  {x | x ∈ Sᶜ ∧ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

/-- The union of the unbounded connected components of `ℝ³ \ S`. -/
def outer (S : Set (Sp 3)) : Set (Sp 3) :=
  {x | x ∈ Sᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Sᶜ x)}

/-- The closed region between two nested spheres: `(I ∪ S) \ I'` with `I = inner S`,
`I' = inner S'`. -/
def gap (S S' : Set (Sp 3)) : Set (Sp 3) := (inner S ∪ S) \ inner S'

/-- `f` is `D`-bi-Lipschitz on `E` for the Euclidean distance. -/
def BiLip (D : ℝ) (f : Sp 3 → Sp 3) (E : Set (Sp 3)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, D⁻¹ * eN (x - y) ≤ eN (f x - f y) ∧ eN (f x - f y) ≤ D * eN (x - y)

/-- **Definition 1.1 of [CT].** A system of spheres of type `(b, M)` for `h`. Here `a = 4/5`,
`t_k = r_k - r_{k+1}`, `I_k = inner (S k)` and `E_k = gap (S k) (S (k + 1))`. -/
structure SphereSystem (h : Sp 3 → Sp 3) (b M : ℝ) where
  /-- the radii `r_k` -/
  r : ℕ → ℝ
  /-- the half-widths `w_k` -/
  w : ℕ → ℝ
  /-- the spheres `Σ_k` -/
  S : ℕ → Set (Sp 3)
  /-- the charts `ψ_k` -/
  ψ : ℕ → Sp 3 → Sp 3
  /-- the exterior chart `ψ_*` -/
  ψs : Sp 3 → Sp 3
  /-- the bi-Lipschitz constants `D_k` -/
  D : ℕ → ℝ
  /-- the bi-Lipschitz constant `D_*` -/
  Ds : ℝ
  -- (S1)
  r_anti : StrictAnti r
  r_lim : Tendsto r atTop (𝓝 (4 / 5))
  r_zero : r 0 = 7 / 8
  w_pos : ∀ k, 0 < w k
  w_zero : w 0 ≤ 1 / 100
  w_add : ∀ k, w k + w (k + 1) ≤ r k - r (k + 1)
  -- (S2)
  S_subset : ∀ k, S k ⊆ h '' band (r k) (w k)
  S_sphere : ∀ k, Nonempty (S k ≃ₜ sph 1)
  h_inner : ∀ k, h '' sph (4 / 5) ⊆ inner (S k)
  -- (S3)
  D_one : ∀ k, 1 ≤ D k
  ψ_lip : ∀ k, BiLip (D k) (ψ k) (gap (S k) (S (k + 1)))
  ψ_image : ∀ k, ψ k '' gap (S k) (S (k + 1)) = annulus 1 2
  ψ_in : ∀ k, ψ k '' S (k + 1) = sph 1
  ψ_out : ∀ k, ψ k '' S k = sph 2
  Ds_one : 1 ≤ Ds
  ψs_lip : BiLip Ds ψs (inner (S 0))ᶜ
  ψs_image : ψs '' (inner (S 0))ᶜ = {z | 1 / 2 ≤ eN z}
  ψs_id : ∀ y, 93 / 100 ≤ eN y → ψs y = y
  ψ_zero : ∀ y ∈ S 0, ψ 0 y = (4 : ℝ) • ψs y
  ψ_succ : ∀ k, ∀ y ∈ S (k + 1), ψ (k + 1) y = (2 : ℝ) • ψ k y
  -- (S4)
  log_Ds : Real.log Ds ≤ M
  log_D : ∀ k, Real.log (D k) + Real.log (1 / (r k - r (k + 1))) ≤ M * b ^ k

/-- `η(b) = 3 - max {p (b - 1/b), 2 s (b - 1/b), 3 q (b² - 1)}`. -/
noncomputable def etaC (p : ℝ) (sc : CofExp) (q b : ℝ) : ℝ :=
  3 - max (max (p * (b - 1 / b)) (2 * (sc : ℝ) * (b - 1 / b))) (3 * q * (b ^ 2 - 1))

/-- `b_*`: the largest number such that `η > 0` on `]1, b_*[`. -/
noncomputable def bStar (p : ℝ) (sc : CofExp) (q : ℝ) : ℝ := sSup {β | 1 < β ∧ ∀ b ∈ Ioo 1 β, 0 < etaC p sc q b}

/-- The interval `]1, b_*[` is not empty. -/
theorem exists_mem_Ioo_bStar {p : ℝ} {sc : CofExp} {q : ℝ} (hp : 0 < p) (hq : 0 < q) : ∃ b, b ∈ Ioo 1 (bStar p sc q) := by
  have hbdd : BddAbove {β | 1 < β ∧ ∀ b ∈ Ioo 1 β, 0 < etaC p sc q b} := by
    refine ⟨2 + 1 / q, fun β hβ => ?_⟩
    by_contra hlt
    push Not at hlt
    have hq' : 0 < 1 / q := by positivity
    have h1 := hβ.2 (2 + 1 / q) ⟨by linarith, hlt⟩
    have h2 : 3 * q * ((2 + 1 / q) ^ 2 - 1) = 9 * q + 12 + 3 / q := by field_simp; ring
    have h3 : 0 < 3 / q := by positivity
    have h4 := le_max_right (max (p * ((2 + 1 / q) - 1 / (2 + 1 / q)))
      (2 * (sc : ℝ) * ((2 + 1 / q) - 1 / (2 + 1 / q)))) (3 * q * ((2 + 1 / q) ^ 2 - 1))
    rw [etaC] at h1
    linarith
  -- a small explicit element of the set
  set β : ℝ := 1 + min 1 (1 / (2 * (p + 2 * (sc : ℝ) + 3 * q))) with hβ
  have hs := sc.pos
  have hpq : 0 < p + 2 * (sc : ℝ) + 3 * q := by positivity
  have hm : 0 < min (1 : ℝ) (1 / (2 * (p + 2 * (sc : ℝ) + 3 * q))) := lt_min one_pos (by positivity)
  have hmem : β ∈ {β | 1 < β ∧ ∀ b ∈ Ioo 1 β, 0 < etaC p sc q b} := by
    refine ⟨by rw [hβ]; linarith, fun b hb => ?_⟩
    have e1 : b - 1 ≤ 1 := by linarith [hb.2, min_le_left (1 : ℝ) (1 / (2 * (p + 2 * (sc : ℝ) + 3 * q)))]
    have e2 : (b - 1) * (p + 2 * (sc : ℝ) + 3 * q) ≤ 1 / 2 := by
      have : b - 1 ≤ 1 / (2 * (p + 2 * (sc : ℝ) + 3 * q)) := by
        linarith [hb.2, min_le_right (1 : ℝ) (1 / (2 * (p + 2 * (sc : ℝ) + 3 * q)))]
      calc (b - 1) * (p + 2 * (sc : ℝ) + 3 * q) ≤ 1 / (2 * (p + 2 * (sc : ℝ) + 3 * q)) * (p + 2 * (sc : ℝ) + 3 * q) := by gcongr
        _ = 1 / 2 := by field_simp
    have hb0 : 0 < b := by linarith [hb.1]
    have e3 : b - 1 / b ≤ 2 * (b - 1) := by
      have : b - 1 / b = (b - 1) * ((b + 1) / b) := by field_simp; ring
      rw [this, mul_comm]
      gcongr
      · linarith [hb.1]
      · rw [div_le_iff₀ hb0]; linarith [hb.1]
    have e4 : b ^ 2 - 1 ≤ 3 * (b - 1) := by nlinarith [hb.1]
    have b1 := hb.1
    have f1 : p * (b - 1 / b) < 3 := by
      calc p * (b - 1 / b) ≤ p * (2 * (b - 1)) := by gcongr
        _ < 3 := by nlinarith [mul_pos (sub_pos.2 b1) hs, mul_pos (sub_pos.2 b1) hp, mul_pos (sub_pos.2 b1) hq]
    have f3 : 2 * (sc : ℝ) * (b - 1 / b) < 3 := by
      calc 2 * (sc : ℝ) * (b - 1 / b) ≤ 2 * (sc : ℝ) * (2 * (b - 1)) := by gcongr
        _ < 3 := by nlinarith [mul_pos (sub_pos.2 b1) hs, mul_pos (sub_pos.2 b1) hp, mul_pos (sub_pos.2 b1) hq]
    have f2 : 3 * q * (b ^ 2 - 1) < 3 := by
      calc 3 * q * (b ^ 2 - 1) ≤ 3 * q * (3 * (b - 1)) := by gcongr
        _ < 3 := by nlinarith [mul_pos (sub_pos.2 b1) hs, mul_pos (sub_pos.2 b1) hp, mul_pos (sub_pos.2 b1) hq]
    rw [etaC]
    linarith [max_lt (max_lt f1 f3) f2]
  exact ⟨(1 + β) / 2, by rw [hβ]; linarith, by
    have := le_csSup hbdd hmem
    have h1 : 1 < β := hmem.1
    exact lt_of_lt_of_le (by linarith) this⟩

end DetCofPos
