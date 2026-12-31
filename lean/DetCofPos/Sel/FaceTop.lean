import DetCofPos.Sel.FacePat
import DetCofPos.Sel.TopComp

/-!
# From a compact subset of a face to a pattern

`FaceTop m D` is a compact subset `F` of the unit square that avoids the corners, with integer
positions `q σ τ` for its points on the boundary, in the same order.

* `FaceTop.data`: the components of `F` that meet the boundary give a `FaceData`. The sets of
  parameters do not cross by `no_cross`.
* `FaceTop.label`: a function that is locally constant outside `F` takes the same value at two
  points of the boundary, if no set of the discrete pattern separates the corresponding points.

This is a part of steps (4b) and (4f) of the proof of Theorem 2.1 of [v2] without the theorem of
Bing.
-/

open Set Topology

namespace DetCofPos

/-! ### The boundary of the unit square -/

/-- The boundary of the unit square, for `0 ≤ θ ≤ 4`. -/
noncomputable def bdR (θ : ℝ) : ℝ × ℝ :=
  (max 0 (min 1 (min θ (3 - θ))), max 0 (min 1 (min (θ - 1) (4 - θ))))

theorem continuous_bdR : Continuous bdR := by unfold bdR; fun_prop

theorem bdR_mem (θ : ℝ) : bdR θ ∈ rect 0 1 0 1 :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

theorem bdR_bdTh (σ : Fin 4) {τ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) : bdR (bdTh σ τ) = edgePt σ τ := by
  obtain ⟨h0, h1⟩ := h
  fin_cases σ <;> refine Prod.ext ?_ ?_ <;>
    simp only [bdR, bdTh, edgePt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> grind

theorem exists_bdTh {θ : ℝ} (h0 : 0 ≤ θ) (h4 : θ ≤ 4) :
    ∃ (σ : Fin 4) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 ∧ bdTh σ τ = θ := by
  by_cases h1 : θ ≤ 1
  · exact ⟨0, θ, ⟨h0, h1⟩, by simp [bdTh]⟩
  by_cases h2 : θ ≤ 2
  · exact ⟨1, θ - 1, ⟨by linarith, by linarith⟩, by simp [bdTh]⟩
  by_cases h3 : θ ≤ 3
  · exact ⟨2, θ - 2, ⟨by linarith, by linarith⟩, by simp [bdTh]⟩
  · exact ⟨3, θ - 3, ⟨by linarith, by linarith⟩, by simp [bdTh]⟩

/-! ### The converse of the path lemmas -/

/-- Neighbours on the boundary have consecutive parameters. -/
theorem bdL_consecutive {i j : Fin 3} {m : ℤ} (hij : i ≠ j) (hm : 2 < m) {s s' : ℤ}
    (s0 : 0 ≤ s) (s1 : s < 4 * m) (s0' : 0 ≤ s') (s1' : s' < 4 * m) {δ : Fin 3 × Bool}
    (e : bdL i j m s' = nb (bdL i j m s) δ) :
    s' = s + 1 ∨ s = s' + 1 ∨ (s = 0 ∧ s' = 4 * m - 1) ∨ (s' = 0 ∧ s = 4 * m - 1) := by
  have n3 : s' ≠ s := by
    rintro rfl
    have := congrFun e δ.1
    rw [nb_self] at this
    split_ifs at this <;> omega
  have k := kAdj_nb (bdL i j m s) δ
  have k1 := abs_le.1 (k i); have k2 := abs_le.1 (k j)
  have k3 : bdL i j m s i = nb (bdL i j m s) δ i ∨ bdL i j m s j = nb (bdL i j m s) δ j := by
    by_cases h : i = δ.1
    · right; rw [nb_ne _ _ fun h' => hij (h.trans h'.symm)]
    · left; rw [nb_ne _ _ h]
  rw [← e, bdL_i, bdL_i] at k1 k3
  rw [← e, bdL_j hij, bdL_j hij] at k2
  rw [bdL_j hij, bdL_j hij] at k3
  simp only [bdX, bdY] at k1 k2 k3
  split_ifs at k1 k2 k3 <;> omega

theorem FaceData.conn_cases {i j : Fin 3} {m D : ℤ} {ι : Type*} (Φ : FaceData m D ι) (hij : i ≠ j)
    (c : ι) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4 * m) (haT : a ∉ Φ.T c)
    (hbT : b ∉ Φ.T c)
    (h : Conn (Lay {i, j} m 0 \ bdL i j m '' Φ.T c) (bdL i j m a) (bdL i j m b)) :
    (∀ t ∈ Φ.T c, ¬ (a ≤ t ∧ t ≤ b)) ∨ ∀ t ∈ Φ.T c, a < t ∧ t < b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨t, ht, t1, t2⟩, t', ht', t3⟩ := hcon
  have hD := Φ.hD; have hm := Φ.hm
  have r := Φ.range ht; have r' := Φ.range ht'
  have n1 : t ≠ a := fun h => haT (h ▸ ht)
  have n2 : t ≠ b := fun h => hbT (h ▸ ht)
  have n3 : t' ≠ a := fun h => haT (h ▸ ht')
  have n4 : t' ≠ b := fun h => hbT (h ▸ ht')
  -- the arc from `t'` to `t`
  let arc : ℤ → Prop := fun s => (t' < a ∧ t' < s ∧ s < t) ∨ (b < t' ∧ (s < t ∨ t' < s))
  have := h {y | ∃ s, 0 ≤ s ∧ s < 4 * m ∧ arc s ∧ bdL i j m s = y}
    ⟨a, ha, by omega, by simp only [arc]; omega, rfl⟩ (by
      rintro _ ⟨s, s0, s1, hs, rfl⟩ δ hδ
      obtain ⟨s', s0', s1', e⟩ := exists_bdL hij (by omega) hδ.1
      have hs' : s' ∉ Φ.T c := fun h => hδ.2 ⟨s', h, e⟩
      have m1 : s' ≠ t := fun h => hs' (h ▸ ht)
      have m2 : s' ≠ t' := fun h => hs' (h ▸ ht')
      have := bdL_consecutive hij (by omega) s0 s1 s0' s1' e
      have l1 : t < 4 * m - 1 ∧ t' < 4 * m - 1 := by
        constructor
        · obtain ⟨σ, h0, h1, h2, h3⟩ := Φ.mid c t ht
          obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
          all_goals omega
        · obtain ⟨σ, h0, h1, h2, h3⟩ := Φ.mid c t' ht'
          obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
          all_goals omega
      exact ⟨s', s0', s1', by simp only [arc] at hs ⊢; omega, e⟩)
  obtain ⟨s, s0, s1, hs, e⟩ := this
  simp only [arc] at hs
  by_cases hb4 : b = 4 * m
  · rw [hb4, bdL_last (by omega), ← bdL_zero (i := i) (j := j) (m := m) (by omega)] at e
    have := bdL_inj hij (by omega) s1 (by omega) s0 le_rfl e
    omega
  · have := bdL_inj hij (by omega) s1 (by omega) s0 (by omega) e
    omega

/-! ### The pattern of a compact set -/

theorem ind2_parity {A B C D : Prop} (h : ind2 A + ind2 B + (ind2 C + ind2 D) = 0) :
    (A ↔ B) ↔ (C ↔ D) := by
  have e : ∀ {P : Prop}, P → ind2 P = 1 := fun h => ind2_pos h
  have e' : ∀ {P : Prop}, ¬ P → ind2 P = 0 := fun h => ind2_neg h
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
    simp only [a, b, c, d, e trivial, e' not_false, iff_true, iff_false, not_true_eq_false]
      at h ⊢ <;> exact absurd h (by decide)

/-- A compact subset of the unit square with positions for its points on the boundary. -/
structure FaceTop (m D : ℤ) where
  F : Set (ℝ × ℝ)
  hF : IsCompact F
  sub : F ⊆ rect 0 1 0 1
  corner : ∀ σ, edgePt σ 0 ∉ F
  q : Fin 4 → ℝ → ℤ
  hD : 0 < D
  hm : 2 * D < m
  mid : ∀ σ, ∀ τ ∈ Ioo (0 : ℝ) 1, edgePt σ τ ∈ F →
    ((σ : ℕ) : ℤ) * m + D < q σ τ ∧ q σ τ < ((σ : ℕ) : ℤ) * m + m - D
  mono : ∀ σ, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ τ' ∈ Ioo (0 : ℝ) 1, edgePt σ τ ∈ F → edgePt σ τ' ∈ F →
    τ < τ' → q σ τ + 2 ≤ q σ τ'

namespace FaceTop

variable {m D : ℤ} (Ψ : FaceTop m D)

/-- The points of `F` on the boundary. -/
def E : Set (Fin 4 × ℝ) := {p | p.2 ∈ Ioo (0 : ℝ) 1 ∧ edgePt p.1 p.2 ∈ Ψ.F}

/-- The components of `F` that meet the boundary. -/
def Cp : Type := {C : Set (ℝ × ℝ) // ∃ p ∈ Ψ.E, C = connectedComponentIn Ψ.F (edgePt p.1 p.2)}

theorem q_lt {p p' : Fin 4 × ℝ} (h : p ∈ Ψ.E) (h' : p' ∈ Ψ.E)
    (hlt : bdTh p.1 p.2 < bdTh p'.1 p'.2) : Ψ.q p.1 p.2 + 2 ≤ Ψ.q p'.1 p'.2 := by
  obtain ⟨σ, τ⟩ := p
  obtain ⟨σ', τ'⟩ := p'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  simp only at *
  by_cases hσ : σ = σ'
  · subst hσ
    exact Ψ.mono σ τ h1 τ' h1' h2 h2' (by simpa [bdTh] using hlt)
  · have a := Ψ.mid σ τ h1 h2
    have a' := Ψ.mid σ' τ' h1' h2'
    have hD := Ψ.hD; have hm := Ψ.hm
    have hlt' : (σ : ℕ) < (σ' : ℕ) := by
      by_contra h3
      have h4 : (σ' : ℕ) + 1 ≤ (σ : ℕ) := by
        have : (σ : ℕ) ≠ (σ' : ℕ) := fun h => hσ (Fin.ext h)
        omega
      have h5 : (((σ' : ℕ) : ℝ) + 1) ≤ ((σ : ℕ) : ℝ) := by exact_mod_cast h4
      simp only [bdTh] at hlt
      linarith [h1.1, h1'.2]
    have h6 : (((σ : ℕ) : ℤ) + 1) * m ≤ ((σ' : ℕ) : ℤ) * m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt') (by omega)
    rw [add_mul, one_mul] at h6
    omega

include Ψ in
theorem th_inj {p p' : Fin 4 × ℝ} (h : p ∈ Ψ.E) (h' : p' ∈ Ψ.E)
    (e : bdTh p.1 p.2 = bdTh p'.1 p'.2) : p = p' := by
  obtain ⟨σ, τ⟩ := p
  obtain ⟨σ', τ'⟩ := p'
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  obtain ⟨⟨h1', h2'⟩, -⟩ := h'
  simp only [bdTh] at *
  have h3 : ((σ : ℕ) : ℝ) < ((σ' : ℕ) : ℝ) + 1 := by linarith
  have h4 : ((σ' : ℕ) : ℝ) < ((σ : ℕ) : ℝ) + 1 := by linarith
  have h5 : (σ : ℕ) < (σ' : ℕ) + 1 := by exact_mod_cast h3
  have h6 : (σ' : ℕ) < (σ : ℕ) + 1 := by exact_mod_cast h4
  have h7 : (σ : ℕ) = (σ' : ℕ) := by omega
  refine Prod.ext (Fin.ext h7) ?_
  rw [h7] at e; simpa using e

theorem q_lt_iff {p p' : Fin 4 × ℝ} (h : p ∈ Ψ.E) (h' : p' ∈ Ψ.E) :
    Ψ.q p.1 p.2 < Ψ.q p'.1 p'.2 ↔ bdTh p.1 p.2 < bdTh p'.1 p'.2 := by
  constructor
  · intro hq
    by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h1 | h1
    · have := Ψ.q_lt h' h h1; omega
    · have e : p = p' := Ψ.th_inj h h' h1.symm
      rw [e] at hq; exact lt_irrefl _ hq
  · intro h1; have := Ψ.q_lt h h' h1; omega

theorem q_near {p p' : Fin 4 × ℝ} (h : p ∈ Ψ.E) (h' : p' ∈ Ψ.E)
    (hq : |Ψ.q p.1 p.2 - Ψ.q p'.1 p'.2| ≤ 1) : p = p' := by
  have h0 := abs_le.1 hq
  refine Ψ.th_inj h h' (le_antisymm ?_ ?_) <;> by_contra hcon
  · have := Ψ.q_lt h' h (not_le.1 hcon); omega
  · have := Ψ.q_lt h h' (not_le.1 hcon); omega

variable {Ψ}

theorem Cp.sub (C : Ψ.Cp) : C.1 ⊆ Ψ.F := by
  obtain ⟨_, p, -, rfl⟩ := C; exact connectedComponentIn_subset _ _

theorem Cp.eq_comp (C : Ψ.Cp) {z : ℝ × ℝ} (hz : z ∈ C.1) : C.1 = connectedComponentIn Ψ.F z := by
  obtain ⟨p, -, e⟩ := C.2; rw [e] at hz ⊢; exact connectedComponentIn_eq hz

theorem Cp.eq_of (C C' : Ψ.Cp) {z : ℝ × ℝ} (hz : z ∈ C.1) (hz' : z ∈ C'.1) : C = C' :=
  Subtype.ext ((C.eq_comp hz).trans (C'.eq_comp hz').symm)

variable (Ψ) in
/-- The component of a point of the boundary. -/
def of {p : Fin 4 × ℝ} (hp : p ∈ Ψ.E) : Ψ.Cp :=
  ⟨connectedComponentIn Ψ.F (edgePt p.1 p.2), p, hp, rfl⟩

theorem mem_of {p : Fin 4 × ℝ} (hp : p ∈ Ψ.E) : edgePt p.1 p.2 ∈ (Ψ.of hp).1 :=
  mem_connectedComponentIn hp.2

theorem Cp.isPreconnected (C : Ψ.Cp) : IsPreconnected C.1 := by
  obtain ⟨_, p, -, rfl⟩ := C; exact isPreconnected_connectedComponentIn

theorem Cp.isCompact (C : Ψ.Cp) : IsCompact C.1 := by
  obtain ⟨_, p, hp, rfl⟩ := C
  have : CompactSpace Ψ.F := isCompact_iff_compactSpace.1 Ψ.hF
  change IsCompact (connectedComponentIn Ψ.F (edgePt p.1 p.2))
  rw [connectedComponentIn_eq_image hp.2]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem finite_Cp (hE : Ψ.E.Finite) : Finite Ψ.Cp := by
  have : Finite Ψ.E := hE
  exact Finite.of_surjective (fun p : Ψ.E => Ψ.of p.2) fun C => by
    obtain ⟨_, p, hp, rfl⟩ := C; exact ⟨⟨p, hp⟩, rfl⟩

theorem card_Cp (hE : Ψ.E.Finite) : Nat.card Ψ.Cp ≤ Ψ.E.ncard := by
  have : Finite Ψ.E := hE
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (fun p : Ψ.E => Ψ.of p.2) fun C => by
    obtain ⟨_, p, hp, rfl⟩ := C; exact ⟨⟨p, hp⟩, rfl⟩

variable (Ψ) in
/-- **The data on the boundary of the face.** -/
def data : FaceData m D Ψ.Cp where
  T C := {t | ∃ p ∈ Ψ.E, edgePt p.1 p.2 ∈ C.1 ∧ Ψ.q p.1 p.2 = t}
  hD := Ψ.hD
  hm := Ψ.hm
  ne C := by
    obtain ⟨_, p, hp, rfl⟩ := C
    exact ⟨_, p, hp, mem_connectedComponentIn hp.2, rfl⟩
  mid C := by
    rintro _ ⟨p, hp, -, rfl⟩
    exact ⟨((p.1 : ℕ) : ℤ), by omega, by have := p.1.2; omega, Ψ.mid _ _ hp.1 hp.2⟩
  far C C' := by
    rintro _ ⟨p, hp, hC, rfl⟩ _ ⟨p', hp', hC', rfl⟩ h
    have := Ψ.q_near hp hp' h
    subst this
    exact ⟨rfl, Cp.eq_of C C' hC hC'⟩
  cross C C' hne := by
    rintro _ ⟨p, hp, hC, rfl⟩ _ ⟨p', hp', hC', rfl⟩ _ ⟨r, hr, hD, rfl⟩ _ ⟨r', hr', hD', rfl⟩
    have := no_cross C.isCompact C'.isCompact C.isPreconnected C'.isPreconnected
      (C.sub.trans Ψ.sub) (C'.sub.trans Ψ.sub)
      (disjoint_left.2 fun z h h' => hne (Cp.eq_of C C' h h')) hp.1 hp'.1 hr.1 hr'.1 hC hC' hD hD'
    rw [Ψ.q_lt_iff hp hr, Ψ.q_lt_iff hp hr', Ψ.q_lt_iff hp' hr, Ψ.q_lt_iff hp' hr']
    exact ind2_parity this

theorem mem_T {C : Ψ.Cp} {t : ℤ} :
    t ∈ Ψ.data.T C ↔ ∃ p ∈ Ψ.E, edgePt p.1 p.2 ∈ C.1 ∧ Ψ.q p.1 p.2 = t := Iff.rfl

/-- A point of `F` on the boundary is in `E`. -/
theorem exists_E {θ : ℝ} (h0 : 0 ≤ θ) (h4 : θ ≤ 4) (h : bdR θ ∈ Ψ.F) :
    ∃ p ∈ Ψ.E, bdTh p.1 p.2 = θ ∧ edgePt p.1 p.2 = bdR θ := by
  obtain ⟨σ, τ, hτ, rfl⟩ := exists_bdTh h0 h4
  rw [bdR_bdTh σ hτ] at h ⊢
  have h1 : τ ≠ 0 := by rintro rfl; exact Ψ.corner σ h
  have h2 : τ ≠ 1 := by
    rintro rfl
    refine Ψ.corner (σ + 1) ?_
    convert h using 1
    fin_cases σ <;> simp [edgePt]
  exact ⟨(σ, τ), ⟨⟨lt_of_le_of_ne hτ.1 h1.symm, lt_of_le_of_ne hτ.2 h2⟩, h⟩, rfl, rfl⟩

/-- **The labels on the boundary of a face.** The integer parameters `a`, `b` and the real
parameters `θ`, `θ'` have the same position with respect to the points of `F`. -/
theorem label {i j : Fin 3} (hij : i ≠ j) {χ : ℝ × ℝ → ZMod 2}
    (hχ : ContinuousOn χ (rect 0 1 0 1 \ Ψ.F)) {a b : ℤ} {θ θ' : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 4 * m) (hb : 0 ≤ b ∧ b ≤ 4 * m) (hθ : 0 ≤ θ ∧ θ ≤ 4) (hθ' : 0 ≤ θ' ∧ θ' ≤ 4)
    (hθF : bdR θ ∉ Ψ.F) (hθF' : bdR θ' ∉ Ψ.F)
    (ca : ∀ p ∈ Ψ.E, Ψ.q p.1 p.2 ≠ a ∧ (Ψ.q p.1 p.2 < a ↔ bdTh p.1 p.2 < θ))
    (cb : ∀ p ∈ Ψ.E, Ψ.q p.1 p.2 ≠ b ∧ (Ψ.q p.1 p.2 < b ↔ bdTh p.1 p.2 < θ'))
    (h : ∀ C, Conn (Lay {i, j} m 0 \ bdL i j m '' Ψ.data.T C) (bdL i j m a) (bdL i j m b)) :
    χ (bdR θ) = χ (bdR θ') := by
  wlog hle : θ ≤ θ' generalizing a b θ θ'
  · refine (this hb ha hθ' hθ hθF' hθF cb ca (fun C => (h C).symm ?_) (le_of_not_ge hle)).symm
    exact Ψ.data.bdL_free hij C ha.1 ha.2 fun ⟨p, hp, _, e⟩ => (ca p hp).1 e
  refine eq_of_comps Ψ.hF hχ (And.intro (bdR_mem _) hθF) (And.intro (bdR_mem _) hθF')
    fun z hz => ?_
  -- a point of the component on the boundary
  have pt : ∀ s, 0 ≤ s → s ≤ 4 → bdR s ∈ connectedComponentIn Ψ.F z →
      ∃ p, ∃ hp : p ∈ Ψ.E, bdTh p.1 p.2 = s ∧ (Ψ.of hp).1 = connectedComponentIn Ψ.F z := by
    intro s s0 s4 hs
    obtain ⟨p, hp, h1, h2⟩ := exists_E s0 s4 (connectedComponentIn_subset _ _ hs)
    exact ⟨p, hp, h1, by rw [← h2] at hs; exact (connectedComponentIn_eq hs).symm⟩
  have mem : ∀ s, 0 ≤ s → s ≤ 4 → bdR s ∈ connectedComponentIn Ψ.F z → s ≠ θ ∧ s ≠ θ' :=
    fun s _ _ hs => ⟨fun e => hθF (e ▸ connectedComponentIn_subset _ _ hs),
      fun e => hθF' (e ▸ connectedComponentIn_subset _ _ hs)⟩
  by_cases hin : ∃ s, θ ≤ s ∧ s ≤ θ' ∧ bdR s ∈ connectedComponentIn Ψ.F z
  swap
  · -- the arc between the points avoids the component
    refine ⟨bdR '' Icc θ θ', isCompact_Icc.image continuous_bdR,
      isPreconnected_Icc.image _ continuous_bdR.continuousOn, ?_, ?_, ⟨θ, ⟨le_rfl, hle⟩, rfl⟩,
      ⟨θ', ⟨hle, le_rfl⟩, rfl⟩⟩
    · rintro _ ⟨s, -, rfl⟩; exact bdR_mem s
    · refine disjoint_left.2 ?_
      rintro _ h1 ⟨s, hs, rfl⟩; exact hin ⟨s, hs.1, hs.2, h1⟩
  · -- the other arc avoids the component
    obtain ⟨s, s1, s2, hs⟩ := hin
    obtain ⟨n1, n2⟩ := mem s (by linarith) (by linarith) hs
    obtain ⟨p, hp, e1, e2⟩ := pt s (by linarith) (by linarith) hs
    have q1 : a < Ψ.q p.1 p.2 := by
      have := (ca p hp).1
      have h3 := (not_congr (ca p hp).2).2 (by rw [e1]; exact not_lt.2 s1)
      omega
    have q2 : Ψ.q p.1 p.2 < b := (cb p hp).2.2 (by rw [e1]; exact lt_of_le_of_ne s2 n2)
    have pT : Ψ.q p.1 p.2 ∈ Ψ.data.T (Ψ.of hp) := ⟨p, hp, mem_of hp, rfl⟩
    have hall := (Ψ.data.conn_cases hij (Ψ.of hp) ha.1 (by omega) hb.2
      (fun ⟨p, hp, _, e⟩ => (ca p hp).1 e) (fun ⟨p, hp, _, e⟩ => (cb p hp).1 e)
      (h (Ψ.of hp))).resolve_left fun h' => h' _ pT ⟨q1.le, q2.le⟩
    have out : ∀ u, 0 ≤ u → u ≤ 4 → bdR u ∈ connectedComponentIn Ψ.F z → θ < u ∧ u < θ' := by
      intro u u0 u4 hu
      obtain ⟨p', hp', e1', e2'⟩ := pt u u0 u4 hu
      have h3 := hall (Ψ.q p'.1 p'.2) ⟨p', hp', by rw [e2, ← e2']; exact mem_of hp', rfl⟩
      obtain ⟨n1', n2'⟩ := mem u u0 u4 hu
      constructor
      · by_contra h4
        have := (ca p' hp').2.2 (by rw [e1']; exact lt_of_le_of_ne (not_lt.1 h4) n1')
        omega
      · have := (cb p' hp').2.1 h3.2
        rwa [e1'] at this
    refine ⟨bdR '' Icc 0 θ ∪ bdR '' Icc θ' 4, (isCompact_Icc.image continuous_bdR).union
      (isCompact_Icc.image continuous_bdR), ?_, ?_, ?_, Or.inl ⟨θ, ⟨hθ.1, le_rfl⟩, rfl⟩,
      Or.inr ⟨θ', ⟨le_rfl, hθ'.2⟩, rfl⟩⟩
    · refine (isPreconnected_Icc.image _ continuous_bdR.continuousOn).union (bdR 0)
        ⟨0, ⟨le_rfl, hθ.1⟩, rfl⟩ ⟨4, ⟨hθ'.2, le_rfl⟩, ?_⟩
        (isPreconnected_Icc.image _ continuous_bdR.continuousOn)
      unfold bdR; norm_num
    · rintro _ (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩) <;> exact bdR_mem s
    · refine disjoint_left.2 ?_
      rintro _ h1 (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · have := out u hu.1 (by linarith [hu.2]) h1; linarith [hu.2]
      · have := out u (by linarith [hu.1]) hu.2 h1; linarith [hu.1]

end FaceTop

end DetCofPos
