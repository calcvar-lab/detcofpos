import DetCofPos.Sel.CubeFill

/-!
# The pattern on the boundary of a face

The boundary of the face `[0, m]²` in the directions `i`, `j` is parametrized by `bdL i j m t` for
`0 ≤ t ≤ 4 m`, from the first corner.

* `facePat`: finite sets `T c` of parameters, far from the corners and from each other, that do not
  cross, give a `Pattern`.
* `facePat_H_conn`: in this case the regions `H c` are connected. By `Pattern.conn`, the pieces of
  the filling are connected.
* `conn_bd`: two points of the boundary with no parameter of `T c` between them are joined outside
  `Γ c`.

This is a part of step (4b) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

variable {i j : Fin 3} {m D : ℤ}

/-- The first coordinate of the boundary of the square. -/
def bdX (m t : ℤ) : ℤ := if t ≤ m then t else if t ≤ 2 * m then m else if t ≤ 3 * m then 3 * m - t
  else 0

/-- The second coordinate of the boundary of the square. -/
def bdY (m t : ℤ) : ℤ := if t ≤ m then 0 else if t ≤ 2 * m then t - m else if t ≤ 3 * m then m
  else 4 * m - t

/-- The boundary of the face in the directions `i`, `j`. -/
def bdL (i j : Fin 3) (m t : ℤ) : Lat := fun l => if l = i then bdX m t else if l = j then bdY m t
  else 0

theorem bdL_i (t : ℤ) : bdL i j m t i = bdX m t := if_pos rfl
theorem bdL_j (h : i ≠ j) (t : ℤ) : bdL i j m t j = bdY m t := by simp [bdL, h.symm]
theorem bdL_o {l : Fin 3} (h : l ≠ i) (h' : l ≠ j) (t : ℤ) : bdL i j m t l = 0 := by
  simp [bdL, h, h']

theorem bdL_mem (hij : i ≠ j) (hm : 0 < m) {t : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 4 * m) :
    bdL i j m t ∈ Lay {i, j} m 0 := by
  have hx : 0 ≤ bdX m t ∧ bdX m t ≤ m := by unfold bdX; split_ifs <;> omega
  have hy : 0 ≤ bdY m t ∧ bdY m t ≤ m := by unfold bdY; split_ifs <;> omega
  have hz : (bdX m t = 0 ∨ bdX m t = m) ∨ (bdY m t = 0 ∨ bdY m t = m) := by
    unfold bdX bdY; split_ifs <;> omega
  refine ⟨fun l => ?_, ?_⟩
  · by_cases hl : l = i
    · subst hl; rw [if_pos (by simp), bdL_i]; omega
    · by_cases hl' : l = j
      · subst hl'; rw [if_pos (by simp), bdL_j hij]; omega
      · rw [if_neg (by simp [hl, hl']), bdL_o hl hl']
  · rcases hz with hz | hz
    · exact ⟨i, by simp, by rw [bdL_i]; omega⟩
    · exact ⟨j, by simp, by rw [bdL_j hij]; omega⟩

theorem exists_bdL (hij : i ≠ j) (hm : 0 < m) {x : Lat} (hx : x ∈ Lay {i, j} m 0) :
    ∃ t, 0 ≤ t ∧ t < 4 * m ∧ bdL i j m t = x := by
  have hi := InB.in hx.1 (i := i) (by simp)
  have hj := InB.in hx.1 (i := j) (by simp)
  have ho : ∀ l, l ≠ i → l ≠ j → x l = 0 := fun l h h' => InB.out hx.1 (by simp [h, h'])
  have hz : (x i = 0 ∨ x i = m) ∨ (x j = 0 ∨ x j = m) := by
    obtain ⟨-, l, hl, h⟩ := hx
    rcases Finset.mem_insert.1 hl with rfl | hl
    · left; omega
    · rw [Finset.mem_singleton] at hl; subst hl; right; omega
  have key : ∃ t, 0 ≤ t ∧ t < 4 * m ∧ bdX m t = x i ∧ bdY m t = x j := by
    by_cases h1 : x j = 0
    · exact ⟨x i, by omega, by omega, by unfold bdX; split_ifs <;> omega,
        by unfold bdY; split_ifs <;> omega⟩
    by_cases h2 : x i = m
    · exact ⟨m + x j, by omega, by omega, by unfold bdX; split_ifs <;> omega,
        by unfold bdY; split_ifs <;> omega⟩
    by_cases h3 : x j = m
    · exact ⟨3 * m - x i, by omega, by omega, by unfold bdX; split_ifs <;> omega,
        by unfold bdY; split_ifs <;> omega⟩
    · exact ⟨4 * m - x j, by omega, by omega, by unfold bdX; split_ifs <;> omega,
        by unfold bdY; split_ifs <;> omega⟩
  obtain ⟨t, h0, h1, h2, h3⟩ := key
  refine ⟨t, h0, h1, funext fun l => ?_⟩
  by_cases hl : l = i
  · subst hl; rw [bdL_i, h2]
  · by_cases hl' : l = j
    · subst hl'; rw [bdL_j hij, h3]
    · rw [bdL_o hl hl', ho l hl hl']

theorem bdL_inj (hij : i ≠ j) (hm : 0 < m) {t t' : ℤ} (h1 : t < 4 * m)
    (h1' : t' < 4 * m) (_ : 0 ≤ t) (_ : 0 ≤ t') (h : bdL i j m t = bdL i j m t') : t = t' := by
  have h2 := congrFun h i
  have h3 := congrFun h j
  rw [bdL_i, bdL_i] at h2
  rw [bdL_j hij, bdL_j hij] at h3
  unfold bdX at h2; unfold bdY at h3
  split_ifs at h2 h3 <;> omega

theorem bdL_zero (hm : 0 < m) : bdL i j m 0 = fun _ => 0 := by
  funext l
  have h1 : bdX m 0 = 0 := by unfold bdX; rw [if_pos hm.le]
  have h2 : bdY m 0 = 0 := by unfold bdY; rw [if_pos hm.le]
  simp only [bdL, h1, h2, ite_self]

theorem bdL_last (hm : 0 < m) : bdL i j m (4 * m) = fun _ => 0 := by
  funext l
  have h1 : bdX m (4 * m) = 0 := by unfold bdX; split_ifs <;> omega
  have h2 : bdY m (4 * m) = 0 := by unfold bdY; split_ifs <;> omega
  simp only [bdL, h1, h2, ite_self]

/-- The next point of the boundary is a neighbour. -/
theorem bdL_step (hij : i ≠ j) {t : ℤ} (h1 : t < 4 * m) :
    ∃ δ, bdL i j m (t + 1) = nb (bdL i j m t) δ := by
  have key : ∀ (l l' : Fin 3) (σ : Bool), l' ≠ l → (∀ k, k = l ∨ k = l' ∨ (k ≠ i ∧ k ≠ j)) →
      bdL i j m (t + 1) l = (if σ then bdL i j m t l + 1 else bdL i j m t l - 1) →
      bdL i j m (t + 1) l' = bdL i j m t l' → bdL i j m (t + 1) = nb (bdL i j m t) (l, σ) := by
    intro l l' σ hl hk h2 h3
    funext k
    rcases hk k with rfl | rfl | ⟨hk, hk'⟩
    · rw [h2, show nb (bdL i j m t) (k, σ) k = _ from nb_self _ (k, σ)]
    · rw [h3, nb_ne _ (l, σ) hl]
    · by_cases hkl : k = l
      · subst hkl; rw [h2, show nb (bdL i j m t) (k, σ) k = _ from nb_self _ (k, σ)]
      · rw [nb_ne _ (l, σ) hkl, bdL_o hk hk', bdL_o hk hk']
  have c1 : ∀ k, k = i ∨ k = j ∨ (k ≠ i ∧ k ≠ j) := fun k => by tauto
  have c2 : ∀ k, k = j ∨ k = i ∨ (k ≠ i ∧ k ≠ j) := fun k => by tauto
  by_cases a1 : t < m
  · refine ⟨_, key i j true hij.symm c1 ?_ ?_⟩ <;> simp only [bdL_i, bdL_j hij, bdX, bdY] <;>
      split_ifs <;> omega
  by_cases a2 : t < 2 * m
  · refine ⟨_, key j i true hij c2 ?_ ?_⟩ <;> simp only [bdL_i, bdL_j hij, bdX, bdY] <;>
      split_ifs <;> omega
  by_cases a3 : t < 3 * m
  · refine ⟨_, key i j false hij.symm c1 ?_ ?_⟩ <;> simp only [bdL_i, bdL_j hij, bdX, bdY] <;>
      split_ifs <;> first | omega | simp_all
  · refine ⟨_, key j i false hij c2 ?_ ?_⟩ <;> simp only [bdL_i, bdL_j hij, bdX, bdY] <;>
      split_ifs <;> first | omega | simp_all

/-- A path along the boundary. -/
theorem conn_bdL (hij : i ≠ j) {W : Set Lat} {a b : ℤ} (hab : a ≤ b) (hb : b ≤ 4 * m)
    (h : ∀ t, a ≤ t → t ≤ b → bdL i j m t ∈ W) : Conn W (bdL i j m a) (bdL i j m b) := by
  have key : ∀ k : ℕ, a + k ≤ b → Conn W (bdL i j m a) (bdL i j m (a + k)) := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.cast_zero, add_zero]; exact Conn.refl _ _
    | succ k ih =>
      intro hk
      push_cast at hk
      refine (ih (by omega)).trans ?_
      obtain ⟨δ, hδ⟩ := bdL_step (i := i) (j := j) (m := m) hij (t := a + k) (by omega)
      have h1 := h (a + k + 1) (by omega) (by omega)
      rw [Nat.cast_succ, ← add_assoc]
      rw [hδ] at h1 ⊢
      exact Conn.step h1
  have := key (b - a).toNat (by omega)
  rwa [show a + ((b - a).toNat : ℤ) = b by omega] at this

/-- The data on the boundary of a face. -/
structure FaceData (m D : ℤ) (ι : Type*) where
  T : ι → Set ℤ
  hD : 0 < D
  hm : 2 * D < m
  ne : ∀ c, (T c).Nonempty
  mid : ∀ c, ∀ t ∈ T c, ∃ σ, 0 ≤ σ ∧ σ ≤ 3 ∧ σ * m + D < t ∧ t < σ * m + m - D
  far : ∀ c c', ∀ t ∈ T c, ∀ t' ∈ T c', |t - t'| ≤ 1 → t = t' ∧ c = c'
  /-- the sets do not cross -/
  cross : ∀ c c', c ≠ c' → ∀ t ∈ T c, ∀ t' ∈ T c, ∀ u ∈ T c', ∀ u' ∈ T c',
    ((t < u ↔ t < u') ↔ (t' < u ↔ t' < u'))

namespace FaceData

variable {ι : Type*} (Φ : FaceData m D ι)

theorem range {c : ι} {t : ℤ} (h : t ∈ Φ.T c) : 0 < t ∧ t < 4 * m := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := Φ.mid c t h
  have := Φ.hD; have := Φ.hm
  obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
  all_goals constructor <;> omega

/-- The coordinates of a point of the pattern: one of them is far from the ends, the other one is at
an end. -/
theorem coord {c : ι} {t : ℤ} (h : t ∈ Φ.T c) :
    (D < bdX m t ∧ bdX m t < m - D ∧ (bdY m t = 0 ∨ bdY m t = m)) ∨
      (D < bdY m t ∧ bdY m t < m - D ∧ (bdX m t = 0 ∨ bdX m t = m)) := by
  obtain ⟨σ, h0, h1, h2, h3⟩ := Φ.mid c t h
  have := Φ.hD; have := Φ.hm
  unfold bdX bdY
  obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
  all_goals split_ifs <;> omega

theorem kAdj_bdL (hij : i ≠ j) {c c' : ι} {t t' : ℤ} (h : t ∈ Φ.T c) (h' : t' ∈ Φ.T c')
    (hk : KAdj (bdL i j m t) (bdL i j m t')) : t = t' ∧ c = c' := by
  refine Φ.far c c' t h t' h' ?_
  have h1 := abs_le.1 (hk i)
  have h2 := abs_le.1 (hk j)
  rw [bdL_i, bdL_i] at h1
  rw [bdL_j hij, bdL_j hij] at h2
  have h3 := Φ.coord h; have h4 := Φ.coord h'
  have h5 := Φ.range h; have h6 := Φ.range h'
  have := Φ.hD; have := Φ.hm
  rw [abs_le]
  simp only [bdX, bdY] at h1 h2 h3 h4
  split_ifs at h1 h2 h3 h4 <;> omega

/-- A point of the boundary whose parameter is not in `T c`. -/
theorem bdL_free (hij : i ≠ j) (c : ι) {t : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 4 * m) (h : t ∉ Φ.T c) :
    bdL i j m t ∈ Lay {i, j} m 0 \ bdL i j m '' Φ.T c := by
  have := Φ.hD; have := Φ.hm
  refine ⟨bdL_mem hij (by omega) h0 h1, ?_⟩
  rintro ⟨u, hu, e⟩
  have h3 := Φ.range hu
  by_cases h4 : t = 4 * m
  · rw [h4, bdL_last (by omega), ← bdL_zero (i := i) (j := j) (m := m) (by omega)] at e
    have := bdL_inj hij (by omega) h3.2 (by omega) (by omega) le_rfl e
    omega
  · have := bdL_inj hij (by omega) h3.2 (by omega) (by omega) (by omega) e
    exact h (this ▸ hu)

/-- Two parameters outside `T c` with no parameter of `T c` between them. -/
theorem conn_mid (hij : i ≠ j) (c : ι) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4 * m)
    (h : ∀ t ∈ Φ.T c, ¬ (a ≤ t ∧ t ≤ b)) :
    Conn (Lay {i, j} m 0 \ bdL i j m '' Φ.T c) (bdL i j m a) (bdL i j m b) :=
  conn_bdL hij hab hb fun t h1 h2 =>
    Φ.bdL_free hij c (by omega) (by omega) fun ht => h t ht ⟨h1, h2⟩

/-- Two parameters such that all the parameters of `T c` are between them. -/
theorem conn_out (hij : i ≠ j) (c : ι) {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 4 * m)
    (h : ∀ t ∈ Φ.T c, a < t ∧ t < b) :
    Conn (Lay {i, j} m 0 \ bdL i j m '' Φ.T c) (bdL i j m a) (bdL i j m b) := by
  have hD := Φ.hD; have hm := Φ.hm
  have h0 := Φ.conn_mid hij c le_rfl ha (by omega) fun t ht h' => by have := h t ht; omega
  have h1 := Φ.conn_mid hij c (by omega) hb le_rfl fun t ht h' => by have := h t ht; omega
  have z := Φ.bdL_free hij c le_rfl (by omega : (0 : ℤ) ≤ 4 * m) fun ht => by
    have := Φ.range ht; omega
  have fb := Φ.bdL_free hij c (by omega : 0 ≤ b) hb fun ht => by have := h b ht; omega
  rw [bdL_zero (by omega)] at h0 z
  rw [bdL_last (by omega)] at h1
  exact (h0.symm z).trans (h1.symm fb)

/-- **The pattern on the boundary of a face.** -/
def pat (hij : i ≠ j) : Pattern {i, j} m D ι where
  Γ c := bdL i j m '' Φ.T c
  hI := ⟨i, by simp, j, by simp, hij⟩
  hD := Φ.hD
  hm := Φ.hm
  sub c := by
    rintro _ ⟨t, ht, rfl⟩
    have := Φ.hD; have := Φ.hm; have := Φ.range ht
    exact bdL_mem hij (by omega) (by omega) (by omega)
  str c := by
    intro x hx
    have hD := Φ.hD; have hm := Φ.hm
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h1 := Φ.coord ht
      refine ⟨t, ht, funext fun l => ?_⟩
      by_cases hl : l = i
      · subst hl; simp only [prj]; rw [bdL_i]; split_ifs <;> omega
      · by_cases hl' : l = j
        · subst hl'; simp only [prj]; rw [bdL_j hij]; split_ifs <;> omega
        · simp only [prj]; rw [bdL_o hl hl']; split_ifs <;> omega
    · rintro ⟨t, ht, e⟩
      have h1 := Φ.coord ht
      have e1 := congrFun e i
      have e2 := congrFun e j
      rw [bdL_i] at e1; rw [bdL_j hij] at e2
      obtain ⟨u, h0, h2, rfl⟩ := exists_bdL hij (by omega) hx
      refine ⟨t, ht, e.trans (funext fun l => ?_)⟩
      have h4 : (bdX m u = 0 ∨ bdX m u = m) ∨ (bdY m u = 0 ∨ bdY m u = m) := by
        obtain ⟨k, hk, h4⟩ := hx.2
        rcases Finset.mem_insert.1 hk with rfl | hk
        · rw [bdL_i] at h4; left; omega
        · rw [Finset.mem_singleton] at hk; subst hk; rw [bdL_j hij] at h4; right; omega
      simp only [prj] at e1 e2
      rw [bdL_i] at e1; rw [bdL_j hij] at e2
      by_cases hl : l = i
      · subst hl; simp only [prj]; rw [bdL_i]; split_ifs at e1 e2 ⊢ <;> omega
      · by_cases hl' : l = j
        · subst hl'; simp only [prj]; rw [bdL_j hij]; split_ifs at e1 e2 ⊢ <;> omega
        · simp only [prj]; rw [bdL_o hl hl']; split_ifs <;> omega
  ne c := (Φ.ne c).image _
  cor c := by
    rintro _ ⟨t, ht, rfl⟩
    rcases Φ.coord ht with h | h
    · exact ⟨i, by simp, by rw [bdL_i]; exact ⟨h.1, h.2.1⟩⟩
    · exact ⟨j, by simp, by rw [bdL_j hij]; exact ⟨h.1, h.2.1⟩⟩
  sep c c' hcc := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    exact hcc (Φ.kAdj_bdL hij ht ht' h).2
  link c := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h hne
    exact absurd (by rw [(Φ.kAdj_bdL hij ht ht' h).1]) hne
  nc c c' hcc := by
    have hD := Φ.hD; have hm := Φ.hm
    have key : ∀ u ∈ Φ.T c', ∀ u' ∈ Φ.T c', u ≤ u' →
        Conn (Lay {i, j} m 0 \ bdL i j m '' Φ.T c) (bdL i j m u) (bdL i j m u') := by
      intro u hu u' hu' huu
      have r := Φ.range hu; have r' := Φ.range hu'
      have ne : ∀ t ∈ Φ.T c, t ≠ u ∧ t ≠ u' := fun t ht =>
        ⟨fun h => hcc (Φ.far c c' t ht u hu (by simp [h])).2,
          fun h => hcc (Φ.far c c' t ht u' hu' (by simp [h])).2⟩
      by_cases h : ∃ t ∈ Φ.T c, u ≤ t ∧ t ≤ u'
      · obtain ⟨t, ht, h1, h2⟩ := h
        refine Φ.conn_out hij c (by omega) huu (by omega) fun t' ht' => ?_
        have h3 := Φ.cross c c' hcc t ht t' ht' u hu u' hu'
        have h4 := ne t ht; have h5 := ne t' ht'
        omega
      · push Not at h
        exact Φ.conn_mid hij c (by omega) huu (by omega) fun t ht h' => by
          have := h t ht h'.1; omega
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    rcases le_total u u' with h | h
    · exact key u hu u' hu' h
    · have r := Φ.range hu'
      exact (key u' hu' u hu h).symm (Φ.bdL_free hij c r.1.le r.2.le fun ht =>
        hcc (Φ.far c c' u' ht u' hu' (by simp)).2)

theorem pat_Γ (hij : i ≠ j) (c : ι) : (Φ.pat hij).Γ c = bdL i j m '' Φ.T c := rfl

/-- **The regions `H c` are connected.** -/
theorem pat_H_conn (hij : i ≠ j) (c : ι) : ∀ x ∈ (Φ.pat hij).H c, ∀ y ∈ (Φ.pat hij).H c,
    Conn ((Φ.pat hij).H c) x y := by
  have hD := Φ.hD; have hm := Φ.hm
  have fin : (Φ.T c).Finite := (finite_Icc 0 (4 * m)).subset fun t ht => by
    have := Φ.range ht; exact ⟨by omega, by omega⟩
  obtain ⟨a, ha, hamin⟩ := fin.exists_minimalFor id _ (Φ.ne c)
  obtain ⟨b, hb, hbmax⟩ := fin.exists_maximalFor id _ (Φ.ne c)
  have amin : ∀ t ∈ Φ.T c, a ≤ t := fun t ht => (le_total a t).elim id fun h => hamin ht h
  have bmax : ∀ t ∈ Φ.T c, t ≤ b := fun t ht => (le_total t b).elim id fun h => hbmax ht h
  have ra := Φ.range ha; have rb := Φ.range hb
  have hab := amin b hb
  have hb' : b < 4 * m - 1 := by
    obtain ⟨σ, h0, h1, h2, h3⟩ := Φ.mid c b hb
    obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by omega
    all_goals omega
  have hU : ∀ t, 0 ≤ t → t < 4 * m → (bdL i j m t ∈ (Φ.pat hij).U c ↔ t < a ∨ b < t) := by
    intro t h0 h1
    constructor
    · intro h
      have := h.2 {x | ∃ s, 0 ≤ s ∧ s < 4 * m ∧ (s < a ∨ b < s) ∧ bdL i j m s = x}
        ⟨0, le_rfl, by omega, Or.inl ra.1, bdL_zero (by omega)⟩ (by
        rintro _ ⟨s, s0, s1, hs, rfl⟩ δ hδ
        obtain ⟨s', s0', s1', e⟩ := exists_bdL hij (by omega) hδ.1
        refine ⟨s', s0', s1', ?_, e⟩
        have hs' : s' ∉ Φ.T c := fun h => hδ.2 ⟨s', h, e⟩
        have n1 : s' ≠ a := fun h => hs' (h ▸ ha)
        have n2 : s' ≠ b := fun h => hs' (h ▸ hb)
        have n3 : s' ≠ s := by
          rintro rfl
          have := congrFun e δ.1
          rw [nb_self] at this
          split_ifs at this <;> omega
        -- consecutive parameters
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
        have : s' = s + 1 ∨ s = s' + 1 ∨ (s = 0 ∧ s' = 4 * m - 1) ∨ (s' = 0 ∧ s = 4 * m - 1) := by
          split_ifs at k1 k2 k3 <;> omega
        omega)
      obtain ⟨s, s0, s1, hs, e⟩ := this
      rwa [← bdL_inj hij (by omega) s1 h1 s0 h0 e]
    · rintro (h | h)
      · have h2 := Φ.conn_mid hij c le_rfl h0 h1.le fun t' ht' h' => by
          have := amin t' ht'; omega
        rw [bdL_zero (by omega)] at h2
        exact ⟨Φ.bdL_free hij c h0 h1.le fun ht => by have := amin t ht; omega, h2⟩
      · have h2 := Φ.conn_mid hij c h0 h1.le le_rfl fun t' ht' h' => by
          have := bmax t' ht'; omega
        have h3 := Φ.bdL_free hij c h0 h1.le fun ht => by have := bmax t ht; omega
        rw [bdL_last (by omega)] at h2
        exact ⟨h3, h2.symm h3⟩
  have key : ∀ t t', a ≤ t → t ≤ t' → t' ≤ b →
      Conn ((Φ.pat hij).H c) (bdL i j m t) (bdL i j m t') := fun t t' h1 h2 h3 =>
    conn_bdL hij h2 (by omega) fun s hs hs' =>
      ⟨bdL_mem hij (by omega) (by omega) (by omega), fun h => by
        have := (hU s (by omega) (by omega)).1 h; omega⟩
  rintro x hx y hy
  obtain ⟨t, h0, h1, rfl⟩ := exists_bdL hij (by omega) hx.1
  obtain ⟨t', h0', h1', rfl⟩ := exists_bdL hij (by omega) hy.1
  have g : ¬ (t < a ∨ b < t) := fun h => hx.2 ((hU t h0 h1).2 h)
  have g' : ¬ (t' < a ∨ b < t') := fun h => hy.2 ((hU t' h0' h1').2 h)
  push Not at g g'
  rcases le_total t t' with h | h
  · exact key t t' g.1 h g'.2
  · exact (key t' t g'.1 h g.2).symm hy

end FaceData

end DetCofPos
