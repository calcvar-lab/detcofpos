import DetCofPos.Sel.GridLabel
import DetCofPos.Sel.FaceTop
import DetCofPos.Sel.GridCocycle

/-!
# The filling of the grid given by a compact set

`GridTop n w` is a compact set `F` that avoids the vertices of the grid of step `1/n` and meets
each edge in at most `w` points. The points of `F` on the edges are moved to integer positions, far
from the ends and from each other (`pos`), and the components of `F` in the faces give a family
`GridTop.faces : GridFaces`. The side of the cubes of the lattice is `mm w = 115 w + 15`.

This is a part of step (4b) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set Topology

namespace DetCofPos

/-- The margin in the cubes. -/
def DD (w : ℕ) : ℤ := 48 * w + 2
/-- The margin in the faces. -/
def DF (w : ℕ) : ℤ := 56 * w + 5
/-- The side of the cubes. -/
def mm (w : ℕ) : ℤ := 115 * w + 15

/-- A compact set in general position with respect to the grid of step `1/n`. -/
structure GridTop (n w : ℕ) where
  F : Set (Sp 3)
  hn : 0 < n
  hF : IsCompact F
  vert : ∀ z : Lat, (fun l => (z l : ℝ) / n) ∉ F
  fin : ∀ (z : Lat) (i : Fin 3),
    {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ (fun l => ((z l : ℝ) + if l = i then t else 0) / n) ∈ F}.Finite
  card : ∀ (z : Lat) (i : Fin 3),
    {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧
      (fun l => ((z l : ℝ) + if l = i then t else 0) / n) ∈ F}.ncard ≤ w

theorem fin3_dir : ∀ k l : Fin 3, l = k ∨ l = fi k ∨ l = fj k := by decide
theorem fi_ne (k : Fin 3) : fi k ≠ k := by revert k; decide
theorem fj_ne (k : Fin 3) : fj k ≠ k := by revert k; decide

/-- The point at the position `t` of an edge. -/
noncomputable def gp (n : ℕ) (z : Lat) (i : Fin 3) (t : ℝ) : Sp 3 :=
  fun l => ((z l : ℝ) + if l = i then t else 0) / n

/-- The lattice point at the position `p` of an edge. -/
def np (m : ℤ) (z : Lat) (i : Fin 3) (p : ℤ) : Lat := fun l => m * z l + if l = i then p else 0

/-- The points of a face. -/
noncomputable def fp (n : ℕ) (z : Lat) (k : Fin 3) (y : ℝ × ℝ) : Sp 3 :=
  fun l => ((z l : ℝ) + if l = fi k then y.1 else if l = fj k then y.2 else 0) / n

/-- The four edges of a face. -/
def fe (z : Lat) (k : Fin 3) : Fin 4 → Lat × Fin 3 :=
  ![(z, fi k), (up z (fi k), fj k), (up z (fj k), fi k), (z, fj k)]

/-- The position on an edge, from the position on a side of the face. -/
noncomputable def rv (σ : Fin 4) (τ : ℝ) : ℝ := ![τ, τ, 1 - τ, 1 - τ] σ

/-- The parameter of the boundary of the face, from the position on an edge. -/
def qv (m : ℤ) (σ : Fin 4) (p : ℤ) : ℤ := ![p, m + p, 3 * m - p, 4 * m - p] σ

theorem rv_mem {σ : Fin 4} {τ : ℝ} (h : τ ∈ Ioo (0 : ℝ) 1) : rv σ τ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := h
  fin_cases σ <;> simp [rv, h0, h1]

theorem rv_rv (σ : Fin 4) (τ : ℝ) : rv σ (rv σ τ) = τ := by
  fin_cases σ <;> simp [rv]

theorem up_val (z : Lat) (i l : Fin 3) : up z i l = z l + if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp [up_self]
  · simp [up_ne _ h, h]

theorem up_cast (z : Lat) (i l : Fin 3) : ((up z i l : ℤ) : ℝ) = z l + if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp [up_self]
  · simp [up_ne _ h, h]

theorem fp_edgePt (n : ℕ) (z : Lat) (k : Fin 3) (σ : Fin 4) (τ : ℝ) :
    fp n z k (edgePt σ τ) = gp n (fe z k σ).1 (fe z k σ).2 (rv σ τ) := by
  have h1 := fi_ne_fj k
  funext l
  have key : ∀ a b : ℝ, a = b → a / (n : ℝ) = b / n := fun _ _ h => by rw [h]
  refine key _ _ ?_
  fin_cases σ <;> simp only [edgePt, fe, rv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, up_cast] <;>
    by_cases a : l = fi k <;> by_cases b : l = fj k <;>
    first
    | exact absurd (a.symm.trans b) h1
    | (simp only [a, b, h1, h1.symm, if_true, if_false]; done)
    | (simp only [a, b, h1, h1.symm, if_true, if_false]; ring)

theorem loc_np (m : ℤ) (z : Lat) (k : Fin 3) (σ : Fin 4) {p : ℤ} (h0 : 0 < p) (h1 : p < m) :
    loc m z (np m (fe z k σ).1 (fe z k σ).2 p) = bdL (fi k) (fj k) m (qv m σ p) := by
  have h2 := fi_ne_fj k
  funext l
  fin_cases σ <;> simp only [loc, np, fe, qv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, bdL] <;>
    by_cases a : l = fi k <;> by_cases b : l = fj k <;>
    first
    | exact absurd (a.symm.trans b) h2
    | (simp only [up_val, a, b, h2, h2.symm, if_true, if_false, mul_add, mul_one, bdX, bdY]
       omega)

theorem cell_eq {m a b u : ℤ} (h0 : 0 ≤ m * a + u - m * b) (h1 : m * a + u - m * b ≤ m)
    (hu : 0 ≤ u) (hum : u < m) : a = b ∨ (a = b + 1 ∧ u = 0) := by
  have hm : 0 < m := by omega
  rcases lt_trichotomy a b with h | h | h
  · exfalso
    have : m * (a + 1) ≤ m * b := mul_le_mul_of_nonneg_left (by omega) hm.le
    rw [mul_add, mul_one] at this; omega
  · exact Or.inl h
  · by_cases h2 : a = b + 1
    · subst h2; rw [mul_add, mul_one] at h1; exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : m * (b + 2) ≤ m * a := mul_le_mul_of_nonneg_left (by omega) hm.le
      rw [mul_add] at this; omega

/-- An edge with an inner point in a face is an edge of this face. -/
theorem exists_side {m : ℤ} {z z' : Lat} {k i : Fin 3} {p : ℤ} (h0 : 0 < p) (h1 : p < m)
    (hx : loc m z (np m z' i p) ∈ InB (fI k) m 0) : ∃ σ, fe z k σ = (z', i) := by
  have hm : 0 < m := by omega
  have hf := fi_ne_fj k
  have r := fun l => InB.range hx hm.le l
  have hk := InB.out hx (i := k) fun h => mem_fI.1 h rfl
  have ek : i ≠ k := by
    rintro rfl
    simp only [loc, np, if_true] at hk
    rcases cell_eq (m := m) (a := z' i) (b := z i) (u := p) (by omega) (by omega) h0.le h1
      with h | h
    · rw [h] at hk; omega
    · omega
  have ei : z' i = z i := by
    have := r i
    simp only [loc, np, if_true] at this
    exact (cell_eq this.1 this.2 h0.le h1).resolve_right (by omega)
  have eo : ∀ l, l ≠ i → z' l = z l ∨ z' l = z l + 1 := fun l hl => by
    have := r l
    simp only [loc, np, if_neg hl] at this
    exact (cell_eq this.1 this.2 le_rfl hm).imp id And.left
  have ezk : z' k = z k := by
    refine (eo k ek.symm).resolve_right fun h => ?_
    simp only [loc, np, if_neg ek.symm] at hk
    rw [h, mul_add] at hk; omega
  rcases fin3_dir k i with h | h | h
  · exact absurd h ek
  · subst h
    rcases eo (fj k) hf.symm with h | h
    · refine ⟨0, Prod.ext (funext fun l => ?_) rfl⟩
      rcases fin3_dir k l with rfl | rfl | rfl
      exacts [ezk.symm, ei.symm, h.symm]
    · refine ⟨2, Prod.ext (funext fun l => ?_) rfl⟩
      change up z (fj k) l = z' l
      rcases fin3_dir k l with h' | h' | h'
      · rw [h', up_ne _ (fj_ne k).symm, ezk]
      · rw [h', up_ne _ hf, ei]
      · rw [h', up_self, h]
  · subst h
    rcases eo (fi k) hf with h | h
    · refine ⟨3, Prod.ext (funext fun l => ?_) rfl⟩
      rcases fin3_dir k l with rfl | rfl | rfl
      exacts [ezk.symm, h.symm, ei.symm]
    · refine ⟨1, Prod.ext (funext fun l => ?_) rfl⟩
      change up z (fi k) l = z' l
      rcases fin3_dir k l with h' | h' | h'
      · rw [h', up_ne _ (fi_ne k).symm, ezk]
      · rw [h', up_self, h]
      · rw [h', up_ne _ hf.symm, ei]

namespace GridTop

variable {n w : ℕ} (𝓣 : GridTop n w)

/-- The points of `F` on an edge. -/
def Ed (z : Lat) (i : Fin 3) : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ gp n z i t ∈ 𝓣.F}

theorem finite_Ed (z : Lat) (i : Fin 3) : (𝓣.Ed z i).Finite := 𝓣.fin z i
theorem card_Ed (z : Lat) (i : Fin 3) : (𝓣.Ed z i).ncard ≤ w := 𝓣.card z i

/-- The integer position of a point of `F` on an edge. -/
noncomputable def pos (z : Lat) (i : Fin 3) (t : ℝ) : ℤ :=
  DF w + 1 + 3 * ((𝓣.Ed z i ∩ Iio t).ncard : ℤ)

theorem pos_lt {z : Lat} {i : Fin 3} {t t' : ℝ} (h : t ∈ 𝓣.Ed z i) (hlt : t < t') :
    𝓣.pos z i t + 3 ≤ 𝓣.pos z i t' := by
  have : (𝓣.Ed z i ∩ Iio t).ncard < (𝓣.Ed z i ∩ Iio t').ncard :=
    ncard_lt_ncard ⟨fun s hs => ⟨hs.1, lt_trans hs.2 hlt⟩, fun h' => lt_irrefl t (h' ⟨h, hlt⟩).2⟩
      ((𝓣.finite_Ed z i).subset inter_subset_left)
  simp only [pos]; omega

theorem pos_mem {z : Lat} {i : Fin 3} {t : ℝ} (h : t ∈ 𝓣.Ed z i) :
    DF w < 𝓣.pos z i t ∧ 𝓣.pos z i t < mm w - DF w := by
  have h1 : (𝓣.Ed z i ∩ Iio t).ncard < (𝓣.Ed z i).ncard :=
    ncard_lt_ncard ⟨inter_subset_left, fun h' => lt_irrefl t (h' h).2⟩ (𝓣.finite_Ed z i)
  have h2 := 𝓣.card_Ed z i
  simp only [pos, mm, DF]; omega

theorem pos_inj {z : Lat} {i : Fin 3} {t t' : ℝ} (h : t ∈ 𝓣.Ed z i) (h' : t' ∈ 𝓣.Ed z i)
    (e : 𝓣.pos z i t = 𝓣.pos z i t') : t = t' := by
  rcases lt_trichotomy t t' with hl | hl | hl
  · have := 𝓣.pos_lt h hl; omega
  · exact hl
  · have := 𝓣.pos_lt h' hl; omega

/-- The compact set in a face. -/
noncomputable def ft (z : Lat) (k : Fin 3) : FaceTop (mm w) (DF w) where
  F := {y | y ∈ rect 0 1 0 1 ∧ fp n z k y ∈ 𝓣.F}
  hF := by
    have h1 : IsCompact (rect 0 1 0 1) := isCompact_Icc.prod isCompact_Icc
    have h2 : Continuous (fp n z k) := by
      refine continuous_pi fun l => ?_
      unfold fp
      split_ifs <;> fun_prop
    exact h1.inter_right (𝓣.hF.isClosed.preimage h2)
  sub _ h := h.1
  corner σ h := by
    have h1 := h.2
    rw [fp_edgePt] at h1
    have : ∃ z' : Lat, gp n (fe z k σ).1 (fe z k σ).2 (rv σ 0) = fun l => ((z' l : ℤ) : ℝ) / n := by
      fin_cases σ
      · exact ⟨z, by funext l; simp [gp, fe, rv]⟩
      · exact ⟨up z (fi k), by funext l; simp [gp, fe, rv]⟩
      · refine ⟨up (up z (fj k)) (fi k), ?_⟩
        funext l; simp [gp, fe, rv, up_cast]
      · refine ⟨up z (fj k), ?_⟩
        funext l; simp [gp, fe, rv, up_cast]
    obtain ⟨z', hz⟩ := this
    rw [hz] at h1; exact 𝓣.vert z' h1
  q σ τ := qv (mm w) σ (𝓣.pos (fe z k σ).1 (fe z k σ).2 (rv σ τ))
  hD := by simp only [DF]; omega
  hm := by simp only [DF, mm]; omega
  mid σ τ hτ h := by
    have h1 := h.2
    rw [fp_edgePt] at h1
    have h2 := 𝓣.pos_mem (z := (fe z k σ).1) (i := (fe z k σ).2) ⟨rv_mem hτ, h1⟩
    generalize 𝓣.pos (fe z k σ).1 (fe z k σ).2 (rv σ τ) = p at h2 ⊢
    fin_cases σ <;> simp [qv] <;> omega
  mono σ τ hτ τ' hτ' h h' hlt := by
    have h1 := h.2; have h1' := h'.2
    rw [fp_edgePt] at h1 h1'
    have e : rv σ τ ∈ 𝓣.Ed (fe z k σ).1 (fe z k σ).2 := ⟨rv_mem hτ, h1⟩
    have e' : rv σ τ' ∈ 𝓣.Ed (fe z k σ).1 (fe z k σ).2 := ⟨rv_mem hτ', h1'⟩
    fin_cases σ
    · have := 𝓣.pos_lt e (t' := rv 0 τ') (by simpa [rv] using hlt)
      simp [qv] at this ⊢; omega
    · have := 𝓣.pos_lt e (t' := rv 1 τ') (by simpa [rv] using hlt)
      simp [qv] at this ⊢; omega
    · have := 𝓣.pos_lt e' (t' := rv 2 τ) (by simpa [rv] using hlt)
      simp [qv] at this ⊢; omega
    · have := 𝓣.pos_lt e' (t' := rv 3 τ) (by simpa [rv] using hlt)
      simp [qv] at this ⊢; omega

/-- The points of `F` on the boundary of a face. -/
theorem mem_E {z : Lat} {k : Fin 3} {p : Fin 4 × ℝ} :
    p ∈ (𝓣.ft z k).E ↔ rv p.1 p.2 ∈ 𝓣.Ed (fe z k p.1).1 (fe z k p.1).2 := by
  obtain ⟨σ, τ⟩ := p
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2.2
    rw [fp_edgePt] at h3
    exact ⟨rv_mem h1, h3⟩
  · rintro ⟨h1, h2⟩
    have h3 := rv_mem (σ := σ) h1
    rw [rv_rv] at h3
    refine ⟨h3, ?_, by rw [fp_edgePt]; exact h2⟩
    rw [← bdR_bdTh σ ⟨h3.1.le, h3.2.le⟩]; exact bdR_mem _

theorem E_eq (z : Lat) (k : Fin 3) : (𝓣.ft z k).E =
    ⋃ σ : Fin 4, (fun t => (σ, rv σ t)) '' 𝓣.Ed (fe z k σ).1 (fe z k σ).2 := by
  ext ⟨σ, τ⟩
  rw [𝓣.mem_E, mem_iUnion]
  constructor
  · intro h; exact ⟨σ, _, h, by simp only; rw [rv_rv]⟩
  · rintro ⟨σ', t, ht, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    simp only; rw [rv_rv]; exact ht

theorem finite_E (z : Lat) (k : Fin 3) : (𝓣.ft z k).E.Finite := by
  rw [E_eq]; exact finite_iUnion fun σ => (𝓣.finite_Ed _ _).image _

theorem ncard_E (z : Lat) (k : Fin 3) : (𝓣.ft z k).E.ncard ≤ 4 * w := by
  rw [E_eq]
  refine (ncard_iUnion_le_of_fintype _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ w fun σ _ =>
    (ncard_image_le (𝓣.finite_Ed _ _)).trans (𝓣.card_Ed _ _)).trans ?_
  simp

/-- The pattern of a face. -/
noncomputable def fpat (z : Lat) (k : Fin 3) : Pattern (fI k) (mm w) (DF w) (𝓣.ft z k).Cp :=
  (𝓣.ft z k).data.pat (fi_ne_fj k)

theorem exists_fdepth (z : Lat) (k : Fin 3) : ∃ d : (𝓣.ft z k).Cp → ℤ,
    (𝓣.fpat z k).IsDepth d ∧ ∀ c, DD w + 1 < d c := by
  have := FaceTop.finite_Cp (𝓣.finite_E z k)
  have := Fintype.ofFinite (𝓣.ft z k).Cp
  obtain ⟨d, h1, h2⟩ := (𝓣.fpat z k).exists_depth
  have h3 := (FaceTop.card_Cp (𝓣.finite_E z k)).trans (𝓣.ncard_E z k)
  rw [Nat.card_eq_fintype_card] at h3
  refine ⟨fun c => d c + (DD w + 1), ⟨fun c => ?_, fun c => ?_, fun c c' hcc h => ?_⟩,
    fun c => ?_⟩
  · have := h1 c; simp only [DD]; omega
  · have := h1 c; simp only [DD, DF]; omega
  · have := h2 c c' hcc h; omega
  · have := h1 c; beta_reduce; omega

/-- The lattice points of the edges. -/
def N1 : Set Lat := {x | ∃ z i, ∃ t ∈ 𝓣.Ed z i, x = np (mm w) z i (𝓣.pos z i t)}

/-- **The filling of the faces given by a compact set.** -/
noncomputable def faces : GridFaces (mm w) (DD w) (DF w) where
  ι z k := (𝓣.ft z k).Cp
  Q := 𝓣.fpat
  d z k := (𝓣.exists_fdepth z k).choose
  hd z k := (𝓣.exists_fdepth z k).choose_spec.1
  hD := by simp only [DD]; omega
  hDD := by simp only [DD, DF]; omega
  hm := by simp only [DF, mm]; omega
  deep z k := (𝓣.exists_fdepth z k).choose_spec.2
  conn z k c _ hx _ hy := Pattern.conn (𝓣.exists_fdepth z k).choose_spec.1
    ((𝓣.ft z k).data.pat_H_conn (fi_ne_fj k) c) hx hy
  N1 := 𝓣.N1
  edge z k x hx := by
    have hm : 0 < mm w := by simp only [mm]; omega
    have hf := fi_ne_fj k
    constructor
    · rintro ⟨C, _, ⟨p, hp, hC, rfl⟩, e⟩
      have hp' := 𝓣.mem_E.1 hp
      have h1 := 𝓣.pos_mem hp'
      have h2 := loc_np (mm w) z k p.1 (p := 𝓣.pos (fe z k p.1).1 (fe z k p.1).2 (rv p.1 p.2))
        (by simp only [DF] at h1; omega) (by simp only [DF] at h1; omega)
      refine ⟨_, _, _, hp', funext fun l => ?_⟩
      have h3 := congrFun (h2.trans e) l
      simp only [loc] at h3
      omega
    · rintro ⟨z', i, t, ht, rfl⟩
      have h1 := 𝓣.pos_mem ht
      have h0 : 0 < 𝓣.pos z' i t ∧ 𝓣.pos z' i t < mm w := by simp only [DF] at h1; omega
      -- the edge is an edge of the face
      obtain ⟨σ, hσ⟩ := exists_side h0.1 h0.2 hx.1
      have hp : (σ, rv σ t) ∈ (𝓣.ft z k).E := by
        rw [𝓣.mem_E]; simp only; rw [rv_rv, hσ]; exact ht
      refine ⟨(𝓣.ft z k).of hp, _, ⟨_, hp, FaceTop.mem_of hp, rfl⟩, ?_⟩
      have h2 := loc_np (mm w) z k σ (p := 𝓣.pos z' i t) h0.1 h0.2
      rw [hσ] at h2
      rw [h2]
      simp only [ft]; rw [rv_rv, hσ]

end GridTop

end DetCofPos
