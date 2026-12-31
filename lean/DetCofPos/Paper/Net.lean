import DetCofPos.Sel.NetSurf
import DetCofPos.Paper.Select

/-!
# The lattice statements of Section 14 of the article

* `GridSphere` : the hypotheses on `n`, `w`, `F` in `prop:chart`.
* `IsNet`, `exists_net` : `lem:net`.
* `exists_solid` : `lem:solid`.

The relations `∼_∞` and `∼` of the article are `KAdj` and `Adj`.
-/

open Set Function Metric Topology

namespace DetCofPos.Paper

open DetCofPos

/-- The edge of the grid of step `1/n` which starts at `z / n` in the direction `i`. -/
def edge (n : ℕ) (z : Lat) (i : Fin 3) : Set (Sp 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, x = fun l => ((z l : ℝ) + if l = i then t else 0) / n}

/-- The hypotheses of `prop:chart` on the topological sphere `F`. -/
structure GridSphere (n w : ℕ) (F : Set (Sp 3)) : Prop where
  hn : 100 ≤ n
  sphere : ∃ f : Sp 3 → Sp 3, ContinuousOn f (sph 1) ∧ InjOn f (sph 1) ∧ F = f '' sph 1
  size : ∀ y ∈ F, 0.78 < eN y ∧ eN y < 0.9
  zero : (0 : Sp 3) ∈ inner F
  vert : ∀ z : Lat, (fun l => (z l : ℝ) / n) ∉ F
  edge : ∀ z i, (edge n z i ∩ F).Finite ∧ (edge n z i ∩ F).ncard ≤ w

theorem isCompact_sph (ρ : ℝ) : IsCompact (sph ρ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_eq continuous_eN continuous_const)
    ((isBounded_eN_lt (ρ + 1)).subset fun x (hx : eN x = ρ) => show eN x < ρ + 1 by linarith)

variable {n w : ℕ} {F : Set (Sp 3)}

theorem GridSphere.pos (h : GridSphere n w F) : 0 < n := by have := h.hn; omega

theorem GridSphere.isCompact (h : GridSphere n w F) : IsCompact F := by
  obtain ⟨f, hf, -, rfl⟩ := h.sphere
  exact (isCompact_sph 1).image_of_continuousOn hf

/-- The data used in the files `Sel`. -/
def GridSphere.top (h : GridSphere n w F) : GridTop n w := by
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have key : ∀ (z : Lat) (i : Fin 3), MapsTo
      (fun t : ℝ => fun l => ((z l : ℝ) + if l = i then t else 0) / (n : ℝ))
      {t : ℝ | t ∈ Ioo (0 : ℝ) 1 ∧ (fun l => ((z l : ℝ) + if l = i then t else 0) / n) ∈ F}
      (Paper.edge n z i ∩ F) := fun z i t ht => ⟨⟨t, Ioo_subset_Icc_self ht.1, rfl⟩, ht.2⟩
  have inj : ∀ (z : Lat) (i : Fin 3), Injective
      (fun t : ℝ => (fun l => ((z l : ℝ) + if l = i then t else 0) / (n : ℝ) : Sp 3)) := by
    intro z i t t' ht
    have := congrFun ht i
    simp only [if_true] at this
    field_simp at this
    linarith
  exact
  { F := F
    hn := h.pos
    hF := h.isCompact
    vert := h.vert
    fin := fun z i => Finite.of_finite_image ((h.edge z i).1.subset (key z i).image_subset)
      (inj z i).injOn
    card := fun z i => (ncard_le_ncard_of_injOn _ (key z i) (inj z i).injOn (h.edge z i).1).trans
      (h.edge z i).2 }

theorem GridSphere.top_F (h : GridSphere n w F) : h.top.F = F := rfl

/-- The conclusion of `lem:net`, with `m = 115 w + 15`. -/
structure IsNet (n w : ℕ) (F : Set (Sp 3)) (N : Set Lat) (χ : Lat → ZMod 2) : Prop where
  fin : N.Finite
  exact : KTriv N
  label : ∀ x ∉ N, ∀ y ∉ N, ∑ i, |x i - y i| ≤ 1 → χ x = χ y
  vert : ∀ z : Lat, (fun l => (115 * w + 15 : ℤ) * z l) ∉ N ∧
    ((fun l => (z l : ℝ) / n) ∈ inner F → χ (fun l => (115 * w + 15 : ℤ) * z l) = 1) ∧
    ((fun l => (z l : ℝ) / n) ∉ inner F → χ (fun l => (115 * w + 15 : ℤ) * z l) = 0)
  loc : ∀ x ∈ N, ∃ z : Lat, (fun l => (x l : ℝ) / ((115 * w + 15) * n)) ∈ gridCube n z ∧
    (gridCube n z ∩ F).Nonempty

/-- The points of a net are in the box of size `m n - 1`. -/
theorem net_bound (h : GridSphere n w F) {x : Lat} {z : Lat}
    (hx : (fun l => (x l : ℝ) / ((115 * w + 15) * n)) ∈ gridCube n z)
    (hz : (gridCube n z ∩ F).Nonempty) (i : Fin 3) :
    |x i| ≤ ((115 * w + 15) * n - 1 : ℕ) := by
  obtain ⟨y, hy, hyF⟩ := hz
  have n0 : (100 : ℝ) ≤ n := by exact_mod_cast h.hn
  have m0 : (15 : ℝ) ≤ 115 * w + 15 := by linarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  have h1 := (mem_gridCube' h.pos).1 hx i
  have h2 := (mem_gridCube' h.pos).1 hy i
  have h3 := abs_le.1 ((abs_apply_le_eN y i).trans (h.size y hyF).2.le)
  have e : (n : ℝ) * ((x i : ℝ) / ((115 * w + 15) * n)) = x i / (115 * w + 15) := by field_simp
  rw [e] at h1
  have h4 : |(x i : ℝ) / (115 * w + 15)| ≤ 0.9 * n + 1 := by
    norm_num at h3 ⊢
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 115 * w + 15), div_le_iff₀ (by linarith)] at h4
  have h5 : |(x i : ℝ)| ≤ (115 * w + 15) * n - 1 := by norm_num at h4; nlinarith
  have h6 : 1 ≤ (115 * w + 15) * n := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) h.pos.ne')
  have h7 : ((|x i| : ℤ) : ℝ) ≤ (((115 * w + 15) * n - 1 : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h6]; exact h5
  exact_mod_cast h7

set_option linter.unnecessarySeqFocus false in
/-- **`lem:net`.** -/
theorem exists_net (h : GridSphere n w F) : ∃ (N : Set Lat) (χ : Lat → ZMod 2),
    IsNet n w F N χ := by
  classical
  obtain ⟨f, hf, hi, hF⟩ := h.sphere
  obtain ⟨N, χ, h1, h2, h3, h4⟩ := h.top.exists_net one_pos hf hi hF
    (continuousOn_side h.isCompact.isClosed)
  have hloc : ∀ x ∈ N, ∃ z : Lat, (fun l => (x l : ℝ) / ((115 * w + 15) * n)) ∈ gridCube n z ∧
      (gridCube n z ∩ F).Nonempty := by
    intro x hx
    obtain ⟨z, hz, y, hy, hyz⟩ := h4 x hx
    refine ⟨z, (mem_gridCube' h.pos).2 fun l => ?_, y, hyz, hy⟩
    have n0 : (0 : ℝ) < n := by exact_mod_cast h.pos
    have m0 : (0 : ℝ) < 115 * w + 15 := by positivity
    have e : (n : ℝ) * ((x l : ℝ) / ((115 * w + 15) * n)) = x l / (115 * w + 15) := by field_simp
    obtain ⟨a, b⟩ := hz l
    rw [mm] at a b
    have a' : ((115 * w + 15) * z l : ℝ) ≤ x l := by exact_mod_cast a
    have b' : (x l : ℝ) ≤ (115 * w + 15) * (z l + 1) := by exact_mod_cast b
    rw [e, le_div_iff₀ m0, div_le_iff₀ m0]
    constructor <;> linarith
  refine ⟨N, χ, ⟨?_, h1, fun x hx y hy hxy => ?_, fun z => ⟨(h3 z).1, fun hz => ?_, fun hz => ?_⟩,
    hloc⟩⟩
  · refine (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(((115 * w + 15) * n - 1 : ℕ) : ℤ))
      ((115 * w + 15) * n - 1 : ℕ)).finite_toSet.subset fun x hx =>
        Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_))
    obtain ⟨z, hz, hz'⟩ := hloc x hx
    exact net_bound h hz hz' i
  · -- two neighbours are equal or differ by one step along an axis
    have h5 : x = y ∨ ∃ i, y = up x i ∨ x = up y i := by
      rw [Fin.sum_univ_three] at hxy
      have key : ∀ a : ℤ, 0 ≤ |a| := abs_nonneg
      by_cases h0 : x 0 = y 0 <;> by_cases h1 : x 1 = y 1 <;> by_cases h2 : x 2 = y 2
      · left; funext l; fin_cases l <;> assumption
      all_goals
        first
        | (exfalso
           have a0 := key (x 0 - y 0); have a1 := key (x 1 - y 1); have a2 := key (x 2 - y 2)
           rcases abs_cases (x 0 - y 0) with b | b <;> rcases abs_cases (x 1 - y 1) with c | c <;>
             rcases abs_cases (x 2 - y 2) with d | d <;> omega)
        | (right
           refine ⟨if x 0 = y 0 then if x 1 = y 1 then 2 else 1 else 0, ?_⟩
           rcases abs_cases (x 0 - y 0) with b | b <;> rcases abs_cases (x 1 - y 1) with c | c <;>
             rcases abs_cases (x 2 - y 2) with d | d <;>
             first
             | (left; funext l; fin_cases l <;> simp [up, h0, h1, h2] <;> omega)
             | (right; funext l; fin_cases l <;> simp [up, h0, h1, h2] <;> omega))
    rcases h5 with rfl | ⟨i, rfl | rfl⟩
    · rfl
    · exact h2 x hx i hy
    · exact (h2 y hy i hx).symm
  · exact ((h3 z).2).trans (if_pos hz)
  · exact ((h3 z).2).trans (if_neg hz)

/-- Connectivity by finite paths in `A`, for the relation `∼`. -/
def PathConn (A : Set Lat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ Adj a b) x y

theorem LatConn.pathConn {A : Set Lat} (h : LatConn A) : PathConn A := by
  classical
  intro x hx y hy
  have h1 := h (fun y => if Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ Adj a b) x y
    then 1 else 0) (fun a ha b hb hab => by
      have : Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ Adj a b) x a ↔
          Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ Adj a b) x b :=
        ⟨fun h => h.tail ⟨ha, hb, hab⟩, fun h => h.tail ⟨hb, ha, hab.symm⟩⟩
      simp only [this]) x hx y hy
  by_contra hne
  simp only [if_pos Relation.ReflTransGen.refl, if_neg hne] at h1
  exact one_ne_zero h1

/-- **`lem:solid`**, with `M = 3 m n` and `m = 115 w + 15`. -/
theorem exists_solid (h : GridSphere n w F) {N : Set Lat} {χ : Lat → ZMod 2}
    (hN : IsNet n w F N χ) : ∃ A : Finset Lat,
      (∀ x ∈ A, ∀ i, |x i| ≤ ((3 * (115 * w + 15) * n : ℕ) : ℤ)) ∧ (0 : Lat) ∈ A ∧
      PathConn (A : Set Lat) ∧ PathConn (A : Set Lat)ᶜ ∧
      (∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) ∧
      ∀ x ∈ A, (∃ y ∉ A, Adj x y) → ∃ z ∈ N, ∀ i, |x i - 3 * z i| ≤ 2 := by
  obtain ⟨N, rfl⟩ := hN.fin.exists_finset_coe
  have n0 : (0 : ℝ) < n := by exact_mod_cast h.pos
  have hn := h.hn
  have hm1 : 1 ≤ (115 * w + 15) * n := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) h.pos.ne')
  have hχ : LocF (N : Set Lat)ᶜ χ := fun x hx i hy => hN.label x hx _ hy (by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [up, hj]) (by simp)]
    simp [up])
  have e0 : (fun l => (115 * w + 15 : ℤ) * (0 : Lat) l) = 0 := by funext l; simp
  have ez : (fun l => (((0 : Lat) l : ℤ) : ℝ) / (n : ℝ)) = 0 := by funext l; simp
  -- a vertex outside
  let o : Lat := fun _ => n
  have ho : (fun l => (o l : ℝ) / n) ∉ inner F := by
    refine not_mem_inner_of_far (ρ := 1) one_pos (fun y hy => ?_) ?_
    · have := (h.size y hy).2; norm_num at this ⊢; linarith
    · have := abs_apply_le_eN (fun l => (o l : ℝ) / n) 0
      simpa [o, n0.ne'] using this
  obtain ⟨A, a1, a2, a3, a4, a5, a6⟩ := exists_solid_king hN.exact hχ
    (r := (115 * w + 15) * n - 1) (fun x hx i => by
      obtain ⟨z, hz, hz'⟩ := hN.loc x hx
      exact net_bound h hz hz' i)
    (a := 0) (o := fun l => (115 * w + 15 : ℤ) * o l) (e0 ▸ (hN.vert 0).1)
    ⟨0, by
      simp only [o]
      rw [abs_of_nonneg (by positivity)]
      push_cast [Nat.cast_sub hm1]; linarith⟩
    (by
      rw [(hN.vert o).2.2 ho]
      have := (hN.vert 0).2.1 (ez ▸ h.zero)
      rw [e0] at this
      rw [this]; exact one_ne_zero)
  refine ⟨A, fun x hx i => (a2 x hx i).trans ?_, ?_, LatConn.pathConn a3, LatConn.pathConn a4, a5,
    fun x hx ⟨y, hy, hxy⟩ => ?_⟩
  · push_cast [Nat.cast_sub hm1]; linarith
  · convert a1 using 1
    funext i; simp
  · obtain ⟨z, hz, hb⟩ := a6 x hx y hy hxy
    exact ⟨z, hz, hb⟩

end DetCofPos.Paper
