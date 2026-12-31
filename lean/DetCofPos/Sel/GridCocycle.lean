import DetCofPos.Sel.SphereCocycle
import DetCofPos.Sel.Shell

/-!
# Cocycles on the faces of the cubic grid

`F` is a topological sphere and `gridCube n z` are the cubes of the grid of step `1/n`. For each
cube `z` and each direction `k` let `G z k` be a function, locally constant on the part of `F` in
the face between `z` and the next cube `up z k`. Suppose that around each edge the sum of the four
functions vanishes on `F`. Then there are functions `s z`, locally constant on the part of `F` in
the cube `z`, with `s z + s (up z k) = G z k` on the faces: `exists_cube_potential`.

This is step (B3) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set Metric Filter Topology

namespace DetCofPos

/-- The next cube in the direction `k`. -/
def up (z : Fin 3 → ℤ) (k : Fin 3) : Fin 3 → ℤ := Function.update z k (z k + 1)

variable {n : ℕ}

theorem mem_gridCube_update {x : Sp 3} {z z' : Fin 3 → ℤ} (h : x ∈ gridCube n z)
    (h' : x ∈ gridCube n z') (k : Fin 3) : x ∈ gridCube n (Function.update z k (z' k)) := by
  intro i
  by_cases hi : i = k
  · subst hi; rw [Function.update_self]; exact h' i
  · rw [Function.update_of_ne hi]; exact h i

/-- Two cubes with a common point differ by at most one in each direction. -/
theorem gridCube_coord (hn : 0 < n) {x : Sp 3} {z z' : Fin 3 → ℤ} (h : x ∈ gridCube n z)
    (h' : x ∈ gridCube n z') (k : Fin 3) : z k = z' k ∨ z' k = z k + 1 ∨ z k = z' k + 1 := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (div_le_div_iff_of_pos_right h0).1 ((h k).1.trans (h' k).2)
  have h2 := (div_le_div_iff_of_pos_right h0).1 ((h' k).1.trans (h k).2)
  have h3 : z k ≤ z' k + 1 := by exact_mod_cast h1
  have h4 : z' k ≤ z k + 1 := by exact_mod_cast h2
  omega

/-- A function on the cubes that does not change through the faces at `x` is constant on the cubes
that contain `x`. -/
theorem eq_of_faces (hn : 0 < n) {x : Sp 3} {d : (Fin 3 → ℤ) → ZMod 2}
    (hd : ∀ z k, x ∈ gridCube n z → x ∈ gridCube n (up z k) → d z = d (up z k))
    {z z' : Fin 3 → ℤ} (h : x ∈ gridCube n z) (h' : x ∈ gridCube n z') : d z = d z' := by
  have step : ∀ {w : Fin 3 → ℤ} (k : Fin 3), x ∈ gridCube n w →
      d w = d (Function.update w k (z' k)) := by
    intro w k hw
    have hu := mem_gridCube_update hw h' k
    rcases gridCube_coord hn hw h' k with e | e | e
    · rw [← e, Function.update_eq_self]
    · rw [e] at hu ⊢; exact hd w k hw hu
    · have e2 : up (Function.update w k (z' k)) k = w := by
        rw [up, Function.update_self, Function.update_idem, ← e, Function.update_eq_self]
      have := hd _ k hu (by rw [e2]; exact hw)
      rw [e2] at this; exact this.symm
  have h1 := mem_gridCube_update h h' 0
  have h2 := mem_gridCube_update h1 h' 1
  rw [step 0 h, step 1 h1, step 2 h2]
  congr 1
  funext i; fin_cases i <;> simp [Function.update]

theorem zmod_aux2 : ∀ a b c d : ZMod 2, a + b + (c + d) = 0 → c + (a + b) = d := by decide

theorem zmod_aux3 : ∀ a b c d e : ZMod 2,
    0 + b + d + (a + c + e) = d + (b + (a + c) + e) := by decide

theorem zmod_aux4 : ∀ a b c d : ZMod 2, a + 0 + b + (a + c + d) = b + (c + d) := by decide

theorem zmod_aux5 : ∀ a b c : ZMod 2, a + b + 0 + (a + b + c) = c := by decide

theorem zmod_aux6 : ∀ a b c d : ZMod 2, a + b = c + d → a + c = b + d := by decide

theorem zmod_aux7 : ∀ a b c d : ZMod 2, a + b = c + d → c + a = d + b := by decide

/-- **A local potential** at a point, from the condition on the squares. -/
theorem exists_point_potential (hn : 0 < n) (x : Sp 3) (γ : (Fin 3 → ℤ) → Fin 3 → ZMod 2)
    (hsq : ∀ z i j, i ≠ j → x ∈ gridCube n z → x ∈ gridCube n (up (up z i) j) →
      γ z i + γ (up z i) j + (γ z j + γ (up z j) i) = 0) :
    ∃ σ : (Fin 3 → ℤ) → ZMod 2, ∀ z k, x ∈ gridCube n z → x ∈ gridCube n (up z k) →
      σ z + σ (up z k) = γ z k := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the lowest cube
  set ℓ : Fin 3 → ℤ := fun k => ⌈x k * n⌉ - 1 with hℓ
  have hlow : x ∈ gridCube n ℓ := by
    intro k
    have h1 := Int.ceil_lt_add_one (x k * n)
    have h2 := Int.le_ceil (x k * n)
    constructor
    · rw [div_le_iff₀ h0, hℓ]; push_cast; linarith
    · rw [le_div_iff₀ h0, hℓ]; push_cast; linarith
  have hcase : ∀ z k, x ∈ gridCube n z → z k = ℓ k ∨ z k = ℓ k + 1 := by
    intro z k hz
    rcases gridCube_coord hn hz hlow k with e | e | e
    · exact Or.inl e
    · exfalso
      have h1 := (hz k).2
      rw [le_div_iff₀ h0] at h1
      have h2 : ⌈x k * n⌉ ≤ z k + 1 := Int.ceil_le.2 (by push_cast; linarith)
      have h3 : ℓ k = ⌈x k * n⌉ - 1 := rfl
      omega
    · exact Or.inr e
  have hup : ∀ z k, x ∈ gridCube n z → x ∈ gridCube n (up z k) → z k = ℓ k := by
    intro z k hz hz'
    rcases hcase z k hz with e | e
    · exact e
    · rcases hcase _ k hz' with e' | e' <;> · rw [up, Function.update_self] at e'; omega
  -- the sum along the path that changes the coordinates one after the other
  set a₁ : (Fin 3 → ℤ) → Fin 3 → ℤ := fun z => Function.update ℓ 0 (z 0) with ha₁
  set a₂ : (Fin 3 → ℤ) → Fin 3 → ℤ := fun z => Function.update (a₁ z) 1 (z 1) with ha₂
  refine ⟨fun z => (if z 0 = ℓ 0 then 0 else γ ℓ 0) + (if z 1 = ℓ 1 then 0 else γ (a₁ z) 1) +
    (if z 2 = ℓ 2 then 0 else γ (a₂ z) 2), fun z k hz hz' => ?_⟩
  have hk := hup z k hz hz'
  have m1 : x ∈ gridCube n (a₁ z) := mem_gridCube_update hlow hz 0
  have m2 : x ∈ gridCube n (a₂ z) := mem_gridCube_update m1 hz 1
  have m1' : x ∈ gridCube n (a₁ (up z k)) := mem_gridCube_update hlow hz' 0
  have m2' : x ∈ gridCube n (a₂ (up z k)) := mem_gridCube_update m1' hz' 1
  have n1 : ∀ m : ℤ, m + 1 ≠ m := fun m => by omega
  fin_cases k
  · -- the direction `0`
    simp only [Fin.zero_eta] at hk hz' m1' m2' ⊢
    have e0 : up z 0 0 = ℓ 0 + 1 := by simp [up, hk]
    have e1 : up z 0 1 = z 1 := by simp [up]
    have e2 : up z 0 2 = z 2 := by simp [up]
    have b1 : a₁ z = ℓ := by rw [ha₁]; simp [hk]
    have b1' : a₁ (up z 0) = up ℓ 0 := by simp only [ha₁, e0]; rfl
    have b2' : a₂ (up z 0) = up (a₂ z) 0 := by
      simp only [ha₂, b1, b1', e1]
      funext i; fin_cases i <;> simp [up]
    -- the first square
    have s1 : (if z 1 = ℓ 1 then 0 else γ ℓ 1) + (γ ℓ 0 + if z 1 = ℓ 1 then 0 else γ (up ℓ 0) 1) =
        γ (a₂ z) 0 := by
      by_cases h1 : z 1 = ℓ 1
      · have : a₂ z = ℓ := by simp only [ha₂, b1, h1]; exact Function.update_eq_self _ _
        simp [h1, this]
      · have h2 : z 1 = ℓ 1 + 1 := (hcase z 1 hz).resolve_left h1
        have b2 : a₂ z = up ℓ 1 := by simp only [ha₂, b1, h2]; rfl
        have b3 : up (up ℓ 0) 1 = a₂ (up z 0) := by
          rw [b2', b2]; funext i; fin_cases i <;> simp [up]
        have q := hsq ℓ 0 1 (by decide) hlow (by rw [b3]; exact m2')
        rw [if_neg h1, if_neg h1, b2]
        exact zmod_aux2 _ _ _ _ q
    have s2 : (if z 2 = ℓ 2 then 0 else γ (a₂ z) 2) +
        (γ (a₂ z) 0 + if z 2 = ℓ 2 then 0 else γ (up (a₂ z) 0) 2) = γ z 0 := by
      have a20 : a₂ z 2 = ℓ 2 := by simp [ha₂, ha₁]
      by_cases h1 : z 2 = ℓ 2
      · have : a₂ z = z := by funext i; fin_cases i <;> simp [ha₂, ha₁, h1]
        simp [h1, this]
      · have h2 : z 2 = ℓ 2 + 1 := (hcase z 2 hz).resolve_left h1
        have b2 : up (a₂ z) 2 = z := by
          funext i; fin_cases i <;> simp [up, ha₂, ha₁, h2]
        have b3 : up (up (a₂ z) 0) 2 = up z 0 := by
          funext i; fin_cases i <;> simp [up, ha₂, ha₁, h2]
        have q := hsq (a₂ z) 0 2 (by decide) m2 (by rw [b3]; exact hz')
        rw [b2] at q
        rw [if_neg h1, if_neg h1]
        exact zmod_aux2 _ _ _ _ q
    simp only [e0, e1, e2, b1', b2', hk, if_true, if_neg (n1 _)]
    rw [← s2, ← s1, b1]
    exact zmod_aux3 _ _ _ _ _
  · -- the direction `1`
    simp only [Fin.mk_one] at hk hz' m1' m2' ⊢
    have e0 : up z 1 0 = z 0 := by simp [up]
    have e1 : up z 1 1 = ℓ 1 + 1 := by simp [up, hk]
    have e2 : up z 1 2 = z 2 := by simp [up]
    have b1' : a₁ (up z 1) = a₁ z := by simp only [ha₁, e0]
    have b2 : a₂ z = a₁ z := by
      simp only [ha₂, hk]; funext i; fin_cases i <;> simp [ha₁]
    have b2' : a₂ (up z 1) = up (a₁ z) 1 := by
      simp only [ha₂, b1', e1]; funext i; fin_cases i <;> simp [up, ha₁]
    have s2 : (if z 2 = ℓ 2 then 0 else γ (a₁ z) 2) +
        (γ (a₁ z) 1 + if z 2 = ℓ 2 then 0 else γ (up (a₁ z) 1) 2) = γ z 1 := by
      by_cases h1 : z 2 = ℓ 2
      · have : a₁ z = z := by funext i; fin_cases i <;> simp [ha₁, h1, hk]
        simp [h1, this]
      · have h2 : z 2 = ℓ 2 + 1 := (hcase z 2 hz).resolve_left h1
        have b3 : up (a₁ z) 2 = z := by
          funext i; fin_cases i <;> simp [up, ha₁, h2, hk]
        have b4 : up (up (a₁ z) 1) 2 = up z 1 := by
          funext i; fin_cases i <;> simp [up, ha₁, h2, hk]
        have q := hsq (a₁ z) 1 2 (by decide) m1 (by rw [b4]; exact hz')
        rw [b3] at q
        rw [if_neg h1, if_neg h1]
        exact zmod_aux2 _ _ _ _ q
    simp only [e0, e1, e2, b1', b2, b2', hk, if_true, if_neg (n1 _)]
    rw [← s2]
    exact zmod_aux4 _ _ _ _
  · -- the direction `2`
    simp only [Fin.reduceFinMk] at hk hz' m1' m2' ⊢
    have e0 : up z 2 0 = z 0 := by simp [up]
    have e1 : up z 2 1 = z 1 := by simp [up]
    have e2 : up z 2 2 = ℓ 2 + 1 := by simp [up, hk]
    have b1' : a₁ (up z 2) = a₁ z := by simp only [ha₁, e0]
    have b2' : a₂ (up z 2) = a₂ z := by simp only [ha₂, b1', e1]
    have b2 : a₂ z = z := by funext i; fin_cases i <;> simp [ha₂, ha₁, hk]
    simp only [e0, e1, e2, b1', b2', b2, hk, if_true, if_neg (n1 _)]
    exact zmod_aux5 _ _ _

/-! ### The global potential -/

/-- The grid is locally finite. -/
theorem locallyFinite_gridCube (hn : 0 < n) : LocallyFinite fun z => gridCube n z := fun x =>
  ⟨ball x 1, ball_mem_nhds x one_pos, finite_gridCube hn isBounded_ball⟩

/-- A locally finite covering by closed sets detects continuity. -/
theorem detects_of_locallyFinite {ι X : Type*} [TopologicalSpace X] {A : ι → Set X}
    (hA : ∀ i, IsClosed (A i)) (hl : LocallyFinite A) (hc : ∀ x, ∃ i, x ∈ A i) : Detects A := by
  refine ⟨hc, fun S d hd x hx => ?_⟩
  obtain ⟨U, hU, hf⟩ := hl x
  have : Finite {z | (A z ∩ U).Nonempty} := hf
  have e : S ∩ U = ⋃ z : {z | (A z ∩ U).Nonempty}, A z.1 ∩ (S ∩ U) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := hc y
      exact mem_iUnion.2 ⟨⟨z, y, hz, hy.2⟩, hz, hy⟩
    · intro hy
      obtain ⟨z, -, h⟩ := mem_iUnion.1 hy
      exact h
  rw [← continuousWithinAt_inter hU, e, ContinuousWithinAt, nhdsWithin_iUnion]
  refine tendsto_iSup.2 fun z => ?_
  by_cases hz : x ∈ A z.1
  · exact (hd z.1 x ⟨hz, hx⟩).mono fun y hy => ⟨hy.1, hy.2.1⟩
  · exact continuousWithinAt_of_notMem_closure fun h =>
      hz (closure_minimal inter_subset_left (hA z.1) h)

theorem detects_gridCube (hn : 0 < n) : Detects fun z => gridCube n z :=
  detects_of_locallyFinite isClosed_gridCube (locallyFinite_gridCube hn) (exists_mem_gridCube hn)

/-- Every cocycle of a locally finite closed covering of `R` indexed by the lattice, with local
solutions, has a solution. -/
def CocTriv (R : Set (Sp 3)) : Prop :=
  ∀ (A : (Fin 3 → ℤ) → Set (Sp 3)) (g : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Sp 3 → ZMod 2),
    (∀ i, IsClosed (A i)) → LocallyFinite A → (∀ x, ∃ i, x ∈ A i) →
    (∀ x ∈ R, ∃ U ∈ 𝓝 x, Solvable A g (U ∩ R)) → Solvable A g R

/-- A topological sphere has no cocycles. -/
theorem cocTriv_sphere {ρ : ℝ} (hρ : 0 < ρ) {f : Sp 3 → Sp 3} (hf : ContinuousOn f (sph ρ))
    (hi : InjOn f (sph ρ)) : CocTriv (f '' sph ρ) := fun _ _ h1 h2 h3 hloc =>
  solvable_sphere (detects_of_locallyFinite h1 h2 h3) hρ hf hi hloc

/-- A topological square has no cocycles. -/
theorem cocTriv_square {φ : ℝ × ℝ → Sp 3} (hφ : ContinuousOn φ (rect 0 1 0 1))
    (hi : InjOn φ (rect 0 1 0 1)) : CocTriv (φ '' rect 0 1 0 1) := fun _ _ h1 h2 h3 hloc =>
  solvable_square (detects_of_locallyFinite h1 h2 h3) hφ hi hloc

/-- **The potential of a cocycle on the faces of the grid**, on a set without cocycles. -/
theorem exists_cube_potential_on (hn : 0 < n) {R : Set (Sp 3)} (hR : CocTriv R)
    (G : (Fin 3 → ℤ) → Fin 3 → Sp 3 → ZMod 2)
    (hG : ∀ z k, ContinuousOn (G z k) (gridCube n z ∩ gridCube n (up z k) ∩ R))
    (hsq : ∀ z i j, i ≠ j → ∀ x ∈ R, x ∈ gridCube n z → x ∈ gridCube n (up (up z i) j) →
      G z i x + G (up z i) j x + (G z j x + G (up z j) i x) = 0) :
    ∃ s : (Fin 3 → ℤ) → Sp 3 → ZMod 2, (∀ z, ContinuousOn (s z) (gridCube n z ∩ R)) ∧
      ∀ z k, ∀ x ∈ R, x ∈ gridCube n z → x ∈ gridCube n (up z k) →
        s z x + s (up z k) x = G z k x := by
  classical
  -- a potential at each point
  have hpt : ∀ x : Sp 3, ∃ σ : (Fin 3 → ℤ) → ZMod 2, x ∈ R → ∀ z k, x ∈ gridCube n z →
      x ∈ gridCube n (up z k) → σ z + σ (up z k) = G z k x := by
    intro x
    by_cases hx : x ∈ R
    · obtain ⟨σ, hσ⟩ := exists_point_potential hn x (fun z k => G z k x)
        fun z i j hij h1 h2 => hsq z i j hij x hx h1 h2
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose σ hσ using hpt
  obtain ⟨s, s1, s2⟩ := hR (fun z => gridCube n z)
    (fun z z' x => σ x z + σ x z') isClosed_gridCube (locallyFinite_gridCube hn)
    (detects_gridCube hn).1 fun x hx => by
      -- near `x` the potential at `x` is a solution
      obtain ⟨U, hU, hfin⟩ := locallyFinite_gridCube hn x
      have h1 : ∀ᶠ y in 𝓝 x, ∀ z ∈ {z | (gridCube n z ∩ U).Nonempty},
          y ∈ gridCube n z → x ∈ gridCube n z := by
        refine (Filter.eventually_all_finite hfin).2 fun z _ => ?_
        by_cases hz : x ∈ gridCube n z
        · exact Eventually.of_forall fun y _ => hz
        · filter_upwards [(isClosed_gridCube z).isOpen_compl.mem_nhds hz] with y hy h
          exact absurd h hy
      have h2 : ∀ᶠ y in 𝓝 x, ∀ z ∈ {z | (gridCube n z ∩ U).Nonempty}, ∀ k,
          y ∈ gridCube n z ∩ gridCube n (up z k) ∩ R →
          x ∈ gridCube n z ∩ gridCube n (up z k) → G z k y = G z k x := by
        refine (Filter.eventually_all_finite hfin).2 fun z _ => eventually_all.2 fun k => ?_
        by_cases hz : x ∈ gridCube n z ∩ gridCube n (up z k)
        · have h3 := hG z k x ⟨hz, hx⟩
          have h4 := eventually_nhdsWithin_iff.1
            (h3.eventually (isOpen_discrete ({G z k x} : Set (ZMod 2)) |>.mem_nhds rfl))
          filter_upwards [h4] with y hy hy' _ using hy hy'
        · exact Eventually.of_forall fun y _ h => absurd h hz
      refine ⟨U ∩ {y | (∀ z ∈ {z | (gridCube n z ∩ U).Nonempty},
          y ∈ gridCube n z → x ∈ gridCube n z) ∧ ∀ z ∈ {z | (gridCube n z ∩ U).Nonempty}, ∀ k,
          y ∈ gridCube n z ∩ gridCube n (up z k) ∩ R →
          x ∈ gridCube n z ∩ gridCube n (up z k) → G z k y = G z k x},
        inter_mem hU (h1.and h2), fun z _ => σ x z, fun z => continuousOn_const,
        fun z z' y hy hz hz' => ?_⟩
      obtain ⟨⟨hyU, y1, y2⟩, hyF⟩ := hy
      refine zmod_aux6 _ _ _ _ (eq_of_faces hn (x := y) (d := fun z => σ x z + σ y z)
        (fun w k hw hw' => ?_) hz hz')
      have w1 := y1 w ⟨y, hw, hyU⟩ hw
      have w2 := y1 (up w k) ⟨y, hw', hyU⟩ hw'
      have g1 := hσ x hx w k w1 w2
      have g2 := hσ y hyF w k hw hw'
      rw [y2 w ⟨y, hw, hyU⟩ k ⟨⟨hw, hw'⟩, hyF⟩ ⟨w1, w2⟩, ← g1] at g2
      exact zmod_aux7 _ _ _ _ g2
  refine ⟨s, s1, fun z k x hx h1 h2 => ?_⟩
  rw [s2 z (up z k) x hx h1 h2]
  exact hσ x hx z k h1 h2

/-- **The potential of a cocycle on the faces of the grid**, on a topological sphere. -/
theorem exists_cube_potential (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) {f : Sp 3 → Sp 3}
    (hf : ContinuousOn f (sph ρ)) (hi : InjOn f (sph ρ))
    (G : (Fin 3 → ℤ) → Fin 3 → Sp 3 → ZMod 2)
    (hG : ∀ z k, ContinuousOn (G z k) (gridCube n z ∩ gridCube n (up z k) ∩ f '' sph ρ))
    (hsq : ∀ z i j, i ≠ j → ∀ x ∈ f '' sph ρ, x ∈ gridCube n z → x ∈ gridCube n (up (up z i) j) →
      G z i x + G (up z i) j x + (G z j x + G (up z j) i x) = 0) :
    ∃ s : (Fin 3 → ℤ) → Sp 3 → ZMod 2, (∀ z, ContinuousOn (s z) (gridCube n z ∩ f '' sph ρ)) ∧
      ∀ z k, ∀ x ∈ f '' sph ρ, x ∈ gridCube n z → x ∈ gridCube n (up z k) →
        s z x + s (up z k) x = G z k x :=
  exists_cube_potential_on hn (cocTriv_sphere hρ hf hi) G hG hsq

end DetCofPos
