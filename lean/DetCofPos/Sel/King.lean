import DetCofPos.Sel.Lattice

/-!
# Two adjacencies on the lattice

In the constructions inside the cubes, two points of a set `N` are adjacent when all their
coordinates differ by at most one (`KAdj`), and two points of its complement are adjacent when they
are neighbours along an axis. This file goes back to the Kuhn adjacency `Adj`.

* `KTriv N`: every cocycle modulo 2 on `N`, for `KAdj`, is trivial.
* `LocF W χ`: `χ` does not change between two neighbours in `W` along an axis.
* `thick N`: each point `x` of `N` is replaced by the cube of centre `3 x` and of radius 2.
* `thick_trivial`: if `KTriv N`, then every cocycle on `thick N`, for `Adj`, is trivial.
* `thick_locC`: if `χ` is constant along the axes outside `N`, then `χ (near y)` is constant along
  the edges outside `thick N`, where `near y` is the point `x` such that `3 x` is nearest to `y`.

This is a part of step (B4) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

/-- All the coordinates differ by at most one. -/
def KAdj (x y : Lat) : Prop := ∀ i, |x i - y i| ≤ 1

theorem KAdj.symm {x y : Lat} (h : KAdj x y) : KAdj y x := fun i => by
  rw [abs_sub_comm]; exact h i

theorem KAdj.refl (x : Lat) : KAdj x x := fun i => by simp

/-- `c` is a cocycle on `N` for `KAdj`. -/
def IsKCoc (N : Set Lat) (c : Lat → Lat → ZMod 2) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, KAdj x y → KAdj y z → KAdj x z → c x y + c y z = c x z

/-- `c` is a coboundary on `N` for `KAdj`. -/
def IsKCob (N : Set Lat) (c : Lat → Lat → ZMod 2) : Prop :=
  ∃ s : Lat → ZMod 2, ∀ x ∈ N, ∀ y ∈ N, KAdj x y → s x + s y = c x y

/-- Every cocycle is trivial. -/
def KTriv (N : Set Lat) : Prop := ∀ c, IsKCoc N c → IsKCob N c

/-- `χ` does not change between two neighbours in `W` along an axis. -/
def LocF (W : Set Lat) (χ : Lat → ZMod 2) : Prop := ∀ x ∈ W, ∀ i, up x i ∈ W → χ x = χ (up x i)

/-! ### Boxes -/

/-- A product of three intervals. -/
def boxS (a b : Lat) : Set Lat := {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}

/-- The nearest point of the box. -/
def clampB (a b : Lat) (x : Lat) : Lat := fun i => max (a i) (min (b i) (x i))

theorem clampB_mem {a b : Lat} (h : ∀ i, a i ≤ b i) (x : Lat) : clampB a b x ∈ boxS a b :=
  fun i => by have := h i; simp only [clampB]; omega

theorem clampB_eq {a b x : Lat} (h : x ∈ boxS a b) : clampB a b x = x := funext fun i => by
  have := h i; simp only [clampB]; omega

theorem Step.clampB {x y : Lat} (h : Step x y) (a b : Lat) :
    Step (clampB a b x) (DetCofPos.clampB a b y) := fun i => by
  have := h i; simp only [DetCofPos.clampB]; omega

theorem Adj.clampB {x y : Lat} (h : Adj x y) (a b : Lat) :
    Adj (clampB a b x) (DetCofPos.clampB a b y) := h.imp (·.clampB a b) (·.clampB a b)

/-- Every cocycle on a box is trivial. -/
theorem box_trivial {a b : Lat} (h : ∀ i, a i ≤ b i) {c : Lat → Lat → ZMod 2}
    (hc : IsCoc (boxS a b) c) : IsCob (boxS a b) c := by
  obtain ⟨s, hs⟩ := lattice_trivial (c := fun x y => c (clampB a b x) (clampB a b y))
    fun x _ y _ z _ hxy hyz hxz => hc _ (clampB_mem h x) _ (clampB_mem h y) _ (clampB_mem h z)
      (hxy.clampB a b) (hyz.clampB a b) (hxz.clampB a b)
  refine ⟨s, fun x hx y hy hxy => ?_⟩
  have := hs x (mem_univ _) y (mem_univ _) hxy
  beta_reduce at this
  rwa [clampB_eq hx, clampB_eq hy] at this

/-- The lattice is connected. -/
theorem univ_const {s : Lat → ZMod 2} (h : ∀ x y, Adj x y → s x = s y) (x y : Lat) :
    s x = s y := by
  have line : ∀ (x : Lat) (i : Fin 3) (t : ℤ), s (Function.update x i t) = s x := by
    intro x i
    have st : ∀ t : ℤ, s (Function.update x i t) = s (Function.update x i (t + 1)) := fun t =>
      h _ _ (Or.inl fun k => by
        by_cases hk : k = i
        · subst hk; right; simp
        · left; simp [hk])
    have key : ∀ t, s (Function.update x i t) = s (Function.update x i 0) := by
      intro t
      induction t using Int.induction_on with
      | zero => rfl
      | succ t ih => rw [← ih]; exact (st _).symm
      | pred t ih => rw [← ih, st, sub_add_cancel]
    intro t
    rw [key, ← key (x i), Function.update_eq_self]
  have key : ∀ x, s x = s (fun _ => 1) := fun x => by
    rw [← line x 0 1, ← line _ 1 1, ← line _ 2 1]
    congr 1
    funext l; fin_cases l <;> simp [Function.update]
  rw [key x, key y]

/-- A box is connected. -/
theorem box_const {a b : Lat} {s : Lat → ZMod 2}
    (hs : ∀ x ∈ boxS a b, ∀ y ∈ boxS a b, Adj x y → s x = s y) {x y : Lat} (hx : x ∈ boxS a b)
    (hy : y ∈ boxS a b) : s x = s y := by
  have h : ∀ i, a i ≤ b i := fun i => (hx i).1.trans (hx i).2
  have := univ_const (s := fun x => s (clampB a b x))
    (fun x y hxy => hs _ (clampB_mem h x) _ (clampB_mem h y) (hxy.clampB a b)) x y
  rwa [clampB_eq hx, clampB_eq hy] at this

/-! ### The thick set -/

/-- The cube of centre `3 x` and radius 2. -/
def blk (x : Lat) : Set Lat := {y | ∀ i, |y i - 3 * x i| ≤ 2}

/-- The union of these cubes. -/
def thick (N : Set Lat) : Set Lat := {y | ∃ x ∈ N, y ∈ blk x}

theorem blk_eq (x : Lat) : blk x = boxS (fun i => 3 * x i - 2) fun i => 3 * x i + 2 := by
  ext y
  refine forall_congr' fun i => ?_
  beta_reduce
  rw [abs_le]
  omega

theorem kAdj_of_blk {x x' y : Lat} (h : y ∈ blk x) (h' : y ∈ blk x') : KAdj x x' := fun i => by
  have h1 := abs_le.1 (h i); have h2 := abs_le.1 (h' i); rw [abs_le]; omega

/-- Two points of an edge in two cubes: there is a common point next to them. -/
theorem exists_blk_mid {x x' y y' : Lat} (h : y ∈ blk x) (h' : y' ∈ blk x') (hs : Step y y') :
    ∃ m ∈ blk x, m ∈ blk x' ∧ Step y m ∧ Step m y' := by
  have key : ∀ i, ∃ m : ℤ, |m - 3 * x i| ≤ 2 ∧ |m - 3 * x' i| ≤ 2 ∧ (m = y i ∨ m = y i + 1) ∧
      (y' i = m ∨ y' i = m + 1) := fun i => by
    have h1 := abs_le.1 (h i)
    have h2 := abs_le.1 (h' i)
    have h3 := hs i
    by_cases h4 : -2 ≤ y i - 3 * x' i ∧ y i - 3 * x' i ≤ 2
    · exact ⟨y i, h i, abs_le.2 h4, Or.inl rfl, h3⟩
    · exact ⟨y' i, by rw [abs_le]; omega, h' i, h3, Or.inl rfl⟩
  choose m h1 h2 h3 h4 using key
  exact ⟨m, h1, h2, h3, h4⟩

theorem king_aux1 : ∀ a b c d : ZMod 2, a + b = c + d → a + c = b + d := by decide
theorem king_aux2 : ∀ a b a' b' a'' b'' : ZMod 2, a + a' + (a' + a'') = a + a'' ∧ b = b ∧
    b' = b' ∧ b'' = b'' := by decide
theorem king_aux3 : ∀ s s' t t' : ZMod 2, t + t' = s + s' → s + t = s' + t' := by decide
theorem king_aux4 : ∀ a m m' b t t' u v w : ZMod 2, a + m = u → m' + b = v → m + t = m' + t' →
    u + v = w → a + t + (b + t') = w := by decide

/-- **The cocycles on the thick set.** -/
theorem thick_trivial {N : Set Lat} (hN : KTriv N) {c : Lat → Lat → ZMod 2}
    (hc : IsCoc (thick N) c) : IsCob (thick N) c := by
  classical
  have sub : ∀ x ∈ N, blk x ⊆ thick N := fun x hx y hy => ⟨x, hx, hy⟩
  have loc : ∀ x, ∃ s : Lat → ZMod 2, x ∈ N → ∀ y ∈ blk x, ∀ y' ∈ blk x, Adj y y' →
      s y + s y' = c y y' := by
    intro x
    by_cases hx : x ∈ N
    · have h : IsCoc (blk x) c := fun y hy z hz w hw =>
        hc y (sub x hx hy) z (sub x hx hz) w (sub x hx hw)
      rw [blk_eq] at h
      obtain ⟨s, hs⟩ := box_trivial (fun i => by omega) h
      exact ⟨s, fun _ => by rw [blk_eq]; exact hs⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose s hs using loc
  -- the difference of two solutions is constant
  have dif : ∀ x ∈ N, ∀ x' ∈ N, ∀ y y', y ∈ blk x → y ∈ blk x' → y' ∈ blk x → y' ∈ blk x' →
      s x y + s x' y = s x y' + s x' y' := by
    intro x hx x' hx' y y' h1 h2 h3 h4
    have e : blk x ∩ blk x' = boxS (fun i => max (3 * x i - 2) (3 * x' i - 2))
        fun i => min (3 * x i + 2) (3 * x' i + 2) := by
      rw [blk_eq, blk_eq]; ext y
      simp only [boxS, mem_inter_iff, mem_ofPred_eq, max_le_iff, le_min_iff]
      exact ⟨fun h i => ⟨⟨(h.1 i).1, (h.2 i).1⟩, (h.1 i).2, (h.2 i).2⟩,
        fun h => ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩⟩
    have hy : y ∈ blk x ∩ blk x' := ⟨h1, h2⟩
    have hy' : y' ∈ blk x ∩ blk x' := ⟨h3, h4⟩
    rw [e] at hy hy'
    refine box_const (s := fun y => s x y + s x' y) (fun z hz w hw hzw => ?_) hy hy'
    rw [← e] at hz hw
    exact king_aux1 _ _ _ _ ((hs x hx z hz.1 w hw.1 hzw).trans (hs x' hx' z hz.2 w hw.2 hzw).symm)
  -- a point in the cubes of three points
  let pt : Lat → Lat → Lat → Lat := fun x y z i => 3 * min (x i) (min (y i) (z i)) + 2
  have pt1 : ∀ x y z, KAdj x y → KAdj y z → KAdj x z →
      pt x y z ∈ blk x ∧ pt x y z ∈ blk y ∧ pt x y z ∈ blk z := by
    intro x y z h1 h2 h3
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
      have a1 := abs_le.1 (h1 i) <;> have a2 := abs_le.1 (h2 i) <;> have a3 := abs_le.1 (h3 i) <;>
      simp only [pt] <;> rw [abs_le] <;> omega
  let g : Lat → Lat → ZMod 2 := fun x y => s x (pt x y y) + s y (pt x y y)
  have hg : ∀ x ∈ N, ∀ y ∈ N, ∀ p, p ∈ blk x → p ∈ blk y → g x y = s x p + s y p := by
    intro x hx y hy p h1 h2
    have h3 := pt1 x y y (kAdj_of_blk h1 h2) (KAdj.refl y) (kAdj_of_blk h1 h2)
    exact dif x hx y hy _ _ h3.1 h3.2.1 h1 h2
  obtain ⟨t, ht⟩ := hN g (by
    intro x hx y hy z hz h1 h2 h3
    obtain ⟨p1, p2, p3⟩ := pt1 x y z h1 h2 h3
    rw [hg x hx y hy _ p1 p2, hg y hy z hz _ p2 p3, hg x hx z hz _ p1 p3]
    exact (king_aux2 _ 0 _ 0 _ 0).1)
  have glue : ∀ x ∈ N, ∀ x' ∈ N, ∀ y, y ∈ blk x → y ∈ blk x' → s x y + t x = s x' y + t x' :=
    fun x hx x' hx' y h1 h2 => king_aux3 _ _ _ _ ((ht x hx x' hx' (kAdj_of_blk h1 h2)).trans
      (hg x hx x' hx' y h1 h2))
  let S : Lat → ZMod 2 := fun y => if h : ∃ x ∈ N, y ∈ blk x then s h.choose y + t h.choose else 0
  have hS : ∀ x ∈ N, ∀ y ∈ blk x, S y = s x y + t x := fun x hx y hy => by
    have h : ∃ x ∈ N, y ∈ blk x := ⟨x, hx, hy⟩
    simp only [S, dif_pos h]
    exact glue _ h.choose_spec.1 x hx y h.choose_spec.2 hy
  have key : ∀ y ∈ thick N, ∀ y' ∈ thick N, Step y y' → S y + S y' = c y y' ∧
      S y' + S y = c y' y := by
    rintro y ⟨x, hx, hy⟩ y' ⟨x', hx', hy'⟩ h
    obtain ⟨m, m1, m2, m3, m4⟩ := exists_blk_mid hy hy' h
    rw [hS x hx y hy, hS x' hx' y' hy']
    have gl := glue x hx x' hx' m m1 m2
    have a1 := hs x hx y hy m m1 (Or.inl m3)
    have a2 := hs x' hx' m m2 y' hy' (Or.inl m4)
    have b1 := hs x hx m m1 y hy (Or.inr m3)
    have b2 := hs x' hx' y' hy' m m2 (Or.inr m4)
    have Y := sub x hx hy
    have Y' := sub x' hx' hy'
    have M := sub x hx m1
    refine ⟨king_aux4 _ _ _ _ _ _ _ _ _ a1 a2 gl
      (hc y Y m M y' Y' (Or.inl m3) (Or.inl m4) (Or.inl h)), ?_⟩
    exact king_aux4 _ _ _ _ _ _ _ _ _ b2 b1 gl.symm
      (hc y' Y' m M y Y (Or.inr m4) (Or.inr m3) (Or.inr h))
  exact ⟨S, fun y hy y' hy' h => h.elim (fun h => (key y hy y' hy' h).1)
    fun h => (key y' hy' y hy h).2⟩

/-! ### The complement -/

/-- The point `x` such that `3 x` is nearest to `y`. -/
def near (y : Lat) : Lat := fun i => (y i + 1) / 3

theorem near_notMem {N : Set Lat} {y : Lat} (hy : y ∉ thick N) : near y ∉ N := fun h =>
  hy ⟨_, h, fun i => by simp only [near]; rw [abs_le]; omega⟩

theorem thick_locC {N : Set Lat} {χ : Lat → ZMod 2} (hχ : LocF Nᶜ χ) {y y' : Lat}
    (hy : y ∉ thick N) (hy' : y' ∉ thick N) (h : Adj y y') : χ (near y) = χ (near y') := by
  classical
  have key : ∀ y y', y ∉ thick N → Step y y' → χ (near y) = χ (near y') := by
    intro y y' hy h
    -- the points between the two
    let q : ℕ → Lat := fun j i => if (i : ℕ) < j then near y' i else near y i
    have q0 : ∀ j, q j ∉ N := fun j hj => hy ⟨_, hj, fun i => by
      have := h i
      simp only [q, near]
      split_ifs <;> rw [abs_le] <;> omega⟩
    have q1 : ∀ j : Fin 3, χ (q j) = χ (q (j + 1)) := by
      intro j
      have e : q (j + 1) = q j ∨ q (j + 1) = up (q j) j := by
        have hj := h j
        have h1 : near y' j = near y j ∨ near y' j = near y j + 1 := by simp only [near]; omega
        refine h1.imp (fun h1 => funext fun i => ?_) fun h1 => funext fun i => ?_
        · by_cases hij : i = j
          · subst hij; simp [q, h1]
          · have : (i : ℕ) < j + 1 ↔ (i : ℕ) < j := by
              have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
              omega
            simp [q, this]
        · by_cases hij : i = j
          · subst hij; simp [q, h1, up]
          · have : (i : ℕ) < j + 1 ↔ (i : ℕ) < j := by
              have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
              omega
            simp [q, this, up, hij]
      rcases e with e | e
      · rw [e]
      · rw [e]; exact hχ _ (q0 j) j (e ▸ q0 (j + 1))
    have e0 : q 0 = near y := by funext i; simp [q]
    have e3 : q 3 = near y' := by funext i; have := i.2; simp [q]
    rw [← e0, ← e3]
    exact (q1 0).trans ((q1 1).trans (q1 2))
  exact h.elim (key y y' hy) fun h => (key y' y hy' h).symm

end DetCofPos
