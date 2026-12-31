import DetCofPos.Alexander.Kuhn
import DetCofPos.Sel.BarySub
import DetCofPos.Sel.KuhnCount

/-!
# The Kuhn triangulation of a cube of any size

`boxCx n` is the Kuhn triangulation of the cube `[-n, n]³`, in cubes of side one. The proofs are
those of `DetCofPos/Alexander/Kuhn.lean`. Its simplices are the images of the sets of pairwise adjacent
points of the lattice `Lat`: `mem_boxCx`.

This is a part of step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- The integer points of the cube. -/
def IsBox (n : ℕ) (v : Sp 3) : Prop := ∃ z : Fin 3 → ℤ, (∀ i, v i = z i) ∧ ∀ i, |z i| ≤ n

theorem IsBox.isInt {n : ℕ} {v : Sp 3} (h : IsBox n v) : IsInt v := h.imp fun _ h => h.1

/-- **The Kuhn triangulation of the cube `[-n, n]³`.** -/
def boxCx (n : ℕ) : SimplicialComplex ℝ (Sp 3) where
  faces := {s | s.Nonempty ∧ (∀ v ∈ s, IsBox n v) ∧ IsChn s}
  isRelLowerSet_faces _ hs := ⟨hs.1, fun _ hts hne =>
    ⟨hne, fun v hv => hs.2.1 v (hts hv), fun u hu v hv => hs.2.2 u (hts hu) v (hts hv)⟩⟩
  indep := by
    rintro s ⟨-, h2, h3⟩
    rw [affineIndependent_iff]
    intro t c h0 h1 i hi
    classical
    have key := chain_zero (t.map (Function.Embedding.subtype _))
      (fun u hu v hv => h3 u (by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hu; exact a.2) v (by
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv; exact a.2))
      (fun u hu => (h2 u (by obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hu; exact a.2)).isInt)
      (fun v => if h : v ∈ s then c ⟨v, h⟩ else 0) (by
        rw [Finset.sum_map]; simpa using h0) (by
        rw [Finset.sum_map]; simpa using h1) i.1 (Finset.mem_map.2 ⟨i, hi, rfl⟩)
    simpa using key
  inter_subset_convexHull := by
    classical
    rintro s t ⟨-, h2, h3⟩ ⟨-, h2', h3'⟩ x ⟨hx, hx'⟩
    obtain ⟨w, hw⟩ := exists_isWeight hx
    obtain ⟨w', hw'⟩ := exists_isWeight hx'
    have h : ∀ v ∈ s, v ∉ s ∩ t → w v = 0 := by
      intro v hv hvt
      by_contra h0
      obtain ⟨θ, a1, a2, a3⟩ := vertex_eq h3 hw hv ((hw.nonneg v).lt_of_ne' h0)
      obtain ⟨u, hu, a4⟩ := exists_ceil h3' hw' a1 a2
      rw [← a3.eq a4 (h2 v hv).isInt (h2' u hu).isInt] at hu
      exact hvt (Finset.mem_inter.2 ⟨hv, hu⟩)
    rw [← Finset.coe_inter]
    refine Finset.mem_convexHull'.2 ⟨w, fun v _ => hw.nonneg v, ?_, ?_⟩
    · rw [← hw.sum]; exact Finset.sum_subset Finset.inter_subset_left h
    · refine Eq.trans ?_ hw.bary
      exact Finset.sum_subset Finset.inter_subset_left fun v hv hv' => by rw [h v hv hv', zero_smul]

/-- The point of the space given by a point of the lattice. -/
def latPt (z : Lat) : Sp 3 := fun i => z i

theorem latPt_inj : Function.Injective latPt := fun x y h => funext fun i => by
  have h1 : (x i : ℝ) = y i := congrFun h i
  exact_mod_cast h1

theorem adj_latPt (x y : Lat) : Alexander.Adj (latPt x) (latPt y) ↔ Step x y := by
  refine forall_congr' fun i => ?_
  simp only [latPt]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : x i ≤ y i := by exact_mod_cast h1
    have h2 : y i ≤ x i + 1 := by exact_mod_cast h2
    omega
  · rintro (h | h) <;> rw [h] <;> push_cast <;> constructor <;> linarith

/-- The point of the lattice lies in the cube. -/
def InBox (n : ℕ) (z : Lat) : Prop := ∀ i, |z i| ≤ n

/-- The simplices of `boxCx n`. -/
theorem mem_boxCx {n : ℕ} {s : Finset (Sp 3)} : s ∈ (boxCx n).faces ↔
    ∃ c : Finset Lat, c.Nonempty ∧ Clq c ∧ (∀ z ∈ c, InBox n z) ∧ s = c.map ⟨latPt, latPt_inj⟩ := by
  classical
  constructor
  · rintro ⟨h1, h2, h3⟩
    choose! f hf hf' using h2
    have e : ∀ v ∈ s, latPt (f v) = v := fun v hv => funext fun i => (hf v hv i).symm
    refine ⟨s.image f, h1.image _, ?_, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      rw [DetCofPos.Adj, ← adj_latPt, ← adj_latPt, e u hu, e v hv]
      exact h3 u hu v hv
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact hf' u hu
    · ext v
      simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
      constructor
      · exact fun hv => ⟨_, ⟨v, hv, rfl⟩, e v hv⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rwa [e u hu]
  · rintro ⟨c, h1, h2, h3, rfl⟩
    refine ⟨h1.map, ?_, ?_⟩
    · intro v hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hv
      exact ⟨z, fun _ => rfl, h3 z hz⟩
    · intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hv
      exact (h2 x hx y hy).imp (adj_latPt x y).2 (adj_latPt y x).2

theorem boxCx_finite (n : ℕ) : (boxCx n).faces.Finite := by
  have h1 : {v : Sp 3 | IsBox n v}.Finite := by
    refine ((Set.finite_Icc (fun _ => -n : Fin 3 → ℤ) (fun _ => n)).image
      fun z i => (z i : ℝ)).subset ?_
    rintro v ⟨z, hz, hb⟩
    exact ⟨z, ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩,
      funext fun i => (hz i).symm⟩
  refine (h1.toFinset.powerset.finite_toSet).subset fun s hs => ?_
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => h1.mem_toFinset.2 (hs.2.1 v hv))

/-- The cube is covered. -/
theorem mem_boxCx_space {N : ℕ} (hN : 0 < N) {x : Sp 3} (hx : ∀ i, |x i| ≤ N) :
    x ∈ (boxCx N).space := by
  classical
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set n : Fin 3 → ℤ := fun i => min ⌊x i⌋ (N - 1) with hn
  set f : Fin 3 → ℝ := fun i => x i - n i with hf
  have hn' : ∀ i, (n i : ℝ) = min (⌊x i⌋ : ℝ) (N - 1) := fun i => by
    simp only [hn]; push_cast; rfl
  have f0 : ∀ i, 0 ≤ f i := fun i => by
    have := Int.floor_le (x i)
    simp only [hf]; rw [hn']; linarith [min_le_left (⌊x i⌋ : ℝ) (N - 1)]
  have f1 : ∀ i, f i ≤ 1 := fun i => by
    have h1 := Int.lt_floor_add_one (x i)
    have h2 := (abs_le.1 (hx i)).2
    simp only [hf]; rw [hn', sub_le_iff_le_add, ← sub_le_iff_le_add', le_min_iff]
    constructor <;> linarith
  have nb : ∀ i, -(N : ℤ) ≤ n i ∧ n i ≤ N - 1 := fun i => by
    have a1 : -(N : ℤ) ≤ ⌊x i⌋ := Int.le_floor.2 (by push_cast; exact (abs_le.1 (hx i)).1)
    simp only [hn]; omega
  -- the coordinates in decreasing order
  obtain ⟨σ, h01, h12⟩ : ∃ σ : Equiv.Perm (Fin 3), f (σ 1) ≤ f (σ 0) ∧ f (σ 2) ≤ f (σ 1) := by
    have h := Tuple.monotone_sort (fun i => -f i)
    refine ⟨Tuple.sort fun i => -f i, ?_, ?_⟩
    · have := h (show (0 : Fin 3) ≤ 1 by decide); simp only [Function.comp] at this; linarith
    · have := h (show (1 : Fin 3) ≤ 2 by decide); simp only [Function.comp] at this; linarith
  set v : Fin 4 → Sp 3 := fun k i => n i + if (σ.symm i : ℕ) < k then 1 else 0 with hv
  have hmono : ∀ k l : Fin 4, k ≤ l → Alexander.Adj (v k) (v l) := by
    intro k l hkl i
    have hkl : (k : ℕ) ≤ l := hkl
    simp only [hv]
    split_ifs with h1 h2 h2
    · constructor <;> linarith
    · omega
    · constructor <;> linarith
    · constructor <;> linarith
  refine SimplicialComplex.mem_space_iff.2 ⟨Finset.univ.image v, ⟨⟨v 0, by simp⟩, ?_, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    refine ⟨fun i => n i + if (σ.symm i : ℕ) < k then 1 else 0, fun i => ?_, fun i => ?_⟩
    · simp only [hv]; push_cast; rfl
    · have := nb i
      dsimp only
      rw [abs_le]
      split_ifs <;> omega
  · intro u hu u' hu'
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hu'
    exact (le_total k l).imp (hmono k l) (hmono l k)
  · have hm : ∀ k, v k ∈ convexHull ℝ ((Finset.univ.image v : Finset (Sp 3)) : Set (Sp 3)) :=
      fun k => subset_convexHull ℝ _
        (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ k)))
    have := (convex_convexHull ℝ ((Finset.univ.image v : Finset (Sp 3)) : Set (Sp 3))).sum_mem
      (t := Finset.univ)
      (w := ![1 - f (σ 0), f (σ 0) - f (σ 1), f (σ 1) - f (σ 2), f (σ 2)]) (z := v) (by
        intro k _
        fin_cases k
        · change 0 ≤ 1 - f (σ 0); linarith [f1 (σ 0)]
        · change 0 ≤ f (σ 0) - f (σ 1); linarith
        · change 0 ≤ f (σ 1) - f (σ 2); linarith
        · exact f0 _) (by simp [Fin.sum_univ_four]) fun k _ => hm k
    convert this using 1
    ext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    have e : x (σ j) = n (σ j) + f (σ j) := by simp only [hf]; ring
    rw [e, Fin.sum_univ_four]
    simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
    fin_cases j <;> simp <;> ring

/-- The space of `boxCx n` is the cube. -/
theorem boxCx_space {n : ℕ} (hn : 0 < n) : (boxCx n).space = {x : Sp 3 | ∀ i, |x i| ≤ n} := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx => mem_boxCx_space hn hx
  obtain ⟨s, ⟨-, h2, -⟩, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  have hc : Convex ℝ {x : Sp 3 | ∀ i, |x i| ≤ n} := by
    rw [show {x : Sp 3 | ∀ i, |x i| ≤ n} = Icc (fun _ => -(n : ℝ)) fun _ => (n : ℝ) from by
      ext x; simp only [mem_ofPred_eq, abs_le, mem_Icc, Pi.le_def, forall_and]]
    exact convex_Icc _ _
  refine convexHull_min (fun v hv => ?_) hc hx
  obtain ⟨z, hz, hb⟩ := h2 v hv
  intro i
  rw [hz i]
  exact_mod_cast hb i

end DetCofPos.Alexander
