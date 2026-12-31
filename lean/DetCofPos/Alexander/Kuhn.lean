import DetCofPos.Alexander.Cyl

/-!
# A triangulation of a cube

The Kuhn triangulation of the cube `[-1, 3]³`, in cubes of side one. It is used to test the
hypotheses of Proposition 2.6 and Lemma 2.8 of [Alex].

* `Adj u v`: each coordinate of `v` is that of `u`, or lies above it by at most one.
* `kuhn`: the simplices are the sets of integer points of the cube, two by two comparable for `Adj`.
* `vertex_eq`: the vertices of the carrier of `x` are the points `⌈x - θ⌉`, `0 ≤ θ < 1`.
* `mem_kuhn_space`: the interior of the cube is covered.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- `v` is above `u`, by at most one in each coordinate. -/
def Adj (u v : Sp 3) : Prop := ∀ i, u i ≤ v i ∧ v i ≤ u i + 1

/-- Two points of `s` are comparable. -/
def IsChn (s : Finset (Sp 3)) : Prop := ∀ u ∈ s, ∀ v ∈ s, Adj u v ∨ Adj v u

/-- The integer points of the cube. -/
def IsLat (v : Sp 3) : Prop := ∃ z : Fin 3 → ℤ, (∀ i, v i = z i) ∧ ∀ i, -1 ≤ z i ∧ z i ≤ 3

/-- The points with integer coordinates. -/
def IsInt (v : Sp 3) : Prop := ∃ z : Fin 3 → ℤ, ∀ i, v i = z i

theorem IsLat.isInt {v : Sp 3} (h : IsLat v) : IsInt v := h.imp fun _ h => h.1

/-- The sum of the coordinates. -/
def ht (v : Sp 3) : ℝ := v 0 + v 1 + v 2

theorem Adj.eq {u v : Sp 3} (h : Adj u v) (h' : ht v ≤ ht u) : u = v := by
  have h0 := (h 0).1; have h1 := (h 1).1; have h2 := (h 2).1
  unfold ht at h'
  have e0 : u 0 = v 0 := by linarith
  have e1 : u 1 = v 1 := by linarith
  have e2 : u 2 = v 2 := by linarith
  ext i; fin_cases i
  exacts [e0, e1, e2]

theorem Adj.refl (u : Sp 3) : Adj u u := fun i => ⟨le_rfl, by linarith⟩

/-- A chain is affinely independent. -/
theorem chain_zero (s : Finset (Sp 3)) : IsChn s → (∀ v ∈ s, IsInt v) → ∀ c : Sp 3 → ℝ,
    ∑ v ∈ s, c v = 0 → ∑ v ∈ s, c v • v = 0 → ∀ v ∈ s, c v = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs hl c h0 h1 v hv
    obtain ⟨m, hm, hmax⟩ := s.exists_max_image ht ⟨v, hv⟩
    have key : c m = 0 := by
      rcases (s.erase m).eq_empty_or_nonempty with he | he
      · rwa [← Finset.add_sum_erase s c hm, he, Finset.sum_empty, add_zero] at h0
      obtain ⟨m', hm', hmax'⟩ := (s.erase m).exists_max_image ht he
      obtain ⟨hne, hms⟩ := Finset.mem_erase.1 hm'
      have a1 : Adj m' m := (hs m' hms m hm).resolve_right fun h => hne (h.eq (hmax m' hms)).symm
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      obtain ⟨z, hz⟩ := hl m hm
      obtain ⟨z', hz'⟩ := hl m' hms
      have a2 : m i = m' i + 1 := by
        have b1 := lt_of_le_of_ne (a1 i).1 hi
        have b2 := (a1 i).2
        rw [hz, hz'] at b1 b2 ⊢
        have b1 : z' i + 1 ≤ z i := by exact_mod_cast b1
        have b2 : z i ≤ z' i + 1 := by exact_mod_cast b2
        exact_mod_cast le_antisymm b2 b1
      have a3 : ∀ u ∈ s.erase m, u i = m i - 1 := by
        intro u hu
        obtain ⟨hum, hus⟩ := Finset.mem_erase.1 hu
        have b1 : Adj u m := (hs u hus m hm).resolve_right fun h => hum (h.eq (hmax u hus)).symm
        have b2 : u i ≤ m' i := by
          rcases hs u hus m' hms with h | h
          · exact (h i).1
          · rw [h.eq (hmax' u hu)]
        linarith [(b1 i).2]
      have h2 : ∑ u ∈ s, c u * u i = 0 := by
        have := congrFun h1 i
        rwa [Finset.sum_apply] at this
      rw [← Finset.add_sum_erase s _ hm, Finset.sum_congr rfl fun u hu => by rw [a3 u hu],
        ← Finset.sum_mul] at h2
      rw [← Finset.add_sum_erase s c hm] at h0
      linear_combination h2 - (m i - 1) * h0
    by_cases hvm : v = m
    · rw [hvm, key]
    refine ih (s.erase m) (Finset.erase_ssubset hm)
      (fun u hu w hw => hs u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw))
      (fun u hu => hl u (Finset.mem_of_mem_erase hu)) c ?_ ?_ v (Finset.mem_erase.2 ⟨hvm, hv⟩)
    · rwa [← Finset.add_sum_erase s c hm, key, zero_add] at h0
    · rwa [← Finset.add_sum_erase s _ hm, key, zero_smul, zero_add] at h1

open Classical in
/-- The weight of the points of `s` above `v`. -/
noncomputable def up (s : Finset (Sp 3)) (w : Sp 3 → ℝ) (v : Sp 3) : ℝ :=
  ∑ u ∈ s, if Adj v u then w u else 0

/-- `v` is the integer point `⌈x - θ⌉`. -/
def IsCeil (x : Sp 3) (θ : ℝ) (v : Sp 3) : Prop := ∀ i, v i - 1 < x i - θ ∧ x i - θ ≤ v i

theorem IsCeil.eq {x v v' : Sp 3} {θ : ℝ} (h : IsCeil x θ v) (h' : IsCeil x θ v') (hv : IsInt v)
    (hv' : IsInt v') : v = v' := by
  obtain ⟨z, hz⟩ := hv
  obtain ⟨z', hz'⟩ := hv'
  ext i
  have h1 := h i
  have h2 := h' i
  rw [hz] at h1 ⊢
  rw [hz'] at h2 ⊢
  have a1 : (z i : ℝ) < z' i + 1 := by linarith
  have a2 : (z' i : ℝ) < z i + 1 := by linarith
  have a1 : z i < z' i + 1 := by exact_mod_cast a1
  have a2 : z' i < z i + 1 := by exact_mod_cast a2
  exact_mod_cast (by omega : z i = z' i)

theorem isCeil_of {s : Finset (Sp 3)} (hs : IsChn s) {w : Sp 3 → ℝ} {x v : Sp 3}
    (hw : IsWeight s w x) (hv : v ∈ s) {θ : ℝ} (h1 : up s w v - w v ≤ θ) (h2 : θ < up s w v) :
    IsCeil x θ v := by
  classical
  intro i
  have e : x i - v i = ∑ u ∈ s, w u * (u i - v i) := by
    have h3 : ∑ u ∈ s, w u * u i = x i := by
      have := congrFun hw.bary i
      rwa [Finset.sum_apply] at this
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, h3, ← Finset.sum_mul, hw.sum, one_mul]
  have a1 : ∑ u ∈ s, w u * (u i - v i) ≤ up s w v - w v := by
    have : w v = ∑ u ∈ s, if u = v then w u else 0 := by rw [Finset.sum_ite_eq' s v w, if_pos hv]
    rw [up, this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have h0 := hw.nonneg u
    by_cases huv : u = v
    · subst huv; rw [if_pos (Adj.refl u), if_pos rfl]; simp
    rw [if_neg huv, sub_zero]
    by_cases h : Adj v u
    · rw [if_pos h]; nlinarith [(h i).2]
    · rw [if_neg h]
      exact mul_nonpos_of_nonneg_of_nonpos h0
        (sub_nonpos.2 (((hs v hv u hu).resolve_left h) i).1)
  have a2 : up s w v - 1 ≤ ∑ u ∈ s, w u * (u i - v i) := by
    rw [up, ← hw.sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have h0 := hw.nonneg u
    by_cases h : Adj v u
    · rw [if_pos h, sub_self]; exact mul_nonneg h0 (sub_nonneg.2 (h i).1)
    · rw [if_neg h]
      nlinarith [(((hs v hv u hu).resolve_left h) i).2]
  constructor <;> linarith

/-- Each point `⌈x - θ⌉` is a vertex. -/
theorem exists_ceil {s : Finset (Sp 3)} (hs : IsChn s) {w : Sp 3 → ℝ} {x : Sp 3}
    (hw : IsWeight s w x) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : ∃ v ∈ s, IsCeil x θ v := by
  classical
  have hsn : s.Nonempty := by
    by_contra h
    have := hw.sum
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hA : (s.filter fun v => θ < up s w v).Nonempty := by
    obtain ⟨m, hm, hmin⟩ := s.exists_min_image ht hsn
    refine ⟨m, Finset.mem_filter.2 ⟨hm, ?_⟩⟩
    have : up s w m = 1 := by
      rw [up, ← hw.sum]
      refine Finset.sum_congr rfl fun u hu => if_pos ?_
      rcases hs m hm u hu with h | h
      · exact h
      · rw [h.eq (hmin u hu)]; exact Adj.refl m
    rwa [this]
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ ht hA
  obtain ⟨hvs, hvθ⟩ := Finset.mem_filter.1 hv
  refine ⟨v, hvs, isCeil_of hs hw hvs ?_ hvθ⟩
  by_contra hcon
  push Not at hcon
  have e : up s w v - w v = ∑ u ∈ s.filter fun u => Adj v u ∧ u ≠ v, w u := by
    have : w v = ∑ u ∈ s, if u = v then w u else 0 := by rw [Finset.sum_ite_eq' s v w, if_pos hvs]
    rw [Finset.sum_filter, up, this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases huv : u = v
    · subst huv; simp [Adj.refl u]
    · simp [huv]
  have hne : (s.filter fun u => Adj v u ∧ u ≠ v).Nonempty := by
    by_contra h
    rw [e, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hcon
    linarith
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image _ ht hne
  obtain ⟨hps, hvp, hpv⟩ := Finset.mem_filter.1 hp
  have h3 : up s w v - w v ≤ up s w p := by
    rw [e, up, Finset.sum_filter]
    refine Finset.sum_le_sum fun u hu => ?_
    by_cases h : Adj v u ∧ u ≠ v
    · rw [if_pos h, if_pos]
      rcases hs p hps u hu with h' | h'
      · exact h'
      · rw [h'.eq (hpmin u (Finset.mem_filter.2 ⟨hu, h⟩))]; exact Adj.refl p
    · rw [if_neg h]; split_ifs; exacts [hw.nonneg u, le_rfl]
  have h4 := hmax p (Finset.mem_filter.2 ⟨hps, hcon.trans_le h3⟩)
  exact hpv (hvp.eq h4).symm

/-- A vertex of positive weight is a point `⌈x - θ⌉`. -/
theorem vertex_eq {s : Finset (Sp 3)} (hs : IsChn s) {w : Sp 3 → ℝ} {x v : Sp 3}
    (hw : IsWeight s w x) (hv : v ∈ s) (hpos : 0 < w v) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ IsCeil x θ v := by
  classical
  have h1 : w v ≤ up s w v := by
    have := Finset.single_le_sum (f := fun u => if Adj v u then w u else 0) (fun u _ => by
      split_ifs; exacts [hw.nonneg u, le_rfl]) hv
    rwa [if_pos (Adj.refl v)] at this
  have h2 : up s w v ≤ 1 := by
    rw [up, ← hw.sum]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs; exacts [le_rfl, hw.nonneg u]
  exact ⟨up s w v - w v, by linarith, by linarith, isCeil_of hs hw hv le_rfl (by linarith)⟩

/-- **The Kuhn triangulation of the cube `[-1, 3]³`.** -/
def kuhn : SimplicialComplex ℝ (Sp 3) where
  faces := {s | s.Nonempty ∧ (∀ v ∈ s, IsLat v) ∧ IsChn s}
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

theorem kuhn_finite : kuhn.faces.Finite := by
  have h1 : {v : Sp 3 | IsLat v}.Finite := by
    refine ((Set.finite_Icc (fun _ => -1 : Fin 3 → ℤ) (fun _ => 3)).image
      fun z i => (z i : ℝ)).subset ?_
    rintro v ⟨z, hz, hb⟩
    exact ⟨z, ⟨fun i => (hb i).1, fun i => (hb i).2⟩, funext fun i => (hz i).symm⟩
  refine (h1.toFinset.powerset.finite_toSet).subset fun s hs => ?_
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => h1.mem_toFinset.2 (hs.2.1 v hv))

/-- The interior of the cube is covered. -/
theorem mem_kuhn_space {x : Sp 3} (hx : ∀ i, -1 < x i ∧ x i ≤ 3) : x ∈ kuhn.space := by
  classical
  set n : Fin 3 → ℤ := fun i => ⌈x i⌉ - 1 with hn
  set f : Fin 3 → ℝ := fun i => x i - n i with hf
  have hn' : ∀ i, (n i : ℝ) = ⌈x i⌉ - 1 := fun i => by simp only [hn]; push_cast; rfl
  have f0 : ∀ i, 0 ≤ f i := fun i => by
    have := Int.ceil_lt_add_one (x i)
    simp only [hf]; rw [hn']; linarith
  have f1 : ∀ i, f i ≤ 1 := fun i => by
    have := Int.le_ceil (x i)
    simp only [hf]; rw [hn']; linarith
  have nb : ∀ i, -1 ≤ n i ∧ n i ≤ 2 := fun i => by
    have a1 : (-1 : ℤ) < ⌈x i⌉ := Int.lt_ceil.2 (by exact_mod_cast (hx i).1)
    have a2 : ⌈x i⌉ ≤ (3 : ℤ) := Int.ceil_le.2 (by exact_mod_cast (hx i).2)
    simp only [hn]; omega
  -- the coordinates in decreasing order
  obtain ⟨σ, h01, h12⟩ : ∃ σ : Equiv.Perm (Fin 3), f (σ 1) ≤ f (σ 0) ∧ f (σ 2) ≤ f (σ 1) := by
    have h := Tuple.monotone_sort (fun i => -f i)
    refine ⟨Tuple.sort fun i => -f i, ?_, ?_⟩
    · have := h (show (0 : Fin 3) ≤ 1 by decide); simp only [Function.comp] at this; linarith
    · have := h (show (1 : Fin 3) ≤ 2 by decide); simp only [Function.comp] at this; linarith
  set v : Fin 4 → Sp 3 := fun k i => n i + if (σ.symm i : ℕ) < k then 1 else 0 with hv
  have hmono : ∀ k l : Fin 4, k ≤ l → Adj (v k) (v l) := by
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

end DetCofPos.Alexander
