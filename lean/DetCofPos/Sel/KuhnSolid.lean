import DetCofPos.Sel.KuhnCount
import DetCofPos.Sel.EulerRank

/-!
# The count for a set without cohomology in degree one

`A` is a nonempty finite set of points of `ℤ³` such that every cocycle modulo two on `A` is a
coboundary. We prove `a₀ - a₁ + a₂ - a₃ ≥ 1`, where `a₀` is the number of points of `A` and `a₁`,
`a₂`, `a₃` are the numbers of cliques of two, three and four points of `A`: `solid_level`.

This is a part of step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

/-- The incidence matrix of two families of finite sets. -/
def inc (W W' : Finset (Finset Lat)) : Matrix W W' (ZMod 2) :=
  Matrix.of fun t s => if s.1 ⊆ t.1 then 1 else 0

/-- The extension of a function by zero. -/
def ext0 {W : Finset (Finset Lat)} (c : W → ZMod 2) (s : Finset Lat) : ZMod 2 :=
  if h : s ∈ W then c ⟨s, h⟩ else 0

theorem ext0_mem {W : Finset (Finset Lat)} (c : W → ZMod 2) (s : W) : ext0 c s.1 = c s := by
  rw [ext0, dif_pos s.2]

theorem ext0_not {W : Finset (Finset Lat)} (c : W → ZMod 2) {s : Finset Lat} (h : s ∉ W) :
    ext0 c s = 0 := dif_neg h

theorem sum_ext0 {W : Finset (Finset Lat)} (c : W → ZMod 2) (p : Finset Lat → Prop)
    [DecidablePred p] : ∑ s : W, (if p s.1 then c s else 0) = ∑ s ∈ W.filter p, ext0 c s := by
  rw [Finset.sum_filter, ← Finset.sum_coe_sort W]
  exact Finset.sum_congr rfl fun s _ => by rw [ext0_mem]

/-- A subset with one element less is obtained by erasing an element. -/
theorem exists_erase {s t : Finset Lat} (h : s ⊆ t) (hc : t.card = s.card + 1) :
    ∃ w ∈ t, s = t.erase w := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (show (t \ s).card = 1 by
    rw [Finset.card_sdiff_of_subset h]; omega)
  have hwt : w ∈ t \ s := hw ▸ Finset.mem_singleton_self w
  refine ⟨w, (Finset.mem_sdiff.1 hwt).1, ?_⟩
  rw [Finset.erase_eq, ← hw, Finset.sdiff_sdiff_eq_self h]

theorem erase_injOn (t : Finset Lat) : InjOn (fun w => t.erase w) (t : Set Lat) :=
  fun a ha b _ h => by
    by_contra hab
    have h1 : a ∈ t.erase b := Finset.mem_erase.2 ⟨hab, ha⟩
    have h2 : t.erase a = t.erase b := h
    rw [← h2] at h1
    exact Finset.notMem_erase a t h1

/-- **The sum over the faces of codimension one.** -/
theorem sum_facets {W : Finset (Finset Lat)} {t : Finset Lat} (hW : ∀ s ∈ W, t.card = s.card + 1)
    (f : Finset Lat → ZMod 2) (hf : ∀ s, s ∉ W → f s = 0) :
    ∑ s ∈ W.filter (· ⊆ t), f s = ∑ w ∈ t, f (t.erase w) := by
  rw [← Finset.sum_image (f := f) (s := t) (g := fun w => t.erase w) (erase_injOn t)]
  refine Finset.sum_subset (fun s hs => ?_) fun s hs hs' => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    obtain ⟨w, hw, rfl⟩ := exists_erase h2 (hW s h1)
    exact Finset.mem_image_of_mem _ hw
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs
    exact hf _ fun h => hs' (Finset.mem_filter.2 ⟨h, Finset.erase_subset _ _⟩)

theorem inc_mulVec {W W' : Finset (Finset Lat)} (c : W' → ZMod 2) (t : W)
    (hW : ∀ s ∈ W', t.1.card = s.card + 1) :
    (inc W W').mulVec c t = ∑ w ∈ t.1, ext0 c (t.1.erase w) := by
  rw [← sum_facets hW (ext0 c) fun s hs => ext0_not c hs, ← sum_ext0]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [inc, Matrix.of_apply, ite_mul, one_mul, zero_mul]

/-- **The square of the boundary is zero.** -/
theorem inc_mul {W W' W'' : Finset (Finset Lat)}
    (h1 : ∀ q ∈ W, ∀ t ∈ W', q.card = t.card + 1)
    (h3 : ∀ q ∈ W, ∀ e ∈ W'', ∀ t, e ⊆ t → t ⊆ q → t.card = e.card + 1 → t ∈ W')
    (h4 : ∀ q ∈ W, ∀ e ∈ W'', q.card = e.card + 2) :
    inc W W' * inc W' W'' = 0 := by
  ext q e
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have e1 : ∀ t : W', inc W W' q t * inc W' W'' t e =
      if t.1 ⊆ q.1 then (if e.1 ⊆ t.1 then 1 else 0) else 0 := fun t => by
    simp only [inc, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl fun t _ => e1 t, sum_ext0 (fun t : W' => if e.1 ⊆ t.1 then 1 else 0)
    (· ⊆ q.1), sum_facets (h1 q.1 q.2) _ fun s hs => ext0_not _ hs]
  by_cases hq : e.1 ⊆ q.1
  · have e2 : ∀ w ∈ q.1, ext0 (fun t : W' => if e.1 ⊆ t.1 then (1 : ZMod 2) else 0) (q.1.erase w) =
        if w ∈ q.1 \ e.1 then 1 else 0 := fun w hw => by
      have c1 := Finset.card_erase_of_mem hw
      have c2 := h4 q.1 q.2 e.1 e.2
      by_cases hwe : w ∈ e.1
      · rw [if_neg fun h => (Finset.mem_sdiff.1 h).2 hwe, ext0]
        split_ifs with h h'
        · exact absurd (h' hwe) (Finset.notMem_erase w _)
        · rfl
        · rfl
      · have hsub : e.1 ⊆ q.1.erase w := fun x hx =>
          Finset.mem_erase.2 ⟨fun h => hwe (h ▸ hx), hq hx⟩
        rw [if_pos (Finset.mem_sdiff.2 ⟨hw, hwe⟩), ext0,
          dif_pos (h3 q.1 q.2 e.1 e.2 _ hsub (Finset.erase_subset _ _) (by omega)), if_pos hsub]
    rw [Finset.sum_congr rfl e2, ← Finset.sum_filter, Finset.sum_const,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 Finset.sdiff_subset,
      Finset.card_sdiff_of_subset hq, h4 q.1 q.2 e.1 e.2, Nat.add_sub_cancel_left, nsmul_eq_mul,
      mul_one]
    rfl
  · refine Finset.sum_eq_zero fun w _ => ?_
    rw [ext0]
    split_ifs with h h'
    · exact absurd (h'.trans (Finset.erase_subset _ _)) hq
    · rfl
    · rfl

theorem inc_transpose (W W' : Finset (Finset Lat)) (y : W → ZMod 2) (t : W') :
    (inc W W').transpose.mulVec y t = ∑ q ∈ W.filter (t.1 ⊆ ·), ext0 y q := by
  rw [← sum_ext0]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [inc, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]

theorem erase_triple {x y z : Lat} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (f : Finset Lat → ZMod 2) :
    ∑ w ∈ ({x, y, z} : Finset Lat), f (({x, y, z} : Finset Lat).erase w) =
      f {y, z} + (f {x, z} + f {x, y}) := by
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton]
  congr 2
  · ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl) <;> simp [hxy.symm, hxz.symm]
  · congr 1
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl) <;> simp [hxy, hyz.symm]
  · congr 1
    ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl) <;> simp [hxz, hyz]

theorem clq_triple {x y z : Lat} (h1 : Adj x y) (h2 : Adj y z) (h3 : Adj x z) :
    Clq {x, y, z} := by
  intro a ha b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact Adj.refl' _ | assumption | (apply Adj.symm; assumption)

/-- A function on the pairs whose sum on the triangles vanishes is a cocycle. -/
theorem isCoc_of_triangles {N : Set Lat} {f : Finset Lat → ZMod 2} (h0 : ∀ x, f {x} = 0)
    (h : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x ≠ y → x ≠ z → y ≠ z → Clq {x, y, z} →
      f {y, z} + (f {x, z} + f {x, y}) = 0) : IsCoc N fun x y => f {x, y} := by
  intro x hx y hy z hz a1 a2 a3
  have t := zmod_two_add_self
  by_cases hxy : x = y
  · subst hxy; simp [h0]
  by_cases hyz : y = z
  · subst hyz; simp [h0]
  by_cases hxz : x = z
  · subst hxz
    simp only [Finset.pair_eq_singleton, h0]
    rw [Finset.pair_comm y x, t]
  have := h x hx y hy z hz hxy hxz hyz (clq_triple a1 a2 a3)
  beta_reduce
  revert this
  generalize f {y, z} = a, f {x, z} = b, f {x, y} = c
  revert a b c; decide

/-- The sum of the coordinates. -/
def ht3 (x : Lat) : ℤ := x 0 + x 1 + x 2

theorem next_spec : ∀ (j : Fin 6), ∀ i ∈ (ty₄ j).erase 0,
    Adj (cor (qT₁ j) + cor 7) (cor i) ∧ cor (qT₁ j) + cor 7 ≠ cor i := by decide +kernel

theorem ht3_next (x : Lat) (j : Fin 6) : ht3 x < ht3 (x + (cor (qT₁ j) + cor 7)) := by
  have : ∀ j, 0 < ht3 (cor (qT₁ j) + cor 7) := by decide
  have h := this j
  simp only [ht3, Pi.add_apply] at h ⊢
  omega

/-- A tetrahedron with first vertex `m`: the face without `m` is in exactly one other tetrahedron,
and the new vertex is higher. -/
theorem exists_next {q : Finset Lat} (hq : Clq q) (hc : q.card = 4) : ∃ m ∈ q, ∃ a, a ∉ q ∧
    ht3 m < ht3 a ∧ ∀ q', Clq q' → q'.card = 4 → q.erase m ⊆ q' → q' = q ∨
      q' = insert a (q.erase m) := by
  obtain ⟨x, j, rfl⟩ := clq_four hq hc
  have h0 := (ty₄_spec.1 j).1
  have hx : x ∈ corS x (ty₄ j) := by
    have := (mem_corS (x := x)).2 h0
    rwa [cor_zero, add_zero] at this
  set a := x + (cor (qT₁ j) + cor 7) with ha
  have hax : ht3 x < ht3 a := ht3_next x j
  have hae : ∀ v ∈ (corS x (ty₄ j)).erase x, Adj a v ∧ a ≠ v := fun v hv => by
    obtain ⟨hvx, hv⟩ := Finset.mem_erase.1 hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    have hi0 : i ≠ 0 := fun h => hvx (by rw [h, cor_zero, add_zero])
    obtain ⟨h1, h2⟩ := next_spec j i (Finset.mem_erase.2 ⟨hi0, hi⟩)
    exact ⟨(adj_translate x _ _).2 h1, fun h => h2 (add_left_cancel h)⟩
  have hax' : a ≠ x := fun h => by rw [h] at hax; exact lt_irrefl _ hax
  refine ⟨x, hx, a, fun h => (hae a (Finset.mem_erase.2 ⟨hax', h⟩)).2 rfl, hax,
    fun q' hq' hc' hsub => ?_⟩
  have c3 : ((corS x (ty₄ j)).erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hc]
  obtain ⟨w, hw, he⟩ := exists_erase hsub (by rw [c3, hc'])
  obtain ⟨u, v, z, huv, huz, hvz, ht⟩ := Finset.card_eq_three.1 c3
  have mem : ∀ y ∈ ({u, v, z} : Finset Lat), y ∈ (corS x (ty₄ j)).erase x := fun y hy => ht ▸ hy
  have cq := hq.mono (Finset.erase_subset x _)
  have mu := mem u (by simp)
  have mv := mem v (by simp)
  have mz := mem z (by simp)
  obtain ⟨b, b', -, hb⟩ := exists_two huv huz hvz (cq u mu v mv) (cq u mu z mz) (cq v mv z mz)
  have com : ∀ y, y ∉ (corS x (ty₄ j)).erase x → (∀ v ∈ (corS x (ty₄ j)).erase x, Adj y v) →
      y = b ∨ y = b' := fun y hy h => (hb y).1 ⟨fun h => hy (h ▸ mu), fun h => hy (h ▸ mv),
        fun h => hy (h ▸ mz), h u mu, h v mv, h z mz⟩
  have h1 := com x (Finset.notMem_erase _ _) fun v hv => hq x hx v (Finset.mem_of_mem_erase hv)
  have h2 := com a (fun h => (hae a h).2 rfl) fun v hv => (hae v hv).1
  have h3 := com w (he ▸ Finset.notMem_erase _ _) fun v hv => hq' w hw v (hsub hv)
  have e1 : q' = insert w ((corS x (ty₄ j)).erase x) := by rw [he, Finset.insert_erase hw]
  have h4 : w = x ∨ w = a := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first
      | exact absurd (h2.trans h1.symm) hax'
      | exact Or.inl (h3.trans h1.symm)
      | exact Or.inr (h3.trans h2.symm)
  rcases h4 with rfl | rfl
  · left; rw [e1, Finset.insert_erase hx]
  · right; exact e1

/-- **The count for the solid.** -/
theorem solid_level {A : Finset Lat} (hne : A.Nonempty)
    (hA : ∀ c, IsCoc (A : Set Lat) c → IsCob (A : Set Lat) c) :
    (clS A 2).card + (clS A 4).card + 1 ≤ A.card + (clS A 3).card := by
  classical
  have : Nonempty A := hne.to_subtype
  have k2 : ∀ s ∈ clS A 2, s.card = 2 := fun s hs => (mem_clS.1 hs).1
  have k3 : ∀ s ∈ clS A 3, s.card = 3 := fun s hs => (mem_clS.1 hs).1
  have k4 : ∀ s ∈ clS A 4, s.card = 4 := fun s hs => (mem_clS.1 hs).1
  have key := solid_count (V := A) (E := clS A 2) (T := clS A 3) (Q := clS A 4)
    (Matrix.of fun e v => if v.1 ∈ e.1 then 1 else 0) (inc _ _) (inc _ _) ?_ ?_ ?_ ?_
  · simpa only [Fintype.card_coe] using key
  · -- the boundary of the constant
    funext e
    obtain ⟨h1, -, h3⟩ := mem_clS.1 e.2
    have : ∑ v : A, (if v.1 ∈ e.1 then (1 : ZMod 2) else 0) = e.1.card := by
      rw [Finset.sum_coe_sort A fun v => if v ∈ e.1 then (1 : ZMod 2) else 0, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 h3, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one, Pi.zero_apply]
    rw [this, h1]; rfl
  · -- every cocycle is a coboundary
    intro c hc
    have hcoc : IsCoc (A : Set Lat) fun x y => ext0 c {x, y} := by
      refine isCoc_of_triangles (fun x => ext0_not c fun h => by
        have := k2 _ h; simp at this) fun x hx y hy z hz hxy hxz hyz hcl => ?_
      have ht : ({x, y, z} : Finset Lat) ∈ clS A 3 := mem_clS.2
        ⟨Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩, hcl, by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          exacts [hx, hy, hz]⟩
      have h1 := congrFun hc ⟨_, ht⟩
      rw [inc_mulVec c _ fun s hs => by rw [k3 _ ht, k2 s hs]] at h1
      rw [← erase_triple hxy hxz hyz]
      exact h1
    obtain ⟨s, hs⟩ := hA _ hcoc
    refine ⟨fun v => s v.1, funext fun e => ?_⟩
    obtain ⟨h1, h2, h3⟩ := mem_clS.1 e.2
    obtain ⟨x, y, hxy, hexy⟩ := Finset.card_eq_two.1 h1
    have hx : x ∈ e.1 := by rw [hexy]; simp
    have hy : y ∈ e.1 := by rw [hexy]; simp
    have h4 := hs x (h3 hx) y (h3 hy) (h2 x hx y hy)
    beta_reduce at h4
    rw [← hexy, ext0_mem] at h4
    rw [← h4]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_coe_sort A fun v => if v ∈ e.1 then s v else 0, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 h3, hexy, Finset.sum_pair hxy]
  · -- the square of the boundary
    refine inc_mul (fun q hq t ht => by rw [k4 q hq, k3 t ht])
      (fun q hq e he t _ h2 h3 => ?_)
      fun q hq t ht => by rw [k4 q hq, k2 t ht]
    obtain ⟨-, a2, a3⟩ := mem_clS.1 hq
    exact mem_clS.2 ⟨by rw [h3, k2 e he], a2.mono h2, h2.trans a3⟩
  · -- no cycle in degree three
    intro y hy
    by_contra hcon
    have hne' : ((clS A 4).filter fun q => ext0 y q ≠ 0).Nonempty := by
      obtain ⟨q, hq⟩ := Function.ne_iff.1 hcon
      exact ⟨q.1, Finset.mem_filter.2 ⟨q.2, by rw [ext0_mem]; exact hq⟩⟩
    obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image _ (fun q => ∑ v ∈ q, ht3 v) hne'
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    obtain ⟨a1, a2, a3⟩ := mem_clS.1 hq1
    obtain ⟨m, hm, a, ha, hma, hnext⟩ := exists_next a2 a1
    have ht : q.erase m ∈ clS A 3 := mem_clS.2 ⟨by rw [Finset.card_erase_of_mem hm, a1],
      a2.mono (Finset.erase_subset _ _), (Finset.erase_subset _ _).trans a3⟩
    have h1 := congrFun hy ⟨_, ht⟩
    rw [inc_transpose, Pi.zero_apply] at h1
    have ha' : a ∉ q.erase m := fun h => ha (Finset.mem_of_mem_erase h)
    have hne2 : q ≠ insert a (q.erase m) := fun h => ha (h ▸ Finset.mem_insert_self _ _)
    have h2 : ∑ q' ∈ (clS A 4).filter (q.erase m ⊆ ·), ext0 y q' =
        ∑ q' ∈ ({q, insert a (q.erase m)} : Finset (Finset Lat)), ext0 y q' := by
      refine Finset.sum_subset (fun q' h => ?_) fun q' h h' => ?_
      · obtain ⟨b1, b2⟩ := Finset.mem_filter.1 h
        obtain ⟨b3, b4, -⟩ := mem_clS.1 b1
        simpa using hnext q' b4 b3 b2
      · refine ext0_not y fun h3 => h' (Finset.mem_filter.2 ⟨h3, ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact Finset.erase_subset _ _
        · exact Finset.subset_insert _ _
    rw [h2, Finset.sum_pair hne2] at h1
    have h3 : ext0 y (insert a (q.erase m)) ≠ 0 := fun h =>
      hq2 (by rw [h, add_zero] at h1; exact h1)
    have h4 : insert a (q.erase m) ∈ clS A 4 := by
      by_contra h; exact h3 (ext0_not y h)
    have h5 := hmax _ (Finset.mem_filter.2 ⟨h4, h3⟩)
    rw [Finset.sum_insert ha', ← Finset.add_sum_erase q ht3 hm] at h5
    linarith

end DetCofPos
