import DetCofPos.Sel.KuhnLink

/-!
# Counting the cliques of the lattice

The cliques of two, three and four points of `ℤ³` are parametrized by the first vertex and by the
types `Fin 7`, `Fin 12` and `Fin 6` of `DetCofPos/Sel/EulerLevel.lean`. We deduce the relation between
the numbers of cliques in a finite set `A` and the numbers of mixed cliques: `card_level`.

This is a part of step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

/-- The clique with first vertex `x` and other vertices at the corners `c`. -/
def corS (x : Lat) (c : Finset (Fin 8)) : Finset Lat := c.image fun i => x + cor i

theorem cor_inj : ∀ i j : Fin 8, cor i = cor j → i = j := by decide

theorem mem_corS {x : Lat} {c : Finset (Fin 8)} {i : Fin 8} : x + cor i ∈ corS x c ↔ i ∈ c := by
  simp only [corS, Finset.mem_image, add_right_inj]
  exact ⟨fun ⟨j, hj, h⟩ => cor_inj _ _ h ▸ hj, fun h => ⟨i, h, rfl⟩⟩

theorem card_corS (x : Lat) (c : Finset (Fin 8)) : (corS x c).card = c.card :=
  Finset.card_image_of_injective _ fun i j h => cor_inj i j (add_left_cancel h)

theorem Step.antisymm {x y : Lat} (h : Step x y) (h' : Step y x) : x = y := funext fun k => by
  rcases h k with a | a <;> rcases h' k with b | b <;> omega

theorem step_cor (x : Lat) (i : Fin 8) : Step x (x + cor i) := step_iff_cor.2 ⟨i, rfl⟩

theorem corS_inj {x y : Lat} {c d : Finset (Fin 8)} (hc : 0 ∈ c) (hd : 0 ∈ d)
    (h : corS x c = corS y d) : x = y ∧ c = d := by
  have e0 : ∀ z : Lat, z + cor 0 = z := fun z => by rw [cor_zero, add_zero]
  have h1 : x ∈ corS y d := by
    have := (mem_corS (x := x)).2 hc
    rwa [e0, h] at this
  have h2 : y ∈ corS x c := by
    have := (mem_corS (x := y)).2 hd
    rwa [e0, ← h] at this
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h2
  have e : x = y := Step.antisymm (hj ▸ step_cor x j) (hi ▸ step_cor y i)
  subst e
  exact ⟨rfl, by ext i; rw [← mem_corS (x := x), h, mem_corS]⟩

/-- The first vertex of a clique. -/
theorem Clq.exists_first {s : Finset Lat} (hs : Clq s) (hne : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, Step x y := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image (fun x => x 0 + x 1 + x 2) hne
  refine ⟨x, hx, fun y hy => (hs x hx y hy).elim id fun h => ?_⟩
  have h1 := hmin y hy
  have a0 := h 0
  have a1 := h 1
  have a2 := h 2
  have e : x = y := funext fun k => by
    fin_cases k
    · change x 0 = y 0; omega
    · change x 1 = y 1; omega
    · change x 2 = y 2; omega
  exact e ▸ Step.refl x

theorem Clq.exists_corS {s : Finset Lat} (hs : Clq s) (hne : s.Nonempty) :
    ∃ x c, 0 ∈ c ∧ s = corS x c ∧ ∀ i ∈ c, ∀ j ∈ c, Adj (cor i) (cor j) := by
  classical
  obtain ⟨x, hx, h⟩ := hs.exists_first hne
  have e : s = corS x (Finset.univ.filter fun i => x + cor i ∈ s) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, rfl⟩ := step_iff_cor.1 (h y hy)
      exact mem_corS.2 (by simpa using hy)
    · intro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      simpa using hi
  refine ⟨x, _, by simpa [cor_zero] using hx, e, fun i hi j hj => ?_⟩
  rw [← adj_translate x]
  exact hs _ (by simpa using hi) _ (by simpa using hj)

theorem adj_cor_clq (x : Lat) (c : Finset (Fin 8)) (h : ∀ i ∈ c, ∀ j ∈ c, Adj (cor i) (cor j)) :
    Clq (corS x c) := by
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
  exact (adj_translate x _ _).2 (h i hi j hj)

/-- The types of the cliques with two points. -/
def ty₂ (j : Fin 7) : Finset (Fin 8) := {0, eT j}

/-- The types of the cliques with three points. -/
def ty₃ (j : Fin 12) : Finset (Fin 8) := {0, tT₁ j, tT₂ j}

/-- The types of the cliques with four points. -/
def ty₄ (j : Fin 6) : Finset (Fin 8) := {0, qT₁ j, qT₂ j, 7}

theorem ty₂_spec : (∀ j, 0 ∈ ty₂ j ∧ (ty₂ j).card = 2 ∧ ∀ i ∈ ty₂ j, ∀ k ∈ ty₂ j,
    Adj (cor i) (cor k)) ∧ (∀ j k, ty₂ j = ty₂ k → j = k) ∧
    ∀ a : Fin 8, a ≠ 0 → ∃ j, {0, a} = ty₂ j := by decide +kernel

theorem ty₃_spec : (∀ j, 0 ∈ ty₃ j ∧ (ty₃ j).card = 3 ∧ ∀ i ∈ ty₃ j, ∀ k ∈ ty₃ j,
    Adj (cor i) (cor k)) ∧ (∀ j k, ty₃ j = ty₃ k → j = k) ∧
    ∀ a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b → Adj (cor a) (cor b) → ∃ j, {0, a, b} = ty₃ j := by
  decide +kernel

theorem ty₄_spec : (∀ j, 0 ∈ ty₄ j ∧ (ty₄ j).card = 4 ∧ ∀ i ∈ ty₄ j, ∀ k ∈ ty₄ j,
    Adj (cor i) (cor k)) ∧ (∀ j k, ty₄ j = ty₄ k → j = k) ∧
    ∀ a b c : Fin 8, (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Adj (cor a) (cor b) ∧
      Adj (cor a) (cor c) ∧ Adj (cor b) (cor c)) → ∃ j, {0, a, b, c} = ty₄ j := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A sum over a family of cliques.** -/
theorem finsum_clq {m : ℕ} (ty : Fin m → Finset (Fin 8)) (h0 : ∀ j, 0 ∈ ty j)
    (hinj : ∀ i j, ty i = ty j → i = j) (W : Finset (Finset Lat))
    (hW : ∀ s ∈ W, ∃ x j, s = corS x (ty j)) (f : Lat → Fin m → ℤ)
    (hf : ∀ x j, f x j = if corS x (ty j) ∈ W then 1 else 0) :
    ∑ᶠ x, ∑ j, f x j = W.card ∧ (Function.support fun x => ∑ j, f x j).Finite := by
  classical
  have inj : Function.Injective fun p : Lat × Fin m => corS p.1 (ty p.2) := fun p q h => by
    obtain ⟨a, b⟩ := corS_inj (h0 _) (h0 _) h
    exact Prod.ext a (hinj _ _ b)
  set U : Finset (Lat × Fin m) := W.preimage _ inj.injOn with hU
  have hUW : U.card = W.card := by
    rw [hU, Finset.card_preimage]
    congr 1
    refine Finset.filter_true_of_mem fun s hs => ?_
    obtain ⟨x, j, rfl⟩ := hW s hs
    exact ⟨(x, j), rfl⟩
  have hsub : (Function.support fun x => ∑ j, f x j) ⊆ ↑(U.image Prod.fst) := by
    intro x hx
    by_contra hcon
    refine hx (Finset.sum_eq_zero fun j _ => ?_)
    rw [hf, if_neg]
    exact fun h => hcon (Finset.mem_coe.2
      (Finset.mem_image.2 ⟨(x, j), Finset.mem_preimage.2 h, rfl⟩))
  refine ⟨?_, (Finset.finite_toSet _).subset hsub⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← hUW, Finset.card_eq_sum_ones,
    ← Finset.sum_product' (f := f), ← Finset.sum_subset (s₁ := U)]
  · push_cast
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hf, if_pos (Finset.mem_preimage.1 hp)]
  · exact fun p hp => Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_univ _⟩
  · intro p _ hp
    rw [hf, if_neg fun h => hp (Finset.mem_preimage.2 h)]

theorem clq_two {s : Finset Lat} (hs : Clq s) (hc : s.card = 2) : ∃ x j, s = corS x (ty₂ j) := by
  obtain ⟨x, c, h0, rfl, h⟩ := hs.exists_corS (Finset.card_pos.1 (by omega))
  rw [card_corS] at hc
  have h1 : (c.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0, hc]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
  have hc' : c = {0, a} := by rw [← ha, Finset.insert_erase h0]
  have ha0 : a ≠ 0 := Finset.ne_of_mem_erase (ha ▸ Finset.mem_singleton_self a)
  obtain ⟨j, hj⟩ := ty₂_spec.2.2 a ha0
  exact ⟨x, j, by rw [hc', hj]⟩

theorem clq_three {s : Finset Lat} (hs : Clq s) (hc : s.card = 3) :
    ∃ x j, s = corS x (ty₃ j) := by
  obtain ⟨x, c, h0, rfl, h⟩ := hs.exists_corS (Finset.card_pos.1 (by omega))
  rw [card_corS] at hc
  have h1 : (c.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0, hc]
  obtain ⟨a, b, hab, ha⟩ := Finset.card_eq_two.1 h1
  have hc' : c = {0, a, b} := by rw [← ha, Finset.insert_erase h0]
  have m : ∀ i ∈ ({a, b} : Finset (Fin 8)), i ≠ 0 := fun i hi => Finset.ne_of_mem_erase (ha ▸ hi)
  obtain ⟨j, hj⟩ := ty₃_spec.2.2 a b (m a (by simp)) (m b (by simp)) hab
    (h a (by simp [hc']) b (by simp [hc']))
  exact ⟨x, j, by rw [hc', hj]⟩

theorem clq_four {s : Finset Lat} (hs : Clq s) (hc : s.card = 4) :
    ∃ x j, s = corS x (ty₄ j) := by
  obtain ⟨x, c, h0, rfl, h⟩ := hs.exists_corS (Finset.card_pos.1 (by omega))
  rw [card_corS] at hc
  have h1 : (c.erase 0).card = 3 := by rw [Finset.card_erase_of_mem h0, hc]
  obtain ⟨a, b, d, hab, had, hbd, ha⟩ := Finset.card_eq_three.1 h1
  have hc' : c = {0, a, b, d} := by rw [← ha, Finset.insert_erase h0]
  have m : ∀ i ∈ ({a, b, d} : Finset (Fin 8)), i ≠ 0 := fun i hi =>
    Finset.ne_of_mem_erase (ha ▸ hi)
  obtain ⟨j, hj⟩ := ty₄_spec.2.2 a b d ⟨m a (by simp), m b (by simp), m d (by simp), hab, had, hbd,
    h a (by simp [hc']) b (by simp [hc']), h a (by simp [hc']) d (by simp [hc']),
    h b (by simp [hc']) d (by simp [hc'])⟩
  exact ⟨x, j, by rw [hc', hj]⟩

/-! ### The mixed cliques of a finite set -/

variable (A : Finset Lat)

/-- The points equal or adjacent to a point of `A` are in this finite set. -/
def nbA : Finset Lat := A.biUnion fun x => Finset.univ.image fun c => x + tri3 c

theorem mem_nbA {x y : Lat} (hx : x ∈ A) (h : Adj y x) : y ∈ nbA A := by
  obtain ⟨c, hc⟩ := adj_zero_tri3 (w := y - x) (by
    rw [← adj_translate x]; simpa using h)
  exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image.2 ⟨c, Finset.mem_univ _, by
    rw [← hc]; abel⟩⟩

/-- A clique with points in `A` and outside `A`. -/
def Mixed (s : Finset Lat) : Prop := Clq s ∧ (∃ x ∈ s, x ∈ A) ∧ ∃ x ∈ s, x ∉ A

instance (s : Finset Lat) : Decidable (Mixed A s) := by unfold Mixed; infer_instance

/-- The mixed cliques with `k` points. -/
def mxS (k : ℕ) : Finset (Finset Lat) := (Finset.powersetCard k (nbA A)).filter (Mixed A)

/-- The cliques with `k` points of `A`. -/
def clS (k : ℕ) : Finset (Finset Lat) := (Finset.powersetCard k A).filter Clq

variable {A}

theorem mem_mxS {k : ℕ} {s : Finset Lat} : s ∈ mxS A k ↔ s.card = k ∧ Mixed A s := by
  simp only [mxS, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun y hy => ?_, h.1⟩, h.2⟩⟩
  obtain ⟨x, hx, hxA⟩ := h.2.2.1
  exact mem_nbA A hxA (h.2.1 y hy x hx)

theorem mem_clS {k : ℕ} {s : Finset Lat} : s ∈ clS A k ↔ s.card = k ∧ Clq s ∧ s ⊆ A := by
  simp only [clS, Finset.mem_filter, Finset.mem_powersetCard]; tauto

theorem mixed_corS {x : Lat} {c : Finset (Fin 8)} (hc : ∀ i ∈ c, ∀ j ∈ c, Adj (cor i) (cor j)) :
    Mixed A (corS x c) ↔ (∃ i ∈ c, x + cor i ∈ A) ∧ ∃ i ∈ c, x + cor i ∉ A := by
  rw [Mixed, and_iff_right (adj_cor_clq x c hc)]
  simp only [corS, Finset.exists_mem_image]

/-- **The Euler characteristic of the mixed cliques**, with the cardinals. -/
theorem card_level : ((mxS A 2).card : ℤ) - (mxS A 3).card + (mxS A 4).card =
    2 * ((A.card : ℤ) - (clS A 2).card + (clS A 3).card - (clS A 4).card) := by
  classical
  set a : Lat → ℤ := fun x => if x ∈ A then 1 else 0 with ha
  have hfin : (Function.support a).Finite := A.finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (if_neg h)
  have h01 : ∀ x, a x = if x ∈ A then 1 else 0 := fun x => rfl
  have e := euler_level a hfin
  obtain ⟨s2, t2⟩ := finsum_clq ty₂ (fun j => (ty₂_spec.1 j).1) ty₂_spec.2.1 (mxS A 2)
    (fun s hs => clq_two (mem_mxS.1 hs).2.1 (mem_mxS.1 hs).1)
    (fun x j => mx₂ (a (x + cor 0)) (a (x + cor (eT j)))) fun x j => by
      simp only [mem_mxS, card_corS, (ty₂_spec.1 j).2.1, true_and,
        mixed_corS (ty₂_spec.1 j).2.2, h01]
      simp only [ty₂, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
      by_cases h1 : x + cor 0 ∈ A <;> by_cases h2 : x + cor (eT j) ∈ A <;> simp [h1, h2, mx₂]
  obtain ⟨s3, t3⟩ := finsum_clq ty₃ (fun j => (ty₃_spec.1 j).1) ty₃_spec.2.1 (mxS A 3)
    (fun s hs => clq_three (mem_mxS.1 hs).2.1 (mem_mxS.1 hs).1)
    (fun x j => mx₃ (a (x + cor 0)) (a (x + cor (tT₁ j))) (a (x + cor (tT₂ j)))) fun x j => by
      simp only [mem_mxS, card_corS, (ty₃_spec.1 j).2.1, true_and,
        mixed_corS (ty₃_spec.1 j).2.2, h01]
      simp only [ty₃, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
      by_cases h1 : x + cor 0 ∈ A <;> by_cases h2 : x + cor (tT₁ j) ∈ A <;>
        by_cases h3 : x + cor (tT₂ j) ∈ A <;> simp [h1, h2, h3, mx₃]
  obtain ⟨s4, t4⟩ := finsum_clq ty₄ (fun j => (ty₄_spec.1 j).1) ty₄_spec.2.1 (mxS A 4)
    (fun s hs => clq_four (mem_mxS.1 hs).2.1 (mem_mxS.1 hs).1)
    (fun x j => mx₄ (a (x + cor 0)) (a (x + cor (qT₁ j))) (a (x + cor (qT₂ j)))
      (a (x + cor 7))) fun x j => by
      simp only [mem_mxS, card_corS, (ty₄_spec.1 j).2.1, true_and,
        mixed_corS (ty₄_spec.1 j).2.2, h01]
      simp only [ty₄, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
      by_cases h1 : x + cor 0 ∈ A <;> by_cases h2 : x + cor (qT₁ j) ∈ A <;>
        by_cases h3 : x + cor (qT₂ j) ∈ A <;> by_cases h4 : x + cor 7 ∈ A <;>
        simp [h1, h2, h3, h4, mx₄]
  obtain ⟨c2, d2⟩ := finsum_clq ty₂ (fun j => (ty₂_spec.1 j).1) ty₂_spec.2.1 (clS A 2)
    (fun s hs => clq_two (mem_clS.1 hs).2.1 (mem_clS.1 hs).1)
    (fun x j => a (x + cor 0) * a (x + cor (eT j))) fun x j => by
      simp only [mem_clS, card_corS, (ty₂_spec.1 j).2.1, true_and,
        adj_cor_clq x _ (ty₂_spec.1 j).2.2, h01]
      simp only [corS, Finset.image_subset_iff, ty₂, Finset.forall_mem_insert, Finset.mem_singleton,
        forall_eq]
      by_cases h1 : x + cor 0 ∈ A <;> by_cases h2 : x + cor (eT j) ∈ A <;> simp [h1, h2]
  obtain ⟨c3, d3⟩ := finsum_clq ty₃ (fun j => (ty₃_spec.1 j).1) ty₃_spec.2.1 (clS A 3)
    (fun s hs => clq_three (mem_clS.1 hs).2.1 (mem_clS.1 hs).1)
    (fun x j => a (x + cor 0) * a (x + cor (tT₁ j)) * a (x + cor (tT₂ j))) fun x j => by
      simp only [mem_clS, card_corS, (ty₃_spec.1 j).2.1, true_and,
        adj_cor_clq x _ (ty₃_spec.1 j).2.2, h01]
      simp only [corS, Finset.image_subset_iff, ty₃, Finset.forall_mem_insert, Finset.mem_singleton,
        forall_eq]
      by_cases h1 : x + cor 0 ∈ A <;> by_cases h2 : x + cor (tT₁ j) ∈ A <;>
        by_cases h3 : x + cor (tT₂ j) ∈ A <;> simp [h1, h2, h3]
  obtain ⟨c4, d4⟩ := finsum_clq ty₄ (fun j => (ty₄_spec.1 j).1) ty₄_spec.2.1 (clS A 4)
    (fun s hs => clq_four (mem_clS.1 hs).2.1 (mem_clS.1 hs).1)
    (fun x j => a (x + cor 0) * a (x + cor (qT₁ j)) * a (x + cor (qT₂ j)) * a (x + cor 7))
    fun x j => by
      simp only [mem_clS, card_corS, (ty₄_spec.1 j).2.1, true_and,
        adj_cor_clq x _ (ty₄_spec.1 j).2.2, h01]
      simp only [corS, Finset.image_subset_iff, ty₄, Finset.forall_mem_insert, Finset.mem_singleton,
        forall_eq]
      by_cases h1 : x + cor 0 ∈ A <;> by_cases h2 : x + cor (qT₁ j) ∈ A <;>
        by_cases h3 : x + cor (qT₂ j) ∈ A <;> by_cases h4 : x + cor 7 ∈ A <;>
        simp [h1, h2, h3, h4]
  have e0 : ∀ x : Lat, x + cor 0 = x := fun x => by rw [cor_zero, add_zero]
  have c1 : ∑ᶠ x, a (x + cor 0) = A.card := by
    simp only [e0]
    rw [finsum_eq_sum_of_support_subset (s := A) _ fun x hx => by
      by_contra h
      exact hx (if_neg h)]
    simp [ha]
  have d1 : (Function.support fun x => a (x + cor 0)).Finite := by simpa only [e0] using hfin
  simp only [chiS, chiA] at e
  rw [finsum_add_distrib ((t2.union t3).subset (Function.support_sub _ _)) t4,
    finsum_sub_distrib t2 t3, s2, s3, s4,
    finsum_sub_distrib (((d1.union d2).subset (Function.support_sub _ _)).union d3 |>.subset
      (Function.support_add _ _)) d4,
    finsum_add_distrib ((d1.union d2).subset (Function.support_sub _ _)) d3,
    finsum_sub_distrib d1 d2, c1, c2, c3, c4] at e
  exact e

end DetCofPos
