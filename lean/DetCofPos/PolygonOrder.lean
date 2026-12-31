import Mathlib

/-!
# Order of the polygons of a cellulated sphere

This is the combinatorial part of the proof of Lemma 4.5 of [v2]. A sphere is cut into polygons.
We want to add the polygons one after the other, such that each new polygon meets the previous ones
along a chain of edges, without isolated vertex.

`PolySphere F E V` is the incidence structure of a closed surface cut into polygons (`F`), edges
(`E`) and vertices (`V`), such that every closed curve made of edges bounds a set of polygons. The
last condition is the vanishing of the first homology group modulo 2. It holds for a sphere.

* `PolySphere.exists_erase_circuit`: a set of at least two polygons bounded by a simple closed curve
  has a polygon whose removal leaves a set bounded by a simple closed curve. This replaces the
  descent on subdisks of the note.
* `PolySphere.connectedEdges_contact`: the contact of this polygon with the others is connected.
* `PolySphere.exists_order`: the order of the polygons.

No cited result is used.
-/

open Finset

namespace DetCofPos

/-- The incidence structure of a sphere cut into polygons. -/
structure PolySphere (F E V : Type*) [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    [DecidableEq V] where
  /-- the edges of a polygon -/
  edges : F → Finset E
  /-- the two ends of an edge -/
  ends : E → Finset V
  ends_card : ∀ e, (ends e).card = 2
  /-- every edge is contained in exactly two polygons -/
  two_faces : ∀ e, ∃ φ ψ, φ ≠ ψ ∧ ∀ δ, e ∈ edges δ ↔ δ = φ ∨ δ = ψ
  /-- the boundary of a polygon is a closed curve that visits each of its vertices once -/
  two_edges : ∀ δ x, (∃ e ∈ edges δ, x ∈ ends e) → {e ∈ edges δ | x ∈ ends e}.card = 2
  edges_nonempty : ∀ δ, (edges δ).Nonempty
  /-- this curve is connected -/
  polygon : ∀ δ, ∀ z ⊆ edges δ, (∀ x, Even {e ∈ z | x ∈ ends e}.card) → z = ∅ ∨ z = edges δ
  /-- the surface is connected -/
  connected : ∀ A : Finset F, (∀ e, ∀ φ ∈ A, ∀ ψ, e ∈ edges φ → e ∈ edges ψ → ψ ∈ A) →
    A = ∅ ∨ A = univ
  /-- around a vertex, the polygons form a single cycle -/
  link : ∀ x, ∀ A : Finset F, (∀ φ ∈ A, ∃ e ∈ edges φ, x ∈ ends e) →
    (∀ e, x ∈ ends e → ∀ φ ∈ A, ∀ ψ, e ∈ edges φ → e ∈ edges ψ → ψ ∈ A) →
    A = ∅ ∨ ∀ φ, (∃ e ∈ edges φ, x ∈ ends e) → φ ∈ A
  /-- every closed curve made of edges bounds -/
  bounds : ∀ z : Finset E, (∀ x, Even {e ∈ z | x ∈ ends e}.card) →
    ∃ A : Finset F, ∀ e, e ∈ z ↔ ∃ φ ∈ A, ∃ ψ ∉ A, e ∈ edges φ ∧ e ∈ edges ψ

namespace PolySphere

variable {F E V : Type*} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E] [DecidableEq V]
  (P : PolySphere F E V)

/-- A set of edges with an even number of edges at each vertex. -/
def EvenSet (z : Finset E) : Prop := ∀ x, Even {e ∈ z | x ∈ P.ends e}.card

/-- A simple closed curve: a nonempty even set, minimal for inclusion. -/
def Circuit (z : Finset E) : Prop :=
  z.Nonempty ∧ P.EvenSet z ∧ ∀ z' ⊆ z, P.EvenSet z' → z' = ∅ ∨ z' = z

/-- The boundary of a set of polygons: the edges between a polygon of `A` and another one. -/
noncomputable def bd (A : Finset F) : Finset E := by
  classical
  exact univ.filter fun e => ∃ φ ∈ A, ∃ ψ ∉ A, e ∈ P.edges φ ∧ e ∈ P.edges ψ

theorem mem_bd {A : Finset F} {e : E} :
    e ∈ P.bd A ↔ ∃ φ ∈ A, ∃ ψ ∉ A, e ∈ P.edges φ ∧ e ∈ P.edges ψ := by
  classical
  simp [bd]

theorem mem_bd_iff {A : Finset F} {e : E} {φ ψ : F}
    (h : ∀ δ, e ∈ P.edges δ ↔ δ = φ ∨ δ = ψ) : e ∈ P.bd A ↔ (φ ∈ A ↔ ψ ∉ A) := by
  rw [mem_bd]
  constructor
  · rintro ⟨a, ha, b, hb, h1, h2⟩
    rcases (h a).1 h1 with rfl | rfl <;> rcases (h b).1 h2 with rfl | rfl <;> tauto
  · intro h1
    by_cases hφ : φ ∈ A
    · exact ⟨φ, hφ, ψ, h1.1 hφ, (h φ).2 (Or.inl rfl), (h ψ).2 (Or.inr rfl)⟩
    · exact ⟨ψ, by tauto, φ, hφ, (h ψ).2 (Or.inr rfl), (h φ).2 (Or.inl rfl)⟩

/-! ## Even sets -/

omit [Fintype E] in
theorem card_symmDiff_mod {s t : Finset E} (q : E → Prop) [DecidablePred q] :
    Even {e ∈ symmDiff s t | q e}.card ↔ (Even {e ∈ s | q e}.card ↔ Even {e ∈ t | q e}.card) := by
  have h : {e ∈ symmDiff s t | q e} = symmDiff {e ∈ s | q e} {e ∈ t | q e} := by
    ext e; simp only [mem_filter, mem_symmDiff]; tauto
  rw [h]
  set a := {e ∈ s | q e}
  set b := {e ∈ t | q e}
  have h1 : (symmDiff a b).card = (a \ b).card + (b \ a).card := by
    rw [← card_union_of_disjoint (disjoint_sdiff_sdiff)]; rfl
  have h2 := card_sdiff_add_card_inter a b
  have h3 := card_sdiff_add_card_inter b a
  rw [inter_comm] at h3
  rw [h1, ← h2, ← h3]
  simp only [Nat.even_add]
  tauto

theorem EvenSet.symmDiff {s t : Finset E} (hs : P.EvenSet s) (ht : P.EvenSet t) :
    P.EvenSet (symmDiff s t) := fun x => (card_symmDiff_mod _).2 (iff_of_true (hs x) (ht x))

theorem EvenSet.sdiff {s t : Finset E} (hs : P.EvenSet s) (ht : P.EvenSet t) (hts : t ⊆ s) :
    P.EvenSet (s \ t) := by
  have h : s \ t = _root_.symmDiff s t := by
    ext e; simp only [mem_sdiff, mem_symmDiff]
    constructor
    · exact fun h => Or.inl h
    · rintro (h | h)
      · exact h
      · exact absurd (hts h.1) h.2
  rw [h]; exact EvenSet.symmDiff P hs ht

theorem bd_symmDiff (A B : Finset F) : P.bd (symmDiff A B) = symmDiff (P.bd A) (P.bd B) := by
  ext e
  obtain ⟨φ, ψ, -, h⟩ := P.two_faces e
  rw [mem_symmDiff, P.mem_bd_iff h, P.mem_bd_iff h, P.mem_bd_iff h, mem_symmDiff, mem_symmDiff]
  tauto

theorem bd_singleton (δ : F) : P.bd {δ} = P.edges δ := by
  ext e
  obtain ⟨φ, ψ, hne, h⟩ := P.two_faces e
  rw [P.mem_bd_iff h, h, mem_singleton, mem_singleton]
  constructor
  · intro h1
    by_cases h2 : φ = δ
    · exact Or.inl h2.symm
    · exact Or.inr (by tauto)
  · rintro (rfl | rfl)
    · exact iff_of_true rfl hne.symm
    · exact iff_of_false hne (by simp)

theorem evenSet_edges (δ : F) : P.EvenSet (P.edges δ) := by
  intro x
  by_cases h : ∃ e ∈ P.edges δ, x ∈ P.ends e
  · rw [P.two_edges δ x h]; exact even_two
  · rw [filter_eq_empty_iff.2 fun e he hx => h ⟨e, he, hx⟩]; simp

theorem evenSet_bd (A : Finset F) : P.EvenSet (P.bd A) := by
  classical
  induction A using Finset.induction_on with
  | empty => intro x; rw [show P.bd ∅ = ∅ by ext e; simp [mem_bd]]; simp
  | insert δ A hδ ih =>
    have h : insert δ A = symmDiff {δ} A := by
      ext φ; simp only [mem_insert, mem_symmDiff, mem_singleton]
      constructor
      · rintro (rfl | h)
        · exact Or.inl ⟨rfl, hδ⟩
        · exact Or.inr ⟨h, fun h1 => hδ (h1 ▸ h)⟩
      · rintro (h | h)
        · exact Or.inl h.1
        · exact Or.inr h.1
    rw [h, bd_symmDiff, bd_singleton]
    exact EvenSet.symmDiff P (P.evenSet_edges δ) ih

theorem bd_eq_empty {A : Finset F} (h : P.bd A = ∅) : A = ∅ ∨ A = univ := by
  refine P.connected A fun e φ hφ ψ h1 h2 => ?_
  by_contra hψ
  exact notMem_empty e (h ▸ P.mem_bd.2 ⟨φ, hφ, ψ, hψ, h1, h2⟩)

theorem eq_of_bd_eq {A B : Finset F} (h : P.bd A = P.bd B) {δ : F} (hA : δ ∉ A) (hB : δ ∉ B) :
    A = B := by
  have h1 : P.bd (symmDiff A B) = ∅ := by rw [bd_symmDiff, h, symmDiff_self]; rfl
  rcases P.bd_eq_empty h1 with h2 | h2
  · exact symmDiff_eq_bot.1 h2
  · exact absurd (h2 ▸ mem_univ δ) (by simp [mem_symmDiff, hA, hB])

theorem bd_compl (A : Finset F) : P.bd Aᶜ = P.bd A := by
  ext e
  obtain ⟨φ, ψ, -, h⟩ := P.two_faces e
  rw [P.mem_bd_iff h, P.mem_bd_iff h, mem_compl, mem_compl]
  tauto

theorem exists_bd {z : Finset E} (hz : P.EvenSet z) (δ : F) : ∃ A, P.bd A = z ∧ δ ∉ A := by
  obtain ⟨A, hA⟩ := P.bounds z hz
  have h1 : P.bd A = z := by ext e; rw [mem_bd, hA]
  by_cases hδ : δ ∈ A
  · exact ⟨Aᶜ, by rw [bd_compl, h1], by simpa using hδ⟩
  · exact ⟨A, h1, hδ⟩

/-! ## A simple closed curve visits each vertex once -/

/-- A simple closed curve has at most two edges at each vertex. -/
theorem Circuit.card_le_two {z : Finset E} (hz : P.Circuit z) (x : V) :
    {e ∈ z | x ∈ P.ends e}.card ≤ 2 := by
  classical
  by_contra! h3
  obtain ⟨e₁, he₁⟩ := card_pos.1 (by omega : 0 < {e ∈ z | x ∈ P.ends e}.card)
  rw [mem_filter] at he₁
  -- the other end of an edge at `x`
  have other : ∀ e, x ∈ P.ends e → ∃ y, y ≠ x ∧ ∀ w, w ∈ P.ends e ↔ w = x ∨ w = y := by
    intro e he
    obtain ⟨a, b, hab, h⟩ := card_eq_two.1 (P.ends_card e)
    rw [h, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨b, hab.symm, fun w => by rw [h, mem_insert, mem_singleton]⟩
    · exact ⟨a, hab, fun w => by rw [h, mem_insert, mem_singleton, or_comm]⟩
  obtain ⟨y₁, hy₁, hends₁⟩ := other e₁ he₁.2
  -- the vertices joined to `y₁` by edges of `z` that avoid `x`
  let K : V → Prop := fun y => ∃ p ⊆ z, (∀ e ∈ p, x ∉ P.ends e) ∧
    ∀ w, Even {e ∈ p | w ∈ P.ends e}.card ↔ (w = y₁ ↔ w = y)
  have hK₁ : K y₁ := ⟨∅, empty_subset _, by simp, by simp⟩
  have hKx : ¬ K x := by
    rintro ⟨p, -, hp, h⟩
    have h1 := (h x).1 (by rw [filter_eq_empty_iff.2 fun e he => hp e he]; simp)
    exact hy₁ (h1.2 rfl).symm
  have hKe : ∀ e ∈ z, x ∉ P.ends e → ∀ a ∈ P.ends e, ∀ b ∈ P.ends e, K a → K b := by
    rintro e he hxe a ha b hb ⟨p, hpz, hpx, hp⟩
    by_cases hab : a = b
    · exact hab ▸ ⟨p, hpz, hpx, hp⟩
    have hends : ∀ w, w ∈ P.ends e ↔ w = a ∨ w = b := by
      intro w
      have : P.ends e = {a, b} := (eq_of_subset_of_card_le (by
        intro v hv; rw [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
        (by rw [P.ends_card, card_pair hab])).symm
      rw [this, mem_insert, mem_singleton]
    refine ⟨symmDiff p {e}, ?_, ?_, fun w => ?_⟩
    · intro g hg; rw [mem_symmDiff, mem_singleton] at hg
      rcases hg with hg | hg
      · exact hpz hg.1
      · exact hg.1 ▸ he
    · intro g hg; rw [mem_symmDiff, mem_singleton] at hg
      rcases hg with hg | hg
      · exact hpx g hg.1
      · exact hg.1 ▸ hxe
    · rw [card_symmDiff_mod, hp w, filter_singleton]
      by_cases h1 : w ∈ P.ends e
      · rw [if_pos h1, card_singleton]
        rcases (hends w).1 h1 with rfl | rfl <;> simp [hab, Ne.symm hab]
      · rw [if_neg h1]
        rw [hends w, not_or] at h1
        simp [h1.1, h1.2]
  -- another edge at `x` ends in `K`
  have hsecond : ∃ e₂ ∈ z, e₂ ≠ e₁ ∧ x ∈ P.ends e₂ ∧ ∃ y ∈ P.ends e₂, K y := by
    by_contra! hno
    set Kf := (z.biUnion P.ends).filter K with hKf
    have hd : ∑ y ∈ Kf, {e ∈ z | y ∈ P.ends e}.card = ∑ e ∈ z, {y ∈ Kf | y ∈ P.ends e}.card := by
      simp_rw [card_filter]; exact sum_comm
    have h1 : Even (∑ e ∈ z, {y ∈ Kf | y ∈ P.ends e}.card) := by
      rw [← hd]; exact even_sum _ fun y _ => hz.2.1 y
    rw [← add_sum_erase _ _ he₁.1] at h1
    have h2 : {y ∈ Kf | y ∈ P.ends e₁} = {y₁} := by
      ext y
      rw [mem_filter, mem_singleton, hKf, mem_filter, mem_biUnion, hends₁]
      constructor
      · rintro ⟨⟨-, h⟩, rfl | rfl⟩
        · exact absurd h hKx
        · rfl
      · rintro rfl
        exact ⟨⟨⟨e₁, he₁.1, (hends₁ _).2 (Or.inr rfl)⟩, hK₁⟩, Or.inr rfl⟩
    have h3 : Even (∑ e ∈ z.erase e₁, {y ∈ Kf | y ∈ P.ends e}.card) := by
      refine even_sum _ fun e he => ?_
      rw [mem_erase] at he
      by_cases hxe : x ∈ P.ends e
      · rw [filter_eq_empty_iff.2 fun y hy hye => hno e he.2 he.1 hxe y hye (mem_filter.1 hy).2]
        simp
      · by_cases hex : ∃ a ∈ P.ends e, K a
        · obtain ⟨a, ha, hKa⟩ := hex
          have : {y ∈ Kf | y ∈ P.ends e} = P.ends e := by
            ext y
            rw [mem_filter, hKf, mem_filter, mem_biUnion]
            exact ⟨fun h => h.2, fun h => ⟨⟨⟨e, he.2, h⟩, hKe e he.2 hxe a ha y h hKa⟩, h⟩⟩
          rw [this, P.ends_card]; exact even_two
        · push Not at hex
          rw [filter_eq_empty_iff.2 fun y hy hye => hex y hye (mem_filter.1 hy).2]
          simp
    rw [h2, card_singleton, Nat.even_add] at h1
    exact absurd (h1.2 h3) (by decide)
  obtain ⟨e₂, he₂, hne, hx₂, y, hy, hKy⟩ := hsecond
  have hyx : y ≠ x := fun h => hKx (h ▸ hKy)
  obtain ⟨p, hpz, hpx, hp⟩ := hKy
  obtain ⟨y₂, -, hends₂⟩ := other e₂ hx₂
  obtain rfl : y = y₂ := ((hends₂ y).1 hy).resolve_left hyx
  -- the closed curve through `x`
  have heven : P.EvenSet (symmDiff p (symmDiff {e₁} {e₂})) := by
    intro w
    rw [card_symmDiff_mod, card_symmDiff_mod, hp w, filter_singleton, filter_singleton]
    have hite : ∀ (c : Prop) [Decidable c] (e : E),
        Even (if c then ({e} : Finset E) else ∅).card ↔ ¬ c := by
      intro c _ e; by_cases h : c <;> simp [h]
    rw [hite, hite, hends₁, hends₂]
    have a1 : w = x → w ≠ y₁ := fun h h' => hy₁ (h' ▸ h)
    have a2 : w = x → w ≠ y := fun h h' => hyx (h' ▸ h)
    tauto
  have hsub : symmDiff p (symmDiff {e₁} {e₂}) ⊆ z := by
    intro g hg
    simp only [mem_symmDiff, mem_singleton] at hg
    rcases hg with hg | ⟨hg | hg, -⟩
    · exact hpz hg.1
    · exact hg.1 ▸ he₁.1
    · exact hg.1 ▸ he₂
  have hxp : ∀ g ∈ p, x ∉ P.ends g := hpx
  have hstar : {e ∈ symmDiff p (symmDiff {e₁} {e₂}) | x ∈ P.ends e} = {e₁, e₂} := by
    ext g
    simp only [mem_filter, mem_symmDiff, mem_singleton, mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h2 (hxp g h1.1)
      · tauto
    · rintro (rfl | rfl)
      · exact ⟨Or.inr ⟨Or.inl ⟨rfl, hne.symm⟩, fun h => hxp _ h he₁.2⟩, he₁.2⟩
      · exact ⟨Or.inr ⟨Or.inr ⟨rfl, hne⟩, fun h => hxp _ h hx₂⟩, hx₂⟩
  rcases hz.2.2 _ hsub heven with h | h
  · rw [h] at hstar
    simp at hstar
    exact absurd (hstar.symm ▸ mem_insert_self e₁ {e₂}) (notMem_empty e₁)
  · rw [h] at hstar
    rw [hstar, card_pair hne.symm] at h3
    omega

/-! ## Removing a polygon -/

/-- `X` is a proper part of `A \ {δ}`, and its boundary is contained in the boundary of
`A \ {δ}`. -/
def Part (A : Finset F) (δ : F) (X : Finset F) : Prop :=
  X.Nonempty ∧ X ⊆ A.erase δ ∧ X ≠ A.erase δ ∧ P.bd X ⊆ P.bd (A.erase δ)

theorem bd_univ : P.bd univ = ∅ := by
  ext e; simp [mem_bd]

/-- If `∂Y ⊆ ∂A`, where `∂A` is a simple closed curve and `δ ∈ A \ Y`, then `Y = ∅` or `Y` is the
complement of `A`. -/
theorem eq_empty_or_eq_compl {A Y : Finset F} (hc : P.Circuit (P.bd A)) {δ : F} (hδ : δ ∈ A)
    (hY : δ ∉ Y) (h : P.bd Y ⊆ P.bd A) : Y = ∅ ∨ Y = Aᶜ := by
  rcases hc.2.2 _ h (P.evenSet_bd Y) with h1 | h1
  · rcases P.bd_eq_empty h1 with h2 | h2
    · exact Or.inl h2
    · exact absurd (h2 ▸ mem_univ δ) hY
  · exact Or.inr (P.eq_of_bd_eq (by rw [h1, bd_compl]) hY (by simpa using hδ))

theorem exists_part {A : Finset F} (hc : P.Circuit (P.bd A)) {δ : F} (hδ : δ ∈ A)
    (he : ∃ e ∈ P.edges δ, e ∈ P.bd A) (hA : (A.erase δ).Nonempty)
    (hn : ¬ P.Circuit (P.bd (A.erase δ))) : ∃ X, P.Part A δ X := by
  have hne : (P.bd (A.erase δ)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    rcases P.bd_eq_empty h with h | h
    · exact hA.ne_empty h
    · exact notMem_erase δ A (h ▸ mem_univ δ)
  obtain ⟨z, hz, hzE, hz0, hz1⟩ : ∃ z ⊆ P.bd (A.erase δ), P.EvenSet z ∧ z ≠ ∅ ∧
      z ≠ P.bd (A.erase δ) := by
    by_contra! h
    exact hn ⟨hne, P.evenSet_bd _, fun z hz hzE => or_iff_not_imp_left.2 fun h0 =>
      h z hz hzE (nonempty_iff_ne_empty.2 h0)⟩
  obtain ⟨X, rfl, hδX⟩ := P.exists_bd hzE δ
  have hXA : X ⊆ A := by
    rw [← sdiff_eq_empty_iff_subset]
    have hY : δ ∉ X \ A := fun h => hδX (mem_sdiff.1 h).1
    refine (P.eq_empty_or_eq_compl hc hδ hY fun e h => ?_).resolve_right fun h => ?_
    · obtain ⟨φ, hφ, ψ, hψ, h1, h2⟩ := P.mem_bd.1 h
      rw [mem_sdiff] at hφ hψ
      by_cases hψA : ψ ∈ A
      · exact P.mem_bd.2 ⟨ψ, hψA, φ, hφ.2, h2, h1⟩
      · have h3 := hz (P.mem_bd.2 ⟨φ, hφ.1, ψ, fun h => hψ ⟨h, hψA⟩, h1, h2⟩)
        obtain ⟨a, ha, b, -, h4, -⟩ := P.mem_bd.1 h3
        obtain ⟨φ', ψ', hne', hf⟩ := P.two_faces e
        have hφψ : φ ≠ ψ := fun h => hψ ⟨h ▸ hφ.1, hψA⟩
        have : a = φ ∨ a = ψ := by
          rcases (hf φ).1 h1 with rfl | rfl <;> rcases (hf ψ).1 h2 with rfl | rfl <;>
            rcases (hf a).1 h4 with rfl | rfl <;> tauto
        rcases this with rfl | rfl
        · exact absurd (mem_of_mem_erase ha) hφ.2
        · exact absurd (mem_of_mem_erase ha) hψA
    · obtain ⟨e, h1, h2⟩ := he
      obtain ⟨φ, hφ, ψ, hψ, h3, h4⟩ := P.mem_bd.1 h2
      have hψX : ψ ∈ X := (mem_sdiff.1 (h ▸ mem_compl.2 hψ)).1
      obtain ⟨φ', ψ', hne', hf⟩ := P.two_faces e
      have hφψ : φ ≠ ψ := fun h => hψ (h ▸ hφ)
      have hδφ : δ = φ := by
        have h5 : δ ≠ ψ := fun h => hψ (h ▸ hδ)
        rcases (hf φ).1 h3 with rfl | rfl <;> rcases (hf ψ).1 h4 with rfl | rfl <;>
          rcases (hf δ).1 h1 with rfl | rfl <;> tauto
      have h5 := hz (P.mem_bd.2 ⟨ψ, hψX, δ, hδX, h4, h1⟩)
      obtain ⟨a, ha, b, -, h6, -⟩ := P.mem_bd.1 h5
      have : a = φ ∨ a = ψ := by
        rcases (hf φ).1 h3 with rfl | rfl <;> rcases (hf ψ).1 h4 with rfl | rfl <;>
          rcases (hf a).1 h6 with rfl | rfl <;> tauto
      rcases this with rfl | rfl
      · exact ne_of_mem_erase ha hδφ.symm
      · exact hψ (mem_of_mem_erase ha)
  refine ⟨X, nonempty_iff_ne_empty.2 fun h => hz0 ?_, fun φ hφ => mem_erase.2
    ⟨fun h => hδX (h ▸ hφ), hXA hφ⟩, fun h => hz1 (by rw [h]), hz⟩
  rw [h]; ext e; simp [mem_bd]

/-- The rest of a proper part is a proper part. -/
theorem Part.rest {A X : Finset F} {δ : F} (h : P.Part A δ X) : P.Part A δ (A.erase δ \ X) := by
  refine ⟨?_, sdiff_subset, fun h1 => ?_, fun e he => ?_⟩
  · rw [sdiff_nonempty]
    exact fun h1 => h.2.2.1 (subset_antisymm h.2.1 h1)
  · obtain ⟨φ, hφ⟩ := h.1
    exact (mem_sdiff.1 (h1 ▸ h.2.1 hφ)).2 hφ
  · obtain ⟨φ, hφ, ψ, hψ, h1, h2⟩ := P.mem_bd.1 he
    rw [mem_sdiff] at hφ hψ
    by_cases h3 : ψ ∈ A.erase δ
    · exact h.2.2.2 (P.mem_bd.2 ⟨ψ, by tauto, φ, hφ.2, h2, h1⟩)
    · exact P.mem_bd.2 ⟨φ, hφ.1, ψ, h3, h1, h2⟩

/-- The two polygons of an edge of `∂X` that both belong to `A` are `δ` and another one, if
`∂X ⊆ ∂(A \ {δ})`. -/
theorem eq_of_mem_bd_erase {A : Finset F} {δ φ ψ : F} {e : E} (h : e ∈ P.bd (A.erase δ))
    (hφ : φ ∈ A) (hψ : ψ ∈ A) (hne : φ ≠ ψ) (h1 : e ∈ P.edges φ) (h2 : e ∈ P.edges ψ) :
    φ = δ ∨ ψ = δ := by
  obtain ⟨a, ha, b, hb, h3, h4⟩ := P.mem_bd.1 h
  obtain ⟨φ', ψ', -, hf⟩ := P.two_faces e
  have : b = φ ∨ b = ψ := by
    rcases (hf φ).1 h1 with rfl | rfl <;> rcases (hf ψ).1 h2 with rfl | rfl <;>
      rcases (hf b).1 h4 with rfl | rfl <;> tauto
  rcases this with rfl | rfl
  · exact Or.inl (by_contra fun h5 => hb (mem_erase.2 ⟨h5, hφ⟩))
  · exact Or.inr (by_contra fun h5 => hb (mem_erase.2 ⟨h5, hψ⟩))

omit [Fintype F] in
theorem erase_eq_symmDiff {A : Finset F} {δ : F} (hδ : δ ∈ A) : A.erase δ = symmDiff A {δ} := by
  ext φ; simp only [mem_erase, mem_symmDiff, mem_singleton]
  constructor
  · exact fun h => Or.inl ⟨h.2, h.1⟩
  · rintro (h | h)
    · exact ⟨h.2, h.1⟩
    · exact absurd (h.1 ▸ hδ) h.2

/-- **The descent.** A set of at least two polygons bounded by a simple closed curve has a polygon
whose removal leaves a set bounded by a simple closed curve. This polygon can be chosen different
from a given polygon `ω`. -/
theorem exists_erase_circuit_ne {A : Finset F} (hc : P.Circuit (P.bd A)) (hA : 2 ≤ A.card) {ω : F}
    (hω : ω ∈ A) : ∃ δ ∈ A, δ ≠ ω ∧ P.Circuit (P.bd (A.erase δ)) := by
  by_contra! hno
  have herase : ∀ δ ∈ A, (A.erase δ).Nonempty := fun δ hδ =>
    card_pos.1 (by rw [card_erase_of_mem hδ]; omega)
  -- no proper part, by induction on the number of its polygons
  have key : ∀ n, ∀ δ ∈ A, (∃ e ∈ P.edges δ, e ∈ P.bd A) → ∀ X, P.Part A δ X → ω ∉ X →
      X.card = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro δ hδ hδe X hX hωX hn
    have hδX : δ ∉ X := fun h => notMem_erase δ A (hX.2.1 h)
    have hXA : X ⊆ A := hX.2.1.trans (erase_subset _ _)
    -- `∂X` contains an edge of `∂A`
    obtain ⟨e, he, heA⟩ : ∃ e ∈ P.bd X, e ∈ P.bd A := by
      by_contra! hnone
      have hsub : P.bd X ⊆ P.edges δ := by
        intro e he
        obtain ⟨φ, hφ, ψ, hψ, h1, h2⟩ := P.mem_bd.1 he
        have hψA : ψ ∈ A := by
          by_contra h
          exact hnone e he (P.mem_bd.2 ⟨φ, hXA hφ, ψ, h, h1, h2⟩)
        rcases P.eq_of_mem_bd_erase (hX.2.2.2 he) (hXA hφ) hψA (fun h => hψ (h ▸ hφ)) h1 h2 with
          h | h
        · exact h ▸ h1
        · exact h ▸ h2
      rcases P.polygon δ _ hsub (P.evenSet_bd X) with h | h
      · rcases P.bd_eq_empty h with h | h
        · exact hX.1.ne_empty h
        · exact hδX (h ▸ mem_univ δ)
      · obtain ⟨e, h1, h2⟩ := hδe
        exact hnone e (h ▸ h1) h2
    obtain ⟨δ', hδ', ψ₀, -, h1, -⟩ := P.mem_bd.1 he
    -- a proper part for `δ'`, without `δ`
    obtain ⟨W, hW, hδW⟩ : ∃ W, P.Part A δ' W ∧ δ ∉ W := by
      obtain ⟨W, hW⟩ := P.exists_part hc (hXA hδ') ⟨e, h1, heA⟩ (herase δ' (hXA hδ'))
        (hno δ' (hXA hδ') fun h => hωX (h ▸ hδ'))
      by_cases h : δ ∈ W
      · exact ⟨_, Part.rest P hW, fun h2 => (mem_sdiff.1 h2).2 h⟩
      · exact ⟨W, hW, h⟩
    have hδ'W : δ' ∉ W := fun h => notMem_erase δ' A (hW.2.1 h)
    have hWA : W ⊆ A := hW.2.1.trans (erase_subset _ _)
    have hWX : W ⊆ X := by
      rw [← sdiff_eq_empty_iff_subset]
      have hY : δ ∉ W \ X := fun h => hδW (mem_sdiff.1 h).1
      refine (P.eq_empty_or_eq_compl hc hδ hY fun g hg => ?_).resolve_right fun h => ?_
      · obtain ⟨φ, hφ, ψ, hψ, h3, h4⟩ := P.mem_bd.1 hg
        rw [mem_sdiff] at hφ hψ
        by_contra hgA
        have hψA : ψ ∈ A := by
          by_contra h
          exact hgA (P.mem_bd.2 ⟨φ, hWA hφ.1, ψ, h, h3, h4⟩)
        by_cases hψX : ψ ∈ X
        · rcases P.eq_of_mem_bd_erase (hX.2.2.2 (P.mem_bd.2 ⟨ψ, hψX, φ, hφ.2, h4, h3⟩)) hψA
            (hWA hφ.1) (fun h => hφ.2 (h ▸ hψX)) h4 h3 with h | h
          · exact hδX (h ▸ hψX)
          · exact hδW (h ▸ hφ.1)
        · have hψW : ψ ∉ W := fun h => hψ ⟨h, hψX⟩
          rcases P.eq_of_mem_bd_erase (hW.2.2.2 (P.mem_bd.2 ⟨φ, hφ.1, ψ, hψW, h3, h4⟩))
            (hWA hφ.1) hψA (fun h => hψW (h ▸ hφ.1)) h3 h4 with h | h
          · exact hδ'W (h ▸ hφ.1)
          · exact hψX (h ▸ hδ')
      · have h2 : Aᶜ = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro φ hφ
          exact (mem_compl.1 hφ) (hWA (mem_sdiff.1 (h ▸ hφ)).1)
        rw [compl_eq_empty_iff] at h2
        exact hc.1.ne_empty (by rw [h2, bd_univ])
    exact ih W.card (hn ▸ card_lt_card ⟨hWX, fun h => hδ'W (h hδ')⟩) δ' (hXA hδ') ⟨e, h1, heA⟩ W hW
      (fun h => hωX (hWX h)) rfl
  -- a polygon different from `ω`, with an edge on the curve
  obtain ⟨δ, hδ, hδω, e, h1, he⟩ : ∃ δ ∈ A, δ ≠ ω ∧ ∃ e ∈ P.edges δ, e ∈ P.bd A := by
    by_contra! hnone
    have hsub : P.bd A ⊆ P.edges ω := by
      intro e he
      obtain ⟨φ, hφ, -, -, h1, -⟩ := P.mem_bd.1 he
      by_cases h : φ = ω
      · exact h ▸ h1
      · exact absurd he (hnone φ hφ h e h1)
    rcases P.polygon ω _ hsub (P.evenSet_bd A) with h | h
    · exact hc.1.ne_empty h
    · have h2 : P.bd (A.erase ω) = ∅ := by
        rw [erase_eq_symmDiff hω, bd_symmDiff, bd_singleton, h, symmDiff_self]; rfl
      rcases P.bd_eq_empty h2 with h3 | h3
      · exact (herase ω hω).ne_empty h3
      · exact notMem_erase ω A (h3 ▸ mem_univ ω)
  obtain ⟨X, hX⟩ := P.exists_part hc hδ ⟨e, h1, he⟩ (herase δ hδ) (hno δ hδ hδω)
  by_cases h : ω ∈ X
  · exact key _ δ hδ ⟨e, h1, he⟩ _ (Part.rest P hX) (fun h2 => (mem_sdiff.1 h2).2 h) rfl
  · exact key _ δ hδ ⟨e, h1, he⟩ X hX h rfl

theorem exists_erase_circuit {A : Finset F} (hc : P.Circuit (P.bd A)) (hA : 2 ≤ A.card) :
    ∃ δ ∈ A, P.Circuit (P.bd (A.erase δ)) := by
  obtain ⟨ω, hω⟩ := card_pos.1 (by omega : 0 < A.card)
  obtain ⟨δ, hδ, -, h⟩ := P.exists_erase_circuit_ne hc hA hω
  exact ⟨δ, hδ, h⟩

/-! ## The contact of a polygon with the previous ones is connected -/

/-- `p` joins `a` to `y`: the number of its edges at a vertex `w` is odd for `w = a` and `w = y`,
and even for the other vertices. If `a = y`, it is always even. -/
def Joins (p : Finset E) (a y : V) : Prop :=
  ∀ w, Even {e ∈ p | w ∈ P.ends e}.card ↔ (w = a ↔ w = y)

theorem joins_step {r p : Finset E} {a y y' : V} (hp : p ⊆ r) (h : P.Joins p a y) {e : E}
    (he : e ∈ r) (hy : y ∈ P.ends e) (hy' : y' ∈ P.ends e) : ∃ p' ⊆ r, P.Joins p' a y' := by
  by_cases hyy : y = y'
  · exact hyy ▸ ⟨p, hp, h⟩
  have hends : ∀ w, w ∈ P.ends e ↔ w = y ∨ w = y' := by
    intro w
    have : P.ends e = {y, y'} := (eq_of_subset_of_card_le (by
      intro v hv; rw [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
      (by rw [P.ends_card, card_pair hyy])).symm
    rw [this, mem_insert, mem_singleton]
  refine ⟨symmDiff p {e}, ?_, fun w => ?_⟩
  · intro g hg; rw [mem_symmDiff, mem_singleton] at hg
    rcases hg with hg | hg
    · exact hp hg.1
    · exact hg.1 ▸ he
  · rw [card_symmDiff_mod, h w, filter_singleton]
    by_cases h1 : w ∈ P.ends e
    · rw [if_pos h1, card_singleton]
      rcases (hends w).1 h1 with rfl | rfl <;> simp [hyy, Ne.symm hyy]
    · rw [if_neg h1]
      rw [hends w, not_or] at h1
      simp [h1.1, h1.2]

/-- Let `K` be a set of vertices. If each edge of `d` with an end in `K` has both ends in `K`,
these edges form an even set as soon as `d` is even. -/
theorem evenSet_of_closed {d : Finset E} (hd : P.EvenSet d) (K : V → Prop) [DecidablePred K]
    (hK : ∀ e ∈ d, ∀ y ∈ P.ends e, ∀ y' ∈ P.ends e, K y → K y') :
    P.EvenSet {e ∈ d | ∃ y ∈ P.ends e, K y} := by
  intro w
  by_cases hw : K w
  · have h : {e ∈ {e ∈ d | ∃ y ∈ P.ends e, K y} | w ∈ P.ends e} = {e ∈ d | w ∈ P.ends e} := by
      ext e; simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, w, h.2, hw⟩, h.2⟩⟩
    rw [h]; exact hd w
  · rw [filter_eq_empty_iff.2 fun e he hwe => ?_]
    · simp
    · obtain ⟨h1, y, hy, hKy⟩ := mem_filter.1 he
      exact hw (hK e h1 y hy w hwe hKy)

/-- Two vertices of a simple closed curve are joined by a part of it. -/
theorem Circuit.exists_joins {z : Finset E} (hz : P.Circuit z) {a b : V}
    (ha : ∃ e ∈ z, a ∈ P.ends e) (hb : ∃ e ∈ z, b ∈ P.ends e) : ∃ p ⊆ z, P.Joins p a b := by
  classical
  have h1 := P.evenSet_of_closed hz.2.1 (fun y => ∃ p ⊆ z, P.Joins p a y)
    fun e he y hy y' hy' ⟨p, hp, h⟩ => P.joins_step hp h he hy hy'
  obtain ⟨e, he, hae⟩ := ha
  obtain ⟨g, hg, hbg⟩ := hb
  rcases hz.2.2 _ (filter_subset _ _) h1 with h2 | h2
  · refine absurd (h2 ▸ mem_filter.2 ⟨he, a, hae, ∅, empty_subset _, fun w => ?_⟩) (notMem_empty e)
    simp
  · obtain ⟨-, y, hy, p, hp, h⟩ := mem_filter.1 (h2 ▸ hg)
    exact P.joins_step hp h hg hy hbg

/-- The number of vertices of odd degree is not one. -/
theorem not_odd_once (q : Finset E) {a : V} (ha : ∃ e ∈ q, a ∈ P.ends e)
    (h : ∀ w, (∃ e ∈ q, w ∈ P.ends e) → (Even {e ∈ q | w ∈ P.ends e}.card ↔ w ≠ a)) : False := by
  have hd : ∑ y ∈ q.biUnion P.ends, {e ∈ q | y ∈ P.ends e}.card =
      ∑ e ∈ q, {y ∈ q.biUnion P.ends | y ∈ P.ends e}.card := by
    simp_rw [card_filter]; exact sum_comm
  have h1 : Even (∑ e ∈ q, {y ∈ q.biUnion P.ends | y ∈ P.ends e}.card) := by
    refine even_sum _ fun e he => ?_
    have : {y ∈ q.biUnion P.ends | y ∈ P.ends e} = P.ends e := by
      ext y; rw [mem_filter, mem_biUnion]
      exact ⟨fun h => h.2, fun h => ⟨⟨e, he, h⟩, h⟩⟩
    rw [this, P.ends_card]; exact even_two
  have ha' : a ∈ q.biUnion P.ends := mem_biUnion.2 ha
  rw [← hd, ← add_sum_erase _ _ ha', Nat.even_add] at h1
  have h2 : Even (∑ y ∈ (q.biUnion P.ends).erase a, {e ∈ q | y ∈ P.ends e}.card) :=
    even_sum _ fun y hy => (h y (mem_biUnion.1 (mem_of_mem_erase hy))).2 (ne_of_mem_erase hy)
  exact (h a ha).1 (h1.2 h2) rfl

/-- The edges of `δ` that belong to a polygon of `A`. -/
noncomputable def contact (A : Finset F) (δ : F) : Finset E := by
  classical
  exact (P.edges δ).filter fun e => ∃ φ ∈ A, e ∈ P.edges φ

theorem mem_contact {A : Finset F} {δ : F} {e : E} :
    e ∈ P.contact A δ ↔ e ∈ P.edges δ ∧ ∃ φ ∈ A, e ∈ P.edges φ := by
  classical
  simp [contact]

/-- A set of edges is connected if it is not the union of two nonempty parts without a common
vertex. -/
def ConnectedEdges (p : Finset E) : Prop :=
  ∀ q ⊆ p, q.Nonempty → q ≠ p → ∃ e ∈ q, ∃ g ∈ p, g ∉ q ∧ ∃ x, x ∈ P.ends e ∧ x ∈ P.ends g

/-- The boundary of a polygon is connected. -/
theorem connectedEdges_edges (δ : F) : P.ConnectedEdges (P.edges δ) := by
  classical
  intro q hq hne hqp
  by_contra! hno
  have h1 := P.evenSet_of_closed (P.evenSet_edges δ) (fun y => ∃ e ∈ q, y ∈ P.ends e)
    fun g hg y hy y' hy' ⟨e, he, hye⟩ => by
      by_cases h : g ∈ q
      · exact ⟨g, h, hy'⟩
      · exact absurd hy (hno e he g hg h y hye)
  obtain ⟨e, he⟩ := hne
  have h2 : ∃ y, y ∈ P.ends e := card_pos.1 (by rw [P.ends_card]; exact two_pos)
  rcases P.polygon δ _ (filter_subset _ _) h1 with h3 | h3
  · obtain ⟨y, hy⟩ := h2
    exact notMem_empty e (h3 ▸ mem_filter.2 ⟨hq he, y, hy, e, he, hy⟩)
  · refine hqp (subset_antisymm hq fun g hg => ?_)
    obtain ⟨-, y, hy, e', he', hye'⟩ := mem_filter.1 (h3 ▸ hg)
    by_contra h
    exact hno e' he' g hg h y hye' hy

theorem bd_eq_symmDiff_erase {A : Finset F} {δ : F} (hδ : δ ∈ A) :
    P.bd A = symmDiff (P.bd (A.erase δ)) (P.edges δ) := by
  rw [erase_eq_symmDiff hδ, bd_symmDiff, bd_singleton, symmDiff_assoc, symmDiff_self]
  exact (symmDiff_bot _).symm

/-- **The contact is connected.** If `A` and `A \ {δ}` are bounded by simple closed curves, the
edges common to `δ` and `A \ {δ}` form a connected set. This uses that closed curves bound: it
fails on a torus. -/
theorem connectedEdges_contact {A : Finset F} {δ : F} (hδ : δ ∈ A) (hc : P.Circuit (P.bd A))
    (hc' : P.Circuit (P.bd (A.erase δ))) : P.ConnectedEdges (P.contact (A.erase δ) δ) := by
  classical
  intro q hqp hne hqne
  by_contra! hno
  set A' := A.erase δ with hA'
  set c := P.bd A' with hcdef
  set d := P.edges δ with hd
  set p := P.contact A' δ with hp
  have hδA' : δ ∉ A' := notMem_erase δ A
  have hpc : ∀ e, e ∈ p ↔ e ∈ d ∧ e ∈ c := by
    intro e
    rw [hp, mem_contact, hcdef, mem_bd]
    constructor
    · rintro ⟨h1, φ, h2, h3⟩; exact ⟨h1, φ, h2, δ, hδA', h3, h1⟩
    · rintro ⟨h1, φ, h2, -, -, h3, -⟩; exact ⟨h1, φ, h2, h3⟩
  have hbdA : P.bd A = symmDiff c d := P.bd_eq_symmDiff_erase hδ
  -- an arc of the boundary of `δ`, outside the contact, from `q` to the rest of the contact
  obtain ⟨a, ⟨ea, hea, haq⟩, b, ⟨eb, heb, hbq⟩, r, hr, hrj⟩ : ∃ a, (∃ e ∈ q, a ∈ P.ends e) ∧ ∃ b,
      (∃ e ∈ p \ q, b ∈ P.ends e) ∧ ∃ r ⊆ d \ p, P.Joins r a b := by
    by_contra! hno'
    have h1 := P.evenSet_of_closed (P.evenSet_edges δ)
      (fun y => ∃ a, (∃ e ∈ q, a ∈ P.ends e) ∧ ∃ r ⊆ d \ p, P.Joins r a y)
      fun g hg y hy y' hy' ⟨a, ha, r, hr, h⟩ => by
        by_cases hgp : g ∈ p
        · by_cases hgq : g ∈ q
          · exact ⟨y', ⟨g, hgq, hy'⟩, ∅, empty_subset _, fun w => by simp⟩
          · exact absurd h (hno' a ha y ⟨g, mem_sdiff.2 ⟨hgp, hgq⟩, hy⟩ r hr)
        · obtain ⟨r', h2, h3⟩ := P.joins_step hr h (mem_sdiff.2 ⟨hg, hgp⟩) hy hy'
          exact ⟨a, ha, r', h2, h3⟩
    have hempty : ∀ y, P.Joins ∅ y y := fun y w => by simp
    rcases P.polygon δ _ (filter_subset _ _) h1 with h2 | h2
    · obtain ⟨e, he⟩ := hne
      obtain ⟨y, hy⟩ : ∃ y, y ∈ P.ends e := card_pos.1 (by rw [P.ends_card]; exact two_pos)
      exact notMem_empty e (h2 ▸ mem_filter.2 ⟨((hpc e).1 (hqp he)).1, y, hy, y, ⟨e, he, hy⟩, ∅,
        empty_subset _, hempty y⟩)
    · obtain ⟨g, hg, hgq⟩ := exists_of_ssubset (hqp.ssubset_of_ne hqne)
      have h3 : g ∈ P.edges δ := ((hpc g).1 hg).1
      rw [← h2] at h3
      obtain ⟨-, y, hy, a, ha, r, hr, h⟩ := mem_filter.1 h3
      exact hno' a ha y ⟨g, mem_sdiff.2 ⟨hg, hgq⟩, hy⟩ r hr h
  have hab : a ≠ b := by
    rintro rfl
    exact hno ea hea eb (mem_sdiff.1 heb).1 (mem_sdiff.1 heb).2 a haq hbq
  have hrc : ∀ e ∈ r, e ∉ c := fun e he h =>
    (mem_sdiff.1 (hr he)).2 ((hpc e).2 ⟨(mem_sdiff.1 (hr he)).1, h⟩)
  -- the contradiction, when the part of `c` bounds with `r` a set disjoint from `A'`
  have key : ∀ c₁ ⊆ c, P.Joins c₁ a b → ∀ X, P.bd X = symmDiff r c₁ → δ ∉ X → A' ∩ X = ∅ →
      False := by
    intro c₁ hc₁ hj X hX hδX hdisj
    have h1 : ∀ e ∈ p, e ∉ c₁ := by
      intro e he hec₁
      obtain ⟨h2, h3⟩ := (hpc e).1 he
      have h4 : e ∈ P.bd X := by
        rw [hX, mem_symmDiff]; exact Or.inr ⟨hec₁, fun h => hrc e h h3⟩
      obtain ⟨φ, hφ, h5⟩ := (P.mem_contact.1 he).2
      obtain ⟨x, hx, -, -, h6, -⟩ := P.mem_bd.1 h4
      obtain ⟨φ', ψ', -, hf⟩ := P.two_faces e
      have hφδ : φ ≠ δ := fun h => hδA' (h ▸ hφ)
      have : x = φ ∨ x = δ := by
        rcases (hf φ).1 h5 with rfl | rfl <;> rcases (hf δ).1 h2 with h7 | h7 <;>
          rcases (hf x).1 h6 with rfl | rfl <;> tauto
      rcases this with rfl | rfl
      · exact notMem_empty x (hdisj ▸ mem_inter.2 ⟨hφ, hx⟩)
      · exact hδX hx
    have h2 : symmDiff r c₁ ⊆ P.bd A := by
      intro e he
      rw [hbdA, mem_symmDiff]
      rw [mem_symmDiff] at he
      rcases he with he | he
      · exact Or.inr ⟨(mem_sdiff.1 (hr he.1)).1, hrc e he.1⟩
      · exact Or.inl ⟨hc₁ he.1, fun h => h1 e ((hpc e).2 ⟨h, hc₁ he.1⟩) he.1⟩
    have hz : P.EvenSet (symmDiff r c₁) := fun w => by
      rw [card_symmDiff_mod, hrj w, hj w]
    have hrne : r.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      exact hab (((hrj a).1 (by simp)).1 rfl)
    rcases hc.2.2 _ h2 hz with h3 | h3
    · obtain ⟨e, he⟩ := hrne
      exact notMem_empty e (h3 ▸ mem_symmDiff.2 (Or.inl ⟨he, fun h => hrc e he (hc₁ h)⟩))
    · -- then `r` is the whole complement of the contact in the boundary of `δ`
      have h4 : ∀ e, e ∈ d → e ∉ p → e ∈ r := by
        intro e he hep
        have h5 : e ∉ c := fun h => hep ((hpc e).2 ⟨he, h⟩)
        have h6 : e ∈ P.bd A := by rw [hbdA, mem_symmDiff]; exact Or.inr ⟨he, h5⟩
        rw [← h3, mem_symmDiff] at h6
        rcases h6 with h6 | h6
        · exact h6.1
        · exact absurd (hc₁ h6.1) h5
      have h5 : p = symmDiff d r := by
        ext e; rw [mem_symmDiff]
        constructor
        · exact fun h => Or.inl ⟨((hpc e).1 h).1, fun h' => (mem_sdiff.1 (hr h')).2 h⟩
        · rintro (h | h)
          · by_contra h'; exact h.2 (h4 e h.1 h')
          · exact absurd (mem_sdiff.1 (hr h.1)).1 h.2
      refine P.not_odd_once q ⟨ea, hea, haq⟩ fun w ⟨e, he, hwe⟩ => ?_
      have h6 : {e ∈ q | w ∈ P.ends e} = {e ∈ p | w ∈ P.ends e} := by
        ext g; rw [mem_filter, mem_filter]
        exact ⟨fun h => ⟨hqp h.1, h.2⟩, fun h => ⟨by_contra fun h' => hno e he g h.1 h' w hwe h.2,
          h.2⟩⟩
      have hwb : w ≠ b := by
        rintro rfl
        exact hno e he eb (mem_sdiff.1 heb).1 (mem_sdiff.1 heb).2 w hwe hbq
      rw [h6, h5, card_symmDiff_mod, hrj w]
      have h7 := P.evenSet_edges δ w
      rw [← hd] at h7
      simp only [h7, true_iff, hwb, iff_false, ne_eq]
  obtain ⟨c₁, hc₁, hj⟩ := Circuit.exists_joins P hc' ⟨ea, ((hpc ea).1 (hqp hea)).2, haq⟩
    ⟨eb, ((hpc eb).1 (mem_sdiff.1 heb).1).2, hbq⟩
  obtain ⟨X, hX, hδX⟩ := P.exists_bd (z := symmDiff r c₁)
    (fun w => by rw [card_symmDiff_mod, hrj w, hj w]) δ
  -- `A'` is contained in `X` or disjoint from `X`
  have hY : P.bd (A' ∩ X) ⊆ c := by
    intro e he
    obtain ⟨φ, hφ, ψ, hψ, h1, h2⟩ := P.mem_bd.1 he
    rw [mem_inter] at hφ hψ
    by_cases hψA : ψ ∈ A'
    · have h3 : e ∈ symmDiff r c₁ := by
        rw [← hX]; exact P.mem_bd.2 ⟨φ, hφ.2, ψ, fun h => hψ ⟨hψA, h⟩, h1, h2⟩
      rcases mem_symmDiff.1 h3 with h3 | h3
      · exfalso
        have h4 := (mem_sdiff.1 (hr h3.1)).1
        obtain ⟨φ', ψ', -, hf⟩ := P.two_faces e
        have h5 : φ ≠ ψ := fun h => hψ (h ▸ hφ)
        have h6 : δ = φ ∨ δ = ψ := by
          rcases (hf φ).1 h1 with rfl | rfl <;> rcases (hf ψ).1 h2 with rfl | rfl <;>
            rcases (hf δ).1 h4 with h7 | h7 <;> tauto
        rcases h6 with h6 | h6
        · exact hδA' (h6 ▸ hφ.1)
        · exact hδA' (h6 ▸ hψA)
      · exact hc₁ h3.1
    · exact P.mem_bd.2 ⟨φ, hφ.1, ψ, hψA, h1, h2⟩
  have hδY : δ ∉ A' ∩ X := fun h => hδX (mem_inter.1 h).2
  rcases hc'.2.2 _ hY (P.evenSet_bd _) with h | h
  · rcases P.bd_eq_empty h with h | h
    · exact key c₁ hc₁ hj X hX hδX h
    · exact hδY (h ▸ mem_univ δ)
  · -- replace `c₁` by the other part of `c`, and `X` by its symmetric difference with `A'`
    have h1 : A' ∩ X = A' := P.eq_of_bd_eq h hδY hδA'
    refine key (symmDiff c c₁) ?_ ?_ (symmDiff X A') ?_ ?_ ?_
    · intro e he
      rcases mem_symmDiff.1 he with he | he
      · exact he.1
      · exact hc₁ he.1
    · intro w; rw [card_symmDiff_mod, hj w]
      simp [hc'.2.1 w]
    · rw [bd_symmDiff, hX, symmDiff_assoc, symmDiff_comm c₁]
    · rw [mem_symmDiff]; tauto
    · ext φ
      rw [mem_inter, mem_symmDiff]
      have h2 : φ ∈ A' → φ ∈ X := fun h => (mem_inter.1 (h1.symm ▸ h)).2
      simp only [notMem_empty, iff_false]
      tauto

/-! ## The order -/

/-- `δ` meets the polygons of `A` along a chain of edges: its contact with them is a nonempty and
connected set of edges, and every vertex of `δ` that belongs to a polygon of `A` is an end of an
edge of this contact. -/
def Attach (A : Finset F) (δ : F) : Prop :=
  ((∃ e ∈ P.edges δ, ∃ φ ∈ A, e ∈ P.edges φ) ∧
    ∀ x, (∃ e ∈ P.edges δ, x ∈ P.ends e) → (∃ φ ∈ A, ∃ e ∈ P.edges φ, x ∈ P.ends e) →
      ∃ e ∈ P.edges δ, x ∈ P.ends e ∧ ∃ φ ∈ A, e ∈ P.edges φ) ∧
    P.ConnectedEdges (P.contact A δ)

/-- `δ` can be added to `A \ {δ}` if both sets are bounded by simple closed curves. -/
theorem attach_erase {A : Finset F} (hc : P.Circuit (P.bd A)) {δ : F} (hδ : δ ∈ A)
    (hA : (A.erase δ).Nonempty) (hc' : P.Circuit (P.bd (A.erase δ))) :
    P.Attach (A.erase δ) δ := by
  refine ⟨?_, P.connectedEdges_contact hδ hc hc'⟩
  constructor
  · by_contra! hno
    have hsub : P.edges δ ⊆ P.bd A := by
      intro e he
      obtain ⟨φ, ψ, hne, hf⟩ := P.two_faces e
      obtain ⟨χ, hχ, hχe⟩ : ∃ χ, χ ≠ δ ∧ e ∈ P.edges χ := by
        rcases (hf δ).1 he with rfl | rfl
        · exact ⟨ψ, hne.symm, (hf ψ).2 (Or.inr rfl)⟩
        · exact ⟨φ, hne, (hf φ).2 (Or.inl rfl)⟩
      exact P.mem_bd.2 ⟨δ, hδ, χ, fun h => hno e he χ (mem_erase.2 ⟨hχ, h⟩) hχe, he, hχe⟩
    rcases hc.2.2 _ hsub (P.evenSet_edges δ) with h | h
    · exact (P.edges_nonempty δ).ne_empty h
    · have h1 : P.bd (A.erase δ) = ∅ := by
        rw [erase_eq_symmDiff hδ, bd_symmDiff, bd_singleton, h, symmDiff_self]; rfl
      rcases P.bd_eq_empty h1 with h2 | h2
      · exact hA.ne_empty h2
      · exact notMem_erase δ A (h2 ▸ mem_univ δ)
  · rintro x hx ⟨φ₀, hφ₀, e₀, he₀, hx₀⟩
    by_contra! hno
    -- the edges of `δ` at `x` are all the edges of `∂A` at `x`
    have h1 : {e ∈ P.edges δ | x ∈ P.ends e} ⊆ {e ∈ P.bd A | x ∈ P.ends e} := by
      intro e he
      rw [mem_filter] at he ⊢
      refine ⟨?_, he.2⟩
      obtain ⟨φ, ψ, hne, hf⟩ := P.two_faces e
      obtain ⟨χ, hχ, hχe⟩ : ∃ χ, χ ≠ δ ∧ e ∈ P.edges χ := by
        rcases (hf δ).1 he.1 with rfl | rfl
        · exact ⟨ψ, hne.symm, (hf ψ).2 (Or.inr rfl)⟩
        · exact ⟨φ, hne, (hf φ).2 (Or.inl rfl)⟩
      exact P.mem_bd.2 ⟨δ, hδ, χ, fun h => hno e he.1 he.2 χ (mem_erase.2 ⟨hχ, h⟩) hχe, he.1, hχe⟩
    have h2 := eq_of_subset_of_card_le h1
      (by rw [P.two_edges δ x hx]; exact Circuit.card_le_two P hc x)
    -- the polygons of `A \ {δ}` at `x` form a union of cycles around `x`
    classical
    have hclosed : ∀ e, x ∈ P.ends e → ∀ φ ∈ (A.erase δ).filter fun φ => ∃ e ∈ P.edges φ,
        x ∈ P.ends e, ∀ ψ, e ∈ P.edges φ → e ∈ P.edges ψ →
        ψ ∈ (A.erase δ).filter fun φ => ∃ e ∈ P.edges φ, x ∈ P.ends e := by
      intro e hxe φ hφ ψ h3 h4
      rw [mem_filter] at hφ ⊢
      refine ⟨mem_erase.2 ⟨?_, ?_⟩, e, h4, hxe⟩
      · rintro rfl
        exact hno e h4 hxe φ hφ.1 h3
      · by_contra hψ
        have h5 : e ∈ {e ∈ P.edges δ | x ∈ P.ends e} := by
          rw [h2, mem_filter]
          exact ⟨P.mem_bd.2 ⟨φ, mem_of_mem_erase hφ.1, ψ, hψ, h3, h4⟩, hxe⟩
        exact hno e (mem_filter.1 h5).1 hxe φ hφ.1 h3
    rcases P.link x _ (fun φ hφ => (mem_filter.1 hφ).2) hclosed with h | h
    · exact notMem_empty φ₀ (h ▸ mem_filter.2 ⟨hφ₀, e₀, he₀, hx₀⟩)
    · exact notMem_erase δ A (mem_filter.1 (h δ hx)).1

/-- The polygons of the list are added from the last one to the first one, and each new polygon
meets the previous ones along edges only. -/
def Ordered : List F → Prop
  | [] => True
  | δ :: l => Ordered l ∧ δ ∉ l ∧ (l ≠ [] → P.Attach l.toFinset δ)

theorem exists_ordered_of_circuit (n : ℕ) : ∀ A : Finset F, A.card = n + 1 → P.Circuit (P.bd A) →
    ∃ l, P.Ordered l ∧ l.toFinset = A := by
  induction n with
  | zero =>
    intro A hA _
    obtain ⟨δ, rfl⟩ := card_eq_one.1 hA
    exact ⟨[δ], ⟨trivial, by simp, by simp⟩, by simp⟩
  | succ n ih =>
    intro A hA hc
    obtain ⟨δ, hδ, hc'⟩ := P.exists_erase_circuit hc (by omega)
    have hcard : (A.erase δ).card = n + 1 := by rw [card_erase_of_mem hδ]; omega
    obtain ⟨l, hl, hlA⟩ := ih _ hcard hc'
    refine ⟨δ :: l, ⟨hl, fun h => ?_, fun _ => ?_⟩, ?_⟩
    · exact notMem_erase δ A (hlA ▸ List.mem_toFinset.2 h)
    · rw [hlA]; exact P.attach_erase hc hδ (card_pos.1 (by omega)) hc'
    · rw [List.toFinset_cons, hlA, insert_erase hδ]

/-- **The polygons of a cellulated sphere can be ordered such that each new polygon meets the
previous ones along a chain of edges.** The chain is the whole boundary for the last polygon. This
is the ordering in the proof of Lemma 4.5 of [v2]. -/
theorem exists_order [Nonempty F] : ∃ l, P.Ordered l ∧ ∀ δ, δ ∈ l := by
  obtain ⟨δ⟩ := ‹Nonempty F›
  -- the last polygon
  have hne : ({δ}ᶜ : Finset F).Nonempty := by
    obtain ⟨e, he⟩ := P.edges_nonempty δ
    obtain ⟨φ, ψ, hne, hf⟩ := P.two_faces e
    rcases (hf δ).1 he with rfl | rfl
    · exact ⟨ψ, by simpa using hne.symm⟩
    · exact ⟨φ, by simpa using hne⟩
  have hc : P.Circuit (P.bd {δ}ᶜ) := by
    rw [bd_compl, bd_singleton]
    exact ⟨P.edges_nonempty δ, P.evenSet_edges δ, P.polygon δ⟩
  obtain ⟨l, hl, hlA⟩ := P.exists_ordered_of_circuit (({δ}ᶜ : Finset F).card - 1) _
    (by have := card_pos.2 hne; omega) hc
  have hmem : ∀ φ, φ ∈ l ↔ φ ≠ δ := fun φ => by
    rw [← List.mem_toFinset, hlA, mem_compl, mem_singleton]
  have hother : ∀ e ∈ P.edges δ, ∃ φ ∈ l.toFinset, e ∈ P.edges φ := by
    intro e he
    obtain ⟨φ, ψ, hne, hf⟩ := P.two_faces e
    rcases (hf δ).1 he with rfl | rfl
    · exact ⟨ψ, List.mem_toFinset.2 ((hmem ψ).2 hne.symm), (hf ψ).2 (Or.inr rfl)⟩
    · exact ⟨φ, List.mem_toFinset.2 ((hmem φ).2 hne), (hf φ).2 (Or.inl rfl)⟩
  have hcont : P.contact l.toFinset δ = P.edges δ := by
    ext e; rw [mem_contact]; exact ⟨fun h => h.1, fun h => ⟨h, hother e h⟩⟩
  refine ⟨δ :: l, ⟨hl, fun h => (hmem δ).1 h rfl, fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩, fun φ => ?_⟩
  · obtain ⟨e, he⟩ := P.edges_nonempty δ
    exact ⟨e, he, hother e he⟩
  · rintro x ⟨e, he, hx⟩ -
    exact ⟨e, he, hx, hother e he⟩
  · rw [hcont]; exact P.connectedEdges_edges δ
  · by_cases h : φ = δ
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((hmem φ).2 h)

end PolySphere

end DetCofPos
