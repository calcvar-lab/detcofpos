import DetCofPos.Sel.EulerRank
import DetCofPos.PolygonOrder

/-!
# The barycentric subdivision of a `PolySphere`

The triangles of the subdivision are the flags: a vertex `v`, an edge `e` and a polygon `f` with
`v ∈ e ⊆ f`. If `V - E + F ≥ 2`, they form a `PolySphere`: `flagSphere`.

This is a part of step (B5) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Finset

namespace DetCofPos

/-- **Every cycle bounds**, for the incidence structure of a connected closed surface with
`V - E + F ≥ 2`. -/
theorem bounds_of_count {F E V : Type*} [Fintype F] [Fintype E] [Fintype V]
    [DecidableEq V] (edges : F → Finset E) (ends : E → Finset V)
    (ends_card : ∀ e, (ends e).card = 2)
    (two_faces : ∀ e, ∃ φ ψ, φ ≠ ψ ∧ ∀ δ, e ∈ edges δ ↔ δ = φ ∨ δ = ψ)
    (two_edges : ∀ δ x, (∃ e ∈ edges δ, x ∈ ends e) → {e ∈ edges δ | x ∈ ends e}.card = 2)
    (connected : ∀ A : Finset F, (∀ e, ∀ φ ∈ A, ∀ ψ, e ∈ edges φ → e ∈ edges ψ → ψ ∈ A) →
      A = ∅ ∨ A = univ)
    (vconn : ∀ g : V → ZMod 2, (∀ e, ∀ x ∈ ends e, ∀ y ∈ ends e, g x = g y) → ∀ x y, g x = g y)
    (hχ : Fintype.card E + 2 ≤ Fintype.card V + Fintype.card F) (z : Finset E)
    (hz : ∀ x, Even {e ∈ z | x ∈ ends e}.card) :
    ∃ A : Finset F, ∀ e, e ∈ z ↔ ∃ φ ∈ A, ∃ ψ ∉ A, e ∈ edges φ ∧ e ∈ edges ψ := by
  classical
  have zo : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have eq2 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have add : ∀ a b : ZMod 2, a + b = 1 → (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1) := by decide
  have add' : ∀ a b : ZMod 2, a = 1 → b ≠ 1 → a + b = 1 := by decide
  let P : Matrix V E (ZMod 2) := Matrix.of fun x e => if x ∈ ends e then 1 else 0
  let R : Matrix E F (ZMod 2) := Matrix.of fun e f => if e ∈ edges f then 1 else 0
  have hR : ∀ (f : F → ZMod 2) e φ ψ, φ ≠ ψ → e ∈ edges φ → e ∈ edges ψ →
      R.mulVec f e = f φ + f ψ := by
    intro f e φ ψ hne h1 h2
    obtain ⟨a, b, -, hab⟩ := two_faces e
    have e1 : (univ.filter fun δ => e ∈ edges δ) = {φ, ψ} := by
      have a1 := (hab φ).1 h1
      have a2 := (hab ψ).1 h2
      ext δ
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hab]
      rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl
      · exact absurd rfl hne
      · exact Iff.rfl
      · exact or_comm
      · exact absurd rfl hne
    simp only [Matrix.mulVec, dotProduct, R, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← sum_filter, e1, sum_pair hne]
  obtain ⟨f, hf⟩ : ∃ f, R.mulVec f = fun e => if e ∈ z then 1 else 0 := by
    refine surface_exact P R ?_ ?_ ?_ hχ ?_
    · ext x f
      simp only [Matrix.mul_apply, P, R, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        Matrix.zero_apply]
      rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have e1 : (filter (fun e => e ∈ edges f) (filter (fun e => x ∈ ends e) univ)) =
          {e ∈ edges f | x ∈ ends e} := by ext e; simp [and_comm]
      rw [e1]
      by_cases h : ∃ e ∈ edges f, x ∈ ends e
      · rw [two_edges f x h]; rfl
      · rw [filter_eq_empty_iff.2 fun e he hx => h ⟨e, he, hx⟩]; rfl
    · intro f hf
      rcases connected (univ.filter fun φ => f φ = 1) (fun e φ hφ ψ h1 h2 => by
        by_cases h : φ = ψ
        · exact h ▸ hφ
        have h3 := hR f e φ ψ h h1 h2
        rw [hf] at h3
        rw [mem_filter] at hφ ⊢
        exact ⟨mem_univ _, (eq2 _ _ h3.symm).symm.trans hφ.2⟩) with h | h
      · refine Or.inl (funext fun φ => (zo _).resolve_right fun h1 => ?_)
        have : φ ∈ (univ.filter fun φ => f φ = 1) := mem_filter.2 ⟨mem_univ _, h1⟩
        rw [h] at this; exact notMem_empty _ this
      · refine Or.inr (funext fun φ => ?_)
        have := mem_univ φ
        rw [← h] at this
        exact (mem_filter.1 this).2
    · intro g hg
      have h1 := vconn g fun e x hx y hy => by
        by_cases hxy : x = y
        · rw [hxy]
        have h2 := congrFun hg e
        have h3 : ends e = {x, y} := (eq_of_subset_of_card_le (by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption) (by rw [ends_card, card_pair hxy])).symm
        simp only [Matrix.mulVec, dotProduct, P, Matrix.transpose_apply, Matrix.of_apply, ite_mul,
          one_mul, zero_mul, Pi.zero_apply] at h2
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, h3, sum_pair hxy] at h2
        exact eq2 _ _ h2
      by_cases h : ∃ x, g x = 1
      · obtain ⟨x, hx⟩ := h
        exact Or.inr (funext fun y => (h1 y x).trans hx)
      · exact Or.inl (funext fun y => (zo _).resolve_right fun h' => h ⟨y, h'⟩)
    · ext x
      simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        Pi.zero_apply]
      rw [← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have e1 : (filter (fun e => e ∈ z) (filter (fun e => x ∈ ends e) univ)) =
          {e ∈ z | x ∈ ends e} := by ext e; simp [and_comm]
      rw [e1]
      exact (ZMod.natCast_eq_zero_iff_even).2 (hz x)
  refine ⟨univ.filter fun φ => f φ = 1, fun e => ?_⟩
  obtain ⟨φ, ψ, hne, h⟩ := two_faces e
  have h1 := (h φ).2 (Or.inl rfl)
  have h2 := (h ψ).2 (Or.inr rfl)
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro he
    have h3 := hR f e φ ψ hne h1 h2
    rw [hf] at h3
    beta_reduce at h3
    rw [if_pos he] at h3
    rcases add _ _ h3.symm with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨φ, a, ψ, b, h1, h2⟩
    · exact ⟨ψ, a, φ, b, h2, h1⟩
  · rintro ⟨φ', a, ψ', b, h1', h2'⟩
    have h3 := hR f e φ' ψ' (fun e => b (e ▸ a)) h1' h2'
    rw [hf, add' _ _ a b] at h3
    beta_reduce at h3
    by_contra hcon
    rw [if_neg hcon] at h3
    exact zero_ne_one h3

namespace PolySphere

variable {F E V : Type*} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
  [DecidableEq V] (P : PolySphere F E V)

/-- The flags. -/
abbrev Flag := {t : V × E × F // t.1 ∈ P.ends t.2.1 ∧ t.2.1 ∈ P.edges t.2.2}

/-- The pairs (vertex, edge). -/
abbrev FlVE := {t : V × E // t.1 ∈ P.ends t.2}

/-- The pairs (edge, polygon). -/
abbrev FlEF := {t : E × F // t.1 ∈ P.edges t.2}

/-- The pairs (vertex, polygon). -/
abbrev FlVF := {t : V × F // ∃ e ∈ P.edges t.2, t.1 ∈ P.ends e}

/-- The edges of the subdivision. -/
abbrev FlEdge := P.FlVE ⊕ P.FlEF ⊕ P.FlVF

/-- The three edges of a flag. -/
def flEdges (t : P.Flag) : Finset P.FlEdge :=
  {Sum.inl ⟨(t.1.1, t.1.2.1), t.2.1⟩, Sum.inr (Sum.inl ⟨(t.1.2.1, t.1.2.2), t.2.2⟩),
    Sum.inr (Sum.inr ⟨(t.1.1, t.1.2.2), _, t.2.2, t.2.1⟩)}

/-- The two ends of an edge of the subdivision. -/
def flEnds : P.FlEdge → Finset (V ⊕ E ⊕ F)
  | Sum.inl t => {Sum.inl t.1.1, Sum.inr (Sum.inl t.1.2)}
  | Sum.inr (Sum.inl t) => {Sum.inr (Sum.inl t.1.1), Sum.inr (Sum.inr t.1.2)}
  | Sum.inr (Sum.inr t) => {Sum.inl t.1.1, Sum.inr (Sum.inr t.1.2)}

theorem mem_flEdges_ve {t : P.Flag} {u : P.FlVE} :
    Sum.inl u ∈ P.flEdges t ↔ t.1.1 = u.1.1 ∧ t.1.2.1 = u.1.2 := by
  obtain ⟨⟨v, e⟩, hu⟩ := u
  simp only [flEdges, mem_insert, mem_singleton, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq,
    reduceCtorEq, or_false]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

theorem mem_flEdges_ef {t : P.Flag} {u : P.FlEF} :
    Sum.inr (Sum.inl u) ∈ P.flEdges t ↔ t.1.2.1 = u.1.1 ∧ t.1.2.2 = u.1.2 := by
  obtain ⟨⟨v, e⟩, hu⟩ := u
  simp only [flEdges, mem_insert, mem_singleton, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq,
    Prod.mk.injEq, reduceCtorEq, or_false, false_or]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

theorem mem_flEdges_vf {t : P.Flag} {u : P.FlVF} :
    Sum.inr (Sum.inr u) ∈ P.flEdges t ↔ t.1.1 = u.1.1 ∧ t.1.2.2 = u.1.2 := by
  obtain ⟨⟨v, e⟩, hu⟩ := u
  simp only [flEdges, mem_insert, mem_singleton, Sum.inr.injEq, Subtype.mk.injEq,
    Prod.mk.injEq, reduceCtorEq, false_or]
  exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- The two ends of an edge. -/
theorem exists_ends (e : E) : ∃ a b, a ≠ b ∧ P.ends e = {a, b} := card_eq_two.1 (P.ends_card e)

theorem fl_two_faces (e : P.FlEdge) : ∃ φ ψ : P.Flag, φ ≠ ψ ∧
    ∀ δ, e ∈ P.flEdges δ ↔ δ = φ ∨ δ = ψ := by
  rcases e with ⟨⟨v, e⟩, hv⟩ | ⟨⟨e, f⟩, he⟩ | ⟨⟨v, f⟩, hx⟩
  · obtain ⟨φ, ψ, hne, h⟩ := P.two_faces e
    refine ⟨⟨(v, e, φ), hv, (h _).2 (Or.inl rfl)⟩, ⟨(v, e, ψ), hv, (h _).2 (Or.inr rfl)⟩,
      fun h' => hne (by simpa using h'), fun δ => ?_⟩
    obtain ⟨⟨v', e', f'⟩, h1, h2⟩ := δ
    rw [mem_flEdges_ve]
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ((h f').1 h2).imp (fun h => ⟨rfl, rfl, h⟩) fun h => ⟨rfl, rfl, h⟩
    · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
  · obtain ⟨a, b, hab, h⟩ := P.exists_ends e
    refine ⟨⟨(a, e, f), by rw [h]; simp, he⟩, ⟨(b, e, f), by rw [h]; simp, he⟩,
      fun h' => hab (by simpa using h'), fun δ => ?_⟩
    obtain ⟨⟨v', e', f'⟩, h1, h2⟩ := δ
    rw [mem_flEdges_ef]
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp only [h, mem_insert, mem_singleton] at h1
      exact h1.imp (fun h => ⟨h, rfl, rfl⟩) fun h => ⟨h, rfl, rfl⟩
    · rintro (h | h) <;> exact h.2
  · obtain ⟨a, b, hab, h⟩ := card_eq_two.1 (P.two_edges f v hx)
    have ha : a ∈ P.edges f ∧ v ∈ P.ends a := mem_filter.1 (h ▸ mem_insert_self a {b})
    have hb : b ∈ P.edges f ∧ v ∈ P.ends b := by
      have : b ∈ ({a, b} : Finset E) := by simp
      rw [← h] at this
      exact mem_filter.1 this
    refine ⟨⟨(v, a, f), ha.2, ha.1⟩, ⟨(v, b, f), hb.2, hb.1⟩,
      fun h' => hab (by simpa using h'), fun δ => ?_⟩
    obtain ⟨⟨v', e', f'⟩, h1, h2⟩ := δ
    rw [mem_flEdges_vf]
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      have : e' ∈ ({a, b} : Finset E) := h ▸ mem_filter.2 ⟨h2, h1⟩
      simp only [mem_insert, mem_singleton] at this
      exact this.imp (fun h => ⟨rfl, h, rfl⟩) fun h => ⟨rfl, h, rfl⟩
    · rintro (h | h) <;> exact ⟨h.1, h.2.2⟩

/-- The flags of a polygon: a set that contains one of them and is stable by the two moves inside
the polygon contains all of them. -/
theorem fl_polygon (f : F) (Q : V → E → Prop)
    (h1 : ∀ e ∈ P.edges f, ∀ v ∈ P.ends e, ∀ v' ∈ P.ends e, Q v e → Q v' e)
    (h2 : ∀ e ∈ P.edges f, ∀ e' ∈ P.edges f, ∀ v ∈ P.ends e, v ∈ P.ends e' → Q v e → Q v e')
    {v v' : V} {e e' : E} (he : e ∈ P.edges f) (hv : v ∈ P.ends e) (he' : e' ∈ P.edges f)
    (hv' : v' ∈ P.ends e') (hQ : Q v e) : Q v' e' := by
  classical
  rcases P.polygon f ((P.edges f).filter fun e => ∀ v ∈ P.ends e, Q v e) (filter_subset _ _)
    (fun x => by
      by_cases hx : ∃ e ∈ P.edges f, x ∈ P.ends e ∧ Q x e
      · obtain ⟨e, he, hxe, hQ⟩ := hx
        have : {e ∈ (P.edges f).filter fun e => ∀ v ∈ P.ends e, Q v e | x ∈ P.ends e} =
            {e ∈ P.edges f | x ∈ P.ends e} := by
          ext e'
          simp only [mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun v hv =>
            h1 e' h.1 x h.2 v hv (h2 e he e' h.1 x hxe h.2 hQ)⟩, h.2⟩⟩
        rw [this, P.two_edges f x ⟨e, he, hxe⟩]; exact even_two
      · rw [filter_eq_empty_iff.2]
        · simp
        · intro e he hxe
          obtain ⟨h3, h4⟩ := mem_filter.1 he
          exact hx ⟨e, h3, hxe, h4 x hxe⟩) with h | h
  · have : e ∈ (P.edges f).filter fun e => ∀ v ∈ P.ends e, Q v e :=
      mem_filter.2 ⟨he, fun w hw => h1 e he v hv w hw hQ⟩
    rw [h] at this; exact absurd this (notMem_empty _)
  · rw [← h] at he'
    exact (mem_filter.1 he').2 v' hv'

theorem card_of_fibers {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (π : X → Y)
    (h : ∀ y, (univ.filter fun x => π x = y).card = 2) :
    Fintype.card X = 2 * Fintype.card Y := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_univ _,
    sum_congr rfl fun y _ => h y, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- The number of edges of the subdivision and the number of flags. -/
theorem fl_card [Fintype V] : Fintype.card P.FlEdge = 6 * Fintype.card E ∧
    Fintype.card P.Flag = 4 * Fintype.card E := by
  have two : ∀ (e : P.FlEdge) (q : P.Flag → Prop) [DecidablePred q],
      (∀ t, q t ↔ e ∈ P.flEdges t) → (univ.filter q).card = 2 := by
    intro e q _ hq
    obtain ⟨φ, ψ, hne, h⟩ := P.fl_two_faces e
    refine card_eq_two.2 ⟨φ, ψ, hne, ?_⟩
    ext δ; simp [hq, h]
  have h1 := card_of_fibers (fun t : P.Flag => (⟨(t.1.1, t.1.2.1), t.2.1⟩ : P.FlVE)) fun y =>
    two (Sum.inl y) _ fun t => by rw [mem_flEdges_ve, Subtype.ext_iff, Prod.ext_iff]
  have h2 := card_of_fibers (fun t : P.Flag => (⟨(t.1.2.1, t.1.2.2), t.2.2⟩ : P.FlEF)) fun y =>
    two (Sum.inr (Sum.inl y)) _ fun t => by rw [mem_flEdges_ef, Subtype.ext_iff, Prod.ext_iff]
  have h3 := card_of_fibers
    (fun t : P.Flag => (⟨(t.1.1, t.1.2.2), _, t.2.2, t.2.1⟩ : P.FlVF)) fun y =>
    two (Sum.inr (Sum.inr y)) _ fun t => by rw [mem_flEdges_vf, Subtype.ext_iff, Prod.ext_iff]
  have h4 := card_of_fibers (fun t : P.FlVE => t.1.2) fun e => by
    obtain ⟨a, b, hab, h⟩ := P.exists_ends e
    refine card_eq_two.2 ⟨⟨(a, e), by rw [h]; simp⟩, ⟨(b, e), by rw [h]; simp⟩,
      fun h' => hab (by simpa using h'), ?_⟩
    ext ⟨⟨v, e'⟩, hv⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      simp only [h, mem_insert, mem_singleton] at hv
      exact hv.imp (fun h => ⟨h, rfl⟩) fun h => ⟨h, rfl⟩
    · rintro (h | h) <;> exact h.2
  have h6 : Fintype.card P.Flag = 2 * Fintype.card P.FlVF := h3.trans (by congr!)
  have h7 : Fintype.card P.Flag = 2 * Fintype.card P.FlEF := h2.trans (by congr!)
  have h8 : Fintype.card P.Flag = 2 * Fintype.card P.FlVE := h1.trans (by congr!)
  have h5 : Fintype.card P.FlEdge =
      Fintype.card P.FlVE + (Fintype.card P.FlEF + Fintype.card P.FlVF) := by
    rw [Fintype.card_sum, Fintype.card_sum]
  omega

/-- The edges of a flag at a vertex of the subdivision. -/
theorem fl_at (t : P.Flag) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ P.flEdges t = {a, b, c} ∧
    ∀ x, ({e ∈ P.flEdges t | x ∈ P.flEnds e} = {a, c} ∧ x = Sum.inl t.1.1) ∨
      ({e ∈ P.flEdges t | x ∈ P.flEnds e} = {a, b} ∧ x = Sum.inr (Sum.inl t.1.2.1)) ∨
      ({e ∈ P.flEdges t | x ∈ P.flEnds e} = {b, c} ∧ x = Sum.inr (Sum.inr t.1.2.2)) ∨
      {e ∈ P.flEdges t | x ∈ P.flEnds e} = ∅ := by
  refine ⟨_, _, _, by simp, by simp, by simp, rfl, fun x => ?_⟩
  rcases x with v | e | f
  · by_cases h : v = t.1.1
    · left; simp [flEdges, filter_insert, filter_singleton, flEnds, h]
    · right; right; right; simp [flEdges, filter_insert, filter_singleton, flEnds, h]
  · by_cases h : e = t.1.2.1
    · right; left; simp [flEdges, filter_insert, filter_singleton, flEnds, h]
    · right; right; right; simp [flEdges, filter_insert, filter_singleton, flEnds, h]
  · by_cases h : f = t.1.2.2
    · right; right; left; simp [flEdges, filter_insert, filter_singleton, flEnds, h]
    · right; right; right; simp [flEdges, filter_insert, filter_singleton, flEnds, h]

theorem even_pair {X : Type*} [DecidableEq X] {z s : Finset X} (hz : z ⊆ s) (p : X → Prop)
    [DecidablePred p] {a b : X} (h : {e ∈ s | p e} = {a, b})
    (hev : Even {e ∈ z | p e}.card) : a ∈ z ↔ b ∈ z := by
  have h1 : {e ∈ z | p e} = {e ∈ ({a, b} : Finset X) | e ∈ z} := by
    ext e
    rw [← h]
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨hz h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [h1, filter_insert, filter_singleton] at hev
  by_cases ha : a ∈ z <;> by_cases hb : b ∈ z <;> simp_all

/-- A set of flags stable by the moves inside the polygons contains all the flags of a polygon or
none. -/
theorem fl_inside (𝒜 : Finset P.Flag) (f : F)
    (h : ∀ u : P.FlEdge, Sum.inr (Sum.inr f) ∈ P.flEnds u → ∀ φ ∈ 𝒜, ∀ ψ, u ∈ P.flEdges φ →
      u ∈ P.flEdges ψ → ψ ∈ 𝒜) {φ ψ : P.Flag} (hφ : φ ∈ 𝒜) (h1 : φ.1.2.2 = f) (h2 : ψ.1.2.2 = f) :
    ψ ∈ 𝒜 := by
  obtain ⟨⟨v, e, f₁⟩, hv, he⟩ := φ
  obtain ⟨⟨v', e', f₂⟩, hv', he'⟩ := ψ
  dsimp only at h1 h2 hv he hv' he'
  subst h1 h2
  obtain ⟨_, _, h3⟩ := P.fl_polygon f₂
    (fun v e => ∃ (h1 : v ∈ P.ends e) (h2 : e ∈ P.edges f₂), (⟨(v, e, f₂), h1, h2⟩ : P.Flag) ∈ 𝒜)
    (fun e he v _ v' hv' ⟨a1, a2, a3⟩ => ⟨hv', he, h (Sum.inr (Sum.inl ⟨(e, f₂), he⟩))
      (by simp [flEnds]) _ a3 _ (by rw [mem_flEdges_ef]; exact ⟨rfl, rfl⟩)
      (by rw [mem_flEdges_ef]; exact ⟨rfl, rfl⟩)⟩)
    (fun e he e' he' v hv hv' ⟨a1, a2, a3⟩ => ⟨hv', he',
      h (Sum.inr (Sum.inr ⟨(v, f₂), e, he, hv⟩))
      (by simp [flEnds]) _ a3 _ (by rw [mem_flEdges_vf]; exact ⟨rfl, rfl⟩)
      (by rw [mem_flEdges_vf]; exact ⟨rfl, rfl⟩)⟩) he hv he' hv' ⟨hv, he, hφ⟩
  exact h3

/-- **The barycentric subdivision of a sphere.** -/
def flagSphere [Fintype V] (hV : ∀ v, ∃ e, v ∈ P.ends e)
    (hχ : Fintype.card E + 2 ≤ Fintype.card V + Fintype.card F) :
    PolySphere P.Flag P.FlEdge (V ⊕ E ⊕ F) := by
  have ends_card : ∀ e, (P.flEnds e).card = 2 := by
    rintro (e | e | e) <;> exact card_pair (by simp)
  have two_edges : ∀ (δ : P.Flag) (x : V ⊕ E ⊕ F), (∃ e ∈ P.flEdges δ, x ∈ P.flEnds e) →
      {e ∈ P.flEdges δ | x ∈ P.flEnds e}.card = 2 := by
    rintro δ x ⟨e, he, hx⟩
    obtain ⟨a, b, c, hab, hac, hbc, -, h⟩ := P.fl_at δ
    rcases h x with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | h
    · rw [h, card_pair hac]
    · rw [h, card_pair hab]
    · rw [h, card_pair hbc]
    · exact absurd (h ▸ mem_filter.2 ⟨he, hx⟩) (notMem_empty e)
  -- from one polygon to the next one
  have connected : ∀ 𝒜 : Finset P.Flag, (∀ e, ∀ φ ∈ 𝒜, ∀ ψ, e ∈ P.flEdges φ → e ∈ P.flEdges ψ →
      ψ ∈ 𝒜) → 𝒜 = ∅ ∨ 𝒜 = univ := by
    intro 𝒜 h
    rcases 𝒜.eq_empty_or_nonempty with h0 | ⟨t, ht⟩
    · exact Or.inl h0
    refine Or.inr (eq_univ_of_forall fun t' => ?_)
    have key : ∀ e, ∀ φ ∈ 𝒜.image (fun t => t.1.2.2), ∀ ψ, e ∈ P.edges φ → e ∈ P.edges ψ →
        ψ ∈ 𝒜.image fun t => t.1.2.2 := by
      intro e φ hφ ψ h1 h2
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hφ
      obtain ⟨a, b, -, hab⟩ := P.exists_ends e
      have ha : a ∈ P.ends e := by rw [hab]; simp
      have h3 : (⟨(a, e, u.1.2.2), ha, h1⟩ : P.Flag) ∈ 𝒜 :=
        P.fl_inside 𝒜 _ (fun u _ => h u) hu rfl rfl
      exact mem_image.2 ⟨⟨(a, e, ψ), ha, h2⟩, h (Sum.inl ⟨(a, e), ha⟩) _ h3 _
        (by rw [mem_flEdges_ve]; exact ⟨rfl, rfl⟩) (by rw [mem_flEdges_ve]; exact ⟨rfl, rfl⟩), rfl⟩
    rcases P.connected _ key with h1 | h1
    · exact absurd (h1 ▸ mem_image_of_mem _ ht) (notMem_empty t.1.2.2)
    · have := mem_univ t'.1.2.2
      rw [← h1] at this
      obtain ⟨u, hu, e⟩ := mem_image.1 this
      exact P.fl_inside 𝒜 _ (fun u _ => h u) hu e rfl
  exact
  { edges := P.flEdges
    ends := P.flEnds
    ends_card := ends_card
    two_faces := P.fl_two_faces
    two_edges := two_edges
    edges_nonempty := fun δ => ⟨_, mem_insert_self _ _⟩
    polygon := fun δ z hz hev => by
      obtain ⟨a, b, c, hab, hac, hbc, he, h⟩ := P.fl_at δ
      have h1 : a ∈ z ↔ c ∈ z := by
        rcases h (Sum.inl δ.1.1) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h
        · exact even_pair hz _ h (hev _)
        · simp at h
        · simp at h
        · have h2 := two_edges δ (Sum.inl δ.1.1) ⟨_, mem_insert_self _ _, by simp [flEnds]⟩
          rw [h] at h2; simp at h2
      have h2 : a ∈ z ↔ b ∈ z := by
        rcases h (Sum.inr (Sum.inl δ.1.2.1)) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩ | h
        · simp at h
        · exact even_pair hz _ h (hev _)
        · simp at h
        · have h2 := two_edges δ (Sum.inr (Sum.inl δ.1.2.1))
            ⟨_, mem_insert_self _ _, by simp [flEnds]⟩
          rw [h] at h2; simp at h2
      rw [he] at hz ⊢
      by_cases ha : a ∈ z
      · right
        refine Subset.antisymm hz fun x hx => ?_
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        exacts [ha, h2.1 ha, h1.1 ha]
      · left
        refine eq_empty_of_forall_notMem fun x hx => ?_
        have := hz hx
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl
        exacts [ha hx, ha (h2.2 hx), ha (h1.2 hx)]
    connected := connected
    link := by
      intro x 𝒜 h0 h
      rcases 𝒜.eq_empty_or_nonempty with h' | ⟨t, ht⟩
      · exact Or.inl h'
      refine Or.inr fun t' ht' => ?_
      have at' : ∀ t : P.Flag, (∃ e ∈ P.flEdges t, x ∈ P.flEnds e) → x = Sum.inl t.1.1 ∨
          x = Sum.inr (Sum.inl t.1.2.1) ∨ x = Sum.inr (Sum.inr t.1.2.2) := by
        rintro t ⟨e, he, hx⟩
        obtain ⟨a, b, c, -, -, -, -, h⟩ := P.fl_at t
        rcases h x with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (h ▸ mem_filter.2 ⟨he, hx⟩) (notMem_empty e)
      have a1 := at' t (h0 t ht)
      have a2 := at' t' ht'
      obtain ⟨⟨v, e, f⟩, hv, he⟩ := t
      obtain ⟨⟨v', e', f'⟩, hv', he'⟩ := t'
      dsimp only at hv he hv' he' a1 a2
      rcases x with x | x | x
      · -- around a vertex
        simp only [Sum.inl.injEq, reduceCtorEq, or_false] at a1 a2
        subst a1 a2
        -- the other edge of the same polygon at the vertex
        have same : ∀ e e' f (he : e ∈ P.edges f) (hv : x ∈ P.ends e) (he' : e' ∈ P.edges f)
            (hv' : x ∈ P.ends e'), (⟨(x, e, f), hv, he⟩ : P.Flag) ∈ 𝒜 →
              (⟨(x, e', f), hv', he'⟩ : P.Flag) ∈ 𝒜 := fun e e' f he hv he' hv' ht =>
          h (Sum.inr (Sum.inr ⟨(x, f), e, he, hv⟩)) (by simp [flEnds]) _ ht _
            (by rw [mem_flEdges_vf]; exact ⟨rfl, rfl⟩) (by rw [mem_flEdges_vf]; exact ⟨rfl, rfl⟩)
        have mem : ∀ f, f ∈ (𝒜.filter fun t => t.1.1 = x).image (fun t => t.1.2.2) ↔
            ∃ e, ∃ (h1 : x ∈ P.ends e) (h2 : e ∈ P.edges f),
              (⟨(x, e, f), h1, h2⟩ : P.Flag) ∈ 𝒜 := fun f => by
          constructor
          · intro hf
            obtain ⟨⟨⟨v₁, e₁, f₁⟩, h1, h2⟩, h5, rfl⟩ := mem_image.1 hf
            obtain ⟨h3, h4⟩ := mem_filter.1 h5
            dsimp only at h4 h1 h2
            subst h4
            exact ⟨e₁, h1, h2, h3⟩
          · rintro ⟨e, h1, h2, h3⟩
            exact mem_image.2 ⟨_, mem_filter.2 ⟨h3, rfl⟩, rfl⟩
        rcases P.link x ((𝒜.filter fun t => t.1.1 = x).image fun t => t.1.2.2)
          (fun f hf => by
            obtain ⟨e, h1, h2, -⟩ := (mem f).1 hf
            exact ⟨e, h2, h1⟩)
          (fun e hx f hf f' h1 h2 => by
            obtain ⟨e₁, h3, h4, h5⟩ := (mem f).1 hf
            have h6 := same e₁ e f h4 h3 h1 hx h5
            exact (mem f').2 ⟨e, hx, h2, h (Sum.inl ⟨(x, e), hx⟩) (by simp [flEnds]) _ h6 _
              (by rw [mem_flEdges_ve]; exact ⟨rfl, rfl⟩)
              (by rw [mem_flEdges_ve]; exact ⟨rfl, rfl⟩)⟩) with h1 | h1
        · have := (mem f).2 ⟨e, hv, he, ht⟩
          rw [h1] at this; exact absurd this (notMem_empty _)
        · obtain ⟨e₁, h3, h4, h5⟩ := (mem f').1 (h1 f' ⟨e', he', hv'⟩)
          exact same e₁ e' f' h4 h3 he' hv' h5
      · -- around an edge
        simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false, false_or] at a1 a2
        subst a1 a2
        have h1 := h (Sum.inr (Sum.inl ⟨(x, f), he⟩)) (by simp [flEnds]) _ ht ⟨(v', x, f), hv', he⟩
          (by rw [mem_flEdges_ef]; exact ⟨rfl, rfl⟩) (by rw [mem_flEdges_ef]; exact ⟨rfl, rfl⟩)
        exact h (Sum.inl ⟨(v', x), hv'⟩) (by simp [flEnds]) _ h1 _
          (by rw [mem_flEdges_ve]; exact ⟨rfl, rfl⟩) (by rw [mem_flEdges_ve]; exact ⟨rfl, rfl⟩)
      · -- inside a polygon
        simp only [Sum.inr.injEq, reduceCtorEq, false_or] at a1 a2
        exact P.fl_inside 𝒜 x h ht a1.symm a2.symm
    bounds := by
      refine bounds_of_count P.flEdges P.flEnds ends_card P.fl_two_faces two_edges connected
        (fun g hg => ?_) ?_
      · have i1 : ∀ v e, v ∈ P.ends e → g (Sum.inl v) = g (Sum.inr (Sum.inl e)) := fun v e h =>
          hg (Sum.inl ⟨(v, e), h⟩) _ (by simp [flEnds]) _ (by simp [flEnds])
        have i2 : ∀ e f, e ∈ P.edges f → g (Sum.inr (Sum.inl e)) = g (Sum.inr (Sum.inr f)) :=
          fun e f h => hg (Sum.inr (Sum.inl ⟨(e, f), h⟩)) _ (by simp [flEnds]) _ (by simp [flEnds])
        have i3 : ∀ f f', g (Sum.inr (Sum.inr f)) = g (Sum.inr (Sum.inr f')) := fun f f' => by
          rcases P.connected
            (univ.filter fun φ => g (Sum.inr (Sum.inr φ)) = g (Sum.inr (Sum.inr f')))
            (fun e φ hφ ψ h1 h2 => by
              rw [mem_filter] at hφ ⊢
              exact ⟨mem_univ _, (i2 e ψ h2).symm.trans ((i2 e φ h1).trans hφ.2)⟩) with h | h
          · have : f' ∈ univ.filter fun φ => g (Sum.inr (Sum.inr φ)) = g (Sum.inr (Sum.inr f')) :=
              mem_filter.2 ⟨mem_univ _, rfl⟩
            rw [h] at this; exact absurd this (notMem_empty _)
          · have := mem_univ f
            rw [← h] at this
            exact (mem_filter.1 this).2
        have i4 : ∀ e, ∃ f, g (Sum.inr (Sum.inl e)) = g (Sum.inr (Sum.inr f)) := fun e => by
          obtain ⟨φ, ψ, -, h⟩ := P.two_faces e
          exact ⟨φ, i2 e φ ((h φ).2 (Or.inl rfl))⟩
        have i5 : ∀ x, ∃ f, g x = g (Sum.inr (Sum.inr f)) := by
          rintro (v | e | f)
          · obtain ⟨e, he⟩ := hV v
            obtain ⟨f, hf⟩ := i4 e
            exact ⟨f, (i1 v e he).trans hf⟩
          · exact i4 e
          · exact ⟨f, rfl⟩
        intro x y
        obtain ⟨f, hf⟩ := i5 x
        obtain ⟨f', hf'⟩ := i5 y
        rw [hf, hf', i3 f f']
      · obtain ⟨h1, h2⟩ := P.fl_card
        rw [h1, h2, Fintype.card_sum, Fintype.card_sum]; omega }

end PolySphere

end DetCofPos
