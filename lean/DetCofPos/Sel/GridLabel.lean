import DetCofPos.Sel.GridFill

/-!
# The filling of the grid separates

* `shell_split`: discrete unicoherence of the boundary of a cube. A function that is locally
  constant outside two sets that are not adjacent is the sum of two functions, each one locally
  constant outside one of the sets.
* `Pattern.label_eq`: on the boundary of a cube, a function that is locally constant outside a
  pattern takes the same value at two points that no set of the pattern separates.
* `GridFaces.exists_grid_label`: a label of the edges outside `N1` extends to a label of the
  complement of `N` that is constant along the axes, if on the boundary of each face two points that
  no set of the pattern separates have the same label.

This is a part of step (4f) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set

namespace DetCofPos

/-- `χ` does not change along the axes in `W`. -/
def LocN (W : Set Lat) (χ : Lat → ZMod 2) : Prop :=
  ∀ z ∈ W, ∀ δ, nb z δ ∈ W → χ z = χ (nb z δ)

/-- **The boundary of a cube** has no first cohomology. -/
theorem shell_qTriv {p q : ℤ} (hpq : p + 2 ≤ q) : QTriv (shell p q) := by
  refine (shell_corner hpq).push sdiff_subset (fun _ => (0, true)) (fun x hx hxV => ?_)
    fun x hx hxV ε hε hy => ?_
  · obtain rfl : x = fun _ => p := by by_contra h; exact hxV ⟨hx, h⟩
    refine ⟨⟨fun i => ?_, 1, Or.inl ?_⟩, fun h => ?_⟩
    · by_cases hi : i = 0
      · subst hi; rw [show nb (fun _ => p) (0, true) 0 = _ from nb_self _ (0, true)]
        simp only [if_true]; omega
      · rw [nb_ne _ (0, true) hi]; omega
    · rw [nb_ne _ (0, true) (by decide)]
    · have := congrFun h 0
      rw [show nb (fun _ => p) (0, true) 0 = _ from nb_self _ (0, true)] at this
      simp at this
  · obtain rfl : x = fun _ => p := by by_contra h; exact hxV ⟨hx, h⟩
    have h1 := hy.1 ε.1
    rw [nb_self] at h1
    obtain ⟨i, σ⟩ := ε
    have hσ : σ = true := by cases σ <;> simp_all
    subst hσ
    have hi : i ≠ 0 := by rintro rfl; exact hε rfl
    refine ⟨⟨⟨fun l => ?_, ?_⟩, fun h => ?_⟩, fun h => absurd ⟨hy, fun h' => ?_⟩ h⟩
    · by_cases hl : l = 0
      · subst hl
        rw [show nb (nb (fun _ => p) (i, true)) (0, true) 0 = _ from nb_self _ (0, true)]
        rw [nb_ne _ (i, true) hi.symm]; simp only [if_true]; omega
      · rw [nb_ne _ (0, true) hl]; exact hy.1 l
    · obtain ⟨l, hl0, hli⟩ : ∃ l : Fin 3, l ≠ 0 ∧ l ≠ i := by
        clear hε hxV hy h1; revert i; decide
      exact ⟨l, Or.inl (by rw [nb_ne _ (0, true) hl0, nb_ne _ (i, true) hli])⟩
    · have := congrFun h 0
      rw [show nb (nb (fun _ => p) (i, true)) (0, true) 0 = _ from nb_self _ (0, true),
        nb_ne _ (i, true) hi.symm] at this
      simp at this
    · have := congrFun h' i
      rw [show nb (fun _ => p) (i, true) i = _ from nb_self _ (i, true)] at this
      simp at this

/-- **Discrete unicoherence.** -/
theorem split_of_qTriv {X A R : Set Lat} (hX : QTriv X) (hAR : ∀ x ∈ A, ∀ y ∈ R, ¬ KAdj x y)
    {χ : Lat → ZMod 2} (hχ : LocN (X \ (A ∪ R)) χ) :
    ∃ s s' : Lat → ZMod 2, LocN (X \ A) s ∧ LocN (X \ R) s' ∧
      ∀ x ∈ X, x ∉ A → x ∉ R → s x + s' x = χ x := by
  classical
  let g : Lat → ZMod 2 := fun x => if x ∈ A ∪ R then 0 else χ x
  let a : Lat → Fin 3 → ZMod 2 := fun x i => if x ∈ R ∨ up x i ∈ R then g x + g (up x i) else 0
  -- an edge that does not meet `A`
  have edgeA : ∀ x i, x ∈ X → up x i ∈ X → x ∉ A → up x i ∉ A → a x i = g x + g (up x i) := by
    intro x i h1 h2 h3 h4
    by_cases h : x ∈ R ∨ up x i ∈ R
    · exact if_pos h
    · push Not at h
      have h5 : x ∉ A ∪ R := fun h' => h'.elim h3 h.1
      have h6 : up x i ∉ A ∪ R := fun h' => h'.elim h4 h.2
      have h7 := hχ x ⟨h1, h5⟩ (i, true) (by
        rw [show nb x (i, true) = up x i from by simp [nb]]; exact ⟨h2, h6⟩)
      simp only [a, g, if_neg h5, if_neg h6, if_neg (not_or.2 h)]
      rw [show nb x (i, true) = up x i from by simp [nb]] at h7
      rw [h7]; exact (CharTwo.add_self_eq_zero _).symm
  have k1 : ∀ x i, KAdj x (up x i) := fun x i => kAdj_nb x (i, true)
  have k2 : ∀ x i j, i ≠ j → KAdj x (up (up x i) j) := fun x i j hij l => by
    by_cases h1 : l = i
    · subst h1; rw [up_ne _ hij, up_self]; simp
    · by_cases h2 : l = j
      · subst h2; rw [up_self, up_ne _ h1]; simp
      · rw [up_ne _ h2, up_ne _ h1]; simp
  have k3 : ∀ x i j, i ≠ j → KAdj (up x i) (up x j) := fun x i j hij l => by
    by_cases h1 : l = i
    · subst h1; rw [up_ne _ hij, up_self]; simp
    · by_cases h2 : l = j
      · subst h2; rw [up_self, up_ne _ h1]; simp
      · rw [up_ne _ h2, up_ne _ h1]; simp
  obtain ⟨t, ht⟩ := hX a (by
    intro x i j hij h1 h2 h3 h4
    by_cases hR : x ∈ R ∨ up x i ∈ R ∨ up x j ∈ R ∨ up (up x i) j ∈ R
    · have far : ∀ u v, u ∈ R → KAdj v u → v ∉ A := fun u v hu h hv => hAR v hv u hu h
      have n1 : x ∉ A := by
        rcases hR with h | h | h | h
        exacts [far _ _ h (KAdj.refl _), far _ _ h (k1 _ _), far _ _ h (k1 _ _),
          far _ _ h (k2 _ _ _ hij)]
      have n2 : up x i ∉ A := by
        rcases hR with h | h | h | h
        exacts [far _ _ h (k1 _ _).symm, far _ _ h (KAdj.refl _), far _ _ h (k3 _ _ _ hij),
          far _ _ h (k1 _ _)]
      have n3 : up x j ∉ A := by
        rcases hR with h | h | h | h
        exacts [far _ _ h (k1 _ _).symm, far _ _ h (k3 _ _ _ hij.symm), far _ _ h (KAdj.refl _),
          far _ _ h (by rw [up_comm x hij]; exact k1 _ _)]
      have n4 : up (up x i) j ∉ A := by
        rcases hR with h | h | h | h
        exacts [far _ _ h (k2 _ _ _ hij).symm, far _ _ h (k1 _ _).symm,
          far _ _ h (by rw [up_comm x hij]; exact (k1 _ _).symm), far _ _ h (KAdj.refl _)]
      rw [edgeA x i h1 h2 n1 n2, edgeA _ j h2 h4 n2 n4, edgeA x j h1 h3 n1 n3,
        edgeA (up x j) i h3 (by rw [← up_comm x hij]; exact h4) n3
          (by rw [← up_comm x hij]; exact n4), ← up_comm x hij]
      exact (by decide : ∀ p q r s : ZMod 2, p + q + (q + s) = p + r + (r + s)) _ _ _ _
    · push Not at hR
      obtain ⟨r1, r2, r3, r4⟩ := hR
      simp only [a]
      rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto),
        if_neg (by rw [← up_comm x hij]; tauto)])
  have ends : ∀ {W : Set Lat} {s : Lat → ZMod 2},
      (∀ x i, x ∈ W → up x i ∈ W → s x = s (up x i)) → LocN W s := by
    rintro W s h z hz ⟨i, σ⟩ hδ
    cases σ
    · have := h (dn z i) i (by simpa [nb] using hδ) (by rw [up_dn]; exact hz)
      rw [up_dn] at this
      simpa [nb] using this.symm
    · simpa [nb] using h z i hz (by simpa [nb] using hδ)
  refine ⟨fun x => g x + t x, t, ends fun x i h1 h2 => ?_, ends fun x i h1 h2 => ?_,
    fun x hx hA hR => ?_⟩
  · have h3 := ht x i h1.1 h2.1
    rw [edgeA x i h1.1 h2.1 h1.2 h2.2] at h3
    exact (by decide : ∀ p q u v : ZMod 2, u + v = p + q → p + u = q + v) _ _ _ _ h3
  · have h3 := ht x i h1.1 h2.1
    have h4 : a x i = 0 := if_neg (not_or.2 ⟨h1.2, h2.2⟩)
    rw [h4] at h3
    exact cub_aux5 _ _ h3
  · have h1 : x ∉ A ∪ R := fun h => h.elim hA hR
    simp only [g, if_neg h1]
    exact (by decide : ∀ p q : ZMod 2, p + q + q = p) _ _

/-- **Points of the boundary of a cube that no set of the pattern separates.** -/
theorem Pattern.label_eq {m D : ℤ} {ι : Type*} [Finite ι] (Q : Pattern Finset.univ m D ι)
    {χ : Lat → ZMod 2} (hχ : LocN (Q.X \ ⋃ c, Q.Γ c) χ) {x y : Lat} (hx : x ∈ Q.X) (hy : y ∈ Q.X)
    (hxΓ : ∀ c, x ∉ Q.Γ c) (hyΓ : ∀ c, y ∉ Q.Γ c) (h : ∀ c, Conn (Q.X \ Q.Γ c) x y) :
    χ x = χ y := by
  classical
  have := Fintype.ofFinite ι
  have hm := Q.hm; have hD := Q.hD
  have hX : QTriv Q.X := by
    change QTriv (Lay Finset.univ m 0)
    rw [Pattern.lay_univ]; exact shell_qTriv (by omega)
  have key : ∀ (S : Finset ι) (χ : Lat → ZMod 2), LocN (Q.X \ ⋃ c ∈ S, Q.Γ c) χ → χ x = χ y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro χ hχ
      have h1 : Conn Q.X x y := (lay_conn (by omega) Q.hI hx).trans
        ((lay_conn (by omega) Q.hI hy).symm hy)
      exact h1.eq hx fun z hz δ hδ => hχ z ⟨hz, by simp⟩ δ ⟨hδ, by simp⟩
    | insert c S hc ih =>
      intro χ hχ
      obtain ⟨s, s', h1, h2, h3⟩ := split_of_qTriv hX (A := Q.Γ c) (R := ⋃ c' ∈ S, Q.Γ c')
        (fun u hu v hv => by
          obtain ⟨c', hc', hv⟩ := mem_iUnion₂.1 hv
          exact Q.sep c c' (by rintro rfl; exact hc hc') u hu v hv)
        (by rwa [Finset.set_biUnion_insert] at hχ)
      have off : ∀ u, (∀ c, u ∉ Q.Γ c) → u ∉ ⋃ c' ∈ S, Q.Γ c' := fun u hu h => by
        obtain ⟨c', -, h⟩ := mem_iUnion₂.1 h; exact hu c' h
      rw [← h3 x hx (hxΓ c) (off x hxΓ), ← h3 y hy (hyΓ c) (off y hyΓ), ih s' h2,
        (h c).eq ⟨hx, hxΓ c⟩ h1]
  exact key Finset.univ χ (by simpa using hχ)

/-! ### The grid -/

/-- Two neighbours on the boundary of a cube are in a common face. -/
theorem exists_onF_pair {m : ℤ} (hm : 1 < m) {x : Lat} (hx : x ∈ Lay Finset.univ m 0)
    {δ : Fin 3 × Bool} (hy : nb x δ ∈ Lay Finset.univ m 0) :
    ∃ s, x ∈ OnF m s ∧ nb x δ ∈ OnF m s := by
  by_cases h : ∃ k, k ≠ δ.1 ∧ (x k = 0 ∨ x k = m)
  · obtain ⟨k, hk, h⟩ := h
    rcases h with h | h
    · exact ⟨(k, false), ⟨hx.1, by simpa using h⟩, hy.1, by rw [nb_ne _ _ hk]; simpa using h⟩
    · exact ⟨(k, true), ⟨hx.1, by simpa using h⟩, hy.1, by rw [nb_ne _ _ hk]; simpa using h⟩
  · push Not at h
    exfalso
    obtain ⟨-, i, -, h1⟩ := hx
    obtain ⟨-, j, -, h2⟩ := hy
    have hi : i = δ.1 := by by_contra hi; have := h i hi; omega
    have hj : j = δ.1 := by
      by_contra hj; rw [nb_ne _ _ hj] at h2; have := h j hj; omega
    subst hi; subst hj
    rw [nb_self] at h2
    split_ifs at h2 <;> omega

theorem loc_nb (m : ℤ) (z x : Lat) (δ : Fin 3 × Bool) : loc m z (nb x δ) = nb (loc m z x) δ := by
  funext l
  by_cases hl : l = δ.1
  · subst hl; simp only [loc]; rw [nb_self, nb_self]; simp only [loc]; split_ifs <;> ring
  · rw [nb_ne _ _ hl]; simp only [loc]; rw [nb_ne _ _ hl]

namespace GridFaces

variable {m D D' : ℤ} {𝓖 : GridFaces m D D'} {e : ∀ z, Comps (𝓖.cube z).B → ℤ}

/-- **The extension of a label to the complement of `N`.** -/
theorem exists_grid_label (he : 𝓖.IsDep e) {χ : Lat → ZMod 2}
    (hχ : ∀ z k x y, loc m z x ∈ Lay (fI k) m 0 → loc m z y ∈ Lay (fI k) m 0 → x ∉ 𝓖.N1 →
      y ∉ 𝓖.N1 → (∀ c, Conn (Lay (fI k) m 0 \ (𝓖.Q z k).Γ c) (loc m z x) (loc m z y)) →
      χ x = χ y) :
    ∃ χ' : Lat → ZMod 2, LocF (𝓖.N e)ᶜ χ' ∧
      ∀ z k x, loc m z x ∈ Lay (fI k) m 0 → x ∉ 𝓖.N1 → χ' x = χ x := by
  classical
  have hm := 𝓖.m_pos
  have hm1 : 1 < m := by have := 𝓖.hD; have := 𝓖.hDD; have := 𝓖.hm; omega
  have un : ∀ z x, (fun l => loc m z x l + m * z l) = x := fun z x => by funext l; simp [loc]
  -- the faces
  have hF : ∀ z k, ∃ f : Lat → ZMod 2, (∀ x, loc m z x ∈ Lay (fI k) m 0 → x ∉ 𝓖.N1 → f x = χ x) ∧
      ∀ x δ, loc m z x ∈ InB (fI k) m 0 → loc m z (nb x δ) ∈ InB (fI k) m 0 →
        (∀ c, loc m z x ∉ 𝓖.PF z k c) → (∀ c, loc m z (nb x δ) ∉ 𝓖.PF z k c) →
        f x = f (nb x δ) := by
    intro z k
    have off : ∀ y ∈ Lay (fI k) m 0, (∀ c, y ∉ (𝓖.Q z k).Γ c) →
        (fun l => y l + m * z l) ∉ 𝓖.N1 := fun y hy h h' => by
      rw [← loc_add (m := m) z y] at hy h
      obtain ⟨c, hc⟩ := (𝓖.edge z k _ hy).2 h'
      exact h c hc
    obtain ⟨f, f1, f2⟩ := Pattern.exists_label (𝓖.hd z k)
      (χ := fun y => χ (fun l => y l + m * z l)) (fun x hx y hy hxΓ hyΓ h =>
        hχ z k _ _ (by rwa [loc_add]) (by rwa [loc_add]) (off x hx hxΓ) (off y hy hyΓ)
          (by rwa [loc_add, loc_add]))
    refine ⟨fun x => f (loc m z x), fun x hx h => ?_, fun x δ hx hy h h' => ?_⟩
    · beta_reduce
      rw [f1 _ hx fun c hc => h ((𝓖.edge z k x hx).1 ⟨c, hc⟩), un]
    · beta_reduce
      rw [loc_nb] at hy h' ⊢
      exact f2 _ hx δ hy h h'
  choose f f1 f2 using hF
  -- the label on the union of the faces
  let onU : Lat → Prop := fun x => ∃ p : Lat × Fin 3, loc m p.1 x ∈ InB (fI p.2) m 0
  let g : Lat → ZMod 2 := fun x => if h : onU x then f h.choose.1 h.choose.2 x else 0
  have g_eq : ∀ z k x, loc m z x ∈ InB (fI k) m 0 → (∀ c, loc m z x ∉ 𝓖.PF z k c) →
      g x = f z k x := by
    intro z k x hx hc
    have h : onU x := ⟨(z, k), hx⟩
    have hp := h.choose_spec
    simp only [g, dif_pos h]
    set z' := h.choose.1; set k' := h.choose.2
    by_cases hzk : z' = z ∧ k' = k
    · rw [hzk.1, hzk.2]
    · -- the point is on an edge
      have r := fun l => InB.range hx hm.le l
      have r' := fun l => InB.range hp hm.le l
      have w1 := InB.out hx (i := k) (fun h => mem_fI.1 h rfl)
      have w2 := InB.out hp (i := k') (fun h => mem_fI.1 h rfl)
      have key : ∀ l, z l ≠ z' l → (loc m z x l = 0 ∨ loc m z x l = m) ∧
          (loc m z' x l = 0 ∨ loc m z' x l = m) := fun l hl => by
        have := loc_cube hm (r l).1 (r l).2 (r' l).1 (r' l).2 hl
        simp only [loc]; omega
      have both : loc m z x ∈ Lay (fI k) m 0 ∧ loc m z' x ∈ Lay (fI k') m 0 := by
        by_cases hk : k = k'
        · have hz : z ≠ z' := fun h => hzk ⟨h.symm, hk.symm⟩
          obtain ⟨l, hl⟩ := Function.ne_iff.1 hz
          have hlk : l ≠ k := by
            rintro rfl
            have := loc_cube hm (r l).1 (r l).2 (r' l).1 (r' l).2 hl
            rw [← hk] at w2
            simp only [loc] at w1 w2; omega
          have h1 := key l hl
          exact ⟨⟨hx, l, mem_fI.2 hlk, by omega⟩, hp, l, mem_fI.2 (hk ▸ hlk), by omega⟩
        · have a1 : loc m z x k' = 0 ∨ loc m z x k' = m := by
            by_cases hl : z k' = z' k'
            · left; simp only [loc] at w2 ⊢; rw [hl]; exact w2
            · exact (key k' hl).1
          have a2 : loc m z' x k = 0 ∨ loc m z' x k = m := by
            by_cases hl : z k = z' k
            · left; simp only [loc] at w1 ⊢; rw [← hl]; exact w1
            · exact (key k hl).2
          exact ⟨⟨hx, k', mem_fI.2 (Ne.symm hk), by omega⟩, hp, k, mem_fI.2 hk, by omega⟩
      have hN : x ∉ 𝓖.N1 := fun h => by
        obtain ⟨c, h⟩ := (𝓖.edge_iff both.1).2 h; exact hc c h
      rw [f1 z' k' x both.2 hN, f1 z k x both.1 hN]
  -- the cubes
  have hC : ∀ z, ∃ F : Lat → ZMod 2,
      (∀ x, loc m z x ∈ Lay Finset.univ m 0 → x ∉ 𝓖.N e → F x = g x) ∧
      ∀ x δ, loc m z x ∈ InB Finset.univ m 0 → loc m z (nb x δ) ∈ InB Finset.univ m 0 →
        x ∉ 𝓖.N e → nb x δ ∉ 𝓖.N e → F x = F (nb x δ) := by
    intro z
    have fin := Comps.finite (𝓖.cube z).B_finite
    have onB : ∀ y, y ∈ (𝓖.cube z).B ↔ ∃ c, y ∈ (𝓖.cube z).pat.Γ c := fun y =>
      ⟨fun h => ⟨Comps.of h, Comps.mem_of h⟩, fun ⟨c, h⟩ => c.sub h⟩
    have lg : LocN ((𝓖.cube z).pat.X \ ⋃ c, (𝓖.cube z).pat.Γ c)
        fun y => g fun l => y l + m * z l := by
      rintro y ⟨hy, hyB⟩ δ ⟨hy', hyB'⟩
      rw [mem_iUnion, ← onB] at hyB hyB'
      obtain ⟨s, s1, s2⟩ := exists_onF_pair hm1 hy hy'
      have ex : ∀ w, w ∈ OnF m s → w ∉ (𝓖.cube z).B →
          loc m (fz z s) (fun l => w l + m * z l) ∈ InB (fI s.1) m 0 ∧
          ∀ c, loc m (fz z s) (fun l => w l + m * z l) ∉ 𝓖.PF (fz z s) s.1 c := by
        intro w hw hB
        rw [← loc_add (m := m) z w] at hw hB
        refine ⟨by rw [← flatL_loc hw]; exact flatL_mem hw.1, fun c hc => hB ?_⟩
        exact (𝓖.mem_B hw).2 ⟨c, hc⟩
      obtain ⟨a1, a2⟩ := ex y s1 hyB
      obtain ⟨b1, b2⟩ := ex _ s2 hyB'
      have e1 : (fun l => nb y δ l + m * z l) = nb (fun l => y l + m * z l) δ := by
        funext l
        by_cases hl : l = δ.1
        · subst hl; rw [nb_self, nb_self]; split_ifs <;> ring
        · rw [nb_ne _ _ hl, nb_ne _ _ hl]
      beta_reduce
      rw [g_eq _ _ _ a1 a2, g_eq _ _ _ b1 b2]
      rw [e1] at b1 b2 ⊢
      exact f2 _ _ _ δ a1 b1 a2 b2
    obtain ⟨F, F1, F2⟩ := Pattern.exists_label (he z) (χ := fun y => g fun l => y l + m * z l)
      fun x hx y hy hxΓ hyΓ h => Pattern.label_eq (𝓖.cube z).pat lg hx hy hxΓ hyΓ h
    refine ⟨fun x => F (loc m z x), fun x hx h => ?_, fun x δ hx hy h h' => ?_⟩
    · beta_reduce
      rw [F1 _ hx fun c hc => h ((mem_N_boundary he hx).2 ((onB _).2 ⟨c, hc⟩)), un]
    · beta_reduce
      have n1 : ∀ C, loc m z x ∉ (𝓖.cube z).pat.P (e z) C := fun C hC =>
        h ((mem_N_iff he hx).2 ⟨C, hC⟩)
      have n2 : ∀ C, loc m z (nb x δ) ∉ (𝓖.cube z).pat.P (e z) C := fun C hC =>
        h' ((mem_N_iff he hy).2 ⟨C, hC⟩)
      rw [loc_nb] at hy n2 ⊢
      exact F2 _ hx δ hy n1 n2
  choose F F1 F2 using hC
  have agree : ∀ z z' x, x ∉ 𝓖.N e → loc m z x ∈ InB Finset.univ m 0 →
      loc m z' x ∈ InB Finset.univ m 0 → F z x = F z' x := by
    intro z z' x hx h h'
    by_cases hz : z = z'
    · rw [hz]
    · rw [F1 z x (lay_of_ne hm h h' hz) hx, F1 z' x (lay_of_ne hm h' h (Ne.symm hz)) hx]
  refine ⟨fun x => F (fun l => x l / m) x, fun x hx i hi => ?_, fun z k x hx h => ?_⟩
  · obtain ⟨z, h1, h2⟩ := exists_loc_pair hm (kAdj_nb x (i, true))
    have e1 : nb x (i, true) = up x i := by simp [nb]
    beta_reduce
    rw [agree _ z x hx (exists_loc hm x) h1, agree _ z _ hi (exists_loc hm _) (by rwa [← e1]),
      ← e1]
    exact F2 z x (i, true) h1 h2 hx (by rw [e1]; exact hi)
  · have h1 : loc m z x ∈ Lay Finset.univ m 0 := by
      refine ⟨fun l => ?_, k, Finset.mem_univ _, Or.inl (InB.out hx.1 fun h => mem_fI.1 h rfl)⟩
      rw [if_pos (Finset.mem_univ l)]
      have := InB.range hx.1 hm.le l; omega
    have h2 : ∀ c, loc m z x ∉ 𝓖.PF z k c := fun c hc => h ((𝓖.edge_iff hx).1 ⟨c, hc⟩)
    have h3 : x ∉ 𝓖.N e := fun hN => by
      have s1 : loc m z x ∈ OnF m (k, false) :=
        ⟨h1.1, by simpa using InB.out hx.1 fun h => mem_fI.1 h rfl⟩
      have h4 := (𝓖.mem_B s1).1 ((mem_N_boundary he h1).1 hN)
      rw [fz_false] at h4
      obtain ⟨c, hc⟩ := h4
      exact h2 c hc
    beta_reduce
    rw [agree _ z x h3 (exists_loc hm x) h1.1, F1 z x h1 h3, g_eq z k x hx.1 h2, f1 z k x hx h]

end GridFaces

end DetCofPos
