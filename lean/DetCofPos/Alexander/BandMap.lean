import DetCofPos.Alexander.SlabInv

/-!
# The band between two windows

Second part of Step 3 of Section 4 of [Alex]. Let `[a, b]` be a slab without vertices of `T`, and
`u` a homeomorphism of the square `C` that preserves its sides.

* `IsDist.prod`, `IsDist.slice`: a map of the plane gives a map of `C × [α, β]`, and a map that
  preserves the height gives a map of the plane at each height.
* `stack_two`: two maps that agree at a common height are glued.
* `IsBand`: a surface that is vertical near the two ends of the slab, and is a displacement between
  them.
* `band_map`: a homeomorphism of the slab, equal to `u` at the height `a` and to the identity at the
  height `b`, that sends each subcomplex of `T` onto a surface of this type.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {D D' α β γ z : ℝ} {C : Set (Sp 2)}

theorem norm_level {x y : Sp 3} (e : x 2 = y 2) : ‖x - y‖ = ‖hor x - hor y‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    have k := fun i => norm_le_pi_norm (hor x - hor y) i
    intro i
    fin_cases i
    · exact k 0
    · exact k 1
    · change |x 2 - y 2| ≤ _; rw [e, sub_self, abs_zero]; exact norm_nonneg _
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    have k := fun i => norm_le_pi_norm (x - y) i
    intro i
    fin_cases i
    · exact k 0
    · exact k 1

/-- A map of the plane, extended vertically. -/
def vext (u : Sp 2 → Sp 2) (x : Sp 3) : Sp 3 := emb (pt (u (hor x)) (x 2))

theorem hor_vext (u : Sp 2 → Sp 2) (x : Sp 3) : hor (vext u x) = u (hor x) := hor_emb _

theorem norm_hor (x y : Sp 3) : ‖hor x - hor y‖ ≤ ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  have k := fun i => norm_le_pi_norm (x - y) i
  intro i
  fin_cases i
  · exact k 0
  · exact k 1

theorem norm_le_hor {x y : Sp 3} {A : ℝ} (h : ‖hor x - hor y‖ ≤ A) (h' : |x 2 - y 2| ≤ A) :
    ‖x - y‖ ≤ A := by
  rw [pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)]
  have k := fun i => (norm_le_pi_norm (hor x - hor y) i).trans h
  intro i
  fin_cases i
  · exact k 0
  · exact k 1
  · exact h'

/-- **The product of a map of the plane with an interval.** -/
theorem IsDist.prod {u : Sp 2 → Sp 2} {A B : Set (Sp 2)} (h : IsDist D u A B) (α β : ℝ) :
    IsDist D (vext u) (wall A α β) (wall B α β) := by
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := h.pieces
  have hD := h.one_le
  refine ⟨hD, ?_, ?_, ι, i, fun j => wall (Q j) α β, hn, ?_, fun j =>
    ⟨isCompact_wall (hp j).compact _ _, convex_wall (hp j).convex _ _, ?_, ?_, ?_⟩⟩
  · intro x hx y hy e
    have e1 := congrArg hor e
    rw [hor_vext, hor_vext] at e1
    exact sp3_ext (h.inj hx.1 hy.1 e1) (congrFun e 2)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨by rw [hor_vext]; exact h.mapsTo hx.1, hx.2⟩
    · rintro ⟨hy, y2⟩
      obtain ⟨p, hp, e⟩ := h.image.symm.subset hy
      refine ⟨emb (pt p (y 2)), ⟨by rw [hor_emb]; exact hp, y2⟩, sp3_ext ?_ rfl⟩
      rw [hor_vext, hor_emb]; exact e
  · rw [← hQ]; ext x; simp only [mem_iUnion, wall, mem_ofPred_eq, exists_and_right]
  · rintro x ⟨hx, -⟩ y ⟨hy, -⟩ s t hs ht hst
    refine sp3_ext ?_ rfl
    rw [hor_vext, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hor_vext, hor_vext]
    exact (hp j).aff _ hx _ hy s t hs ht hst
  · rintro x ⟨hx, -⟩ y ⟨hy, -⟩
    refine norm_le_hor ?_ ?_
    · rw [hor_vext, hor_vext]
      exact ((hp j).le _ hx _ hy).trans (mul_le_mul_of_nonneg_left (norm_hor x y) (by linarith))
    · exact (norm_le_pi_norm (x - y) 2).trans (le_mul_of_one_le_left (norm_nonneg _) hD)
  · rintro x ⟨hx, -⟩ y ⟨hy, -⟩
    refine norm_le_hor ?_ ?_
    · refine ((hp j).ge _ hx _ hy).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      rw [← hor_vext u x, ← hor_vext u y]; exact norm_hor _ _
    · exact (norm_le_pi_norm (vext u x - vext u y) 2).trans
        (le_mul_of_one_le_left (norm_nonneg _) hD)

/-- The map of the plane at the height `z`. -/
def sliceMap (F : Sp 3 → Sp 3) (z : ℝ) (p : Sp 2) : Sp 2 := hor (F (emb (pt p z)))

/-- **The restriction of a map to a height.** -/
theorem IsDist.slice {F : Sp 3 → Sp 3} (h : IsDist D F (wall C α β) (wall C α β))
    (hh : ∀ x ∈ wall C α β, F x 2 = x 2) (hz : z ∈ Icc α β) :
    IsDist D (sliceMap F z) C C := by
  obtain ⟨ι, i, Q, hn, hQ, hp⟩ := h.pieces
  have mem : ∀ {p}, p ∈ C → emb (pt p z) ∈ wall C α β := fun hp => ⟨by rw [hor_emb]; exact hp, hz⟩
  have sub : ∀ j, Q j ⊆ wall C α β := fun j => hQ ▸ subset_iUnion Q j
  have ex : ∀ {p}, p ∈ C → F (emb (pt p z)) = emb (pt (sliceMap F z p) z) := fun hp =>
    sp3_ext (hor_emb (pt (sliceMap F z _) z)).symm (hh _ (mem hp))
  have cst : ∀ p p' : Sp 2, ‖emb (pt p z) - emb (pt p' z)‖ = ‖p - p'‖ := fun p p' => by
    rw [norm_level (x := emb (pt p z)) (y := emb (pt p' z)) rfl, hor_emb, hor_emb]; rfl
  have inC : ∀ {j p}, emb (pt p z) ∈ Q j → p ∈ C := fun {j p} hp => by
    have := (sub j hp).1; rwa [hor_emb] at this
  have cont : Continuous fun p : Sp 2 => emb (pt p z) :=
    continuous_embpt.comp (continuous_id.prodMk continuous_const)
  have combo : ∀ (p p' : Sp 2) (s t : ℝ), s + t = 1 →
      emb (pt (s • p + t • p') z) = s • emb (pt p z) + t • emb (pt p' z) := by
    intro p p' s t hst
    refine sp3_ext ?_ ?_
    · rw [hor_emb, map_add, map_smul, map_smul, hor_emb, hor_emb]; rfl
    · change z = s * z + t * z
      rw [← add_mul, hst, one_mul]
  refine ⟨h.one_le, fun p hp p' hp' e => ?_, ?_, ι, i, fun j => {p | emb (pt p z) ∈ Q j}, hn, ?_,
    fun j => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have := h.inj (mem hp) (mem hp') (by rw [ex hp, ex hp', e])
    have := congrArg hor this
    rwa [hor_emb, hor_emb] at this
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (h.mapsTo (mem hp)).1
    · intro hy
      obtain ⟨x, hx, e⟩ := h.image.symm.subset (mem hy)
      have x2 : x 2 = z := by rw [← hh x hx, e]; rfl
      refine ⟨hor x, hx.1, ?_⟩
      have : emb (pt (hor x) z) = x := by rw [← x2]; exact emb_hor x
      rw [sliceMap, this, e, hor_emb]; rfl
  · ext p
    constructor
    · intro hp; obtain ⟨j, hj⟩ := mem_iUnion.1 hp; exact inC hj
    · intro hp
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hQ.symm ▸ mem hp : emb (pt p z) ∈ ⋃ j, Q j)
      exact mem_iUnion.2 ⟨j, hj⟩
  · refine ((hp j).compact.image hor.continuous).of_isClosed_subset
      ((hp j).compact.isClosed.preimage cont) fun p hp => ⟨_, hp, hor_emb _⟩
  · intro p hp' p' hp'' s t hs ht hst
    change emb _ ∈ Q j
    rw [combo p p' s t hst]
    exact (hp j).convex hp' hp'' hs ht hst
  · intro p hp' p' hp'' s t hs ht hst
    rw [sliceMap, combo p p' s t hst, (hp j).aff _ hp' _ hp'' s t hs ht hst, map_add, map_smul,
      map_smul]
    rfl
  · intro p hp' p' hp''
    have := (hp j).le _ hp' _ hp''
    rwa [ex (inC hp'), ex (inC hp''), cst, cst] at this
  · intro p hp' p' hp''
    have := (hp j).ge _ hp' _ hp''
    rwa [ex (inC hp'), ex (inC hp''), cst, cst] at this

/-- **Two maps that agree at the height `β` are glued.** -/
theorem stack_two {f f' : Sp 3 → Sp 3} (h : IsDist D f (wall C α β) (wall C α β))
    (h' : IsDist D' f' (wall C β γ) (wall C β γ)) (hh : ∀ x ∈ wall C α β, f x 2 = x 2)
    (hh' : ∀ x ∈ wall C β γ, f' x 2 = x 2) (hαβ : α ≤ β) (hβγ : β ≤ γ)
    (e : ∀ p ∈ C, f (emb (pt p β)) = f' (emb (pt p β))) : ∃ φ : Sp 3 → Sp 3,
      IsDist (D + D') φ (wall C α γ) (wall C α γ) ∧ (∀ x ∈ wall C α γ, φ x 2 = x 2) ∧
      EqOn φ f (wall C α β) ∧ EqOn φ f' (wall C β γ) := by
  have u : wall C α β ∪ wall C β γ = wall C α γ := by
    ext x
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      exacts [⟨h1, h2, h3.trans hβγ⟩, ⟨h1, hαβ.trans h2, h3⟩]
    · rintro ⟨h1, h2, h3⟩
      exact (le_total (x 2) β).imp (fun k => ⟨h1, h2, k⟩) fun k => ⟨h1, k, h3⟩
  have lv : ∀ {x : Sp 3}, x 2 = β → emb (pt (hor x) β) = x := fun hx => by
    rw [← hx]; exact emb_hor _
  obtain ⟨φ, h1, h2, h3⟩ := h.glue h' (fun x hx => by
    have := e (hor x) hx.1.1
    rwa [lv (le_antisymm hx.1.2.2 hx.2.2.1)] at this) (by
    rintro y ⟨hy, hy'⟩
    obtain ⟨x, hx, rfl⟩ := h.image.symm.subset hy
    exact ⟨x, ⟨hx, hx.1, by rw [← hh x hx]; exact hy'.2.1, hx.2.2.trans hβγ⟩, rfl⟩)
  rw [u] at h1
  refine ⟨φ, h1, fun x hx => ?_, h2, h3⟩
  rcases u.symm.subset hx with k | k
  · rw [h2 k]; exact hh x k
  · rw [h3 k]; exact hh' x k

/-- A surface that is vertical on `[a, a + η]` and on `[b - η, b]`, and is a displacement between
these two parts. The set `{p | emb (pt p a) ∈ S}` is its section at the height `a`. -/
structure IsBand (C : Set (Sp 2)) (S : Set (Sp 3)) (a b η K : ℝ) : Prop where
  low : ∀ x ∈ S, x 2 ∈ Icc a (a + η) → ∀ z ∈ Icc a (a + η), emb (pt (hor x) z) ∈ S
  high : ∀ x ∈ S, x 2 ∈ Icc (b - η) b → ∀ z ∈ Icc (b - η) b, emb (pt (hor x) z) ∈ S
  move : ∃ G : Sp 3 → Sp 3,
    IsDist K G (wall C (a + η) (b - η)) (wall C (a + η) (b - η)) ∧
    (∀ x ∈ wall C (a + η) (b - η), G x 2 = x 2) ∧
    (∀ x ∈ wall C (a + η) (b - η), x 2 = a + η → G x = x) ∧
    {x ∈ S | a + η ≤ x 2 ∧ x 2 ≤ b - η} = G '' wall {p | emb (pt p a) ∈ S} (a + η) (b - η)

/-- The bound for the band. -/
noncomputable def bandC (N R₀ δ D : ℝ) : ℝ :=
  (D + slabConst N R₀ δ) * (2 + 36 * (4 * R₀ / δ) ^ 2) * (D + slabConst N R₀ δ)

/-- The weight of the coefficients of the map of the middle of a band. -/
def joinW (k ku : ℕ) : ℕ := 25 * (ku + 2 * slabW k 4 + k + 1) + 130 * (3 * k + 5) + 200

/-- The weight of the coefficients of the map of a band. -/
def bandW (k ku : ℕ) : ℕ := 3 * slabW k 4 + 4 * joinW k ku

/-- The number of pieces of the map of a band. -/
noncomputable def bandN (N n : ℝ) : ℝ := N * 625 * (n + 24 * (n + N * 625) + N * 625)

/-- **The map of a band.** If the data are rational, its coefficients are rational and
controlled. -/
theorem band_map {T : SimplicialComplex ℝ (Sp 3)} {N R₀ δ r a b : ℝ} {c : Sp 2}
    (h : Regular T R₀ δ a b) (hT : T.faces.Finite) (hN1 : 1 ≤ N)
    (hN : (T.faces.ncard : ℝ) ≤ N)
    (cover : ∀ x : Sp 3, a ≤ x 2 → x 2 ≤ b → (x ∈ T.space ↔ hor x ∈ closedBall c r))
    (inC : ∀ s ∈ T.faces, ∀ w ∈ s, hor w ∈ closedBall c r) (hr : δ ≤ r) (hrR : r ≤ R₀)
    (hba : b - a ≤ 2 * R₀) {u : Sp 2 → Sp 2} (hu : IsDist D u (closedBall c r) (closedBall c r))
    (su : PresSides c r u) : ∃ H : Sp 3 → Sp 3,
      IsDist (bandC N R₀ δ D) H (wall (closedBall c r) a b) (wall (closedBall c r) a b) ∧
      (∀ x ∈ wall (closedBall c r) a b, H x 2 = x 2) ∧
      (∀ p ∈ closedBall c r, H (emb (pt p a)) = emb (pt (u p) a)) ∧
      (∀ p ∈ closedBall c r, H (emb (pt p b)) = emb (pt p b)) ∧
      (∀ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces →
        IsBand (closedBall c r) (H '' (K.space ∩ wall (closedBall c r) a b)) a b ((b - a) / 4)
          (bandC N R₀ δ D)) ∧
      ∀ (Q : ℝ) (k ku : ℕ) (n : ℝ), 1 ≤ Q → RatCx Q k T → Wt Q k a → Wt Q k b →
        (∀ i, Wt Q k (c i)) → Wt Q k r → 1 ≤ n →
        IsRatPW Q ku n (fun x => emb (pt (u (hor x)) (x 2))) (wall (closedBall c r) a b) →
        IsRatPW Q (bandW k ku) (bandN N n) H (wall (closedBall c r) a b) := by
  have hδ := h.pos
  have hab := h.lt
  have hR := h.one_le
  have hr0 : 0 < r := hδ.trans_le hr
  set C := closedBall c r with hC
  obtain ⟨E, E1, E2, E3, E4, P₀, EP, Pm, Ph, ER⟩ := slab_inverse h hT hN1 hN
  have eS : inSlab T a b = wall C a b := by
    ext x
    exact ⟨fun k => ⟨(cover x k.2.1 k.2.2).1 k.1, k.2⟩, fun k =>
      ⟨(cover x k.2.1 k.2.2).2 k.1, k.2⟩⟩
  have eO : overSec T a b = wall C a b := by
    ext x
    have := cover (lev a x) le_rfl hab.le
    rw [hor_lev] at this
    exact and_congr_left fun _ => this
  have sidesE : ∀ x ∈ wall C a b, ∀ i ε,
      hor (E x) i = c i + sg ε * r ↔ hor x i = c i + sg ε * r := by
    intro x hx i ε
    have key : ∀ y : Sp 3, hor y i = c i + sg ε * r ↔ hc i ε y = r + sg ε * c i := fun y => by
      rw [hc_apply]
      rcases sg_cases ε with e | e <;> rw [e] <;> constructor <;> intro h <;> linarith
    have cutC : ∀ s ∈ T.faces, (∀ w ∈ s, hc i ε w ≤ r + sg ε * c i) ∨
        ∀ w ∈ s, r + sg ε * c i ≤ hc i ε w := by
      refine fun s hs => Or.inl fun w hw => ?_
      have h1 := inC s hs w hw
      rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg hr0.le] at h1
      have h1 := abs_le.1 (h1 i)
      rw [Pi.sub_apply] at h1
      rw [hc_apply]
      rcases sg_cases ε with e | e <;> rw [e] <;> linarith
    have := inverse_cut E4 E1.mapsTo (hc i ε) (hc_lev i ε a) cutC (eS.symm.subset hx)
    rw [key, key, le_antisymm_iff, le_antisymm_iff (a := hc i ε x)]
    exact and_congr this.1 this.2
  have subE : ∀ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces → ∀ x ∈ wall C a b,
      lev a (E x) ∈ K.space ↔ x ∈ K.space := fun K hK x hx =>
    inverse_sub E4 E1.mapsTo hK subset_rfl (eS.symm.subset hx)
  rw [eS] at E1 E2 E3 Pm ER
  rw [eO] at E1 EP Pm Ph ER
  set K₀ := slabConst N R₀ δ with hK₀
  -- the inverse of the section of `E` at the height `b`
  have e1 := E1.slice E2 (z := b) ⟨hab.le, le_rfl⟩
  obtain ⟨w, w1, w2, w3⟩ := e1.symm
  have memb : ∀ {p z}, p ∈ C → z ∈ Icc a b → emb (pt p z) ∈ wall C a b := fun hp hz =>
    ⟨by rw [hor_emb]; exact hp, hz⟩
  have sw : PresSides c r w := by
    intro x hx i ε
    have h1 := sidesE _ (memb (w1.mapsTo hx) ⟨hab.le, le_rfl⟩) i ε
    rw [hor_emb] at h1
    have h2 : hor (E (emb (pt (w x) b))) = x := w3 hx
    rw [h2] at h1
    exact h1.symm
  set η := (b - a) / 4 with hη
  have η0 : 0 < η := by rw [hη]; linarith
  have hab' : a + η < b - η := by rw [hη]; linarith
  set D' := D + K₀ with hD'
  have hD1 := hu.one_le
  have hK1 := E1.one_le
  set M := 4 * R₀ / δ with hM
  have M1 : 1 ≤ M := by rw [hM, le_div_iff₀ hδ]; linarith [h.le_one]
  have Mδ : M * δ = 4 * R₀ := div_mul_cancel₀ _ hδ.ne'
  have hgap := h.gap
  obtain ⟨J, J1, J2, J3, J4, J5⟩ := join_lemma (M := M) hr0 hab' (hu.mono (by linarith : D ≤ D'))
    (w1.mono (by linarith : K₀ ≤ D')) su sw M1 (by
      have : R₀ ≤ M * ((b - η - (a + η)) / 2) := by
        have e : (b - η - (a + η)) / 2 = (b - a) / 4 := by rw [hη]; ring
        rw [e]; nlinarith
      linarith) (by
      have e : (b - η - (a + η)) / 2 = (b - a) / 4 := by rw [hη]; ring
      rw [e]; nlinarith)
  obtain ⟨Q, Q1, Q2, Q3, Q4⟩ := stack_two (hu.prod a (a + η)) J1 (fun _ _ => rfl) J2
    (by linarith) hab'.le (fun p hp => by
      rw [J3 p hp]; exact sp3_ext (by rw [hor_vext, hor_emb, hor_emb]; rfl) rfl)
  obtain ⟨J', P1, P2, P3, P4⟩ := stack_two Q1 (w1.prod (b - η) b) Q2 (fun _ _ => rfl)
    (by linarith) (by linarith) (fun p hp => by
      rw [Q4 ⟨by rw [hor_emb]; exact hp, hab'.le, le_rfl⟩, J4 p hp]
      exact sp3_ext (by rw [hor_vext, hor_emb, hor_emb]; rfl) rfl)
  have M2 : 1 ≤ M ^ 2 := one_le_pow₀ M1
  have P1' := P1.mono (R' := D' * (2 + 36 * M ^ 2)) (by nlinarith)
  -- the three parts of `J'`
  have low : ∀ x ∈ wall C a (a + η), J' x = vext u x := fun x hx => by
    rw [P3 ⟨hx.1, hx.2.1, hx.2.2.trans hab'.le⟩, Q3 hx]
  have mid : ∀ x ∈ wall C (a + η) (b - η), J' x = J x := fun x hx => by
    rw [P3 ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩, Q4 hx]
  have high : ∀ x ∈ wall C (b - η) b, J' x = vext w x := fun x hx => P4 hx
  have hbound : D' * (2 + 36 * M ^ 2) * K₀ ≤ bandC N R₀ δ D := by
    unfold bandC
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨J' ∘ E, (P1'.comp E1).mono hbound, fun x hx => ?_, fun p hp => ?_, fun p hp => ?_,
    fun K hK => ?_, ?_⟩
  · exact (P2 _ (E1.mapsTo hx)).trans (E2 x hx)
  · change J' (E (emb (pt p a))) = _
    rw [E3 _ (memb hp ⟨le_rfl, hab.le⟩) rfl,
      low _ ⟨by rw [hor_emb]; exact hp, le_rfl, by change a ≤ a + η; linarith⟩]
    exact sp3_ext (by rw [hor_vext, hor_emb, hor_emb]; rfl) rfl
  · change J' (E (emb (pt p b))) = _
    have hx := memb hp ⟨hab.le, le_rfl⟩
    have h2 : E (emb (pt p b)) 2 = b := E2 _ hx
    rw [high _ ⟨(E1.mapsTo hx).1, by rw [h2]; linarith, h2.le⟩]
    refine sp3_ext ?_ h2
    rw [hor_vext, hor_emb]; exact w2 hp
  · set Sf := (J' ∘ E) '' (K.space ∩ wall C a b) with hSf
    -- the surface is the image by `J'` of a vertical set
    have mem : ∀ y, y ∈ Sf ↔ ∃ x ∈ wall C a b, lev a x ∈ K.space ∧ J' x = y := by
      intro y
      constructor
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
        exact ⟨E x, E1.mapsTo h2, (subE K hK x h2).2 h1, rfl⟩
      · rintro ⟨x, h1, h2, rfl⟩
        obtain ⟨x', hx', rfl⟩ := E1.image.symm.subset h1
        exact ⟨x', ⟨(subE K hK x' hx').1 h2, hx'⟩, rfl⟩
    -- a part where `J'` is a vertical extension
    have collar : ∀ {α β : ℝ} {f : Sp 2 → Sp 2}, a ≤ α → β ≤ b →
        (∀ x ∈ wall C α β, J' x = vext f x) → ∀ x ∈ Sf, x 2 ∈ Icc α β → ∀ z ∈ Icc α β,
          emb (pt (hor x) z) ∈ Sf := by
      intro α β f hα hβ hf x hx hx2 z hz
      obtain ⟨y, hy, hy', rfl⟩ := (mem x).1 hx
      rw [P2 y hy] at hx2
      have hm : emb (pt (hor y) z) ∈ wall C α β := ⟨by rw [hor_emb]; exact hy.1, hz⟩
      refine (mem _).2 ⟨emb (pt (hor y) z), ⟨hm.1, hα.trans hz.1, hz.2.trans hβ⟩, ?_, ?_⟩
      · have : lev a (emb (pt (hor y) z)) = lev a y :=
          sp3_ext (by rw [hor_lev, hor_lev, hor_emb]; rfl) rfl
        rw [this]; exact hy'
      · rw [hf _ hm, hf y ⟨hy.1, hx2⟩]
        exact sp3_ext (by rw [hor_vext, hor_emb, hor_emb, pt_fst, pt_fst, hor_vext]) rfl
    refine ⟨collar le_rfl (by linarith) low, collar (by linarith) le_rfl high, ?_⟩
    obtain ⟨u', u1, u2, u3⟩ := hu.symm
    refine ⟨J ∘ vext u', (J1.comp (u1.prod (a + η) (b - η))).mono ?_, fun x hx => ?_,
      fun x hx hxa => ?_, ?_⟩
    · unfold bandC
      rw [← hK₀, ← hD', ← hM]
      have : 36 * M ^ 2 * D' ≤ D' * (2 + 36 * M ^ 2) := by nlinarith
      exact mul_le_mul this (by linarith) (by linarith) (by positivity)
    · exact J2 _ ((u1.prod _ _).mapsTo hx)
    · have e : vext u' x = emb (pt (u' (hor x)) (a + η)) := by rw [← hxa]; rfl
      change J (vext u' x) = x
      rw [e, J3 _ (u1.mapsTo hx.1), u3 hx.1, ← hxa, emb_hor]
    · ext x
      constructor
      · rintro ⟨hx, hx2⟩
        obtain ⟨y, hy, hy', rfl⟩ := (mem x).1 hx
        rw [P2 y hy] at hx2
        have ha : lev a y ∈ wall C a (a + η) := ⟨by rw [hor_lev]; exact hy.1, le_rfl, by
          change a ≤ a + η; linarith⟩
        refine ⟨vext u y, ⟨?_, hx2⟩, ?_⟩
        · change emb (pt (hor (vext u y)) a) ∈ Sf
          refine (mem _).2 ⟨lev a y, ⟨ha.1, le_rfl, hab.le⟩, ?_, ?_⟩
          · have : lev a (lev a y) = lev a y := sp3_ext (by rw [hor_lev]) rfl
            rw [this]; exact hy'
          · rw [low _ ha]
            exact sp3_ext (by rw [hor_vext, hor_emb, hor_lev, pt_fst, hor_vext]) rfl
        · have : vext u' (vext u y) = y :=
            sp3_ext (by rw [hor_vext, hor_vext]; exact u2 hy.1) rfl
          change J (vext u' (vext u y)) = J' y
          rw [this, mid y ⟨hy.1, hx2⟩]
      · rintro ⟨y, ⟨hy, hy2⟩, rfl⟩
        have hy : emb (pt (hor y) a) ∈ Sf := hy
        obtain ⟨x, hx, hx', e⟩ := (mem _).1 hy
        have x2 : x 2 = a := by rw [← P2 x hx, e]; rfl
        have ex : u (hor x) = hor y := by
          rw [low x ⟨hx.1, x2.ge, by rw [x2]; linarith⟩] at e
          have := congrArg hor e
          rwa [hor_vext, hor_emb] at this
        have hm : emb (pt (hor x) (y 2)) ∈ wall C (a + η) (b - η) :=
          ⟨by rw [hor_emb]; exact hx.1, hy2⟩
        have ev : vext u' y = emb (pt (hor x) (y 2)) :=
          sp3_ext (by rw [hor_vext, hor_emb, ← ex, u2 hx.1]; rfl) rfl
        change J (vext u' y) ∈ _
        rw [ev]
        have hy3 : a + η ≤ y 2 ∧ y 2 ≤ b - η := hy2
        have hm' : emb (pt (hor x) (y 2)) ∈ wall C a b :=
          ⟨hm.1, show a ≤ y 2 by linarith [hy3.1], show y 2 ≤ b by linarith [hy3.2]⟩
        refine ⟨(mem _).2 ⟨_, hm', ?_, mid _ hm⟩, ?_⟩
        · have : lev a (emb (pt (hor x) (y 2))) = lev a x :=
            sp3_ext (by rw [hor_lev, hor_lev, hor_emb]; rfl) rfl
          rw [this]; exact hx'
        · rw [J2 _ hm]; exact hy2
  · intro Q k ku n hQ rc wa wb wc wr hn hu'
    obtain ⟨rP, rE⟩ := ER Q k hQ rc wa wb
    have w4 : Wt Q 5 (4 : ℝ) := by simpa using Wt.natCast hQ 4
    have wη : Wt Q (2 * k + 5) η := ((wb.sub wa).div w4).mono hQ (by omega)
    have wlo : Wt Q (3 * k + 5) (a + η) := (wa.add wη).mono hQ (by omega)
    have whi : Wt Q (3 * k + 5) (b - η) := (wb.sub wη).mono hQ (by omega)
    have N0 : (0 : ℝ) ≤ N * 625 := by nlinarith
    -- `w` is the section of `P₀` at the height `b`
    have ew : ∀ p ∈ C, w p = sliceMap P₀ b p := by
      intro p hp
      have hx := memb hp ⟨hab.le, le_rfl⟩
      have h1 : P₀ (emb (pt p b)) ∈ wall C a b := Pm hx
      have h2 : P₀ (emb (pt p b)) 2 = b := Ph _ hx
      have h3 : E (emb (pt (sliceMap P₀ b p) b)) = emb (pt p b) := by
        have : emb (pt (sliceMap P₀ b p) b) = P₀ (emb (pt p b)) :=
          sp3_ext (hor_emb _) h2.symm
        rw [this]; exact EP hx
      have h4 : sliceMap E b (sliceMap P₀ b p) = p := by
        change hor (E (emb (pt (sliceMap P₀ b p) b))) = p
        rw [h3, hor_emb]; rfl
      have := w2 (x := sliceMap P₀ b p) h1.1
      rwa [h4] at this
    have rw' : IsRatPW Q (2 * slabW k 4 + k + 1) (N * 625)
        (fun x => emb (pt (w (hor x)) (x 2))) (wall C a b) := by
      refine (rP.vslice wb (A' := wall C a b) (fun x hx => ?_) hQ).congr fun x hx => ?_
      · exact ⟨by rw [hor_lev]; exact hx.1, hab.le, le_rfl⟩
      · beta_reduce
        rw [ew _ hx.1]; rfl
    have rJ := J5 Q (3 * k + 5) (ku + 2 * slabW k 4 + k + 1) (n + N * 625) hQ
      (fun i => (wc i).mono hQ (by omega)) (wr.mono hQ (by omega)) wlo whi (by linarith)
      (hu'.mono hQ (by omega) (by linarith) fun x hx =>
        ⟨hx.1, by rw [hx.2]; linarith, by rw [hx.2]; linarith⟩)
      (rw'.mono hQ (by omega) (by linarith) fun x hx =>
        ⟨hx.1, by rw [hx.2]; linarith, by rw [hx.2]; linarith⟩)
    have clw : ∀ α β, IsClosed (wall C α β) := fun α β =>
      (isCompact_wall (isCompact_closedBall c r) α β).isClosed
    have r1 : IsRatPW Q (joinW k ku) n J' (wall C a (a + η)) :=
      (hu'.mono hQ (by unfold joinW; omega) le_rfl fun x hx =>
        ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩).congr fun x hx => low x hx
    have r2 : IsRatPW Q (joinW k ku) (24 * (n + N * 625)) J' (wall C (a + η) (b - η)) :=
      rJ.congr fun x hx => mid x hx
    have r3 : IsRatPW Q (joinW k ku) (N * 625) J' (wall C (b - η) b) :=
      (rw'.mono hQ (by unfold joinW; omega) le_rfl fun x hx =>
        ⟨hx.1, by linarith [hx.2.1], hx.2.2⟩).congr fun x hx => high x hx
    have rJ' : IsRatPW Q (joinW k ku) (n + 24 * (n + N * 625) + N * 625) J' (wall C a b) :=
      ((r1.union r2 (clw _ _) (clw _ _)).union r3 ((clw _ _).union (clw _ _)) (clw _ _)).mono hQ
        le_rfl le_rfl fun x hx => by
          rcases le_total (x 2) (a + η) with k1 | k1
          · exact Or.inl (Or.inl ⟨hx.1, hx.2.1, k1⟩)
          · rcases le_total (x 2) (b - η) with k2 | k2
            · exact Or.inl (Or.inr ⟨hx.1, k1, k2⟩)
            · exact Or.inr ⟨hx.1, k2, hx.2.2⟩
    exact rJ'.comp rE E1.mapsTo hQ

end DetCofPos.Alexander
