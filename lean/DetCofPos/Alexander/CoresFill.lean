import DetCofPos.Alexander.LevelArr
import DetCofPos.Alexander.Cores
import DetCofPos.Alexander.StagedFill

/-!
# A chain of cores in an adapted triangulation is filled

`IsCores.filled`: the surface is a chain of cores (`IsCores`), and the triangulation is adapted to
the horizontal planes (`IsLevelArr`) at the following heights: the ends and the middle of each core,
and the heights `u k - η ± η / (2 + e)` and `w k + η ± η / (2 + e)` of the bases of the cylinders
of Proposition 3.2 of [Alex], for each integer `e` at most the number of simplices of the surface.
Then the conditions `Adapted` and `AdaptedEvents` of `staged_fill` hold, and the sphere is filled.

The integer `e` stands for the depth of a disc of a level. It is at most the number of discs of the
level, which is at most the number of simplices of a complex whose space is the surface
(`card_discs_le`): the heights are known before the triangulation is chosen.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- The number of discs bounded by the curves of a level is at most the number of simplices of the
surface. -/
theorem card_discs_le {S₀ : SimplicialComplex ℝ (Sp 3)} (hfin : S₀.faces.Finite) {Γ : Set (Sp 2)}
    {s : ℝ} (hY : ∀ p, lifted s p ∈ S₀.space ↔ p ∈ Γ) {𝒟 : Finset (Set (Sp 2))}
    (hd : ∀ P ∈ 𝒟, IsPlaneDisc P)
    (hdj : ∀ P ∈ 𝒟, ∀ Q ∈ 𝒟, P ≠ Q → Disjoint (frontier P) (frontier Q))
    (hΓ : Γ = {p | ∃ P ∈ 𝒟, p ∈ frontier P}) : 𝒟.card ≤ S₀.faces.ncard := by
  classical
  have ex : ∀ P, ∃ t : Finset (Sp 3), P ∈ 𝒟 → t ∈ S₀.faces ∧
      ∃ p ∈ frontier P, lifted s p ∈ convexHull ℝ (t : Set (Sp 3)) := by
    intro P
    by_cases hP : P ∈ 𝒟
    · obtain ⟨p, hp⟩ := (hd P hP).frontier_nonempty
      have : lifted s p ∈ S₀.space := (hY p).2 (hΓ ▸ ⟨P, hP, hp⟩)
      obtain ⟨t, ht, hpt⟩ := SimplicialComplex.mem_space_iff.1 this
      exact ⟨t, fun _ => ⟨ht, p, hp, hpt⟩⟩
    · exact ⟨∅, fun k => absurd k hP⟩
  choose f hf using ex
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_le_card_of_injOn f
    (fun P hP => hfin.mem_toFinset.2 (hf P (by simpa using hP)).1) ?_
  intro P hP P' hP' e
  have hP : P ∈ 𝒟 := by simpa using hP
  have hP' : P' ∈ 𝒟 := by simpa using hP'
  by_contra hne
  obtain ⟨ht, p, hp, hpt⟩ := hf P hP
  obtain ⟨-, p', hp', hpt'⟩ := hf P' hP'
  rw [← e] at hpt'
  have seg : segment ℝ (lifted s p) (lifted s p') ⊆ S₀.space := fun z hz =>
    S₀.convexHull_subset_space ht ((convex_convexHull ℝ _).segment_subset hpt hpt' hz)
  have sub : hor '' segment ℝ (lifted s p) (lifted s p') ⊆ Γ := by
    rintro _ ⟨z, hz, rfl⟩
    have z2 : z 2 = s := by
      obtain ⟨a, b, -, -, hab, rfl⟩ := hz
      change a * s + b * s = s
      rw [← add_mul, hab, one_mul]
    rw [← hY, lifted_hor z2]
    exact seg hz
  have pc : IsPreconnected (hor '' segment ℝ (lifted s p) (lifted s p')) :=
    (convex_segment _ _).isPreconnected.image _ hor.continuous.continuousOn
  obtain ⟨q, -, hq⟩ := isPreconnected_closed_iff.1 pc (frontier P)
    {p | ∃ Q ∈ 𝒟.erase P, p ∈ frontier Q} isClosed_frontier (isClosed_curves _)
    (fun q hq => by
      have := sub hq
      rw [hΓ] at this
      obtain ⟨Q, hQ, hqQ⟩ := this
      by_cases e' : Q = P
      · exact Or.inl (e' ▸ hqQ)
      · exact Or.inr ⟨Q, Finset.mem_erase.2 ⟨e', hQ⟩, hqQ⟩)
    ⟨p, ⟨lifted s p, left_mem_segment _ _ _, hor_lifted p⟩, hp⟩
    ⟨p', ⟨lifted s p', right_mem_segment _ _ _, hor_lifted p'⟩, P',
      Finset.mem_erase.2 ⟨fun k => hne k.symm, hP'⟩, hp'⟩
  obtain ⟨hq1, Q, hQ, hq2⟩ := hq
  exact Set.disjoint_left.1 (hdj P hP Q (Finset.mem_of_mem_erase hQ)
    (Finset.ne_of_mem_erase hQ).symm) hq1 hq2

/-- The depth of a disc is at most the number of discs of its level. -/
theorem Staging.depth_le_card (σ : Staging) (i : ℕ) (P : Set (Sp 2)) :
    σ.depth i P ≤ (σ.discs i).card := by
  classical
  unfold Staging.depth
  exact Finset.sup_le fun c hc =>
    Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hc).1)

/-- A point with strict inequalities is in the interior of the box. -/
theorem mem_interior_wall {C : Set (Sp 2)} {lo hi : ℝ} {x : Sp 3} (h : hor x ∈ interior C)
    (h1 : lo < x 2) (h2 : x 2 < hi) : x ∈ interior (wall C lo hi) := by
  have o : IsOpen {y : Sp 3 | hor y ∈ interior C ∧ lo < y 2 ∧ y 2 < hi} :=
    (isOpen_interior.preimage hor.continuous).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt (continuous_apply 2) continuous_const))
  have sub : {y : Sp 3 | hor y ∈ interior C ∧ lo < y 2 ∧ y 2 < hi} ⊆ wall C lo hi :=
    fun y hy => ⟨interior_subset hy.1, hy.2.1.le, hy.2.2.le⟩
  exact interior_maximal sub o ⟨h, h1, h2⟩

/-- The constant of a displacement can be increased. -/
theorem IsMove.mono {N N' : ℝ} {C Γ : Set (Sp 2)} {S : Set (Sp 3)} {α β : ℝ}
    (h : IsMove N C Γ S α β) (h0 : 0 ≤ N) (hN : N ≤ N') : IsMove N' C Γ S α β := by
  obtain ⟨G, g1, g2, g3, g4⟩ := h
  exact ⟨G, g1.mono (Real.exp_le_exp.2 (pow_le_pow_left₀ h0 hN 2)), g2, g3, g4⟩

/-- The constant of the displacements of a chain of cores can be increased. -/
theorem IsCores.mono {N N' ℓ : ℝ} {C : Set (Sp 2)} {X : Set (Sp 3)} {K : ℕ} {u w : ℕ → ℝ}
    {Γ : ℕ → Set (Sp 2)} (h : IsCores N C X ℓ K u w Γ) (h0 : 0 ≤ N) (hN : N ≤ N') :
    IsCores N' C X ℓ K u w Γ :=
  ⟨h.col_le, h.gap, h.core_lt, h.col,
    fun k hk => (h.core k hk).imp (fun m : IsMove N C (Γ k) X (u k) (w (k + 1)) => m.mono h0 hN) id,
    h.ev⟩

/-- **A chain of cores in an adapted triangulation is filled.** -/
theorem IsCores.filled {T S S₀ : SimplicialComplex ℝ (Sp 3)} {N R₀ ℓ η : ℝ} {σ : Type}
    {𝒞 : σ → Fin 4 → ℤ} {C : Set (Sp 2)} {lo hi : ℝ} {ℋ : Set ℝ} {K : ℕ} {u w : ℕ → ℝ}
    {Γ : ℕ → Set (Sp 2)} (g : Good T N R₀) (σS : IsSphCx T S)
    (hSi : S.space ⊆ interior T.space) (hS : S.space = S₀.space)
    (arr : IsLevelArr T S₀ 𝒞 C lo hi ℋ) (h : IsCores N C S.space ℓ K u w Γ)
    (sq : ∃ c : Sp 2, ∃ r > 0, C = closedBall c r) (ins : ∀ x ∈ S.space, hor x ∈ interior C)
    (η0 : 0 < η) (hη : 4 * η < ℓ) (e0 : w 0 + 2 * η ≤ u 0) (eK : w K + 2 * η ≤ u K)
    (bd : ∀ x ∈ S.space, w 0 ≤ x 2 ∧ x 2 ≤ u K) (Γ0 : Γ 0 = ∅) (ΓK : Γ K = ∅)
    (hu : ∀ k < K, u k ∈ ℋ) (hw : ∀ k < K, w (k + 1) ∈ ℋ)
    (hm : ∀ k < K, (u k + w (k + 1)) / 2 ∈ ℋ)
    (hl : ∀ k, 0 < k → k < K → ∀ e : ℕ, e ≤ S₀.faces.ncard →
      u k - η - η / (2 + e) ∈ ℋ ∧ u k - η + η / (2 + e) ∈ ℋ ∧
      w k + η - η / (2 + e) ∈ ℋ ∧ w k + η + η / (2 + e) ∈ ℋ) :
    Filled (Dbl ℝ) (bdConst N) (Real.exp (160001800 * N ^ 3)) (inside S.space) S.space := by
  classical
  have hT := g.fin
  obtain ⟨c, r, r0, rfl⟩ := sq
  have cC : IsCompact (closedBall c r) := isCompact_closedBall c r
  have vC : Convex ℝ (closedBall c r) := convex_closedBall c r
  have hCi : closedBall c r ⊆ closure (interior (closedBall c r)) := by
    rw [interior_closedBall c r0.ne', closure_ball c r0.ne']
  -- the sphere has an empty interior
  obtain ⟨Kr, -, -, k3⟩ := σS.exists_region hT g.compl hSi
  have Yint : interior S.space = ∅ := k3.interior_eq_empty
  -- the columns
  have colw : ∀ k ≤ K, ∀ z : Sp 3, w k < z 2 → z 2 < u k → (z ∈ S.space ↔ hor z ∈ Γ k) :=
    fun k hk z h1 h2 => h.col k hk z h1.le h2.le
  have ΓC : ∀ k ≤ K, Γ k ⊆ interior (closedBall c r) := fun k hk p hp => by
    have h1 := (h.col k hk (lifted (w k) p) le_rfl (h.col_le k hk)).2 (by rwa [hor_lifted])
    have h2 := ins _ h1
    rwa [hor_lifted] at h2
  have wide : ∀ k, 0 < k → k < K → w k + 4 * η < u k := fun k k0 hk => by
    linarith [h.gap k k0 hk]
  have arm : ∀ k, 0 < k → k < K → ∀ p ∈ Γ k, ∃ d d', TwoArm (Γ k) p d d' := fun k k0 hk p hp =>
    exists_twoArm hT σS (by linarith [wide k k0 hk]) (colw k hk.le) hp
  have armAll : ∀ j ≤ K, ∀ p ∈ Γ j, ∃ d d', TwoArm (Γ j) p d d' := fun j hj p hp => by
    by_cases c : 0 < j ∧ j < K
    · exact arm j c.1 c.2 p hp
    · have : j = 0 ∨ j = K := by omega
      rcases this with rfl | rfl
      · rw [Γ0] at hp; exact absurd hp (notMem_empty p)
      · rw [ΓK] at hp; exact absurd hp (notMem_empty p)
  -- a height of reference in each inner column
  have ref : ∀ k, 0 < k → k < K → u k - η - η / 2 ∈ ℋ := fun k k0 hk => by
    have := (hl k k0 hk 0 (Nat.zero_le _)).1
    rwa [Nat.cast_zero, add_zero] at this
  -- the discs
  have ex : ∀ k, ∃ F : Finset (Set (Sp 2)),
      (∀ P ∈ F, IsPlaneDisc P ∧ P ⊆ interior (closedBall c r)) ∧
      (∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint (frontier P) (frontier Q)) ∧
      (k ≤ K → Γ k = {p | ∃ P ∈ F, p ∈ frontier P}) := by
    intro k
    by_cases hk : 0 < k ∧ k < K
    · obtain ⟨k0, hk⟩ := hk
      have s1 : w k < u k - η - η / 2 := by linarith [wide k k0 hk]
      have s2 : u k - η - η / 2 < u k := by linarith
      obtain ⟨cZ, sZ⟩ := arr.flat_column hS (colw k hk.le) (ref k k0 hk) s1 s2
      obtain ⟨F, F1, F2, F3⟩ := arr.flat_discs hT σS (ref k k0 hk) cZ sZ (arm k k0 hk)
        (ΓC k hk.le)
      exact ⟨F, fun P hP => ⟨(F1 P hP).1, (F1 P hP).2.1⟩, F2, fun _ => F3⟩
    · refine ⟨∅, fun P hP => absurd hP (Finset.notMem_empty P),
        fun P hP => absurd hP (Finset.notMem_empty P), fun hkK => ?_⟩
      have : k = 0 ∨ k = K := by omega
      rcases this with rfl | rfl
      · rw [Γ0]; ext p; simp
      · rw [ΓK]; ext p; simp
  choose 𝒟 D1 D2 D3 using ex
  have hd : ∀ k ≤ K, ∀ P ∈ 𝒟 k, IsPlaneDisc P := fun k _ P hP => (D1 k P hP).1
  have hdj : ∀ k ≤ K, ∀ P ∈ 𝒟 k, ∀ Q ∈ 𝒟 k, P ≠ Q → Disjoint (frontier P) (frontier Q) :=
    fun k _ => D2 k
  have hΓ : ∀ k ≤ K, Γ k = {p | ∃ P ∈ 𝒟 k, p ∈ frontier P} := D3
  have inner : ∀ k ≤ K, ∀ P ∈ 𝒟 k, 0 < k ∧ k < K := by
    intro k hk P hP
    obtain ⟨p, hp⟩ := (D1 k P hP).1.frontier_nonempty
    have hpΓ : p ∈ Γ k := by rw [hΓ k hk]; exact ⟨P, hP, hp⟩
    refine ⟨Nat.pos_of_ne_zero fun k0 => ?_, lt_of_le_of_ne hk fun kK => ?_⟩
    · rw [k0, Γ0] at hpΓ; exact hpΓ
    · rw [kK, ΓK] at hpΓ; exact hpΓ
  have card : ∀ k, 0 < k → k < K → (𝒟 k).card ≤ S₀.faces.ncard := fun k k0 hk => by
    have s1 : w k < u k - η - η / 2 := by linarith [wide k k0 hk]
    have s2 : u k - η - η / 2 < u k := by linarith
    refine card_discs_le arr.fin (s := u k - η - η / 2) (fun p => ?_) (hd k hk.le) (hdj k hk.le)
      (hΓ k hk.le)
    rw [← hS, colw k hk.le _ s1 s2, hor_lifted]
  -- the discs at the heights of `ℋ` in a column
  have colDisc : ∀ k, 0 < k → k < K → ∀ s ∈ ℋ, w k < s → s < u k → ∀ P ∈ 𝒟 k, HasDisc T P s :=
    fun k k0 hk s hs s1 s2 P hP => by
      obtain ⟨cZ, sZ⟩ := arr.flat_column hS (colw k hk.le) hs s1 s2
      exact (arr.hasDisc hT σS hs cZ sZ (arm k k0 hk) (ΓC k hk.le) (hd k hk.le) (hdj k hk.le)
        (hΓ k hk.le) P hP).2
  have hstaged := h.isStaged ⟨c, r, r0, rfl⟩ ins η0 hη e0 eK bd Γ0 ΓK hd hdj hΓ
  refine staged_fill g σS hSi hstaged ?_ ?_
  · -- the cylinders
    intro p hp
    obtain ⟨hpn, hpd⟩ := Staging.mem_idx.1 hp
    obtain ⟨i, P⟩ := p
    change i ≤ 2 * K - 1 at hpn
    change P ∈ 𝒟 ((i + 1) / 2) at hpd
    obtain ⟨k, hk⟩ : ∃ k, k = (i + 1) / 2 := ⟨_, rfl⟩
    rw [← hk] at hpd
    have hkK : k ≤ K := by omega
    obtain ⟨k0, hkK'⟩ := inner k hkK P hpd
    obtain ⟨e, he⟩ : ∃ e, e = (coreStaging K u w η 𝒟).depth i P := ⟨_, rfl⟩
    have e_le : e ≤ S₀.faces.ncard := by
      rw [he]
      refine ((coreStaging K u w η 𝒟).depth_le_card i P).trans ?_
      change (𝒟 ((i + 1) / 2)).card ≤ _
      rw [← hk]
      exact card k k0 hkK'
    obtain ⟨l1, l2, l3, l4⟩ := hl k k0 hkK' e e_le
    have e0' : (0 : ℝ) < 2 + (e : ℝ) := by positivity
    have wd : 0 < η / (2 + (e : ℝ)) := div_pos η0 e0'
    have wd' : η / (2 + (e : ℝ)) ≤ η / 2 :=
      div_le_div_of_nonneg_left η0.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) e])
    have wk := wide k k0 hkK'
    obtain ⟨z, hz, s1, s2, m1, m2⟩ : ∃ z : ℝ, (coreStaging K u w η 𝒟).z i = z ∧
        w k < z - η / (2 + (e : ℝ)) ∧ z + η / (2 + (e : ℝ)) < u k ∧
        z - η / (2 + (e : ℝ)) ∈ ℋ ∧ z + η / (2 + (e : ℝ)) ∈ ℋ := by
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · have : k = j := by omega
        subst this
        exact ⟨u k - η, coreStaging_z_even k, by linarith, by linarith, l1, l2⟩
      · have : k = j + 1 := by omega
        subst this
        exact ⟨w (j + 1) + η, coreStaging_z_odd j, by linarith, by linarith, l3, l4⟩
    have eb : (coreStaging K u w η 𝒟).band ⟨i, P⟩ =
        ⟨P, z - η / (2 + (e : ℝ)), z + η / (2 + (e : ℝ))⟩ := by
      rw [he, ← hz]; rfl
    rw [eb]
    have hPint := (D1 k P hpd).2
    refine ⟨(D1 k P hpd).1, ?_, colDisc k k0 hkK' _ m2 (by linarith) s2 P hpd,
      colDisc k k0 hkK' _ m1 s1 (by linarith) P hpd, ?_, ?_⟩
    · change z - η / (2 + (e : ℝ)) < z + η / (2 + (e : ℝ))
      linarith
    · exact arr.exists_cyl hS (colw k hkK) m1 m2 s1 s2 (hd k hkK) (hdj k hkK) (hΓ k hkK) hpd
        (hPint.trans interior_subset)
    · intro x hx
      rw [arr.space]
      exact mem_interior_wall (hPint hx.1) ((arr.mem _ m1).1.trans_le hx.2.1)
        (hx.2.2.trans_lt (arr.mem _ m2).2)
  · -- the events
    intro i hi s Q ev P hP
    change i < 2 * K - 1 at hi
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · have hk : k < K := by omega
      have e1 : (coreStaging K u w η 𝒟).z (2 * k) + (coreStaging K u w η 𝒟).η = u k := by
        rw [coreStaging_z_even]; change u k - η + η = u k; ring
      have e2 : (coreStaging K u w η 𝒟).z (2 * k + 1) - (coreStaging K u w η 𝒟).η =
          w (k + 1) := by
        rw [coreStaging_z_odd]; change w (k + 1) + η - η = w (k + 1); ring
      have c1 : (coreStaging K u w η 𝒟).curves (2 * k) = Γ k := by
        unfold Staging.curves; rw [coreStaging_discs_even, ← hΓ k hk.le]
      have c2 : (coreStaging K u w η 𝒟).curves (2 * k + 1) = Γ (k + 1) := by
        unfold Staging.curves; rw [coreStaging_discs_odd, ← hΓ (k + 1) hk]
      rw [e1, e2, c1, c2] at ev
      have hs : (u k + w (k + 1)) / 2 = s := by
        have := h.ev k hk s Q ev
        linarith
      have hsℋ : s ∈ ℋ := hs ▸ hm k hk
      obtain ⟨ev1, ev2⟩ := arr.event_discs hT σS hS ev (hu k hk) hsℋ (hw k hk)
        (armAll k hk.le) (armAll (k + 1) hk) (ΓC k hk.le) (ΓC (k + 1) hk) (hd k hk.le)
        (hdj k hk.le) (hΓ k hk.le) (hd (k + 1) hk) (hdj (k + 1) hk) (hΓ (k + 1) hk)
      rw [coreStaging_discs_even, coreStaging_discs_odd] at hP
      obtain ⟨j, hPj⟩ : ∃ j, P ∈ 𝒟 j := hP.elim (fun k' => ⟨k, k'⟩) fun k' => ⟨k + 1, k'⟩
      refine ⟨hP.elim (ev1 P) (ev2 P), fun x hx => ?_⟩
      rw [arr.space]
      exact mem_interior_wall ((D1 j P hPj).2 hx.1) (hx.2 ▸ (arr.mem s hsℋ).1)
        (hx.2 ▸ (arr.mem s hsℋ).2)
    · exfalso
      have hk : k + 1 < K := by omega
      have e3 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [e3] at ev
      have e1 : (coreStaging K u w η 𝒟).z (2 * k + 1) + (coreStaging K u w η 𝒟).η =
          w (k + 1) + 2 * η := by
        rw [coreStaging_z_odd]; change w (k + 1) + η + η = w (k + 1) + 2 * η; ring
      have e2 : (coreStaging K u w η 𝒟).z (2 * (k + 1)) - (coreStaging K u w η 𝒟).η =
          u (k + 1) - 2 * η := by
        rw [coreStaging_z_even]; change u (k + 1) - η - η = u (k + 1) - 2 * η; ring
      have c1 : (coreStaging K u w η 𝒟).curves (2 * k + 1) = Γ (k + 1) := by
        unfold Staging.curves; rw [coreStaging_discs_odd, ← hΓ (k + 1) hk.le]
      have c2 : (coreStaging K u w η 𝒟).curves (2 * (k + 1)) = Γ (k + 1) := by
        unfold Staging.curves; rw [coreStaging_discs_even, ← hΓ (k + 1) hk.le]
      rw [e1, e2, c1, c2] at ev
      have mv : IsMove N (closedBall c r) (Γ (k + 1)) S.space (w (k + 1) + 2 * η)
          (u (k + 1) - 2 * η) :=
        isMove_id cC vC fun x h1 h2 => h.col (k + 1) hk.le x (by linarith) (by linarith)
      have Γi : interior (Γ (k + 1)) = ∅ :=
        interior_curve_eq_empty Yint (by linarith [wide (k + 1) (by omega) hk])
          (colw (k + 1) hk.le)
      exact mv.not_event ((ΓC (k + 1) hk.le).trans interior_subset) hCi Γi ev

end DetCofPos.Alexander
