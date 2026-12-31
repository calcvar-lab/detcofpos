import DetCofPos.Alexander.Window
import DetCofPos.Alexander.BandMap

/-!
# The surface is made vertical between the vertices

End of Step 3 of Section 4 of [Alex]. The slab is a stack of windows `[a i, b i]`, `i ≤ n`, and of
bands `[b i, a (i + 1)]`, `i < n`. The map of each window is the identity at its bottom, and the map
of each band is the identity at its top. So the maps are glued without any accumulation of
distortion: the distortion is linear in the number of windows.

* `IsTower`: the assumptions on the windows and on the bands.
* `straighten`: the global map.
* `IsWinMap.surface`: outside the box of a window, the image of the surface is vertical.

The existence of the complexes, with controlled bounds, is an assumption. In the note it comes from
the principle of integrality (`ArrangeBound`), which is not applied yet.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- A stack of windows and bands, for a set `S`. The complexes `T i` and `T' i` triangulate the
windows and the bands, and `S` is a subcomplex of each of them. -/
structure IsTower (S : Set (Sp 3)) (T T' : ℕ → SimplicialComplex ℝ (Sp 3)) (N R₀ δ : ℝ) (c : Sp 2)
    (r : ℝ) (v : ℕ → Sp 3) (q : ℕ → Sp 2) (r' a b : ℕ → ℝ) (n : ℕ) : Prop where
  win : ∀ i ≤ n, IsWin (T i) N R₀ δ c r (v i) (q i) (r' i) (a i) (b i)
  winS : ∀ i ≤ n, ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ (T i).faces ∧
    ∀ x ∈ wall (closedBall c r) (a i) (b i), x ∈ K.space ↔ x ∈ S
  fin : ∀ i < n, (T' i).faces.Finite
  card : ∀ i < n, ((T' i).faces.ncard : ℝ) ≤ N
  reg : ∀ i < n, Regular (T' i) R₀ δ (b i) (a (i + 1))
  cover : ∀ i < n, ∀ x ∈ wall (closedBall c r) (b i) (a (i + 1)), x ∈ (T' i).space
  inC : ∀ i < n, ∀ s ∈ (T' i).faces, ∀ w ∈ s, hor w ∈ closedBall c r
  size : ∀ i < n, a (i + 1) - b i ≤ 2 * R₀
  bandS : ∀ i < n, ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ (T' i).faces ∧
    ∀ x ∈ wall (closedBall c r) (b i) (a (i + 1)), x ∈ K.space ↔ x ∈ S

variable {S : Set (Sp 3)} {T T' : ℕ → SimplicialComplex ℝ (Sp 3)} {N R₀ δ r : ℝ} {c : Sp 2}
  {v : ℕ → Sp 3} {q : ℕ → Sp 2} {r' a b : ℕ → ℝ} {n : ℕ}

/-- The bound for a band above a window. -/
noncomputable def bandC' (N R₀ δ : ℝ) : ℝ := bandC N R₀ δ (winConst N R₀ δ)

/-- The first windows of a stack. -/
theorem IsTower.res (h : IsTower S T T' N R₀ δ c r v q r' a b n) {m : ℕ} (hm : m ≤ n) :
    IsTower S T T' N R₀ δ c r v q r' a b m :=
  ⟨fun i hi => h.win i (hi.trans hm), fun i hi => h.winS i (hi.trans hm),
    fun i hi => h.fin i (hi.trans_le hm), fun i hi => h.card i (hi.trans_le hm),
    fun i hi => h.reg i (hi.trans_le hm), fun i hi => h.cover i (hi.trans_le hm),
    fun i hi => h.inC i (hi.trans_le hm), fun i hi => h.size i (hi.trans_le hm),
    fun i hi => h.bandS i (hi.trans_le hm)⟩

theorem IsTower.bottom_le (h : IsTower S T T' N R₀ δ c r v q r' a b n) :
    ∀ m ≤ n, a 0 ≤ a m := by
  intro m
  induction m with
  | zero => exact fun _ => le_rfl
  | succ m im =>
    intro hm
    have h1 := im (by omega)
    have h2 := (h.win m (by omega)).lt
    have h3 := (h.reg m (by omega)).lt
    linarith

theorem IsTower.le_top (h : IsTower S T T' N R₀ δ c r v q r' a b n) :
    ∀ m ≤ n, ∀ k ≤ m, b k ≤ b m := by
  intro m
  induction m with
  | zero => intro _ k hk; obtain rfl := Nat.le_zero.1 hk; exact le_rfl
  | succ m im =>
    intro hm k hk
    rcases Nat.lt_or_ge m k with e | e
    · obtain rfl : k = m + 1 := by omega
      exact le_rfl
    · have h1 := im (by omega) k e
      have h2 := (h.reg m (by omega)).lt
      have h3 := (h.win (m + 1) (by omega)).lt
      linarith

/-- The data of a stack are rational, with weight `k`. -/
structure RatTower (Q : ℝ) (k : ℕ) (T T' : ℕ → SimplicialComplex ℝ (Sp 3)) (c : Sp 2) (r : ℝ)
    (v : ℕ → Sp 3) (q : ℕ → Sp 2) (r' a b : ℕ → ℝ) (n : ℕ) : Prop where
  cxW : ∀ i ≤ n, RatCx Q k (T i)
  cxB : ∀ i < n, RatCx Q k (T' i)
  wc : ∀ i, Wt Q k (c i)
  wr : Wt Q k r
  wv : ∀ i ≤ n, ∀ l, Wt Q k (v i l)
  wq : ∀ i ≤ n, ∀ j, Wt Q k (q i j)
  wr' : ∀ i ≤ n, Wt Q k (r' i)
  wa : ∀ i ≤ n, Wt Q k (a i)
  wb : ∀ i ≤ n, Wt Q k (b i)

theorem RatTower.res {Q : ℝ} {k : ℕ} (h : RatTower Q k T T' c r v q r' a b n) {m : ℕ}
    (hm : m ≤ n) : RatTower Q k T T' c r v q r' a b m :=
  ⟨fun i hi => h.cxW i (hi.trans hm), fun i hi => h.cxB i (hi.trans_le hm), h.wc, h.wr,
    fun i hi => h.wv i (hi.trans hm), fun i hi => h.wq i (hi.trans hm),
    fun i hi => h.wr' i (hi.trans hm), fun i hi => h.wa i (hi.trans hm),
    fun i hi => h.wb i (hi.trans hm)⟩

/-- The weight of the coefficients of the map of a stack. -/
def towW (k : ℕ) : ℕ := bandW k (2 * winW k + k + 1)

/-- The number of pieces of the map of a window and of the band above it. -/
noncomputable def towN (N : ℝ) : ℝ := N * 15625 + bandN N (N * 15625)

theorem winW_le_towW (k : ℕ) : 2 * winW k + k + 1 ≤ towW k := by
  unfold towW bandW joinW; omega

/-- **The surface is made vertical between the vertices.** The map `H` preserves the heights. It is
the identity at the bottom. In each window it has the properties of `IsWinMap`: vertical outside a
box, and a cone in this box. In each band the image of `S` is vertical near the two ends, and is a
displacement between them. -/
theorem straighten (h : IsTower S T T' N R₀ δ c r v q r' a b n) : ∃ H : Sp 3 → Sp 3,
    IsDist ((n + 1) * (winConst N R₀ δ + bandC' N R₀ δ)) H (wall (closedBall c r) (a 0) (b n))
      (wall (closedBall c r) (a 0) (b n)) ∧
    (∀ x ∈ wall (closedBall c r) (a 0) (b n), H x 2 = x 2) ∧
    (∀ x ∈ wall (closedBall c r) (a 0) (b n), x 2 = a 0 → H x = x) ∧
    (∀ i ≤ n, IsWinMap (T i) c r (v i) (q i) (r' i) (a i) (b i) H ∧
      IsDist (winConst N R₀ δ) H (wall (closedBall c r) (a i) (b i))
        (wall (closedBall c r) (a i) (b i))) ∧
    (∀ i < n, IsBand (closedBall c r)
      (H '' (S ∩ wall (closedBall c r) (b i) (a (i + 1)))) (b i) (a (i + 1))
      ((a (i + 1) - b i) / 4) (bandC' N R₀ δ)) ∧
    ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → RatTower Q k T T' c r v q r' a b n →
      (∀ i ≤ n, IsRatPW Q (winW k) (N * 15625) H (wall (closedBall c r) (a i) (b i))) ∧
      IsRatPW Q (towW k) ((n + 1) * towN N) H (wall (closedBall c r) (a 0) (b n)) := by
  have B0 : 0 ≤ bandC' N R₀ δ := by
    have h0 := h.win 0 (Nat.zero_le n)
    have h1 : 0 ≤ slabConst N R₀ δ := by
      unfold slabConst; exact mul_nonneg (by linarith [h0.one_le]) (by positivity)
    have h2 : 0 ≤ winConst N R₀ δ := by unfold winConst; positivity
    unfold bandC' bandC; positivity
  induction n with
  | zero =>
    obtain ⟨E, E1, E2, E3⟩ := window (h.win 0 le_rfl)
    refine ⟨E, E1.mono ?_, E2.height, E2.bottom, fun i hi => ?_, fun i hi =>
      absurd hi (Nat.not_lt_zero i), fun Q k hQ rt => ?_⟩
    · rw [Nat.cast_zero, zero_add, one_mul]; linarith
    · obtain rfl := Nat.le_zero.1 hi; exact ⟨E2, E1⟩
    · have r0 := E3 Q k hQ (rt.cxW 0 le_rfl) (rt.wa 0 le_rfl) (rt.wb 0 le_rfl) (rt.wq 0 le_rfl)
        (rt.wr' 0 le_rfl) (rt.wv 0 le_rfl)
      have hN := (h.win 0 le_rfl).one_le
      refine ⟨fun i hi => ?_, r0.mono hQ (by have := winW_le_towW k; omega) ?_ subset_rfl⟩
      · obtain rfl := Nat.le_zero.1 hi; exact r0
      · have : 0 ≤ bandN N (N * 15625) := by unfold bandN; positivity
        rw [Nat.cast_zero, zero_add, one_mul]
        unfold towN; linarith
  | succ n ih =>
    obtain ⟨H, H1, H2, H3, H4, H5, H6⟩ := ih (h.res n.le_succ)
    have wn := h.win n n.le_succ
    have w' := h.win (n + 1) le_rfl
    obtain ⟨hW, hWd⟩ := H4 n le_rfl
    obtain ⟨E, E1, E2, E3⟩ := window w'
    have reg := h.reg n n.lt_succ_self
    have lw := wn.lt
    have lb := reg.lt
    have lw' := w'.lt
    have a0n := h.bottom_le n n.le_succ
    have topn : b n ∈ Icc (a n) (b n) := ⟨lw.le, le_rfl⟩
    have r0 : δ ≤ r := by linarith [wn.r'_pos, wn.inside 0, abs_nonneg (q n 0 - c 0)]
    have mem : ∀ {p α β z}, p ∈ closedBall c r → z ∈ Icc α β →
        emb (pt p z) ∈ wall (closedBall c r) α β := fun hp hz => ⟨by rw [hor_emb]; exact hp, hz⟩
    -- the map at the top of the window `n`
    have hu := hWd.slice hW.height topn
    have su : PresSides c r (sliceMap H (b n)) := fun p hp i ε => by
      have := hW.sides _ (mem hp topn) i ε
      rwa [hor_emb] at this
    have cov : ∀ x : Sp 3, b n ≤ x 2 → x 2 ≤ a (n + 1) →
        (x ∈ (T' n).space ↔ hor x ∈ closedBall c r) := fun x h1 h2 => by
      refine ⟨fun hx => ?_, fun hx => h.cover n n.lt_succ_self x ⟨hx, h1, h2⟩⟩
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact convexHull_min (t := {x | hor x ∈ closedBall c r}) (h.inC n n.lt_succ_self s hs)
        ((convex_closedBall c r).linear_preimage (hor : Sp 3 →ₗ[ℝ] Sp 2)) hxs
    obtain ⟨G, G1, G2, G3, G4, G5, G6⟩ := band_map reg (h.fin n n.lt_succ_self) wn.one_le
      (h.card n n.lt_succ_self) cov (h.inC n n.lt_succ_self) r0 wn.size (h.size n n.lt_succ_self)
      hu su
    -- the band, then the window `n + 1`
    obtain ⟨φ, p1, p2, p3, p4⟩ := stack_two H1 G1 H2 G2 (a0n.trans lw.le) lb.le (fun p hp => by
      rw [G3 p hp]
      exact sp3_ext (hor_emb (pt (sliceMap H (b n) p) (b n))).symm
        (H2 _ (mem hp ⟨a0n.trans lw.le, le_rfl⟩)))
    obtain ⟨ψ, s1, s2, s3, s4⟩ := stack_two p1 E1 p2 E2.height
      ((a0n.trans lw.le).trans lb.le) lw'.le (fun p hp => by
      rw [p4 (mem hp ⟨lb.le, le_rfl⟩), G4 p hp, E2.bottom _ (mem hp ⟨le_rfl, lw'.le⟩) rfl])
    have sub1 : wall (closedBall c r) (a 0) (b n) ⊆ wall (closedBall c r) (a 0) (a (n + 1)) :=
      fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans lb.le⟩
    have eH : EqOn ψ H (wall (closedBall c r) (a 0) (b n)) := fun x hx =>
      (s3 (sub1 hx)).trans (p3 hx)
    have eG : EqOn ψ G (wall (closedBall c r) (b n) (a (n + 1))) := fun x hx =>
      (s3 ⟨hx.1, (a0n.trans lw.le).trans hx.2.1, hx.2.2⟩).trans (p4 hx)
    have le := h.le_top n n.le_succ
    refine ⟨ψ, s1.mono (le_of_eq ?_), s2, fun x hx hxa => ?_, fun i hi => ?_, fun i hi => ?_,
      fun Q k hQ rt => ?_⟩
    · push_cast; unfold bandC'; ring
    · have hx' : x ∈ wall (closedBall c r) (a 0) (b n) :=
        ⟨hx.1, hx.2.1, by rw [hxa]; exact a0n.trans lw.le⟩
      rw [eH hx']; exact H3 x hx' hxa
    · rcases Nat.lt_or_ge n i with e | e
      · obtain rfl : i = n + 1 := by omega
        exact ⟨E2.congr w' s4, E1.congr s4.symm⟩
      · have sub : wall (closedBall c r) (a i) (b i) ⊆ wall (closedBall c r) (a 0) (b n) :=
          fun x hx => ⟨hx.1, (h.bottom_le i (by omega)).trans hx.2.1, hx.2.2.trans (le i e)⟩
        exact ⟨(H4 i e).1.congr (h.win i hi) (eH.mono sub), (H4 i e).2.congr (eH.mono sub).symm⟩
    · rcases Nat.lt_or_ge i n with e | e
      · have sub : S ∩ wall (closedBall c r) (b i) (a (i + 1)) ⊆
            wall (closedBall c r) (a 0) (b n) := fun x hx => by
          have h1 := h.bottom_le i (by omega)
          have h2 := (h.win i (by omega)).lt
          have h3 := (h.win (i + 1) (by omega)).lt
          have h4 := le (i + 1) (by omega)
          exact ⟨hx.2.1, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
        rw [(eH.mono sub).image_eq]; exact H5 i e
      · obtain rfl : i = n := by omega
        obtain ⟨K, hK, hKS⟩ := h.bandS i hi
        have e1 : S ∩ wall (closedBall c r) (b i) (a (i + 1)) =
            K.space ∩ wall (closedBall c r) (b i) (a (i + 1)) := by
          ext x; exact and_congr_left fun hx => (hKS x hx).symm
        rw [(eG.mono inter_subset_right).image_eq, e1]; exact G5 K hK
    · obtain ⟨hw, hgl⟩ := H6 Q k hQ (rt.res n.le_succ)
      have hN := wn.one_le
      have rE := (E3 Q k hQ (rt.cxW _ le_rfl) (rt.wa _ le_rfl) (rt.wb _ le_rfl) (rt.wq _ le_rfl)
        (rt.wr' _ le_rfl) (rt.wv _ le_rfl)).congr s4
      have hu' : IsRatPW Q (2 * winW k + k + 1) (N * 15625)
          (fun x => emb (pt (sliceMap H (b n) (hor x)) (x 2)))
          (wall (closedBall c r) (b n) (a (n + 1))) :=
        (hw n le_rfl).vslice (rt.wb n n.le_succ)
          (fun x hx => ⟨by rw [hor_lev]; exact hx.1, lw.le, le_rfl⟩) hQ
      have rG := (G6 Q k _ _ hQ (rt.cxB n n.lt_succ_self) (rt.wb n n.le_succ)
        (rt.wa (n + 1) le_rfl) rt.wc rt.wr (by nlinarith) hu').congr eG
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases Nat.lt_or_ge n i with e | e
        · obtain rfl : i = n + 1 := by omega
          exact rE
        · have sub : wall (closedBall c r) (a i) (b i) ⊆ wall (closedBall c r) (a 0) (b n) :=
            fun x hx => ⟨hx.1, (h.bottom_le i (by omega)).trans hx.2.1, hx.2.2.trans (le i e)⟩
          exact (hw i e).congr (eH.mono sub)
      · have clw := fun α β => (isCompact_wall (isCompact_closedBall c r) α β).isClosed
        have u := ((hgl.congr eH).union rG (clw _ _) (clw _ _)).union
          (rE.mono hQ (by have := winW_le_towW k; omega) le_rfl subset_rfl)
          ((clw _ _).union (clw _ _)) (clw _ _)
        refine u.mono hQ le_rfl ?_ fun x hx => ?_
        · have e : bandN N (N * 15625) + N * 15625 = towN N := by unfold towN; ring
          push_cast
          linarith
        · rcases le_total (x 2) (b n) with k1 | k1
          · exact Or.inl (Or.inl ⟨hx.1, hx.2.1, k1⟩)
          · rcases le_total (x 2) (a (n + 1)) with k2 | k2
            · exact Or.inl (Or.inr ⟨hx.1, k1, k2⟩)
            · exact Or.inr ⟨hx.1, k2, hx.2.2⟩

/-- **Outside the box of a window, the image of the surface is vertical.** -/
theorem IsWinMap.surface {T : SimplicialComplex ℝ (Sp 3)} {v : Sp 3} {q : Sp 2} {r' a b R : ℝ}
    {H : Sp 3 → Sp 3} (hE : IsWinMap T c r v q r' a b H)
    (hR : IsDist R H (wall (closedBall c r) a b) (wall (closedBall c r) a b))
    (hS : ∃ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces ∧
      ∀ x ∈ wall (closedBall c r) a b, x ∈ K.space ↔ x ∈ S) {y : Sp 3}
    (hy : y ∈ wall (closedBall c r) a b) (ho : Outs q r' y) :
    y ∈ H '' (S ∩ wall (closedBall c r) a b) ↔
      lev a y ∈ H '' (S ∩ wall (closedBall c r) a b) := by
  obtain ⟨K, hK, hKS⟩ := hS
  have hab : a ≤ b := hy.2.1.trans hy.2.2
  have key : ∀ z ∈ wall (closedBall c r) a b, Outs q r' z →
      (z ∈ H '' (S ∩ wall (closedBall c r) a b) ↔ lev a z ∈ K.space) := by
    intro z hz hzo
    obtain ⟨x, hx, rfl⟩ := hR.image.symm.subset hz
    rw [hE.vert K hK x hx ((hE.out x hx).1 hzo), hKS x hx]
    exact ⟨fun ⟨x', h1, h2⟩ => hR.inj h1.2 hx h2 ▸ h1.1, fun k => ⟨x, ⟨k, hx⟩, rfl⟩⟩
  have hl : lev a y ∈ wall (closedBall c r) a b := ⟨by rw [hor_lev]; exact hy.1, le_rfl, hab⟩
  have ho' : Outs q r' (lev a y) := by
    obtain ⟨i, ε, k⟩ := ho; exact ⟨i, ε, by rw [hc_lev]; exact k⟩
  have e : lev a (lev a y) = lev a y := sp3_ext (by rw [hor_lev]) rfl
  rw [key y hy ho, key _ hl ho', e]

end DetCofPos.Alexander
