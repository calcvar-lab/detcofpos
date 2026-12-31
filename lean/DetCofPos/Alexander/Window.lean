import DetCofPos.Alexander.SlabInv

/-!
# The window of a vertex

First part of Step 3 of Section 4 of [Alex]. Let `v` be the only vertex of a complex `T` whose
height is in `[a, b]`, and let `d` be a square of the plane whose interior contains the projection
of `v`. The complex `T` is cut by the four vertical planes that contain the sides of `d`.

* `IsWin`: these assumptions, with the bounds.
* `IsWinMap`: the conclusions. The map makes `T` vertical outside `d × [a, b]`. In this box it is a
  cone with vertex `v`.
* `window`: the map exists, with an explicit distortion.
* `star_cone`, `IsWinMap.cone_image`: in the box, the image of the surface is a cone with vertex
  `v`, if the box meets only simplices of the surface with vertex `v`.

The existence of the cut complex, with controlled bounds, is an assumption. In the note it comes
from the principle of integrality (`ArrangeBound`), which is not applied yet.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T : SimplicialComplex ℝ (Sp 3)} {N R₀ δ r r' a b : ℝ} {c q : Sp 2} {v : Sp 3}

/-- The points outside the interior of the square with centre `q` and half-side `r'`. -/
def Outs (q : Sp 2) (r' : ℝ) (x : Sp 3) : Prop := ∃ i ε, r' + sg ε * q i ≤ hc i ε x

/-- The assumptions on the window of the vertex `v`. -/
structure IsWin (T : SimplicialComplex ℝ (Sp 3)) (N R₀ δ : ℝ) (c : Sp 2) (r : ℝ) (v : Sp 3)
    (q : Sp 2) (r' a b : ℝ) : Prop where
  fin : T.faces.Finite
  card : (T.faces.ncard : ℝ) ≤ N
  one_le : 1 ≤ N
  ctrl : ∀ s ∈ T.faces, Ctrl T R₀ s
  one_le' : 1 ≤ R₀
  pos : 0 < δ
  le_one : δ ≤ 1
  /-- `T` covers the slab over the square `C`. -/
  cover : ∀ x : Sp 3, a ≤ x 2 → x 2 ≤ b → hor x ∈ closedBall c r → x ∈ T.space
  inC : ∀ s ∈ T.faces, ∀ w ∈ s, hor w ∈ closedBall c r
  /-- `T` is cut by the four vertical planes over the sides of `d`. -/
  cut : ∀ s ∈ T.faces, ∀ i ε, (∀ w ∈ s, hc i ε w ≤ r' + sg ε * q i) ∨
    ∀ w ∈ s, r' + sg ε * q i ≤ hc i ε w
  vert : ∀ s ∈ T.faces, ∀ w ∈ s, w ≠ v → w 2 ≤ a - δ ∨ b + δ ≤ w 2
  near : ∀ i, |hor v i - q i| + δ ≤ r'
  low : a + δ ≤ v 2
  high : v 2 + δ ≤ b
  inside : ∀ i, |q i - c i| + r' < r
  size : r ≤ R₀
  size' : b - a ≤ 2 * R₀

/-- The properties of the map of the window. -/
structure IsWinMap (T : SimplicialComplex ℝ (Sp 3)) (c : Sp 2) (r : ℝ) (v : Sp 3) (q : Sp 2)
    (r' a b : ℝ) (E : Sp 3 → Sp 3) : Prop where
  height : ∀ x ∈ wall (closedBall c r) a b, E x 2 = x 2
  bottom : ∀ x ∈ wall (closedBall c r) a b, x 2 = a → E x = x
  /-- Each side of `C` is preserved. -/
  sides : ∀ x ∈ wall (closedBall c r) a b, ∀ i ε,
    hor (E x) i = c i + sg ε * r ↔ hor x i = c i + sg ε * r
  /-- The exterior of `d` is preserved. -/
  out : ∀ x ∈ wall (closedBall c r) a b, Outs q r' (E x) ↔ Outs q r' x
  /-- Outside `d`, the image of a subcomplex is vertical. -/
  vert : ∀ K : SimplicialComplex ℝ (Sp 3), K.faces ⊆ T.faces → ∀ x ∈ wall (closedBall c r) a b,
    Outs q r' x → (lev a (E x) ∈ K.space ↔ x ∈ K.space)
  centre : E v = v
  /-- The box is preserved. -/
  box : ∀ x ∈ wall (closedBall c r) a b,
    E x ∈ wall (closedBall q r') a b ↔ x ∈ wall (closedBall q r') a b
  /-- In the box, the map is a cone with vertex `v`. -/
  cone : ∀ y ∈ wall (closedBall q r') a b, (Outs q r' y ∨ y 2 = a ∨ y 2 = b) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → E (v + t • (y - v)) = v + t • (E y - v)

theorem mem_sq (h0 : 0 ≤ r') {p : Sp 3} :
    hor p ∈ closedBall q r' ↔ ∀ i ε, hc i ε p ≤ r' + sg ε * q i := by
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg h0]
  constructor
  · intro h i ε
    have := abs_le.1 (h i)
    rw [Pi.sub_apply] at this
    rw [hc_apply]
    rcases sg_cases ε with e | e <;> rw [e] <;> linarith
  · intro h i
    have h1 := h i true
    have h2 := h i false
    simp only [hc_apply, sg, if_true, Bool.false_eq_true, if_false] at h1 h2
    change |hor p i - q i| ≤ r'
    rw [abs_le]; constructor <;> linarith

/-- A side of a square, with `hc`. -/
theorem side_iff (i : Fin 2) (ε : Bool) (x : Sp 3) :
    hor x i = q i + sg ε * r' ↔ hc i ε x = r' + sg ε * q i := by
  rw [hc_apply]
  rcases sg_cases ε with e | e <;> rw [e] <;> constructor <;> intro h <;> linarith

/-- The centre and the half-sides of the box `d × [a, b]`. -/
noncomputable def boxO (q : Sp 2) (a b : ℝ) : Sp 3 := ![q 0, q 1, (a + b) / 2]

/-- See `boxO`. -/
noncomputable def boxR (r' a b : ℝ) : Sp 3 := ![r', r', (b - a) / 2]

theorem box_wall (h0 : 0 ≤ r') :
    box (boxO q a b) (boxR r' a b) Finset.univ = wall (closedBall q r') a b := by
  have memC : ∀ p : Sp 2, p ∈ closedBall q r' ↔ ∀ i, |p i - q i| ≤ r' := fun p => by
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg h0]; rfl
  ext x
  constructor
  · rintro ⟨h, -⟩
    have h3 : |x 2 - (a + b) / 2| ≤ (b - a) / 2 := h 2 (Finset.mem_univ _)
    have h3 := abs_le.1 h3
    refine ⟨(memC _).2 fun i => ?_, by linarith, by linarith⟩
    fin_cases i
    · exact h 0 (Finset.mem_univ _)
    · exact h 1 (Finset.mem_univ _)
  · rintro ⟨h, h3, h4⟩
    have h := (memC _).1 h
    refine ⟨fun k _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk⟩
    fin_cases k
    · exact h 0
    · exact h 1
    · change |x 2 - (a + b) / 2| ≤ (b - a) / 2
      rw [abs_le]; constructor <;> linarith

/-- The horizontal faces of the box. -/
theorem side_level (h0 : 0 ≤ r') (ε : Bool) : side (boxO q a b) (boxR r' a b) 2 ε =
    {x ∈ wall (closedBall q r') a b | x 2 = if ε then b else a} := by
  ext x
  unfold side
  rw [box_wall h0]
  refine and_congr_right fun _ => ?_
  have : boxO q a b 2 + sg ε * boxR r' a b 2 = if ε then b else a := by
    change (a + b) / 2 + sg ε * ((b - a) / 2) = _
    cases ε
    · simp only [sg, Bool.false_eq_true, if_false]; ring
    · simp only [sg, if_true]; ring
  rw [this]

/-- The lateral faces of the box. -/
theorem side_lat {k : Fin 3} (hk : k ≠ 2) : ∃ i : Fin 2, ∀ x ε,
    x k = boxO q a b k + sg ε * boxR r' a b k ↔ hc i ε x = r' + sg ε * q i := by
  fin_cases k
  · exact ⟨0, fun x ε => side_iff 0 ε x⟩
  · exact ⟨1, fun x ε => side_iff 1 ε x⟩
  · exact absurd rfl hk

theorem side_lat' (i : Fin 2) : ∃ k : Fin 3, k ≠ 2 ∧ ∀ x ε,
    x k = boxO q a b k + sg ε * boxR r' a b k ↔ hc i ε x = r' + sg ε * q i := by
  fin_cases i
  · exact ⟨0, by decide, fun x ε => side_iff 0 ε x⟩
  · exact ⟨1, by decide, fun x ε => side_iff 1 ε x⟩

/-- The simplices of `T` outside the interior of `d`. -/
def outCx (T : SimplicialComplex ℝ (Sp 3)) (q : Sp 2) (r' : ℝ) : SimplicialComplex ℝ (Sp 3) where
  faces := {s ∈ T.faces | ∃ i ε, ∀ w ∈ s, r' + sg ε * q i ≤ hc i ε w}
  isRelLowerSet_faces := fun _ hs => ⟨T.nonempty_of_mem_faces hs.1, fun _ hts ht =>
    ⟨T.down_closed hs.1 hts ht, hs.2.imp fun _ => Exists.imp fun _ h w hw => h w (hts hw)⟩⟩
  indep := fun hs => T.indep hs.1
  inter_subset_convexHull := fun hs ht => T.inter_subset_convexHull hs.1 ht.1

theorem outCx_sub : (outCx T q r').faces ⊆ T.faces := fun _ h => h.1

namespace IsWin

variable (h : IsWin T N R₀ δ c r v q r' a b)
include h

theorem lt : a < b := by linarith [h.low, h.high, h.pos]

theorem r'_pos : δ ≤ r' := by linarith [h.near 0, abs_nonneg (hor v 0 - q 0)]

theorem sub_sq : closedBall q r' ⊆ closedBall c r := by
  intro p hp
  have h0 : 0 ≤ r' := h.pos.le.trans h.r'_pos
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg h0] at hp
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg
    (by linarith [h.inside 0, abs_nonneg (q 0 - c 0)])]
  intro i
  have h1 := abs_le.1 (hp i)
  have h2 := h.inside i
  have h3 := abs_le.1 (le_refl |q i - c i|)
  rw [Pi.sub_apply] at h1
  change |p i - c i| ≤ r
  rw [abs_le]; constructor <;> linarith

theorem hor_mem {x : Sp 3} (hx : x ∈ T.space) : hor x ∈ closedBall c r := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  exact convexHull_min (t := {x | hor x ∈ closedBall c r}) (h.inC s hs)
    ((convex_closedBall c r).linear_preimage (hor : Sp 3 →ₗ[ℝ] Sp 2)) hxs

theorem out_space {x : Sp 3} (hx : x ∈ T.space) : x ∈ (outCx T q r').space ↔ Outs q r' x := by
  constructor
  · intro hx'
    obtain ⟨s, ⟨hs, i, ε, k⟩, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx'
    have := hull_le (-hc i ε) (fun w hw => neg_le_neg (k w hw)) hxs
    exact ⟨i, ε, neg_le_neg_iff.1 this⟩
  · rintro ⟨i, ε, k⟩
    obtain ⟨s, hs, w, p⟩ := exists_carrier hx
    refine SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, i, ε, ?_⟩, w.mem⟩
    rcases h.cut s hs i ε with k' | k'
    · have := carrier_const (-hc i ε) (fun w hw => neg_le_neg (k' w hw)) w p (neg_le_neg k)
      exact fun u hu => (neg_inj.1 (this u hu)).ge
    · exact k'

/-- The part of the slab outside `d`. -/
theorem inSlab_eq : inSlab (outCx T q r') a b =
    {x | hor x ∈ closedBall c r ∧ Outs q r' x ∧ a ≤ x 2 ∧ x 2 ≤ b} := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x ∈ T.space := by
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 h1
      exact SimplicialComplex.mem_space_iff.2 ⟨s, hs.1, hxs⟩
    exact ⟨h.hor_mem hx, (h.out_space hx).1 h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(h.out_space (h.cover x h3.1 h3.2 h1)).2 h2, h3⟩

theorem overSec_eq : overSec (outCx T q r') a b =
    {x | hor x ∈ closedBall c r ∧ Outs q r' x ∧ a ≤ x 2 ∧ x 2 ≤ b} := by
  have o : ∀ x, Outs q r' (lev a x) ↔ Outs q r' x := fun x => by
    unfold Outs; simp only [hc_lev]
  have k := h.inSlab_eq
  ext x
  have k' := Set.ext_iff.1 k (lev a x)
  change ((lev a x ∈ (outCx T q r').space ∧ a ≤ a ∧ a ≤ b) ↔
    (hor (lev a x) ∈ closedBall c r ∧ Outs q r' (lev a x) ∧ a ≤ a ∧ a ≤ b)) at k'
  rw [hor_lev, o] at k'
  have := h.lt.le
  change (lev a x ∈ (outCx T q r').space ∧ _) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4, -⟩ := k'.1 ⟨h1, le_rfl, this⟩
    exact ⟨h3, h4, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(k'.2 ⟨h1, h2, le_rfl, this⟩).1, h3⟩

theorem regular : Regular (outCx T q r') R₀ δ a b := by
  refine ⟨fun s hs => (h.ctrl s hs.1).sub outCx_sub hs, h.one_le', h.pos, h.le_one,
    by linarith [h.low, h.high, h.pos], fun s hs w hw => h.vert s hs.1 w hw ?_⟩
  rintro rfl
  obtain ⟨-, i, ε, k⟩ := hs
  have k := k _ hw
  rw [hc_apply] at k
  have h1 := h.near i
  have h2 := abs_le.1 (le_refl |hor w i - q i|)
  have h3 := h.pos
  rcases sg_cases ε with e | e <;> rw [e] at k <;> linarith

end IsWin

/-- The bound for the window. -/
noncomputable def winConst (N R₀ δ : ℝ) : ℝ :=
  slabConst N R₀ δ + 36 * (2 * R₀ / δ) ^ 2 * slabConst N R₀ δ

/-- The weight of the coefficients of the map of a window. -/
def winW (k : ℕ) : ℕ := 25 * slabW k 4 + 130 * k + 200

/-- A subcomplex has the same rational data. -/
theorem RatCx.sub {Q : ℝ} {k : ℕ} {L : SimplicialComplex ℝ (Sp 3)} (h : RatCx Q k T)
    (hL : L.faces ⊆ T.faces) : RatCx Q k L :=
  ⟨fun s hs => h.vx s (hL hs), fun s hs v hv => by
    obtain ⟨c, hc, e⟩ := h.co s (hL hs) v hv
    exact ⟨c, hc, fun y hy => by rw [coord_sub hL hs hy]; exact e y hy⟩⟩

/-- **The map of a window.** If the data are rational, its coefficients are rational and
controlled. -/
theorem window (h : IsWin T N R₀ δ c r v q r' a b) : ∃ E : Sp 3 → Sp 3,
    IsDist (winConst N R₀ δ) E (wall (closedBall c r) a b) (wall (closedBall c r) a b) ∧
    IsWinMap T c r v q r' a b E ∧
    ∀ (Q : ℝ) (k : ℕ), 1 ≤ Q → RatCx Q k T → Wt Q k a → Wt Q k b → (∀ i, Wt Q k (q i)) →
      Wt Q k r' → (∀ l, Wt Q k (v l)) →
      IsRatPW Q (winW k) (N * 15625) E (wall (closedBall c r) a b) := by
  classical
  have hδ := h.pos
  have hab := h.lt
  have hr' := h.r'_pos
  have h0 : 0 ≤ r' := hδ.le.trans hr'
  have hR := h.one_le'
  obtain ⟨g, g1, g2, g3, g4, P, -, -, -, gR⟩ := slab_inverse h.regular (h.fin.subset outCx_sub)
    h.one_le ((Nat.cast_le.2 (ncard_le_ncard outCx_sub h.fin)).trans h.card)
  have clU : IsClosed (inSlab (outCx T q r') a b) :=
    (isCompact_space (h.fin.subset outCx_sub)).isClosed.inter
      ((isClosed_le continuous_const (continuous_apply 2)).inter
        (isClosed_le (continuous_apply 2) continuous_const))
  have gR := fun Q k hQ rc wa wb => (gR Q k hQ rc wa wb).2
  have gm := g1.mapsTo
  have pres := fun {y} (hy : y ∈ inSlab (outCx T q r') a b) (i : Fin 2) (ε : Bool) =>
    inverse_cut g4 gm (hc i ε) (hc_lev i ε a) (fun s hs => h.cut s hs.1 i ε) hy
  have presC := fun {y} (hy : y ∈ inSlab (outCx T q r') a b) (i : Fin 2) (ε : Bool) =>
    inverse_cut g4 gm (hc i ε) (hc_lev i ε a) (z := r + sg ε * c i) (fun s hs => Or.inl
      fun w hw => (mem_sq (by linarith [h.inside 0, abs_nonneg (q 0 - c 0)])).1
        (h.inC s hs.1 w hw) i ε) hy
  have vertK := fun (K : SimplicialComplex ℝ (Sp 3)) (hK : K.faces ⊆ T.faces) {y}
    (hy : y ∈ inSlab (outCx T q r') a b) => inverse_sub g4 gm hK outCx_sub hy
  rw [h.inSlab_eq] at g1 g2 g3 gR clU
  rw [h.overSec_eq] at g1
  have pres := fun {y} (hy : y ∈ {x | hor x ∈ closedBall c r ∧ Outs q r' x ∧ a ≤ x 2 ∧ x 2 ≤ b}) =>
    pres (h.inSlab_eq.symm.subset hy)
  have presC := fun {y} (hy : y ∈ {x | hor x ∈ closedBall c r ∧ Outs q r' x ∧ a ≤ x 2 ∧
    x 2 ≤ b}) => presC (h.inSlab_eq.symm.subset hy)
  have vertK := fun (K) (hK) {y} (hy : y ∈ {x | hor x ∈ closedBall c r ∧ Outs q r' x ∧ a ≤ x 2 ∧
    x 2 ≤ b}) => vertK K hK (h.inSlab_eq.symm.subset hy)
  clear g4 gm
  set U : Set (Sp 3) := {x | hor x ∈ closedBall c r ∧ Outs q r' x ∧ a ≤ x 2 ∧ x 2 ≤ b} with hU
  set o := boxO q a b with ho
  set ρ := boxR r' a b with hρd
  have eB : box o ρ Finset.univ = wall (closedBall q r') a b := box_wall h0
  have o2 : o 2 = (a + b) / 2 := rfl
  have ρ2 : ρ 2 = (b - a) / 2 := rfl
  have hρ : ∀ k, δ ≤ ρ k := by
    intro k
    fin_cases k
    · exact hr'
    · exact hr'
    · change δ ≤ (b - a) / 2; linarith [h.low, h.high]
  have sq := h.sub_sq
  -- the lateral faces are outside `d`
  have latU : ∀ k ε, k ≠ 2 → side o ρ k ε ⊆ U := by
    rintro k ε hk x ⟨hx, e⟩
    rw [eB] at hx
    obtain ⟨i, hi⟩ := side_lat (q := q) (r' := r') (a := a) (b := b) hk
    exact ⟨sq hx.1, ⟨i, ε, ((hi x ε).1 e).ge⟩, hx.2⟩
  have boxiff : ∀ x ∈ U, g x ∈ box o ρ Finset.univ ↔ x ∈ box o ρ Finset.univ := by
    intro x hx
    rw [eB]
    refine and_congr ?_ (by rw [g2 x hx])
    rw [mem_sq h0, mem_sq h0]
    exact forall_congr' fun i => forall_congr' fun ε => (pres hx i ε).1
  have sideiff : ∀ x ∈ U, ∀ k ε, g x k = o k + sg ε * ρ k ↔ x k = o k + sg ε * ρ k := by
    intro x hx k ε
    by_cases hk : k = 2
    · subst hk; rw [g2 x hx]
    · obtain ⟨i, hi⟩ := side_lat (q := q) (r' := r') (a := a) (b := b) hk
      rw [hi, hi, le_antisymm_iff, le_antisymm_iff (a := hc i ε x)]
      exact and_congr (pres hx i ε).1 (pres hx i ε).2
  have L : LatMap o ρ (slabConst N R₀ δ) g := by
    refine ⟨g1.one_le, fun k ε hk x hx => g2 x (latU k ε hk hx), fun k ε hk => ?_,
      fun k ε hk x hx l ε' => sideiff x (latU k ε hk hx) l ε',
      fun k ε k' ε' hk hk' x hx y hy e => g1.inj (latU k ε hk hx) (latU k' ε' hk' hy) e,
      fun k ε hk x hx e => g3 x (latU k ε hk hx) ?_⟩
    · have e : side o ρ k ε = U ∩ side o ρ k ε := (inter_eq_self_of_subset_right (latU k ε hk)).symm
      have cl : IsClosed (side o ρ k ε) :=
        ((isCompact_box _ _ _).inter_right (isClosed_level k _)).isClosed
      have := g1.restrict_closed (H := side o ρ k ε) (B' := side o ρ k ε) cl
        ((convex_box _ _ _).inter (convex_level k _)) (by
          ext y
          constructor
          · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
            exact ⟨(boxiff x hx).2 hx'.1, (sideiff x hx k ε).2 hx'.2⟩
          · intro hy
            obtain ⟨x, hx, rfl⟩ := g1.image.symm.subset (latU k ε hk hy)
            exact ⟨x, ⟨hx, (boxiff x hx).1 hy.1, (sideiff x hx k ε).1 hy.2⟩, rfl⟩)
      rwa [← e] at this
    · rw [e, o2, ρ2]; simp only [sg, Bool.false_eq_true, if_false]; ring
  -- the map in the box
  have M1 : 1 ≤ 2 * R₀ / δ := by rw [le_div_iff₀ hδ]; linarith [h.le_one]
  have rR : r' ≤ R₀ := by linarith [h.inside 0, abs_nonneg (q 0 - c 0), h.size]
  obtain ⟨F, F1, F2, F3, F4, F5, F6, FR⟩ := L.fill (p := v) (m := δ) (Λ := 1 / δ) (Δ := 2 * R₀)
    (M := 2 * R₀ / δ) (fun k => hδ.trans_le (hρ k)) (fun k => one_div_le_one_div_of_le hδ (hρ k))
    (by
      intro k
      fin_cases k
      · change 2 * r' ≤ _; linarith
      · change 2 * r' ≤ _; linarith
      · change 2 * ((b - a) / 2) ≤ _; linarith [h.size'])
    (le_of_eq (by ring)) M1 hδ (by
      intro k
      fin_cases k
      · exact h.near 0
      · exact h.near 1
      · change |v 2 - (a + b) / 2| + δ ≤ (b - a) / 2
        have : |v 2 - (a + b) / 2| ≤ (b - a) / 2 - δ := by
          rw [abs_le]; constructor <;> linarith [h.low, h.high]
        linarith) le_rfl
  -- a point of the box outside `d` is on a lateral face
  have latO : ∀ x ∈ box o ρ Finset.univ, Outs q r' x → ∃ k ε, k ≠ 2 ∧ x ∈ side o ρ k ε := by
    rintro x hx ⟨i, ε, k⟩
    obtain ⟨l, hl, hl'⟩ := side_lat' (q := q) (r' := r') (a := a) (b := b) i
    refine ⟨l, ε, hl, hx, (hl' x ε).2 (le_antisymm ?_ k)⟩
    rw [eB] at hx
    exact (mem_sq h0).1 hx.1 i ε
  have cover : U ∪ box o ρ Finset.univ = wall (closedBall c r) a b := by
    rw [eB]
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, hx.2.2⟩
      · exact ⟨sq hx.1, hx.2⟩
    · intro hx
      by_cases k : Outs q r' x
      · exact Or.inl ⟨hx.1, k, hx.2⟩
      · refine Or.inr ⟨(mem_sq h0).2 fun i ε => ?_, hx.2⟩
        by_contra k'
        exact k ⟨i, ε, (not_le.1 k').le⟩
  obtain ⟨E, E1, E2, E3⟩ := g1.glue F1 (fun x hx => by
    obtain ⟨k, ε, hk, hx'⟩ := latO x hx.2 hx.1.2.1
    exact (F3 k ε hk x hx').symm) (by
    rintro y ⟨hy, hy'⟩
    obtain ⟨x, hx, rfl⟩ := g1.image.symm.subset hy
    exact ⟨x, ⟨hx, (boxiff x hx).1 hy'⟩, rfl⟩)
  rw [cover] at E1
  have inU : ∀ x ∈ wall (closedBall c r) a b, Outs q r' x → x ∈ U := fun x hx k =>
    ⟨hx.1, k, hx.2⟩
  have shellS : ∀ y ∈ wall (closedBall q r') a b, (Outs q r' y ∨ y 2 = a ∨ y 2 = b) →
      ∃ k ε, y ∈ side o ρ k ε := by
    rintro y hy (k | k | k)
    · obtain ⟨k, ε, -, h1⟩ := latO y (eB.symm ▸ hy) k; exact ⟨k, ε, h1⟩
    · exact ⟨2, false, (side_level h0 false).symm.subset ⟨hy, by simpa using k⟩⟩
    · exact ⟨2, true, (side_level h0 true).symm.subset ⟨hy, by simpa using k⟩⟩
  have hvB : v ∈ box o ρ Finset.univ := by
    rw [eB]
    refine ⟨(mem_sq h0).2 fun i ε => ?_, by linarith [h.low], by linarith [h.high]⟩
    have h1 := h.near i
    have h2 := abs_le.1 (le_refl |hor v i - q i|)
    rw [hc_apply]
    rcases sg_cases ε with e | e <;> rw [e] <;> linarith
  refine ⟨E, E1, ⟨fun x hx => ?_, fun x hx hxa => ?_, fun x hx i ε => ?_, fun x hx => ⟨fun k => ?_,
    fun k => ?_⟩, fun K hK x hx k => ?_, ?_, fun x hx => ?_, fun y hy k t t0 t1 => ?_⟩, ?_⟩
  · rcases cover.symm.subset hx with k | k
    · rw [E2 k]; exact g2 x k
    · rw [E3 k]; exact F2 x k
  · rcases cover.symm.subset hx with k | k
    · rw [E2 k]; exact g3 x k hxa
    · rw [E3 k]
      exact F4 x ((side_level h0 false).symm.subset ⟨eB ▸ k, by simpa using hxa⟩)
  · rcases cover.symm.subset hx with k | k
    · rw [E2 k, side_iff, side_iff, le_antisymm_iff, le_antisymm_iff (a := hc i ε x)]
      exact and_congr (presC k i ε).1 (presC k i ε).2
    · have no : ∀ y ∈ box o ρ Finset.univ, hor y i ≠ c i + sg ε * r := by
        intro y hy e
        rw [eB] at hy
        have h1 := (mem_sq h0).1 hy.1 i ε
        have h2 := h.inside i
        have h3 := abs_le.1 (le_refl |q i - c i|)
        rw [hc_apply, e] at h1
        rcases sg_cases ε with e | e <;> rw [e] at h1 <;> linarith
      rw [E3 k]
      exact iff_of_false (no _ (F1.mapsTo k)) (no _ k)
  · have hU' : E x ∈ U := inU _ (E1.mapsTo hx) k
    obtain ⟨x', hx', e⟩ := g1.image.symm.subset hU'
    rw [← E2 hx'] at e
    rw [← E1.inj (cover.subset (Or.inl hx')) hx e]
    exact hx'.2.1
  · rw [E2 (inU x hx k)]; exact (g1.mapsTo (inU x hx k)).2.1
  · rw [E2 (inU x hx k)]; exact vertK K hK (inU x hx k)
  · rw [E3 hvB]; exact F5
  · rw [← eB]
    rcases cover.symm.subset hx with k | k
    · rw [E2 k]; exact boxiff x k
    · rw [E3 k]; exact iff_of_true (F1.mapsTo k) k
  · obtain ⟨l, ε, hl⟩ := shellS y hy k
    have mem : v + t • (y - v) ∈ box o ρ Finset.univ := by
      have := (convex_box o ρ Finset.univ) hvB hl.1 (sub_nonneg.2 t1) t0 (sub_add_cancel 1 t)
      convert this using 1; module
    rw [E3 mem, E3 hl.1]; exact (F6 l ε y hl).2 t t0 t1
  · intro Q k hQ rc wa wb wq wr' wv
    have w2 := Wt.two hQ
    have wo : ∀ l, Wt Q (2 * k + 2) (o l) := by
      intro l
      fin_cases l
      exacts [(wq 0).mono hQ (by omega), (wq 1).mono hQ (by omega),
        ((wa.add wb).div w2).mono hQ (by omega)]
    have wρ : ∀ l, Wt Q (2 * k + 2) (ρ l) := by
      intro l
      fin_cases l
      exacts [wr'.mono hQ (by omega), wr'.mono hQ (by omega),
        ((wb.sub wa).div w2).mono hQ (by omega)]
    have wv' : ∀ l, Wt Q (2 * k + 2) (v l) := fun l => (wv l).mono hQ (by omega)
    have rg := gR Q k hQ (rc.sub outCx_sub) wa wb
    have N0 : (1 : ℝ) ≤ N * 625 := by nlinarith [h.one_le]
    have rF := FR Q (2 * k + 2) (slabW k 4) (N * 625) hQ wo wρ wv' N0 fun k' ε hk =>
      rg.mono hQ le_rfl le_rfl (latU k' ε hk)
    have := (rg.mono hQ (by omega : slabW k 4 ≤ 25 * slabW k 4 + 65 * (2 * k + 2) + 70) le_rfl
      subset_rfl).glue rF clU (isCompact_box _ _ _).isClosed E2 E3
    rw [cover] at this
    exact this.mono hQ (by unfold winW; omega) (by linarith) subset_rfl

theorem IsWin.centre_mem (h : IsWin T N R₀ δ c r v q r' a b) : v ∈ wall (closedBall q r') a b := by
  have hδ := h.pos
  refine ⟨(mem_sq (hδ.le.trans h.r'_pos)).2 fun i ε => ?_, by linarith [h.low],
    by linarith [h.high]⟩
  have h1 := h.near i
  have h2 := abs_le.1 (le_refl |hor v i - q i|)
  rw [hc_apply]
  rcases sg_cases ε with e | e <;> rw [e] <;> linarith

theorem ray_mem (h : IsWin T N R₀ δ c r v q r' a b) {y : Sp 3}
    (hy : y ∈ wall (closedBall q r') a b) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    v + t • (y - v) ∈ wall (closedBall q r') a b := by
  have := convex_wall (convex_closedBall q r') a b h.centre_mem hy (sub_nonneg.2 t1) t0
    (sub_add_cancel 1 t)
  convert this using 1; module

/-- **A complex is a cone in a box that meets only simplices with vertex `v`.** -/
theorem star_cone {K : SimplicialComplex ℝ (Sp 3)} {B : Set (Sp 3)}
    (star : ∀ s ∈ K.faces, (convexHull ℝ (s : Set (Sp 3)) ∩ B).Nonempty → v ∈ s) {y : Sp 3}
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → v + t • (y - v) ∈ B) {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) :
    v + t • (y - v) ∈ K.space ↔ y ∈ K.space := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, w, -⟩ := exists_carrier h
    set z := v + t • (y - v) with hz
    have hv : v ∈ s := star s hs ⟨z, w.mem, hB t t0.le t1⟩
    set l := coord K z v with hl
    have l0 : 0 ≤ l := w.nonneg v
    have sum' : ∑ u ∈ s.erase v, coord K z u = 1 - l := by
      rw [← w.sum, ← Finset.add_sum_erase s _ hv]; ring
    have bary' : ∑ u ∈ s.erase v, coord K z u • u = z - l • v := by
      conv_rhs => rw [← w.bary]
      rw [← Finset.add_sum_erase s _ hv]; abel
    have l1 : 0 ≤ 1 - l := sum' ▸ Finset.sum_nonneg fun u _ => w.nonneg u
    -- the ray does not leave the simplex before `y`
    have key : 1 - l ≤ t := by
      by_contra k
      have k := not_le.1 k
      have p0 : 0 < 1 - l := t0.trans k
      have ne : (s.erase v).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro e
        rw [e, Finset.sum_empty] at sum'; linarith
      have e1 : v + (t / (1 - l)) • (y - v) = ∑ u ∈ s.erase v, ((1 - l)⁻¹ * coord K z u) • u := by
        simp only [mul_smul]
        rw [← Finset.smul_sum, bary', hz]
        have : (1 - l)⁻¹ • (v + t • (y - v) - l • v) =
            ((1 - l)⁻¹ * (1 - l)) • v + (t / (1 - l)) • (y - v) := by
          rw [div_eq_inv_mul]; module
        rw [this, inv_mul_cancel₀ p0.ne', one_smul]
      have e2 : v + (t / (1 - l)) • (y - v) ∈ convexHull ℝ ((s.erase v : Finset (Sp 3)) :
          Set (Sp 3)) := by
        rw [e1]
        refine (convex_convexHull ℝ _).sum_mem (fun u _ => mul_nonneg (inv_nonneg.2 l1)
          (w.nonneg u)) ?_ fun u hu => subset_convexHull ℝ _ hu
        rw [← Finset.mul_sum, sum', inv_mul_cancel₀ p0.ne']
      exact absurd (star _ (K.down_closed hs (Finset.erase_subset v s) ne)
        ⟨_, e2, hB _ (div_nonneg t0.le l1) ((div_le_one p0).2 k.le)⟩) (Finset.notMem_erase v s)
    refine SimplicialComplex.mem_space_iff.2 ⟨s, hs, ?_⟩
    have e : y = (1 - t⁻¹ * (1 - l)) • v + ∑ u ∈ s.erase v, (t⁻¹ * coord K z u) • u := by
      simp only [mul_smul]
      rw [← Finset.smul_sum, bary', hz]
      have : (1 - t⁻¹ * (1 - l)) • v + t⁻¹ • (v + t • (y - v) - l • v) =
          v + (t⁻¹ * t) • (y - v) := by module
      rw [this, inv_mul_cancel₀ t0.ne', one_smul, add_sub_cancel]
    have cf : ∑ u ∈ s, (if u = v then 1 - t⁻¹ * (1 - l) else t⁻¹ * coord K z u) = 1 := by
      rw [← Finset.add_sum_erase s _ hv, if_pos rfl, Finset.sum_congr rfl fun u hu =>
        if_neg (Finset.ne_of_mem_erase hu), ← Finset.mul_sum, sum']
      ring
    have e' : y = ∑ u ∈ s, (if u = v then 1 - t⁻¹ * (1 - l) else t⁻¹ * coord K z u) • u := by
      rw [← Finset.add_sum_erase s _ hv, if_pos rfl]
      conv_lhs => rw [e]
      congr 1
      exact Finset.sum_congr rfl fun u hu => by rw [if_neg (Finset.ne_of_mem_erase hu)]
    rw [e']
    refine (convex_convexHull ℝ _).sum_mem (fun u _ => ?_) cf fun u hu => subset_convexHull ℝ _ hu
    split_ifs
    · have := (inv_mul_le_iff₀ t0).2 (by linarith : 1 - l ≤ t * 1)
      linarith
    · exact mul_nonneg (inv_nonneg.2 t0.le) (w.nonneg u)
  · intro h
    obtain ⟨s, hs, hy⟩ := SimplicialComplex.mem_space_iff.1 h
    have yB : y ∈ B := by have := hB 1 zero_le_one le_rfl; rwa [one_smul, add_sub_cancel] at this
    have hv : v ∈ s := star s hs ⟨y, hy, yB⟩
    refine SimplicialComplex.mem_space_iff.2 ⟨s, hs, ?_⟩
    have := (convex_convexHull ℝ (s : Set (Sp 3))) (subset_convexHull ℝ _ hv) hy
      (sub_nonneg.2 t1) t0.le (sub_add_cancel 1 t)
    convert this using 1; module

/-- **In the box, the image of the surface is a cone with vertex `v`.** -/
theorem IsWinMap.cone_image {E : Sp 3 → Sp 3} {R : ℝ} (h : IsWin T N R₀ δ c r v q r' a b)
    (hE : IsWinMap T c r v q r' a b E)
    (hR : IsDist R E (wall (closedBall c r) a b) (wall (closedBall c r) a b))
    {K : SimplicialComplex ℝ (Sp 3)}
    (star : ∀ s ∈ K.faces,
      (convexHull ℝ (s : Set (Sp 3)) ∩ wall (closedBall q r') a b).Nonempty → v ∈ s) {y : Sp 3}
    (hy : y ∈ wall (closedBall q r') a b) (hs : Outs q r' y ∨ y 2 = a ∨ y 2 = b) {t : ℝ}
    (t0 : 0 < t) (t1 : t ≤ 1) :
    v + t • (y - v) ∈ E '' (K.space ∩ wall (closedBall q r') a b) ↔
      y ∈ E '' (K.space ∩ wall (closedBall q r') a b) := by
  have sub : wall (closedBall q r') a b ⊆ wall (closedBall c r) a b := fun x hx =>
    ⟨h.sub_sq hx.1, hx.2⟩
  obtain ⟨x, hx, rfl⟩ := hR.image.symm.subset (sub hy)
  have hxB := (hE.box x hx).1 hy
  have hs' : Outs q r' x ∨ x 2 = a ∨ x 2 = b := by
    rwa [hE.out x hx, hE.height x hx] at hs
  have key : ∀ z ∈ wall (closedBall q r') a b,
      E z ∈ E '' (K.space ∩ wall (closedBall q r') a b) ↔ z ∈ K.space := fun z hz =>
    ⟨fun ⟨z', h1, h2⟩ => hR.inj (sub h1.2) (sub hz) h2 ▸ h1.1, fun k => ⟨z, ⟨k, hz⟩, rfl⟩⟩
  rw [← hE.cone x hxB hs' t t0.le t1, key _ (ray_mem h hxB t0.le t1), key _ hxB]
  exact star_cone star (fun t t0 t1 => ray_mem h hxB t0 t1) t0 t1

/-- The properties of the map of the window depend only on its values on the slab. -/
theorem IsWinMap.congr {E E' : Sp 3 → Sp 3} (h : IsWin T N R₀ δ c r v q r' a b)
    (hE : IsWinMap T c r v q r' a b E) (e : EqOn E' E (wall (closedBall c r) a b)) :
    IsWinMap T c r v q r' a b E' := by
  have sub : wall (closedBall q r') a b ⊆ wall (closedBall c r) a b := fun x hx =>
    ⟨h.sub_sq hx.1, hx.2⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun K hK x hx => ?_, ?_,
    fun x hx => ?_, fun y hy hs t t0 t1 => ?_⟩
  · rw [e hx]; exact hE.height x hx
  · rw [e hx]; exact hE.bottom x hx
  · rw [e hx]; exact hE.sides x hx
  · rw [e hx]; exact hE.out x hx
  · rw [e hx]; exact hE.vert K hK x hx
  · rw [e (sub h.centre_mem)]; exact hE.centre
  · rw [e hx]; exact hE.box x hx
  · rw [e (sub hy), e (sub (ray_mem h hy t0 t1))]; exact hE.cone y hy hs t t0 t1

end DetCofPos.Alexander
