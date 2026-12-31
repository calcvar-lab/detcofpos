import DetCofPos.Alexander.CoreHeights
import DetCofPos.Alexander.SidesImage
import DetCofPos.Alexander.CoreChain
import DetCofPos.Alexander.TowerArr

/-!
# A chain of cores gives a bound

`HasCores.filled`: let `S'` be a sphere of a controlled triangulation of a box, with rational
vertices. Let `L` be a piecewise affine homeomorphism of the box with rational coefficients. If
`L(S')` is a chain of cores with rational heights, then `B(S')` has an explicit bound.

The proof uses two triangulations. The first one contains `L(S')`. The second one is adapted to
the horizontal planes of the chain (`IsLevelArr`), and `IsCores.filled` gives a bound for `L(S')`.
The bound comes back to `S'` by `Filled.back`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- The bound for the coefficients of the map `L` and of the planes of the sphere and of the box. -/
noncomputable def chQ₁ (q nL N : ℝ) (kL : ℕ) : ℝ :=
  ((2 * q) ^ kL / 2) ^ 12 + ((2 * q) ^ simpW 1 / 2) ^ 4 + nL + 8 * N + 6

/-- The bound for the vertices of the first triangulation and for the heights. -/
noncomputable def chQ₂ (q nL N R : ℝ) (kL : ℕ) : ℝ :=
  192 * chQ₁ q nL N kL ^ 7 + q + imgN (chQ₁ q nL N kL) R + 2

/-- The bound for the planes of the second triangulation. -/
noncomputable def chQ₃ (q nL N R N' : ℝ) (kL k₂ M' : ℕ) : ℝ :=
  ((2 * chQ₂ q nL N R kL) ^ simpW k₂ / 2) ^ 4 + 8 * imgN (chQ₁ q nL N kL) R +
    6 * (7 * M' * (imgN (chQ₁ q nL N kL) R + 1) + 1) + N'

/-- The constant of the second triangulation. -/
noncomputable def chN₃ (q nL N R N' : ℝ) (kL κ j M' : ℕ) : ℝ :=
  imgN (chQ₃ q nL N R N' kL (2 * κ + 2 * j + 9) M') 1

/-- The bound of `HasCores.filled`. -/
noncomputable def coresConst (q nL N R N' : ℝ) (kL κ j M' : ℕ) : ℝ :=
  3 * (bdConst N * (Real.exp (160001800 * chN₃ q nL N R N' kL κ j M' ^ 3) *
    (R * chN₃ q nL N R N' kL κ j M') * 8)) *
    (Real.exp (160001800 * chN₃ q nL N R N' kL κ j M' ^ 3) * (R * chN₃ q nL N R N' kL κ j M'))

/-- **A chain of cores for `L(S')` gives a bound for `S'`.** The box is `C × [lo, hi]`, where `C`
is the square of centre `c` and radius `r`. The data are rational of weight `1` with respect to
the natural number `q`, the heights of the chain have weight `κ`, and the columns between two
cores have a height at least `2 / (2 q) ^ j`. -/
theorem HasCores.filled {T S' : SimplicialComplex ℝ (Sp 3)} {N R₀ N' R nL nB : ℝ} {q : ℕ}
    {κ kL j M' : ℕ} {c : Sp 2} {r lo hi : ℝ} {L : Sp 3 → Sp 3}
    (g : Good T N R₀) (σ : IsSphCx T S') (hSi : S'.space ⊆ interior T.space)
    (hT : T.space = wall (closedBall c r) lo hi) (r0 : 0 < r) (hq : 1 ≤ q)
    (wS : ∀ s ∈ S'.faces, ∀ v ∈ s, ∀ l, Wt (q : ℝ) 1 (v l))
    (wc : ∀ i, Wt (q : ℝ) 1 (c i)) (wr : Wt (q : ℝ) 1 r) (wlo : Wt (q : ℝ) 1 lo)
    (whi : Wt (q : ℝ) 1 hi)
    (hL : IsDist R L (wall (closedBall c r) lo hi) (wall (closedBall c r) lo hi))
    (rL : IsRatPW (q : ℝ) kL nL L (wall (closedBall c r) lo hi)) (hnL : nL ≤ nB) (hnB : 0 ≤ nB)
    (N'0 : 0 ≤ N')
    (hc : HasCores N' (closedBall c r) (L '' S'.space) (2 / (2 * (q : ℝ)) ^ j) q κ M'
      (2 / (2 * (q : ℝ)) ^ j) (2 / (2 * (q : ℝ)) ^ j) lo hi) :
    Filled (Dbl ℝ) (bdConst N) (coresConst q nB N R N' kL κ j M') (inside S'.space) S'.space := by
  classical
  obtain ⟨K, u, w, Γ, cores, w0, uK, e0, eK, KM, wt⟩ := hc
  have hq0 : 0 < q := hq
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) ≤ q := by linarith
  have q0' : (0 : ℝ) < q := by linarith
  have cC := isCompact_closedBall c r
  have vC := convex_closedBall c r
  have kA := isCompact_wall cC lo hi
  have vA := convex_wall vC lo hi
  have hS'fin := g.fin.subset σ.sub
  have cS' : (S'.faces.ncard : ℝ) ≤ N :=
    (Nat.cast_le.2 (ncard_le_ncard σ.sub g.fin)).trans g.card
  have N1 := g.one_le
  -- the planes of the sphere and of the box
  obtain ⟨σ₁, _, C₁, c1, c2, c3, c4, -⟩ := exists_level_planes (n := 0) (s := fun _ => 0) q1
    hS'fin wS r0.le wc wr wlo whi (fun i hi => absurd hi (Nat.not_lt_zero i))
  -- the first triangulation: it contains the image of the sphere
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = chQ₁ q nB N kL := ⟨_, rfl⟩
  have p1 : (0 : ℝ) ≤ ((2 * (q : ℝ)) ^ kL / 2) ^ 12 := by positivity
  have p2 : (0 : ℝ) ≤ ((2 * (q : ℝ)) ^ simpW 1 / 2) ^ 4 := by positivity
  have Q₁e : Q₁ = ((2 * (q : ℝ)) ^ kL / 2) ^ 12 + ((2 * (q : ℝ)) ^ simpW 1 / 2) ^ 4 + nB +
      8 * N + 6 := hQ₁
  have b1 : ((2 * (q : ℝ)) ^ kL / 2) ^ 12 ≤ Q₁ := by rw [Q₁e]; linarith
  have b2 : ((2 * (q : ℝ)) ^ simpW 1 / 2) ^ 4 ≤ Q₁ := by rw [Q₁e]; linarith
  have b3 : nB ≤ Q₁ := by rw [Q₁e]; linarith
  have b4 : 8 * N + 6 ≤ Q₁ := by rw [Q₁e]; linarith
  have Q₁1 : 1 ≤ Q₁ := by linarith
  have Q₁0 : 0 ≤ Q₁ := by linarith
  have rm : IsRatMap Q₁ L (wall (closedBall c r) lo hi) :=
    rL.isRatMap kA.isClosed (hnL.trans b3) b1
  have hc2 : (Fintype.card σ₁ : ℝ) ≤ Q₁ := by
    have h : (Fintype.card σ₁ : ℝ) ≤ 8 * S'.faces.ncard + 6 * (((0 : ℕ) : ℝ) + 1) := c2
    rw [Nat.cast_zero] at h
    linarith
  obtain ⟨T₂, S₂, g₂, t2, tr, σ₂, s2, s2i, -⟩ := exists_good_image Q₁1 rm hL kA vA
    (fun i l => (c1 i l).trans b2) hc2 c3 g.fin σ (by rw [← hT]; exact hSi) c4
  obtain ⟨N₂, hN₂⟩ : ∃ N₂, N₂ = imgN Q₁ R := ⟨_, rfl⟩
  rw [← hN₂] at g₂
  have cS₂ : (S₂.faces.ncard : ℝ) ≤ N₂ :=
    (Nat.cast_le.2 (ncard_le_ncard σ₂.sub g₂.fin)).trans g₂.card
  have N₂1 := g₂.one_le
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂, Q₂ = chQ₂ q nB N R kL := ⟨_, rfl⟩
  have Q₂e : Q₂ = 192 * Q₁ ^ 7 + q + N₂ + 2 := by rw [hQ₂, hN₂, hQ₁]; rfl
  have p3 : 0 ≤ 192 * Q₁ ^ 7 := by positivity
  have d1 : 192 * Q₁ ^ 7 ≤ Q₂ := by rw [Q₂e]; linarith
  have d2 : (q : ℝ) ≤ Q₂ := by rw [Q₂e]; linarith
  have d3 : N₂ + 2 ≤ Q₂ := by rw [Q₂e]; linarith
  have Q₂1 : 1 ≤ Q₂ := by linarith
  -- the heights
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = 2 / (2 * (q : ℝ)) ^ j := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (4 * (2 * (q : ℝ)) ^ j) := ⟨_, rfl⟩
  rw [← hℓ] at cores e0 eK
  have pj : (0 : ℝ) < (2 * (q : ℝ)) ^ j := by positivity
  have P1 : (1 : ℝ) ≤ (2 * (q : ℝ)) ^ j := one_le_pow₀ (by linarith)
  have h8 : (8 : ℝ) ≤ (2 * (q : ℝ)) ^ 3 := by
    have h2 : (2 : ℝ) ≤ 2 * q := by linarith
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (2 * (q : ℝ)) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
  have η0 : 0 < η := by rw [hη]; positivity
  have ℓ0 : 0 < ℓ := by rw [hℓ]; positivity
  have ℓη : 4 * η < ℓ := by
    have e : 4 * η = 1 / (2 * (q : ℝ)) ^ j := by rw [hη]; field_simp
    rw [e, hℓ]
    exact div_lt_div_of_pos_right (by norm_num) pj
  have wη : Wt (q : ℝ) (j + 3) η := by
    refine ⟨1, 4 * (2 * (q : ℤ)) ^ j, by positivity, ?_, ?_, ?_⟩
    · push_cast
      rw [pow_add]
      have := mul_le_mul_of_nonneg_left h8 pj.le
      linarith
    · rw [Int.cast_one, abs_one, pow_add]
      have := mul_le_mul P1 h8 (by norm_num) pj.le
      linarith
    · rw [hη]
      push_cast
      field_simp
  have mono := cores.heights_mono
  have lo_le_w : ∀ k ≤ K, lo ≤ w k := fun k hk => w0 ▸ (mono k hk 0 (Nat.zero_le k)).1
  have w_lt_hi : ∀ k ≤ K, w k < hi := fun k hk => by
    have := (mono K le_rfl k hk).1
    linarith
  have lo_lt_u : ∀ k ≤ K, lo < u k := fun k hk => by
    have := (mono k hk 0 (Nat.zero_le k)).2
    linarith
  have u_lt_hi : ∀ k < K, u k < hi := fun k hk =>
    (cores.core_lt k hk).trans (w_lt_hi (k + 1) hk)
  obtain ⟨ℋ, hℋ⟩ : ∃ ℋ, ℋ = coreHeights K S₂.faces.ncard u w η := ⟨_, rfl⟩
  have frac : ∀ e : ℕ, 0 < η / (2 + (e : ℝ)) ∧ η / (2 + (e : ℝ)) ≤ η / 2 := fun e => by
    have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    exact ⟨by positivity, div_le_div_of_nonneg_left η0.le (by norm_num) (by linarith)⟩
  have bℋ : ∀ t ∈ ℋ, lo < t ∧ t < hi := by
    rw [hℋ]
    refine coreHeights_forall (fun k hk => ?_) fun k hk0 hk e _ => ?_
    · have a1 := lo_lt_u k hk.le
      have a2 := u_lt_hi k hk
      have a3 := cores.core_lt k hk
      have a4 := w_lt_hi (k + 1) hk
      exact ⟨⟨a1, a2⟩, ⟨by linarith, a4⟩, ⟨by linarith, by linarith⟩⟩
    · have a1 := cores.gap k hk0 hk
      have a2 := lo_le_w k hk.le
      have a3 := u_lt_hi k hk
      obtain ⟨f1, f2⟩ := frac e
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have wu : ∀ k ≤ K, Wt Q₂ κ (u k) := fun k hk => (wt k hk).1.base q0 d2
  have ww : ∀ k ≤ K, Wt Q₂ κ (w k) := fun k hk => (wt k hk).2.base q0 d2
  have wη₂ : Wt Q₂ (j + 3) η := wη.base q0 d2
  have wℋ : ∀ t ∈ ℋ, Wt Q₂ (2 * κ + 2 * j + 9) t := by
    rw [hℋ]
    refine coreHeights_forall (fun k hk => ?_) fun k hk0 hk e he => ?_
    · exact ⟨(wu k hk.le).mono Q₂1 (by omega), (ww (k + 1) hk).mono Q₂1 (by omega),
        (((wu k hk.le).add (ww (k + 1) hk)).div (Wt.two Q₂1)).mono Q₂1 (by omega)⟩
    · have we : Wt Q₂ 1 (2 + (e : ℝ)) := by
        have he' : (e : ℝ) ≤ S₂.faces.ncard := Nat.cast_le.2 he
        have h := Wt.of_int Q₂1 (n := ((2 + e : ℕ) : ℤ)) (by
          push_cast
          rw [abs_of_nonneg (by positivity)]
          linarith)
        have e' : (((2 + e : ℕ) : ℤ) : ℝ) = 2 + (e : ℝ) := by push_cast; ring
        rwa [e'] at h
      exact ⟨(((wu k hk.le).sub wη₂).sub (wη₂.div we)).mono Q₂1 (by omega),
        (((wu k hk.le).sub wη₂).add (wη₂.div we)).mono Q₂1 (by omega),
        (((ww k hk.le).add wη₂).sub (wη₂.div we)).mono Q₂1 (by omega),
        (((ww k hk.le).add wη₂).add (wη₂.div we)).mono Q₂1 (by omega)⟩
  -- the second triangulation: it is adapted to the horizontal planes
  obtain ⟨Q₃, hQ₃⟩ : ∃ Q₃, Q₃ = chQ₃ q nB N R N' kL (2 * κ + 2 * j + 9) M' := ⟨_, rfl⟩
  have Q₃e : Q₃ = ((2 * Q₂) ^ simpW (2 * κ + 2 * j + 9) / 2) ^ 4 + 8 * N₂ +
      6 * (7 * M' * (N₂ + 1) + 1) + N' := by rw [hQ₃, hQ₂, hN₂, hQ₁]; rfl
  have p4 : 0 ≤ ((2 * Q₂) ^ simpW (2 * κ + 2 * j + 9) / 2) ^ 4 := by positivity
  have p5 : (0 : ℝ) ≤ 7 * M' * (N₂ + 1) := by positivity
  have f1 : ((2 * Q₂) ^ simpW (2 * κ + 2 * j + 9) / 2) ^ 4 ≤ Q₃ := by rw [Q₃e]; linarith
  have f2 : 8 * N₂ + 6 * (7 * M' * (N₂ + 1) + 1) ≤ Q₃ := by rw [Q₃e]; linarith
  have f3 : N' ≤ Q₃ := by rw [Q₃e]; linarith
  have Q₃1 : 1 ≤ Q₃ := by linarith
  have cardℋ : (ℋ.card : ℝ) ≤ 7 * M' * (N₂ + 1) := by
    have h := card_coreHeights_le K S₂.faces.ncard u w η
    rw [← hℋ] at h
    have h' : (ℋ.card : ℝ) ≤ 7 * K * (S₂.faces.ncard + 1) := by exact_mod_cast h
    have hK : (K : ℝ) ≤ M' := Nat.cast_le.2 KM
    calc (ℋ.card : ℝ) ≤ 7 * K * (S₂.faces.ncard + 1) := h'
      _ ≤ 7 * M' * (N₂ + 1) := by gcongr
  obtain ⟨T₃, S₃, σ₃t, 𝒞, g₃, σ₃, s3, s3i, arr⟩ := exists_levelArr_finset Q₂1 g₂.fin σ₂
    (fun t ht v hv l => (IsRat.wt (tr t (σ₂.sub ht) v hv) d1 l).mono Q₂1 (by omega)) r0
    (by rw [← t2]; exact s2i)
    (fun i => ((wc i).base q0 d2).mono Q₂1 (by omega)) ((wr.base q0 d2).mono Q₂1 (by omega))
    ((wlo.base q0 d2).mono Q₂1 (by omega)) ((whi.base q0 d2).mono Q₂1 (by omega))
    wℋ bℋ f1 (by linarith)
  obtain ⟨N₃, hN₃⟩ : ∃ N₃, N₃ = imgN Q₃ 1 := ⟨_, rfl⟩
  rw [← hN₃] at g₃
  have N'N₃ : N' ≤ N₃ := f3.trans (hN₃ ▸ le_imgN Q₃1 zero_le_one)
  have eS : L '' S'.space = S₃.space := by rw [s3, s2]
  rw [eS] at cores
  have s3w : S₃.space ⊆ interior (wall (closedBall c r) lo hi) := by
    rw [← arr.space]; exact s3i
  have Γ0 : Γ 0 = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    have hx : lifted lo p ∈ S₃.space :=
      (cores.col 0 (Nat.zero_le K) (lifted lo p) (by rw [lifted_two, w0])
        (by rw [lifted_two]; linarith)).2 (by rw [hor_lifted]; exact hp)
    have := (interior_wall_lt (s3w hx)).1
    rw [lifted_two] at this
    exact lt_irrefl _ this
  have ΓK : Γ K = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
    have hx : lifted hi p ∈ S₃.space :=
      (cores.col K le_rfl (lifted hi p) (by rw [lifted_two]; linarith)
        (by rw [lifted_two, uK])).2 (by rw [hor_lifted]; exact hp)
    have := (interior_wall_lt (s3w hx)).2
    rw [lifted_two] at this
    exact lt_irrefl _ this
  -- the bound for the image, then for the sphere
  have fill := IsCores.filled g₃ σ₃ s3i s3 arr (cores.mono N'0 N'N₃) ⟨c, r, r0, rfl⟩
    (fun x hx => hor_mem_interior (s3w hx)) η0 ℓη (by rw [w0]; linarith) (by rw [uK]; linarith)
    (fun x hx => by
      have := interior_wall_lt (s3w hx)
      rw [w0, uK]
      exact ⟨this.1.le, this.2.le⟩) Γ0 ΓK
    (fun k hk => Finset.mem_coe.2 (hℋ ▸ (mem_coreHeights_core hk).1))
    (fun k hk => Finset.mem_coe.2 (hℋ ▸ (mem_coreHeights_core hk).2.1))
    (fun k hk => Finset.mem_coe.2 (hℋ ▸ (mem_coreHeights_core hk).2.2))
    (fun k hk0 hk e he => by
      obtain ⟨m1, m2, m3, m4⟩ := mem_coreHeights_band (u := u) (w := w) (η := η) hk0 hk he
      rw [← hℋ] at m1 m2 m3 m4
      exact ⟨Finset.mem_coe.2 m1, Finset.mem_coe.2 m2, Finset.mem_coe.2 m3, Finset.mem_coe.2 m4⟩)
  have back := Filled.back g σ hSi g₃ σ₃ s3i hT arr.space hL (by rw [s3, s2]) fill
  have e : coresConst q nB N R N' kL κ j M' =
      3 * (bdConst N * (Real.exp (160001800 * N₃ ^ 3) * (R * N₃) * 8)) *
        (Real.exp (160001800 * N₃ ^ 3) * (R * N₃)) := by rw [hN₃, hQ₃]; rfl
  rw [e]
  exact back

end DetCofPos.Alexander
