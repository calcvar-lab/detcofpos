import DetCofPos.RT.Sig

/-!
# The immersion of the half-space with holes

`Flat ρ`: a map from `ℝ² × (0, ∞)` to `ℝ³`, close to the identity, equal to it for `t ≥ T`, and
commuting with the translations by `ℤ²`. Its magnification is comparable to `1 / t` when `t → 0`. It
is a smooth local diffeomorphism, with uniform estimates, away from the balls of radius
`ρ lam (t)` around the points of a countable set `Z`. The points of `Z` are far from each other:
`|z - z'| ≥ lam (t)`.

`exists_flat`: such a map exists for every `ρ > 0`. This is the lemma of immersion of [RT] for the
half-space. The number `ρ` is as small as we like, and it is chosen before the other constants.
The constants come from compactness arguments: they have no known expression.
-/

open Set Function Filter Topology Metric
open scoped ContDiff

namespace DetCofPos

/-- The identity `(y, t) ↦ (y₀, y₁, t)`. -/
noncomputable def jj : Sp 2 × ℝ →L[ℝ] Tgt 3 := ext3 incl (cr incl)

theorem cr_incl : cr incl = ![0, 0, 1] := by
  rw [cr_eq]; funext i; fin_cases i <;> simp [incl]

theorem jj_apply (z : Sp 2 × ℝ) : jj z = ![z.1 0, z.1 1, z.2] := by
  rw [jj, ext3_apply, cr_incl]
  funext i; fin_cases i <;> simp [incl]

theorem norm_jj (z : Sp 2 × ℝ) : ‖jj z‖ = ‖z‖ := by
  rw [jj_apply]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    fin_cases i
    · exact (norm_le_pi_norm z.1 0).trans (norm_fst_le z)
    · exact (norm_le_pi_norm z.1 1).trans (norm_fst_le z)
    · exact norm_snd_le z
  · rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) ?_
    · fin_cases i
      · exact norm_le_pi_norm (![z.1 0, z.1 1, z.2] : Tgt 3) 0
      · exact norm_le_pi_norm (![z.1 0, z.1 1, z.2] : Tgt 3) 1
    · exact norm_le_pi_norm (![z.1 0, z.1 1, z.2] : Tgt 3) 2

theorem nearLin_jj (s : Set (Sp 2 × ℝ)) : NearLin jj s 1 0 1 :=
  ⟨jj, fun u => by simp [norm_jj], fun u => by simp [norm_jj], fun a _ b _ => by simp⟩

/-- **The immersion of the half-space with holes.** See the header of the file. -/
structure Flat (ρ : ℝ) where
  M : ℕ
  one_le_M : 1 ≤ M
  map : Sp 2 × ℝ → Tgt 3
  Z : Set (Sp 2 × ℝ)
  T : ℝ
  K : ℝ
  C : ℝ
  one_le_T : 1 ≤ T
  T_ge : 4 * (M : ℝ) ≤ T
  nonneg_K : 0 ≤ K
  one_le_C : 1 ≤ C
  map_add : ∀ v y t, map (y + iv v, t) = map (y, t) + incl (iv v)
  map_top : ∀ z : Sp 2 × ℝ, T ≤ z.2 → map z = jj z
  map_close : ∀ z : Sp 2 × ℝ, 0 < z.2 → ‖map z - jj z‖ ≤ K
  Z_count : Z.Countable
  Z_mem : ∀ z ∈ Z, 0 < z.2 ∧ z.2 < T
  Z_add : ∀ v, ∀ z ∈ Z, (z.1 + iv v, z.2) ∈ Z
  Z_sep : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → lam M z.2 ≤ ‖z - z'‖
  near : ∀ η > 0, ∃ c > 0, ∀ z : Sp 2 × ℝ, 0 < z.2 → (∀ z' ∈ Z, ρ * lam M z'.2 ≤ ‖z - z'‖) →
    ContDiffOn ℝ ∞ map (ball z (c * lam M z.2)) ∧
      NearLin map (ball z (c * lam M z.2)) C η (lam M z.2)⁻¹

theorem thk_congr {s s' : Sp 2 → Tgt 3} {θ : ℝ → ℝ} {z : Sp 2 × ℝ} (h : s =ᶠ[𝓝 z.1] s') :
    thk s θ z = thk s' θ z := by
  rw [thk, thk, h.fderiv_eq, h.self_of_nhds]

/-- Change of the magnification. -/
theorem NearLin.rescale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E} {C κ m m' A : ℝ}
    (h : NearLin f s C κ m) (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hA : 1 ≤ A) (h0 : 0 ≤ m') (h1 : m ≤ m')
    (h2 : m' ≤ A * m) : NearLin f s (A * C) κ m' := by
  obtain ⟨L, l1, l2, l3⟩ := h
  refine ⟨L, fun u => (l1 u).trans ?_, fun u => ?_, fun a ha b hb => (l3 a ha b hb).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left h1 hC).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC hA) h0)
  · calc m' * ‖u‖ ≤ A * m * ‖u‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = A * (m * ‖u‖) := by ring
      _ ≤ A * (C * ‖L u‖) := mul_le_mul_of_nonneg_left (l2 u) (by linarith)
      _ = _ := by ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hκ) (norm_nonneg _)

namespace Srf

variable {n : ℕ} (S : Srf n)

/-- The centers of the holes. -/
def holes (n : ℕ) : Set (Sp 2 × ℝ) := Set.range fun i : ℕ × (Fin 2 → ℤ) =>
  (sc (n ^ 2) i.1 • (ctr n (i.1 % n ^ 2) + iv i.2), lvl (n ^ 2) (i.1 + 1))

/-- The formula used between the levels `p + 1` and `p`. -/
noncomputable def piece (θ : ℝ → ℝ) (c : ℝ) (p : ℕ) : Sp 2 × ℝ → Tgt 3 :=
  if p = 0 then thk (fun y => incl y) θ else thk (S.sig p) (sqf c)

/-- The immersion of the half-space. -/
noncomputable def imm (θ : ℝ → ℝ) (c : ℝ) (z : Sp 2 × ℝ) : Tgt 3 :=
  S.piece θ c (lev (n ^ 2) z.2) z

variable {θ : ℝ → ℝ} {c : ℝ}

theorem piece_eq (hn : 1 ≤ n) (hθ : ∀ t ≤ 5 * ((n ^ 2 : ℕ) : ℝ), θ t = c * t ^ 2) (p : ℕ)
    {z : Sp 2 × ℝ} (hz : z.2 ≤ 5 * ((n ^ 2 : ℕ) : ℝ)) :
    S.piece θ c p z = thk (S.sig p) (sqf c) z := by
  rw [piece]
  split_ifs with h
  · subst h
    rw [S.sig_low (Nat.one_le_pow _ _ hn), S.A_zero, thk, thk, hθ _ hz]
    rfl
  · rfl

/-- **Locality.** Away from the holes, only one formula is used in a small ball. -/
theorem imm_local (hn : 4 ≤ n) (hθ : ∀ t ≤ 5 * ((n ^ 2 : ℕ) : ℝ), θ t = c * t ^ 2)
    {z : Sp 2 × ℝ} (hz0 : 0 < z.2) (hz : ∀ z' ∈ holes n, 8 / n * lam (n ^ 2) z'.2 ≤ ‖z - z'‖)
    {c₀ : ℝ} (hc : c₀ ≤ 1 / n) (hc0 : 0 < c₀) {z' : Sp 2 × ℝ}
    (hz' : z' ∈ ball z (c₀ * lam (n ^ 2) z.2)) :
    S.imm θ c z' = S.piece θ c (lev (n ^ 2) z.2) z' := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hM' : (1 : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM
  set M := n ^ 2 with hMdef
  set r := c₀ * lam M z.2 with hr
  set p := lev M z.2 with hp
  have hρ : (1 : ℝ) / n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn'
  have hρ0 : (0 : ℝ) < 1 / n := by positivity
  obtain ⟨t1, t2⟩ := lev_spec hM hz0
  obtain ⟨l1, l2⟩ := lam_bounds hM hz0
  rw [← hp] at t1 t2 l1 l2
  have hq0 : ∀ i, 0 < qq M ^ i := fun i => pow_pos (qq_pos M) i
  have hqs : ∀ i, qq M ^ i ≤ 2 * qq M ^ (i + 1) := fun i => by
    have := half_le_qq hM
    rw [pow_succ]
    nlinarith [hq0 i]
  have hr1 : r ≤ c₀ * qq M ^ p := mul_le_mul_of_nonneg_left l2 hc0.le
  rw [mem_ball, dist_eq_norm] at hz'
  have hy : ‖z'.1 - z.1‖ < r := (norm_fst_le (z' - z)).trans_lt hz'
  have ht : |z'.2 - z.2| < r := (norm_snd_le (z' - z)).trans_lt hz'
  obtain ⟨ht3, ht4⟩ := abs_lt.1 ht
  have hlv : ∀ i, lvl M i ≤ 5 * (M : ℝ) := fun i => by
    have h1 := (lvl_anti hM).antitone (Nat.zero_le i)
    have h2 : lvl M 0 = 4 * M := by rw [lvl, pow_zero, mul_one]
    linarith
  have hc4 : c₀ ≤ 1 / 4 := hc.trans hρ
  have hz0' : 0 < z'.2 := by
    have h1 := lvl_gap hM (p + 1)
    have h2 := lvl_pos hM (p + 1 + 1)
    have h3 := hqs p
    nlinarith [hq0 p, hq0 (p + 1)]
  obtain ⟨s1, s2⟩ := lev_spec hM hz0'
  -- the two surfaces on both sides of a level crossed by the ball agree near `z'`
  have cross : ∀ m, r ≤ 2 * (1 / n) * qq M ^ (m + 1) → |z.2 - lvl M (m + 1)| < r →
      S.sig (m + 1) =ᶠ[𝓝 z'.1] S.sig m := by
    intro m hrm hlm
    have h1 : ball z.1 r ∈ 𝓝 z'.1 := isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])
    filter_upwards [h1] with w hw
    refine S.sig_step (by omega) m w fun v => ?_
    rw [mem_ball, dist_eq_norm] at hw
    have h2 := hz _ ⟨(m, v), rfl⟩
    simp only [← hMdef, lam_lvl hM] at h2
    set cv := sc M m • (ctr n (m % M) + iv v) with hcv
    have h3 : 8 / n * qq M ^ (m + 1) ≤ ‖z.1 - cv‖ := by
      rw [Prod.norm_def] at h2
      rcases le_max_iff.1 h2 with h4 | h4
      · exact h4
      · exfalso
        have h5 : ‖(z - (cv, lvl M (m + 1))).2‖ < r := hlm
        have h6 : (8 : ℝ) / n * qq M ^ (m + 1) = 8 * (1 / n * qq M ^ (m + 1)) := by ring
        have h7 : 0 < 1 / (n : ℝ) * qq M ^ (m + 1) := mul_pos hρ0 (hq0 _)
        rw [h6] at h4
        linarith
    have h4 : ‖z.1 - cv‖ ≤ ‖w - cv‖ + ‖w - z.1‖ := by
      have : z.1 - cv = (w - cv) - (w - z.1) := by abel
      rw [this]; exact norm_sub_le _ _
    have h5 := scale_le hM m
    have h6 : (8 : ℝ) / n * qq M ^ (m + 1) = 8 * (1 / n * qq M ^ (m + 1)) := by ring
    have h7 : 0 < 1 / (n : ℝ) * qq M ^ (m + 1) := mul_pos hρ0 (hq0 _)
    have h8 : 1 / (n : ℝ) * sc M m ≤ 4 * (1 / n * qq M ^ (m + 1)) := by
      calc 1 / (n : ℝ) * sc M m ≤ 1 / n * (4 * qq M ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left h5 hρ0.le
        _ = _ := by ring
    rw [h6] at h3
    linarith
  rw [imm, ← hMdef]
  rcases lt_trichotomy (lev M z'.2) p with h | h | h
  · -- `z'` is above the next level
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have hzp : z.2 ≤ lvl M p := t2.resolve_left (by omega)
    have h1 : lvl M p ≤ lvl M (lev M z'.2 + 1) := (lvl_anti hM).antitone (by omega)
    have h2 : lvl M (m + 1) < z'.2 := by rw [← hm]; linarith
    have h3 : z'.2 ≤ lvl M m := by
      have h4 := lvl_gap hM m
      have h5 : qq M ^ (m + 1) ≤ qq M ^ m :=
        pow_le_pow_of_le_one (qq_pos M).le (qq_lt_one hM).le (Nat.le_succ m)
      rw [hm] at hr1 hzp
      nlinarith [hq0 m, hq0 (m + 1)]
    rw [lev_eq hM h2 (Or.inr h3), S.piece_eq (by omega) hθ m (h3.trans (hlv m)),
      S.piece_eq (by omega) hθ p (h3.trans (hlv m)), hm]
    refine (thk_congr (cross m ?_ ?_)).symm
    · rw [hm] at hr1
      nlinarith [hq0 (m + 1)]
    · rw [← hm, abs_lt]
      constructor <;> linarith [hm ▸ h2]
  · rw [h]
  · -- `z'` is below the previous level
    have hzp : z'.2 ≤ lvl M (lev M z'.2) := s2.resolve_left (by omega)
    have h1 : z'.2 ≤ lvl M (p + 1) := hzp.trans ((lvl_anti hM).antitone (by omega))
    have h2 : lvl M (p + 1 + 1) < z'.2 := by
      have h3 := lvl_gap hM (p + 1)
      have h4 := hqs p
      nlinarith [hq0 p, hq0 (p + 1)]
    rw [lev_eq hM h2 (Or.inr h1), S.piece_eq (by omega) hθ (p + 1) (h1.trans (hlv _)),
      S.piece_eq (by omega) hθ p (h1.trans (hlv _))]
    refine thk_congr (cross p ?_ ?_)
    · calc r ≤ c₀ * qq M ^ p := hr1
        _ ≤ 1 / n * (2 * qq M ^ (p + 1)) := mul_le_mul hc (hqs p) (hq0 p).le hρ0.le
        _ = _ := by ring
    · rw [abs_lt]
      constructor <;> linarith

theorem fderiv_nrm_incl (y : Sp 2) :
    fderiv ℝ (fun y => cr (fderiv ℝ (fun y => incl y) y)) y = 0 := by
  have h : (fun y => cr (fderiv ℝ (fun y => incl y) y)) = fun _ => cr incl :=
    funext fun y => by rw [fderiv_incl]
  rw [h]
  exact (hasFDerivAt_const _ _).fderiv

theorem thkInj_incl (y : Sp 2) (a : ℝ) : ThkInj (fun y => incl y) y a := by
  rw [ThkInj, fderiv_nrm_incl, fderiv_incl, smul_zero, add_zero]
  exact ext3_cr_injective incl_injective

theorem thk_incl (θ : ℝ → ℝ) (z : Sp 2 × ℝ) :
    thk (fun y => incl y) θ z = incl z.1 + θ z.2 • cr incl := by
  rw [thk, fderiv_incl]

theorem norm_cr_incl : ‖cr incl‖ = 1 := by
  have h := norm_jj (0, 1)
  rw [jj, ext3_apply, map_zero, zero_add, one_smul] at h
  rw [h]; simp [Prod.norm_def]

theorem contDiff_piece (hn : 1 ≤ n) (hθ : ContDiff ℝ ∞ θ) (p : ℕ) :
    ContDiff ℝ ∞ (S.piece θ c p) := by
  rw [piece]
  split_ifs
  · exact contDiff_thk adm_incl.smooth hθ
  · exact contDiff_thk (S.sig_adm hn p).smooth (contDiff_sqf c)

theorem thk_add {s : Sp 2 → Tgt 3} (hs : Adm incl s) (θ : ℝ → ℝ) (v : Fin 2 → ℤ) (y : Sp 2)
    (t : ℝ) : thk s θ (y + iv v, t) = thk s θ (y, t) + incl (iv v) := by
  simp only [thk, hs.per, hs.fderiv_add]; abel

theorem piece_add (hn : 1 ≤ n) (p : ℕ) (v : Fin 2 → ℤ) (y : Sp 2) (t : ℝ) :
    S.piece θ c p (y + iv v, t) = S.piece θ c p (y, t) + incl (iv v) := by
  rw [piece]
  split_ifs
  · exact thk_add adm_incl _ _ _ _
  · exact thk_add (S.sig_adm hn p) _ _ _ _

/-- The pieces used below the first level are close to invertible linear maps. -/
theorem nearLin_piece (hn : 1 ≤ n) {C η r c₀ : ℝ} (hC : 1 ≤ C) (hη : 0 < η)
    (h : ∀ i, ∀ j ≤ n ^ 2, ∀ e ∈ Icc (0 : ℝ) 1, ∀ z : Sp 2 × ℝ,
      z.2 ∈ Icc ((n ^ 2 : ℕ) : ℝ) (4 * ((n ^ 2 : ℕ) : ℝ)) →
        NearLin (thk (S.fam i j e) (sqf c)) (ball z r) C η 1)
    (hc₀ : 0 < c₀) (hr : c₀ ≤ r) {z : Sp 2 × ℝ} (hz : 0 < z.2) (hp : lev (n ^ 2) z.2 ≠ 0) :
    NearLin (S.piece θ c (lev (n ^ 2) z.2)) (ball z (c₀ * lam (n ^ 2) z.2)) (4 * C) η
      (lam (n ^ 2) z.2)⁻¹ := by
  have hM : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  set M := n ^ 2 with hMdef
  set p := lev M z.2 with hpdef
  obtain ⟨t1, t2⟩ := lev_spec hM hz
  obtain ⟨l1, l2⟩ := lam_bounds hM hz
  rw [← hpdef] at t1 t2 l1 l2
  have t2 := t2.resolve_left hp
  have hk : (0 : ℝ) < 2 ^ kk M p := by positivity
  have hl := lam_pos hM hz
  have hsc := sc_pos M p
  have hsk := sc_mul M p
  have hkinv : (2 : ℝ) ^ kk M p = (sc M p)⁻¹ := eq_inv_of_mul_eq_one_right hsk
  have h1 : (((2 : ℝ) ^ kk M p) • z).2 ∈ Icc (M : ℝ) (4 * (M : ℝ)) := by
    refine ⟨?_, ?_⟩
    · exact (range_lo hM p).trans (mul_le_mul_of_nonneg_left t1.le hk.le)
    · exact (mul_le_mul_of_nonneg_left t2 hk.le).trans (range_hi hM p)
  have h2 := h (decide (M ≤ p)) (p % M) (Nat.mod_lt _ (by omega)).le (sc M p) (sc_mem _ _) _ h1
  have hmaps : MapsTo (fun w : Sp 2 × ℝ => (2 : ℝ) ^ kk M p • w) (ball z (c₀ * lam M z.2))
      (ball ((2 : ℝ) ^ kk M p • z) r) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw ⊢
    rw [← smul_sub, norm_smul_of_nonneg hk.le]
    calc (2 : ℝ) ^ kk M p * ‖w - z‖ < 2 ^ kk M p * (c₀ * lam M z.2) :=
          mul_lt_mul_of_pos_left hw hk
      _ ≤ 2 ^ kk M p * (c₀ * sc M p) := by
          gcongr
          exact l2.trans (le_scale hM p)
      _ = c₀ * (sc M p * 2 ^ kk M p) := by ring
      _ ≤ r := by rw [hsk, mul_one]; exact hr
  have h3 := (NearLin.smul hk.le (ball z (c₀ * lam M z.2))).comp h2 hmaps zero_le_one
    (by linarith) hη.le hk.le zero_le_one
  simp only [mul_one, add_zero, mul_zero, one_mul] at h3
  have h4 : NearLin (S.piece θ c p) (ball z (c₀ * lam M z.2)) C η (2 ^ kk M p) := by
    refine h3.congr fun w _ => ?_
    rw [piece, if_neg hp, thk_sig]
    rfl
  refine h4.rescale (by linarith) hη.le (by norm_num) (inv_nonneg.2 hl.le) ?_ ?_
  · rw [hkinv]
    exact inv_anti₀ hl (l2.trans (le_scale hM p))
  · rw [hkinv, inv_le_comm₀ hl (by positivity), mul_inv, inv_inv]
    have := scale_le hM p
    linarith

/-- The first piece is close to invertible linear maps. -/
theorem nearLin_top (hn : 1 ≤ n) (hθ1 : ∀ t, 5 * ((n ^ 2 : ℕ) : ℝ) + 1 ≤ t → θ t = t)
    {C η r c₀ : ℝ} (hC : 1 ≤ C) (hη : 0 < η)
    (h : ∀ z : Sp 2 × ℝ, z.2 ∈ Icc ((n ^ 2 : ℕ) : ℝ) (5 * ((n ^ 2 : ℕ) : ℝ) + 2) →
        NearLin (thk (fun y => incl y) θ) (ball z r) C η 1)
    (hc₀ : 0 < c₀) (hr : c₀ ≤ r) (hc1 : c₀ ≤ 1) {z : Sp 2 × ℝ} (hz : 0 < z.2)
    (hp : lev (n ^ 2) z.2 = 0) :
    NearLin (S.piece θ c 0) (ball z (c₀ * lam (n ^ 2) z.2)) (4 * C) η
      (lam (n ^ 2) z.2)⁻¹ := by
  have hM : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  set M := n ^ 2 with hMdef
  obtain ⟨t1, -⟩ := lev_spec hM hz
  obtain ⟨l1, l2⟩ := lam_bounds hM hz
  rw [hp, zero_add] at t1 l1
  rw [hp, pow_zero] at l2
  rw [pow_one] at l1
  have hq := half_le_qq hM
  have hl := lam_pos hM hz
  have hr0 : c₀ * lam M z.2 ≤ c₀ := mul_le_of_le_one_right hc₀.le l2
  have h1 : NearLin (S.piece θ c 0) (ball z (c₀ * lam M z.2)) C η 1 := by
    rw [piece, if_pos rfl]
    rcases le_total z.2 (5 * (M : ℝ) + 2) with h2 | h2
    · refine (h z ⟨?_, h2⟩).mono (ball_subset_ball (hr0.trans hr)) le_rfl le_rfl zero_le_one
      have h3 : lvl M 1 = 4 * M * qq M := by rw [lvl, pow_one]
      have h4 : (0 : ℝ) < M := by exact_mod_cast hM
      rw [h3] at t1
      nlinarith
    · refine ((nearLin_jj _).mono Subset.rfl hC hη.le zero_le_one).congr fun w hw => ?_
      have h3 : ‖(w - z).2‖ < c₀ * lam M z.2 := (norm_snd_le _).trans_lt (by
        rwa [mem_ball, dist_eq_norm] at hw)
      have h4 := (abs_lt.1 h3).1
      rw [Prod.snd_sub] at h4
      rw [thk_incl, hθ1 w.2 (by linarith), jj, ext3_apply]
  refine h1.rescale (by linarith) hη.le (by norm_num) (inv_nonneg.2 hl.le) ?_ ?_
  · exact (one_le_inv₀ hl).2 l2
  · rw [mul_one, inv_le_comm₀ hl (by norm_num)]
    linarith

/-- The pieces are at a bounded distance from the identity. -/
theorem close_piece (hn : 1 ≤ n) {K : ℝ} (hK0' : 0 ≤ K) (hc : 0 ≤ c)
    (hK : ∀ b, ∀ j ≤ n ^ 2, ∀ e ∈ Icc (0 : ℝ) 1, ∀ y,
      ‖S.fam b j e y - drift b e • incl y‖ ≤ K ∧ ‖cr (fderiv ℝ (S.fam b j e) y)‖ ≤ K)
    {z : Sp 2 × ℝ} (hz : 0 < z.2) (hp : lev (n ^ 2) z.2 ≠ 0) :
    ‖S.piece θ c (lev (n ^ 2) z.2) z - jj z‖
      ≤ K + c * (4 * ((n ^ 2 : ℕ) : ℝ)) ^ 2 * K + 4 * ((n ^ 2 : ℕ) : ℝ) := by
  have hK0 := hK0'
  have hM : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have hM' : (1 : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM
  obtain ⟨t1, t2⟩ := lev_spec hM hz
  set p := lev (n ^ 2) z.2 with hpdef
  have t2 := t2.resolve_left hp
  have hk : (0 : ℝ) < 2 ^ kk (n ^ 2) p := by positivity
  obtain ⟨k1, k2⟩ := hK (decide (n ^ 2 ≤ p)) (p % n ^ 2) (Nat.mod_lt _ (by omega)).le
    (sc (n ^ 2) p) (sc_mem _ _) ((2 : ℝ) ^ kk (n ^ 2) p • z.1)
  have e1 : drift (decide (n ^ 2 ≤ p)) (sc (n ^ 2) p) • incl ((2 : ℝ) ^ kk (n ^ 2) p • z.1)
      = incl z.1 := by rw [map_smul, smul_smul, drift_mul, one_smul]
  rw [e1] at k1
  have h1 : 2 ^ kk (n ^ 2) p * z.2 ≤ 4 * ((n ^ 2 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left t2 hk.le).trans (range_hi hM p)
  have h2 : z.2 ≤ 4 * ((n ^ 2 : ℕ) : ℝ) := by
    refine t2.trans (((lvl_anti hM).antitone (Nat.zero_le p)).trans ?_)
    rw [lvl, pow_zero, mul_one]
  rw [piece, if_neg hp, thk_sig, thk, jj, ext3_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  set f := S.fam (decide (n ^ 2 ≤ p)) (p % n ^ 2) (sc (n ^ 2) p)
  have e2 : f ((2 : ℝ) ^ kk (n ^ 2) p • z.1) + sqf c (2 ^ kk (n ^ 2) p * z.2) •
        cr (fderiv ℝ f ((2 : ℝ) ^ kk (n ^ 2) p • z.1)) - (incl z.1 + z.2 • cr incl)
      = (f ((2 : ℝ) ^ kk (n ^ 2) p • z.1) - incl z.1) + sqf c (2 ^ kk (n ^ 2) p * z.2) •
        cr (fderiv ℝ f ((2 : ℝ) ^ kk (n ^ 2) p • z.1)) - z.2 • cr incl := by abel
  rw [e2]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add k1 ?_)) ?_)
  · have h3 : 0 ≤ sqf c (2 ^ kk (n ^ 2) p * z.2) := by rw [sqf]; positivity
    rw [norm_smul, Real.norm_of_nonneg h3]
    refine mul_le_mul ?_ k2 (norm_nonneg _) (by positivity)
    rw [sqf]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) hc
  · rw [norm_smul, norm_cr_incl, mul_one, Real.norm_of_nonneg hz.le]
    exact h2

/-- The centers of the holes are far from each other. -/
theorem holes_sep (hn : 1 ≤ n) : ∀ z ∈ holes n, ∀ z' ∈ holes n, z ≠ z' →
    lam (n ^ 2) z.2 ≤ ‖z - z'‖ := by
  have hM : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have hq0 : ∀ i, 0 < qq (n ^ 2) ^ i := fun i => pow_pos (qq_pos _) i
  have hqs : ∀ i, qq (n ^ 2) ^ (i + 1) ≤ qq (n ^ 2) ^ i := fun i =>
    pow_le_pow_of_le_one (qq_pos _).le (qq_lt_one hM).le (Nat.le_succ i)
  rintro _ ⟨⟨p, v⟩, rfl⟩ _ ⟨⟨p', v'⟩, rfl⟩ hne
  simp only [lam_lvl hM]
  rcases lt_trichotomy p p' with h | h | h
  · refine le_trans ?_ (norm_snd_le _)
    rw [Prod.snd_sub, Real.norm_eq_abs]
    have h1 := (lvl_anti hM).antitone (show p + 1 + 1 ≤ p' + 1 by omega)
    have h2 := lvl_gap hM (p + 1)
    refine le_trans ?_ (le_abs_self _)
    simp only
    linarith [hq0 (p + 1)]
  · subst h
    have hv : v ≠ v' := fun h => hne (by rw [h])
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    refine le_trans ?_ (norm_fst_le _)
    refine le_trans ?_ (norm_le_pi_norm _ i)
    have h1 : (1 : ℝ) ≤ |(v i : ℝ) - v' i| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
    have h2 := sc_pos (n ^ 2) p
    have h3 : ((sc (n ^ 2) p • (ctr n (p % n ^ 2) + iv v), lvl (n ^ 2) (p + 1)) -
        (sc (n ^ 2) p • (ctr n (p % n ^ 2) + iv v'), lvl (n ^ 2) (p + 1)) : Sp 2 × ℝ).1 i
          = sc (n ^ 2) p * ((v i : ℝ) - v' i) := by
      simp [iv]; ring
    rw [h3, Real.norm_eq_abs, abs_mul, abs_of_pos h2]
    calc qq (n ^ 2) ^ (p + 1) ≤ sc (n ^ 2) p := (hqs p).trans (le_scale hM p)
      _ ≤ _ := le_mul_of_one_le_right h2.le h1
  · refine le_trans ?_ (norm_snd_le _)
    rw [Prod.snd_sub, Real.norm_eq_abs, abs_sub_comm]
    have h1 := (lvl_anti hM).antitone (show p' + 1 ≤ p by omega)
    have h2 := lvl_gap hM p
    refine le_trans ?_ (le_abs_self _)
    simp only
    linarith [hq0 p, hqs p]

end Srf

/-- **The immersion of the half-space with holes** exists for every `ρ > 0`. -/
theorem exists_flat {ρ : ℝ} (hρ : 0 < ρ) : Nonempty (Flat ρ) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (8 / ρ)
  set n := max 4 n₀ with hndef
  have hn : 4 ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := by omega
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnρ : 8 / (n : ℝ) ≤ ρ := by
    have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast le_max_right _ _
    rw [div_le_iff₀ (by linarith)]
    rw [div_lt_iff₀ hρ] at hn₀
    nlinarith
  obtain ⟨S⟩ := exists_srf hn
  have hM : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn1
  have hM' : (1 : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast hM
  set M : ℝ := ((n ^ 2 : ℕ) : ℝ) with hMdef
  obtain ⟨c₁, hc₁, hconst⟩ := S.exists_const (a := M) (b := 4 * M) (by linarith) (by linarith)
  set c := min c₁ (1 / (5 * M + 1)) with hcdef
  have hc : 0 < c := lt_min hc₁ (by positivity)
  obtain ⟨C₁, hC₁, hnear1⟩ := hconst c hc (min_le_left _ _)
  obtain ⟨θ, th1, th2, th3, th4, th5⟩ := exists_theta (a := 5 * M) (c := c) (by linarith) hc (by
    have h1 : c ≤ 1 / (5 * M + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at h1)
  obtain ⟨C₂, hC₂, hnear2⟩ := thick_nearLin (s := fun _ y => incl y) (θ := θ) (a := M)
    (b := 5 * M + 2) (incl.contDiff.comp contDiff_snd) (fun _ v y => by simp only [fderiv_incl])
    th1 (fun _ _ y t _ => Srf.thkInj_incl y _) (fun t ht => th4 t (by linarith [ht.1]))
  obtain ⟨K, hK0, hK⟩ := S.exists_bound n
  have hl0 : lvl (n ^ 2) 0 = 4 * M := by rw [lvl, pow_zero, mul_one]
  have hlt : ∀ p, lvl (n ^ 2) p ≤ 4 * M := fun p => by
    rw [← hl0]; exact (lvl_anti hM).antitone (Nat.zero_le p)
  exact ⟨{
    M := n ^ 2
    one_le_M := hM
    map := S.imm θ c
    Z := Srf.holes n
    T := 5 * M + 1
    K := (5 * M + 1) + (K + c * (4 * M) ^ 2 * K + 4 * M)
    C := max (4 * C₁) (4 * C₂)
    one_le_T := by linarith
    T_ge := by rw [← hMdef]; linarith
    nonneg_K := by positivity
    one_le_C := le_trans (by linarith) (le_max_left _ _)
    map_add := fun v y t => S.piece_add hn1 _ v y t
    map_top := fun z hz => by
      have h1 : lev (n ^ 2) z.2 = 0 :=
        lev_eq hM (by have := hlt 1; linarith) (Or.inl rfl)
      rw [Srf.imm, h1, Srf.piece, if_pos rfl, Srf.thk_incl, th3 _ hz, jj, ext3_apply]
    map_close := fun z hz => by
      rw [Srf.imm]
      by_cases hp : lev (n ^ 2) z.2 = 0
      · rw [hp, Srf.piece, if_pos rfl, Srf.thk_incl, jj, ext3_apply,
          show incl z.1 + θ z.2 • cr incl - (incl z.1 + z.2 • cr incl) = (θ z.2 - z.2) • cr incl by
            rw [sub_smul]; abel, norm_smul, Srf.norm_cr_incl, mul_one]
        have h1 := th5 z.2 hz.le
        have h2 : 0 ≤ K + c * (4 * M) ^ 2 * K + 4 * M := by positivity
        rw [Real.norm_eq_abs]
        linarith
      · have h1 := S.close_piece (θ := θ) hn1 hK0 hc.le hK hz hp
        linarith
    Z_count := Set.countable_range _
    Z_mem := by
      rintro _ ⟨i, rfl⟩
      exact ⟨lvl_pos hM _, by have := hlt (i.1 + 1); simp only; linarith⟩
    Z_add := by
      rintro v _ ⟨⟨p, w⟩, rfl⟩
      refine ⟨(p, w + fun l => 2 ^ kk (n ^ 2) p * v l), ?_⟩
      have h1 : iv (w + fun l => 2 ^ kk (n ^ 2) p * v l) =
          iv w + (2 : ℝ) ^ kk (n ^ 2) p • iv v := by
        rw [pow_smul_iv]; funext l; simp [iv]
      simp only [h1, ← add_assoc, smul_add _ (_ + _), smul_smul, sc_mul, one_smul]
    Z_sep := Srf.holes_sep hn1
    near := fun η hη => by
      obtain ⟨r₁, hr₁, k1⟩ := hnear1 η hη
      obtain ⟨r₂, hr₂, k2⟩ := hnear2 η hη
      have hn0 : (0 : ℝ) < 1 / n := by positivity
      set c₀ := min (1 / (n : ℝ)) (min r₁ r₂) with hc₀
      have hc0 : 0 < c₀ := lt_min hn0 (lt_min hr₁ hr₂)
      refine ⟨c₀, hc0, fun z hz hzZ => ?_⟩
      have hloc : EqOn (S.imm θ c) (S.piece θ c (lev (n ^ 2) z.2))
          (ball z (c₀ * lam (n ^ 2) z.2)) := fun w hw =>
        S.imm_local hn th2 hz (fun z' hz' => (mul_le_mul_of_nonneg_right hnρ
          (lam_pos hM (by obtain ⟨i, rfl⟩ := hz'; exact lvl_pos hM _)).le).trans (hzZ z' hz'))
          (min_le_left _ _) hc0 hw
      refine ⟨(S.contDiff_piece hn1 th1 _).contDiffOn.congr hloc, ?_⟩
      by_cases hp : lev (n ^ 2) z.2 = 0
      · refine NearLin.congr ?_ hloc
        rw [hp]
        refine (S.nearLin_top hn1 th3 hC₂ hη (fun w hw => k2 0 ⟨le_rfl, zero_le_one⟩ w hw) hc0
          ((min_le_right _ _).trans (min_le_right _ _)) ?_ hz hp).mono Subset.rfl
            (le_max_right _ _) le_rfl (inv_nonneg.2 (lam_pos hM hz).le)
        refine (min_le_left _ _).trans ?_
        rw [div_le_one (by linarith)]
        linarith
      · refine NearLin.congr ?_ hloc
        exact (S.nearLin_piece hn1 hC₁ hη k1 hc0 ((min_le_right _ _).trans (min_le_left _ _)) hz
          hp).mono Subset.rfl (le_max_left _ _) le_rfl (inv_nonneg.2 (lam_pos hM hz).le) }⟩

end DetCofPos
