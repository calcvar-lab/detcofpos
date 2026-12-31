import DetCofPos.RT.Chart

/-!
# The immersion of the solid torus with holes

`Gam C₀ c₀ r₀ B h γ P`: a map `γ` from the solid torus `{dep > 0}` to the space, equal to the
identity at depth `≥ C₀ h` and at a distance at most `C₀ h` of the identity everywhere. The scale at
the point `x` is `msc B h x = min h (dep x / B)`. Away from the balls of radius `(r₀ / 4) msc p`
around the points `p ∈ P`, the map `γ` is smooth and close to invertible linear maps, of
magnification `h / msc x`, in balls of radius `c₀ msc x`. The magnification tends to infinity at the
boundary: this is why the lift of a map close to the identity is the identity on the boundary.

`exists_gam`: such maps exist for all `h = 1 / n` with `n` large, with constants independent of `n`.
This replaces the lemma of immersion of [RT] in the collar of the boundary.
-/

open Set Function Filter Topology Metric
open scoped ContDiff

namespace DetCofPos

/-- The scale at a point of the solid torus. -/
noncomputable def msc (B h : ℝ) (x : Sp 3) : ℝ := min h (dep x / B)

/-- **The immersion with holes.** See the header of the file. -/
structure Gam (C₀ c₀ r₀ B h : ℝ) (γ : Sp 3 → Sp 3) (P : Set (Sp 3)) : Prop where
  far : ∀ x, C₀ * h ≤ dep x → γ x = x
  close : ∀ x, 0 < dep x → ‖γ x - x‖ ≤ C₀ * h
  count : P.Countable
  mem : ∀ p ∈ P, 0 < dep p ∧ dep p + h ≤ C₀ * h
  sep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → r₀ * (msc B h p + msc B h p') < ‖p - p'‖
  near : ∀ x, 0 < dep x → (∀ p ∈ P, r₀ / 4 * msc B h p ≤ ‖x - p‖) →
    ContDiffOn ℝ ∞ γ (ball x (c₀ * msc B h x)) ∧
      NearLin γ (ball x (c₀ * msc B h x)) C₀ (1 / (8 * C₀)) (h / msc B h x)

/-- The inverse of `jj`. -/
noncomputable def jinv : Sp 3 →L[ℝ] Sp 2 × ℝ :=
  (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]).prod
    (ContinuousLinearMap.proj 2)

theorem jinv_snd (u : Sp 3) : (jinv u).2 = u 2 := rfl

theorem jj_jinv (u : Sp 3) : jj (jinv u) = u := by
  rw [jj_apply]
  funext i; fin_cases i <;> simp [jinv]

theorem jinv_jj (z : Sp 2 × ℝ) : jinv (jj z) = z := by
  rw [jj_apply]
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;> simp [jinv]
  · simp [jinv]

theorem norm_jinv (u : Sp 3) : ‖jinv u‖ = ‖u‖ := by rw [← norm_jj, jj_jinv]

theorem jj_two (z : Sp 2 × ℝ) : jj z 2 = z.2 := by rw [jj_apply]; simp

theorem nearLin_jinv {a : ℝ} (ha : 0 ≤ a) (s : Set (Sp 3)) :
    NearLin (fun u => a • jinv u) s 1 0 a :=
  ⟨a • jinv, fun u => by simp [norm_smul, norm_jinv, abs_of_nonneg ha],
    fun u => by simp [norm_smul, norm_jinv, abs_of_nonneg ha], fun a _ b _ => by simp [smul_sub]⟩

section Build

variable {ρ : ℝ} (𝓕 : Flat ρ)

/-- The coordinates of a point of the solid torus, at the scale `h`. -/
noncomputable def zc (h : ℝ) (x : Sp 3) : Sp 2 × ℝ := h⁻¹ • jinv (tht x)

/-- The immersion of the solid torus. -/
noncomputable def gmap (h : ℝ) (x : Sp 3) : Sp 3 :=
  open Classical in if h * 𝓕.T ≤ dep x then x else psi (h • 𝓕.map (zc h x))

theorem smul_jj_zc {h : ℝ} (hh : 0 < h) (x : Sp 3) : h • jj (zc h x) = tht x := by
  rw [zc, map_smul, jj_jinv, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]

theorem zc_two (h : ℝ) (x : Sp 3) : (zc h x).2 = dep x / h := by
  rw [zc, Prod.smul_snd, jinv_snd, tht_two, smul_eq_mul, inv_mul_eq_div]

theorem psi_zc {h : ℝ} (hh : 0 < h) (x : Sp 3) : psi (h • jj (zc h x)) = x := by
  rw [smul_jj_zc hh, psi_tht]

theorem iv_nsmul (n : ℕ) (v : Fin 2 → ℤ) : iv (fun i => (n : ℤ) * v i) = (n : ℝ) • iv v := by
  funext i; simp [iv]

theorem jj_add (y : Sp 2) (v : Fin 2 → ℤ) (t : ℝ) :
    jj (y + iv v, t) = jj (y, t) + incl (iv v) := by
  simp only [jj, ext3_apply, map_add]; abel

theorem dep_psi_jj {h : ℝ} (hh : 0 < h) {z : Sp 2 × ℝ} (hz : 0 < z.2) (hz1 : h * z.2 < 1) :
    dep (psi (h • jj z)) = h * z.2 := by
  have e : (h • jj z) 2 = h * z.2 := by rw [Pi.smul_apply, jj_two, smul_eq_mul]
  have h0 : 0 < h * z.2 := by positivity
  rw [dep_psi (by rw [e]; linarith) (by rw [e]; exact hz1), e]

/-- In the coordinates, `gmap` is the immersion of the half-space. -/
theorem gam_psi {n : ℕ} (hn : 1 ≤ n) {z : Sp 2 × ℝ} (hz : 0 < z.2) (hz1 : 1 / n * z.2 < 1) :
    gmap 𝓕 (1 / n) (psi ((1 / n : ℝ) • jj z)) = psi ((1 / n : ℝ) • 𝓕.map z) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh : (0 : ℝ) < 1 / n := by positivity
  have hd := dep_psi_jj hh hz hz1
  rw [gmap]
  split_ifs with h
  · rw [hd] at h
    rw [𝓕.map_top z (le_of_mul_le_mul_left h hh)]
  · have e : ((1 / n : ℝ) • jj z) 2 = 1 / n * z.2 := by rw [Pi.smul_apply, jj_two, smul_eq_mul]
    have h0 : 0 < 1 / n * z.2 := by positivity
    obtain ⟨v, hv⟩ := psi_inj (u := (1 / n : ℝ) • jj z) (u' := tht (psi ((1 / n : ℝ) • jj z)))
      (by rw [e]; linarith) (by rw [e]; exact hz1) (by rw [tht_two, hd]; linarith)
      (by rw [tht_two, hd]; exact hz1) (psi_tht _).symm
    have e1 : zc (1 / n) (psi ((1 / n : ℝ) • jj z)) = (z.1 + iv fun i => (n : ℤ) * v i, z.2) := by
      have h2 : jj (zc (1 / n) (psi ((1 / n : ℝ) • jj z)))
          = jj (z.1 + iv fun i => (n : ℤ) * v i, z.2) := by
        rw [jj_add, iv_nsmul, map_smul, zc, map_smul, jj_jinv, hv, smul_add, smul_smul,
          inv_mul_cancel₀ hh.ne', one_smul, one_div, inv_inv]
      rw [← jinv_jj (zc _ _), h2, jinv_jj]
    rw [e1, 𝓕.map_add, smul_add, iv_nsmul, map_smul, smul_smul, one_div_mul_cancel hn'.ne',
      one_smul, psi_add]

theorem msc_eq {h : ℝ} (hh : 0 < h) (x : Sp 3) :
    msc (4 * 𝓕.M) h x = h * lam 𝓕.M (zc h x).2 := by
  rw [msc, lam, zc_two, mul_min_of_nonneg _ _ hh.le, mul_one]
  congr 1
  field_simp

theorem msc_lip {B : ℝ} (hB : 1 ≤ B) (h : ℝ) (x y : Sp 3) :
    |msc B h x - msc B h y| ≤ 30 * ‖x - y‖ := by
  rw [msc, msc]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div,
    abs_of_pos (show 0 < B by linarith)]
  exact (div_le_self (abs_nonneg _) hB).trans (dep_lip x y)

variable {D ηp cp η ca c₁ r₀ : ℝ}

/-- **Estimates near the boundary.** Composition of the inverse of the coordinates, of the immersion
of the half-space, and of the coordinates. -/
theorem gam_near_aux (hD : 1 ≤ D) (hηp : 0 < ηp) (hηp2 : D * ηp ≤ 1 / 2)
    (hnp : ∀ u ∈ slab, NearLin psi (ball u cp) D ηp 1)
    (hlip : ∀ u ∈ slab, ∀ u' ∈ slab, ‖psi u - psi u'‖ ≤ D * ‖u - u'‖) (hη : 0 < η)
    (hna : ∀ z : Sp 2 × ℝ, 0 < z.2 → (∀ z' ∈ 𝓕.Z, ρ * lam 𝓕.M z'.2 ≤ ‖z - z'‖) →
      ContDiffOn ℝ ∞ 𝓕.map (ball z (ca * lam 𝓕.M z.2)) ∧
        NearLin 𝓕.map (ball z (ca * lam 𝓕.M z.2)) 𝓕.C η (lam 𝓕.M z.2)⁻¹)
    (hc1 : 0 < c₁) (h1a : c₁ ≤ ca) (h1p : c₁ ≤ cp) (h11 : c₁ ≤ 1) (h1C : (𝓕.C + η) * c₁ ≤ cp)
    (hr : D * ρ ≤ r₀ / 4) {n : ℕ} (hn : 1 ≤ n) (hsm : 1 / n * (𝓕.T + 2 + 𝓕.K) ≤ 1 / 4)
    {x : Sp 3} (hx : 0 < dep x) (hx1 : dep x < 1 / n * (𝓕.T + 1))
    (hP : ∀ z' ∈ 𝓕.Z, r₀ / 4 * msc (4 * 𝓕.M) (1 / n) (psi ((1 / n : ℝ) • jj z')) ≤
      ‖x - psi ((1 / n : ℝ) • jj z')‖) :
    ContDiffOn ℝ ∞ (gmap 𝓕 (1 / n)) (ball x (c₁ / (4 * D) * msc (4 * 𝓕.M) (1 / n) x)) ∧
      NearLin (gmap 𝓕 (1 / n)) (ball x (c₁ / (4 * D) * msc (4 * 𝓕.M) (1 / n) x)) (D * (𝓕.C * D))
        (ηp * (𝓕.C * D + (η * (D + 2 * D ^ 2 * ηp) + 𝓕.C * (2 * D ^ 2 * ηp)))
          + D * (η * (D + 2 * D ^ 2 * ηp) + 𝓕.C * (2 * D ^ 2 * ηp)))
        (1 / n / msc (4 * 𝓕.M) (1 / n) x) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : (0 : ℝ) < 1 / n := by positivity
  have hh1 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  set h : ℝ := 1 / n with hhdef
  have hK := 𝓕.nonneg_K
  have hT := 𝓕.one_le_T
  have hC := 𝓕.one_le_C
  have hM : (1 : ℝ) ≤ 𝓕.M := by exact_mod_cast 𝓕.one_le_M
  set z := zc h x with hzdef
  have hz2 : z.2 = dep x / h := zc_two h x
  have hz0 : 0 < z.2 := by rw [hz2]; positivity
  have hhz : h * z.2 = dep x := by rw [hz2]; field_simp
  have hzT : z.2 < 𝓕.T + 1 := by rw [hz2, div_lt_iff₀ hh]; linarith
  have hexp : h * 𝓕.T + 2 * h + h * 𝓕.K ≤ 1 / 4 := by linarith [hsm]
  have hhK : 0 ≤ h * 𝓕.K := by positivity
  have hhT : 0 ≤ h * 𝓕.T := by positivity
  set l := lam 𝓕.M z.2 with hl
  have hl0 : 0 < l := lam_pos 𝓕.one_le_M hz0
  have hl1 : l ≤ 1 := min_le_left _ _
  have hlz : l < z.2 := by
    refine (min_le_right _ _).trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hm : msc (4 * 𝓕.M) h x = h * l := msc_eq 𝓕 hh x
  have hu : h • jj z = tht x := smul_jj_zc hh x
  set u₀ := tht x with hu0
  have hpu : psi u₀ = x := psi_tht x
  have hslab : ∀ w : Sp 2 × ℝ, 0 < w.2 → w.2 < 𝓕.T + 2 → h • jj w ∈ slab := by
    intro w hw hw'
    change |(h • jj w) 2| ≤ 1 / 2
    rw [Pi.smul_apply, jj_two, smul_eq_mul, abs_of_nonneg (by positivity)]
    have : h * w.2 ≤ h * (𝓕.T + 2) := mul_le_mul_of_nonneg_left hw'.le hh.le
    linarith
  have hus : u₀ ∈ slab := by rw [← hu]; exact hslab z hz0 (by linarith)
  have hvs : h • 𝓕.map z ∈ slab := by
    change |(h • 𝓕.map z) 2| ≤ 1 / 2
    have k1 : (h • 𝓕.map z) 2 = h * (𝓕.map z - jj z) 2 + h * z.2 := by
      rw [Pi.smul_apply, Pi.sub_apply, jj_two, smul_eq_mul]; ring
    have k2 : |(𝓕.map z - jj z) 2| ≤ 𝓕.K := (norm_le_pi_norm _ 2).trans (𝓕.map_close z hz0)
    rw [k1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hh, abs_of_nonneg (show 0 ≤ h * z.2 by positivity)]
    have k3 : h * |(𝓕.map z - jj z) 2| ≤ h * 𝓕.K := mul_le_mul_of_nonneg_left k2 hh.le
    have k4 : h * z.2 ≤ h * (𝓕.T + 1) := mul_le_mul_of_nonneg_left hzT.le hh.le
    linarith
  -- the point is away from the holes of the half-space
  have hZ : ∀ z' ∈ 𝓕.Z, ρ * lam 𝓕.M z'.2 ≤ ‖z - z'‖ := by
    intro z' hz'
    obtain ⟨m0, m1⟩ := 𝓕.Z_mem z' hz'
    have k1 := hP z' hz'
    have k2 : h * z'.2 < 1 := by
      have : h * z'.2 ≤ h * 𝓕.T := mul_le_mul_of_nonneg_left m1.le hh.le
      linarith
    have k3 : msc (4 * 𝓕.M) h (psi (h • jj z')) = h * lam 𝓕.M z'.2 := by
      rw [msc_eq 𝓕 hh, zc_two, dep_psi_jj hh m0 k2, mul_div_cancel_left₀ _ hh.ne']
    have k4 : ‖x - psi (h • jj z')‖ ≤ D * (h * ‖z - z'‖) := by
      have k5 := hlip _ hus _ (hslab z' m0 (by linarith))
      rwa [hpu, ← hu, ← smul_sub, ← map_sub, norm_smul_of_nonneg hh.le, norm_jj] at k5
    rw [k3] at k1
    have k6 := k1.trans k4
    have hl' : 0 < lam 𝓕.M z'.2 := lam_pos 𝓕.one_le_M m0
    have k7 : D * ρ * (h * lam 𝓕.M z'.2) ≤ D * (h * ‖z - z'‖) :=
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans k6
    have k8 : D * h * (ρ * lam 𝓕.M z'.2) ≤ D * h * ‖z - z'‖ := by linarith
    exact le_of_mul_le_mul_left k8 (by positivity)
  obtain ⟨cd, nl⟩ := hna z hz0 hZ
  -- the inverse of the coordinates
  set s := c₁ * (h * l) with hs
  have hs0 : 0 < s := by positivity
  have hhl : h * l ≤ 1 := mul_le_one₀ hh1 hl0.le hl1
  have hsp : s ≤ cp := (mul_le_of_le_one_right hc1.le hhl).trans h1p
  have n1 : NearLin psi (ball u₀ s) D ηp 1 :=
    (hnp u₀ hus).mono (ball_subset_ball hsp) le_rfl le_rfl zero_le_one
  have hsub := n1.surj rfl (by linarith) hηp2 hηp.le one_pos hs0
  have ht : ball x (c₁ / (4 * D) * msc (4 * 𝓕.M) h x) = ball (psi u₀) (1 * s / (4 * D)) := by
    rw [hpu, hm]; congr 1; rw [hs]; ring
  rw [ht]
  set t := ball (psi u₀) (1 * s / (4 * D)) with htdef
  set i := invFunOn psi (ball u₀ s) with hidef
  have hi : MapsTo i t (ball u₀ s) := fun a ha => invFunOn_mem (hsub ha)
  have hfi : ∀ a ∈ t, psi (i a) = a := fun a ha => invFunOn_eq (hsub ha)
  have n2 := n1.inv rfl hi hfi (by linarith) hηp2 hηp.le one_pos
  have cdi : ContDiffOn ℝ ∞ i t := n1.contDiffOn_inv rfl isOpen_ball isOpen_ball (by simp)
    contDiff_psi.contDiffOn hi hfi (by linarith) hηp2 hηp.le one_pos
  have n3 := n2.comp (nearLin_jinv (inv_nonneg.2 hh.le) univ) (mapsTo_univ _ _) (by linarith)
    zero_le_one le_rfl (by norm_num) (inv_nonneg.2 hh.le)
  set g := (fun u : Sp 3 => h⁻¹ • jinv u) ∘ i with hg
  have hgz : ∀ a ∈ t, ‖g a - z‖ < c₁ * l := by
    intro a ha
    have k1 := hi ha
    rw [mem_ball, dist_eq_norm] at k1
    have k2 : g a - z = h⁻¹ • jinv (i a - u₀) := by
      rw [map_sub, smul_sub, hzdef, zc]; rfl
    rw [k2, norm_smul_of_nonneg (inv_nonneg.2 hh.le), norm_jinv, inv_mul_lt_iff₀ hh]
    calc _ < s := k1
      _ = _ := by rw [hs]; ring
  have hg2 : ∀ a ∈ t, 0 < (g a).2 ∧ (g a).2 < 𝓕.T + 2 := by
    intro a ha
    have k1 : |(g a).2 - z.2| < l := (norm_snd_le (g a - z)).trans_lt
      ((hgz a ha).trans_le (mul_le_of_le_one_left hl0.le h11))
    obtain ⟨k2, k3⟩ := abs_lt.1 k1
    constructor <;> linarith
  have hmaps : MapsTo g t (ball z (ca * l)) := fun a ha => by
    rw [mem_ball, dist_eq_norm]
    exact (hgz a ha).trans_le (mul_le_mul_of_nonneg_right h1a hl0.le)
  have hκ0 : 0 ≤ 0 * (D + 2 * D ^ 2 * ηp) + 1 * (2 * D ^ 2 * ηp) := by positivity
  have n4 := n3.comp nl hmaps (by linarith) (by linarith) hη.le (by positivity) (by positivity)
  have n5 := n4.comp (NearLin.smul hh.le univ) (mapsTo_univ _ _) (by positivity) zero_le_one le_rfl
    (by positivity) hh.le
  have hmaps2 : MapsTo ((fun y : Tgt 3 => h • y) ∘ 𝓕.map ∘ g) t (ball (h • 𝓕.map z) cp) := by
    intro a ha
    rw [mem_ball, dist_eq_norm, comp_apply, comp_apply, ← smul_sub, norm_smul_of_nonneg hh.le]
    have hz' : z ∈ ball z (ca * l) := mem_ball_self (by
      have := hc1.trans_le h1a
      positivity)
    have k1 := nl.upper (hmaps ha) hz'
    have k2 : (𝓕.C + η) * l⁻¹ * ‖g a - z‖ < (𝓕.C + η) * c₁ := by
      calc _ < (𝓕.C + η) * l⁻¹ * (c₁ * l) :=
            mul_lt_mul_of_pos_left (hgz a ha) (by positivity)
        _ = (𝓕.C + η) * c₁ * (l⁻¹ * l) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hl0.ne', mul_one]
    have k3 : ‖𝓕.map (g a) - 𝓕.map z‖ < cp := (k1.trans_lt k2).trans_le h1C
    calc h * ‖𝓕.map (g a) - 𝓕.map z‖ ≤ 1 * ‖𝓕.map (g a) - 𝓕.map z‖ :=
          mul_le_mul_of_nonneg_right hh1 (norm_nonneg _)
      _ < cp := by rw [one_mul]; exact k3
  have n6 := n5.comp (hnp _ hvs) hmaps2 (by positivity) (by linarith) hηp.le (by positivity)
    zero_le_one
  have hcongr : EqOn (gmap 𝓕 h) (psi ∘ (fun y : Tgt 3 => h • y) ∘ 𝓕.map ∘ g) t := by
    intro a ha
    have k1 : h • jj (g a) = i a := by
      rw [hg, comp_apply, map_smul, jj_jinv, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    obtain ⟨k2, k3⟩ := hg2 a ha
    have k4 : 1 / (n : ℝ) * (g a).2 < 1 := by
      have : h * (g a).2 ≤ h * (𝓕.T + 2) := mul_le_mul_of_nonneg_left k3.le hh.le
      rw [← hhdef]
      linarith
    have k5 := gam_psi 𝓕 hn k2 k4
    rw [← hhdef, k1, hfi a ha] at k5
    exact k5
  refine ⟨?_, ?_⟩
  · refine ContDiffOn.congr ?_ hcongr
    refine contDiff_psi.comp_contDiffOn ((contDiff_const_smul h).comp_contDiffOn
      (cd.comp ?_ hmaps))
    exact ((contDiff_const_smul h⁻¹).comp jinv.contDiff).comp_contDiffOn cdi
  · refine NearLin.congr ?_ hcongr
    convert n6 using 1
    · ring
    · ring
    · rw [hm, ← hl]
      field_simp

/-- The centers of the holes in the solid torus are far from each other. -/
theorem gam_sep_aux (hD : 1 ≤ D) (hηp : 0 < ηp) (hηp2 : D * ηp ≤ 1 / 2)
    (hnp : ∀ u ∈ slab, NearLin psi (ball u cp) D ηp 1) (hr0 : 0 < r₀) (hr : r₀ * D ≤ 1 / 60)
    {n : ℕ} (hn : 1 ≤ n) (hncp : (1 : ℝ) / n ≤ cp) (hsm : 1 / n * 𝓕.T ≤ 1 / 4)
    {z z' : Sp 2 × ℝ} (hz : z ∈ 𝓕.Z) (hz' : z' ∈ 𝓕.Z)
    (hle : msc (4 * 𝓕.M) (1 / n) (psi ((1 / n : ℝ) • jj z')) ≤
      msc (4 * 𝓕.M) (1 / n) (psi ((1 / n : ℝ) • jj z)))
    (hne : psi ((1 / n : ℝ) • jj z) ≠ psi ((1 / n : ℝ) • jj z')) :
    r₀ * (msc (4 * 𝓕.M) (1 / n) (psi ((1 / n : ℝ) • jj z)) +
      msc (4 * 𝓕.M) (1 / n) (psi ((1 / n : ℝ) • jj z'))) <
        ‖psi ((1 / n : ℝ) • jj z) - psi ((1 / n : ℝ) • jj z')‖ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : (0 : ℝ) < 1 / n := by positivity
  have hh1 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  set h : ℝ := 1 / n with hhdef
  obtain ⟨m0, m1⟩ := 𝓕.Z_mem z hz
  obtain ⟨m0', m1'⟩ := 𝓕.Z_mem z' hz'
  have k1 : h * z.2 < 1 / 4 := (mul_lt_mul_of_pos_left m1 hh).trans_le hsm
  have k1' : h * z'.2 < 1 / 4 := (mul_lt_mul_of_pos_left m1' hh).trans_le hsm
  have k0 : 0 < h * z.2 := by positivity
  have k0' : 0 < h * z'.2 := by positivity
  by_contra hcon
  push Not at hcon
  have hl0 : 0 < lam 𝓕.M z.2 := lam_pos 𝓕.one_le_M m0
  have hl1 : lam 𝓕.M z.2 ≤ 1 := min_le_left _ _
  have hm : msc (4 * 𝓕.M) h (psi (h • jj z)) = h * lam 𝓕.M z.2 := by
    rw [msc_eq 𝓕 hh, zc_two, dep_psi_jj hh m0 (by linarith), mul_div_cancel_left₀ _ hh.ne']
  rw [hm] at hle hcon
  set l := lam 𝓕.M z.2 with hl
  have hhl : 0 < h * l := by positivity
  have hhl1 : h * l ≤ h := mul_le_of_le_one_right hh.le hl1
  have e2 : (h • jj z) 2 = h * z.2 := by rw [Pi.smul_apply, jj_two, smul_eq_mul]
  have e2' : (h • jj z') 2 = h * z'.2 := by rw [Pi.smul_apply, jj_two, smul_eq_mul]
  have hus : h • jj z ∈ slab := by
    change |(h • jj z) 2| ≤ 1 / 2
    rw [e2, abs_of_pos k0]; linarith
  have n1 : NearLin psi (ball (h • jj z) (h * l / 4)) D ηp 1 :=
    (hnp _ hus).mono (ball_subset_ball (by linarith)) le_rfl le_rfl zero_le_one
  have hsub := n1.surj rfl (by linarith) hηp2 hηp.le one_pos (by positivity)
  have hmem : psi (h • jj z') ∈ ball (psi (h • jj z)) (1 * (h * l / 4) / (4 * D)) := by
    rw [mem_ball, dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity)]
    have k2 : ‖psi (h • jj z) - psi (h • jj z')‖ ≤ r₀ * (2 * (h * l)) :=
      hcon.trans (mul_le_mul_of_nonneg_left (by linarith) hr0.le)
    calc _ ≤ r₀ * (2 * (h * l)) * (4 * D) := mul_le_mul_of_nonneg_right k2 (by positivity)
      _ = r₀ * D * (8 * (h * l)) := by ring
      _ ≤ 1 / 60 * (8 * (h * l)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ < _ := by linarith
  obtain ⟨u, hu, hup⟩ := hsub hmem
  rw [mem_ball, dist_eq_norm] at hu
  have k3 : |u 2 - (h • jj z) 2| < h * l / 4 := (norm_le_pi_norm (u - h • jj z) 2).trans_lt hu
  rw [e2] at k3
  obtain ⟨k4, k5⟩ := abs_lt.1 k3
  obtain ⟨v, hv⟩ := psi_inj (u := h • jj z') (u' := u) (by rw [e2']; linarith)
    (by rw [e2']; linarith) (by linarith) (by linarith) hup.symm
  have hz'' := 𝓕.Z_add (fun i => (n : ℤ) * v i) z' hz'
  have k6 : h • jj (z'.1 + iv fun i => (n : ℤ) * v i, z'.2) = u := by
    rw [jj_add, iv_nsmul, map_smul, smul_add, smul_smul, hhdef,
      one_div_mul_cancel (by positivity), one_smul, ← hhdef]
    exact hv.symm
  have k7 : ‖(z'.1 + iv fun i => (n : ℤ) * v i, z'.2) - z‖ < l := by
    rw [← k6, ← smul_sub, ← map_sub, norm_smul_of_nonneg hh.le, norm_jj] at hu
    have k8 : h * ‖(z'.1 + iv fun i => (n : ℤ) * v i, z'.2) - z‖ < h * l := by linarith
    exact lt_of_mul_lt_mul_left k8 hh.le
  have k9 : z = (z'.1 + iv fun i => (n : ℤ) * v i, z'.2) := by
    by_contra hne'
    have := 𝓕.Z_sep z hz _ hz'' hne'
    rw [norm_sub_rev] at this
    linarith
  exact hne (by rw [← hup, ← k6, ← k9])

end Build

/-- The choice of the errors in the composition of `gam_near_aux`. -/
theorem kappa_bound {C D C₀ : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hC₀ : 1 ≤ C₀) :
    1 / C₀ / (64 * C * D ^ 3) * (C * D + (1 / C₀ / (32 * D ^ 2) *
      (D + 2 * D ^ 2 * (1 / C₀ / (64 * C * D ^ 3))) + C * (2 * D ^ 2 *
        (1 / C₀ / (64 * C * D ^ 3))))) + D * (1 / C₀ / (32 * D ^ 2) *
      (D + 2 * D ^ 2 * (1 / C₀ / (64 * C * D ^ 3))) + C * (2 * D ^ 2 *
        (1 / C₀ / (64 * C * D ^ 3)))) ≤ 1 / (8 * C₀) := by
  have hD0 : 0 < D := by linarith
  have k0 : 1 / (8 * C₀) = 1 / C₀ / 8 := by field_simp
  rw [k0]
  set a := 1 / C₀ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; exact hC₀
  set ηp := a / (64 * C * D ^ 3) with hηp
  set η := a / (32 * D ^ 2) with hη
  have hηp0 : 0 < ηp := by positivity
  have hη0 : 0 < η := by positivity
  set E := 2 * D ^ 2 * ηp with hE
  have hE0 : 0 < E := by positivity
  have k1 : D * (C * E) = a / 32 := by rw [hE, hηp]; field_simp; norm_num
  have k2 : E ≤ D := by
    have : E ≤ D * (C * E) := by
      have : 1 ≤ D * C := one_le_mul_of_one_le_of_one_le hD hC
      nlinarith
    linarith
  have k3 : D * (η * (D + E)) ≤ a / 16 := by
    calc D * (η * (D + E)) ≤ D * (η * (D + D)) := by gcongr
      _ = a / 16 := by rw [hη]; field_simp; norm_num
  set κ := η * (D + E) + C * E with hκdef
  have hκ0 : 0 < κ := by positivity
  have k4 : D * κ ≤ 3 * a / 32 := by rw [hκdef, mul_add]; linarith
  have k5 : ηp * (C * D) ≤ a / 64 := by
    have : ηp * (C * D) = a / (64 * D ^ 2) := by rw [hηp]; field_simp
    rw [this]
    apply div_le_div_of_nonneg_left ha0.le (by norm_num)
    nlinarith [one_le_pow₀ (n := 2) hD]
  have k6 : ηp ≤ 1 / 64 := by
    have : ηp ≤ ηp * (C * D) :=
      le_mul_of_one_le_right hηp0.le (one_le_mul_of_one_le_of_one_le hC hD)
    linarith
  have k7 : ηp * κ ≤ a / 64 := by
    have k8 : κ ≤ D * κ := le_mul_of_one_le_left hκ0.le hD
    calc ηp * κ ≤ 1 / 64 * (3 * a / 32) :=
          mul_le_mul k6 (k8.trans k4) hκ0.le (by norm_num)
      _ ≤ _ := by linarith
  rw [mul_add]
  linarith

section Build2

variable {ρ : ℝ} (𝓕 : Flat ρ)

/-- The immersion is close to the identity. -/
theorem gam_close {D h : ℝ} (hD : 1 ≤ D)
    (hlip : ∀ u ∈ slab, ∀ u' ∈ slab, ‖psi u - psi u'‖ ≤ D * ‖u - u'‖) (hh : 0 < h)
    (hexp : h * 𝓕.T + h * 𝓕.K ≤ 1 / 4) {x : Sp 3} (hx : 0 < dep x) :
    ‖gmap 𝓕 h x - x‖ ≤ D * 𝓕.K * h := by
  have hK := 𝓕.nonneg_K
  have hhK : 0 ≤ h * 𝓕.K := by positivity
  by_cases hT' : h * 𝓕.T ≤ dep x
  · rw [gmap, if_pos hT', sub_self, norm_zero]; positivity
  · push Not at hT'
    rw [gmap, if_neg (not_le.2 hT')]
    set z := zc h x with hz
    have hz2 : z.2 = dep x / h := zc_two h x
    have hz0 : 0 < z.2 := by rw [hz2]; positivity
    have hhz : h * z.2 = dep x := by rw [hz2]; field_simp
    have k2 := 𝓕.map_close z hz0
    have a1 : h • jj z ∈ slab := by
      change |(h • jj z) 2| ≤ 1 / 2
      rw [Pi.smul_apply, jj_two, smul_eq_mul, hhz, abs_of_pos hx]; linarith
    have a2 : h • 𝓕.map z ∈ slab := by
      change |(h • 𝓕.map z) 2| ≤ 1 / 2
      have k1 : (h • 𝓕.map z) 2 = h * (𝓕.map z - jj z) 2 + dep x := by
        rw [Pi.smul_apply, Pi.sub_apply, jj_two, smul_eq_mul, ← hhz]; ring
      rw [k1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hh, abs_of_pos hx]
      have k3 : h * |(𝓕.map z - jj z) 2| ≤ h * 𝓕.K :=
        mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ 2).trans k2) hh.le
      linarith
    have k4 := hlip _ a2 _ a1
    rw [psi_zc hh x, ← smul_sub, norm_smul_of_nonneg hh.le] at k4
    calc _ ≤ D * (h * ‖𝓕.map z - jj z‖) := k4
      _ ≤ D * (h * 𝓕.K) := by gcongr
      _ = D * 𝓕.K * h := by ring

/-- Far from the boundary, the immersion is the identity in small balls. -/
theorem gam_far_near {C₀ c₀ h : ℝ} (hC₀ : 1 ≤ C₀) (hc₀ : c₀ ≤ 1 / 40) (hh : 0 < h) {x : Sp 3}
    (hfar : h * (𝓕.T + 1) ≤ dep x) :
    ContDiffOn ℝ ∞ (gmap 𝓕 h) (ball x (c₀ * msc (4 * 𝓕.M) h x)) ∧
      NearLin (gmap 𝓕 h) (ball x (c₀ * msc (4 * 𝓕.M) h x)) C₀ (1 / (8 * C₀))
        (h / msc (4 * 𝓕.M) h x) := by
  have hM : (1 : ℝ) ≤ 𝓕.M := by exact_mod_cast 𝓕.one_le_M
  have hm : msc (4 * 𝓕.M) h x = h := by
    rw [msc]
    refine min_eq_left ?_
    rw [le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left 𝓕.T_ge hh.le
    linarith
  have hid : EqOn (gmap 𝓕 h) (fun y => (1 : ℝ) • y) (ball x (c₀ * msc (4 * 𝓕.M) h x)) := by
    intro y hy
    rw [hm, mem_ball, dist_eq_norm] at hy
    have k1 := abs_le.1 (dep_lip y x)
    have k2 : 30 * ‖y - x‖ ≤ h := by
      have : c₀ * h ≤ 1 / 40 * h := mul_le_mul_of_nonneg_right hc₀ hh.le
      linarith
    rw [gmap, if_pos (by linarith [k1.1])]
    exact (one_smul ℝ y).symm
  refine ⟨(contDiff_const_smul (1 : ℝ)).contDiffOn.congr hid, ?_⟩
  refine NearLin.congr ?_ hid
  rw [hm, div_self hh.ne']
  exact (NearLin.smul zero_le_one _).mono Subset.rfl hC₀ (by positivity) zero_le_one

end Build2

/-- **The immersions of the solid torus with holes** exist, with uniform constants. -/
theorem exists_gam : ∃ (C₀ c₀ r₀ B : ℝ) (n₀ : ℕ), 1 ≤ C₀ ∧ 0 < c₀ ∧ c₀ ≤ 1 / 40 ∧ 0 < r₀ ∧
    r₀ ≤ 1 / 60 ∧ 4 ≤ B ∧ 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → C₀ * (1 / n) ≤ 1 / 2 ∧
      ∃ γ P, Gam C₀ c₀ r₀ B (1 / n) γ P := by
  obtain ⟨D, hD, hpsi, hlip⟩ := nearLin_psi
  have hD0 : 0 < D := by linarith
  set r₀ := 1 / (60 * D) with hr₀
  have hr0 : 0 < r₀ := by positivity
  have hrD : r₀ * D = 1 / 60 := by rw [hr₀]; field_simp
  obtain ⟨𝓕⟩ := exists_flat (show 0 < r₀ / (4 * D) by positivity)
  have hK := 𝓕.nonneg_K
  have hT := 𝓕.one_le_T
  have hC := 𝓕.one_le_C
  have hM : (1 : ℝ) ≤ 𝓕.M := by exact_mod_cast 𝓕.one_le_M
  set C₀ := max (𝓕.T + 2) (max (D * 𝓕.K) (D * (𝓕.C * D))) with hC₀
  have c1 : 𝓕.T + 2 ≤ C₀ := le_max_left _ _
  have c2 : D * 𝓕.K ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have c3 : D * (𝓕.C * D) ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hC₀1 : 1 ≤ C₀ := by linarith
  set a := 1 / C₀ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; exact hC₀1
  set ηp := a / (64 * 𝓕.C * D ^ 3) with hηp
  set η := a / (32 * D ^ 2) with hη
  have hηp0 : 0 < ηp := by positivity
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    nlinarith [pow_le_pow_left₀ zero_le_one hD 2]
  have hηp2 : D * ηp ≤ 1 / 2 := by
    have : D * ηp = a / (64 * 𝓕.C * D ^ 2) := by rw [hηp]; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have k1 : (1 : ℝ) ≤ 𝓕.C * D ^ 2 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hD)
    nlinarith
  have hκ := kappa_bound hC hD hC₀1
  obtain ⟨cp, hcp, hnp⟩ := hpsi ηp hηp0
  obtain ⟨ca, hca, hna⟩ := 𝓕.near η hη0
  set c₁ := min (min ca cp) (min (1 / 10) (cp / (𝓕.C + 1))) with hc₁
  have hc0 : 0 < c₁ := lt_min (lt_min hca hcp) (lt_min (by norm_num) (by positivity))
  have h1a : c₁ ≤ ca := (min_le_left _ _).trans (min_le_left _ _)
  have h1p : c₁ ≤ cp := (min_le_left _ _).trans (min_le_right _ _)
  have h1t : c₁ ≤ 1 / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have h1C : (𝓕.C + η) * c₁ ≤ cp := by
    have k1 : c₁ ≤ cp / (𝓕.C + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at k1
    nlinarith
  have hc40 : c₁ / (4 * D) ≤ 1 / 40 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max (4 * (𝓕.T + 2 + 𝓕.K)) (max (1 / cp) (2 * C₀)))
  have hr60 : r₀ ≤ 1 / 60 := by
    rw [hr₀]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨C₀, c₁ / (4 * D), r₀, 4 * 𝓕.M, max 1 n₀, hC₀1, by positivity, hc40, hr0, hr60,
    by linarith, le_max_left _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnn : max (4 * (𝓕.T + 2 + 𝓕.K)) (max (1 / cp) (2 * C₀)) ≤ (n : ℝ) :=
    hn₀.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hh : (0 : ℝ) < 1 / n := by positivity
  have s1 : 1 / (n : ℝ) * (𝓕.T + 2 + 𝓕.K) ≤ 1 / 4 := by
    have := (le_max_left _ _).trans hnn
    rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]; linarith
  have s2 : 1 / (n : ℝ) ≤ cp := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans hnn
    rw [one_div_le (by linarith) hcp]; exact this
  have s3 : C₀ * (1 / n) ≤ 1 / 2 := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hnn
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  refine ⟨s3, gmap 𝓕 (1 / n), (fun z => psi ((1 / n : ℝ) • jj z)) '' 𝓕.Z, ?_⟩
  set h : ℝ := 1 / n with hhdef
  have hhK : 0 ≤ h * 𝓕.K := by positivity
  have hhT : 0 ≤ h * 𝓕.T := by positivity
  have hexp : h * 𝓕.T + 2 * h + h * 𝓕.K ≤ 1 / 4 := by linarith [s1]
  refine ⟨fun x hx => ?_, fun x hx => ?_, 𝓕.Z_count.image _, ?_, ?_, fun x hx hxP => ?_⟩
  · -- far from the boundary
    rw [gmap, if_pos]
    have : h * (𝓕.T + 2) ≤ C₀ * h := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right c1 hh.le
    linarith
  · -- distance to the identity
    exact (gam_close 𝓕 hD hlip hh (by linarith) hx).trans (mul_le_mul_of_nonneg_right c2 hh.le)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨m0, m1⟩ := 𝓕.Z_mem z hz
    have k1 : h * z.2 < h * 𝓕.T := mul_lt_mul_of_pos_left m1 hh
    have k2 : h * (𝓕.T + 2) ≤ C₀ * h := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right c1 hh.le
    simp only
    rw [dep_psi_jj hh m0 (by linarith)]
    exact ⟨by positivity, by linarith⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hne
    have sT : 1 / (n : ℝ) * 𝓕.T ≤ 1 / 4 := by rw [← hhdef]; linarith
    rcases le_total (msc (4 * 𝓕.M) h (psi (h • jj z'))) (msc (4 * 𝓕.M) h (psi (h • jj z)))
      with hle | hle
    · exact gam_sep_aux 𝓕 hD hηp0 hηp2 hnp hr0 hrD.le hn1 s2 sT hz hz' hle hne
    · have k1 := gam_sep_aux 𝓕 hD hηp0 hηp2 hnp hr0 hrD.le hn1 s2 sT hz' hz hle hne.symm
      rw [norm_sub_rev, add_comm] at k1
      exact k1
  · -- estimates away from the holes
    by_cases hfar : h * (𝓕.T + 1) ≤ dep x
    · exact gam_far_near 𝓕 hC₀1 hc40 hh hfar
    · push Not at hfar
      have k1 := gam_near_aux 𝓕 hD hηp0 hηp2 hnp hlip hη0 hna hc0 h1a h1p (by linarith) h1C
        (r₀ := r₀) (le_of_eq (by field_simp)) hn1 s1 hx hfar
        (fun z' hz' => hxP _ ⟨z', hz', rfl⟩)
      refine ⟨k1.1, k1.2.mono Subset.rfl c3 hκ ?_⟩
      have hB : (0 : ℝ) < 4 * 𝓕.M := by linarith
      exact div_nonneg hh.le (le_min hh.le (by positivity))

end DetCofPos
