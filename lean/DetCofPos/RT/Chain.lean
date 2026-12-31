import DetCofPos.RT.Discs
import DetCofPos.RT.HPrinciple

/-!
# From one immersed surface to another, by changes in small discs

`Adm L S`: `S : ℝ² → ℝ³` is a smooth immersion with `S (y + v) = S (y) + L v` for `v ∈ ℤ²`.

`chain`: let `P₀` and `P₁` be two such surfaces, whose derivatives are joined by a smooth periodic
homotopy of injective maps. Then `P₀` can be changed into `P₁` by finitely many steps, each of which
changes the surface only in the squares of half-side `1 / n` centered at the points of `c + ℤ²`,
for some `c`. All the intermediate surfaces satisfy `Adm L`.
-/

open Set Function Filter Topology Metric
open scoped ContDiff

namespace DetCofPos

/-! ## Periodic extension -/

theorem rep_add_rd (c y : Sp 2) : rep c y + iv (rd c y) = y := by rw [rep, sub_add_cancel]

theorem per_rep {E : Type*} {φ : Sp 2 → E} (h : ∀ v y, φ (y + iv v) = φ y) (c y : Sp 2) :
    φ (rep c y) = φ y := by rw [← h (rd c y) (rep c y), rep_add_rd]

theorem rep_mem_disc {c : Sp 2} {a : ℝ} {y : Sp 2} : rep c y ∈ disc c a ↔ y ∈ disc c a := by
  rw [← disc_add (rd c y), rep_add_rd]

theorem cos_lt {r s : ℝ} (hr : 0 ≤ r) (h : r < s) (hs : s ≤ 1 / 2) :
    Real.cos (2 * Real.pi * s) < Real.cos (2 * Real.pi * r) := by
  have hp := Real.pi_pos
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith)
    (mul_lt_mul_of_pos_left h (by positivity))

/-- Near a point of the disc, the representative is obtained by a fixed translation. -/
theorem eventually_rep {c y : Sp 2} {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1 / 2)
    (hy : y ∈ disc c (Real.cos (2 * Real.pi * r))) :
    ∀ᶠ z in 𝓝 y, rep c z = z - iv (rd c y) := by
  filter_upwards [eventually_rd fun i => (abs_rep_le_of_mem_disc h0 hy i).trans_lt hr] with z hz
  rw [rep, hz]

/-- Away from the closed disc, a function that vanishes off the disc vanishes near the point. -/
theorem eventually_off {c y : Sp 2} {a : ℝ} (hy : y ∉ disc c a) : ∀ᶠ z in 𝓝 y, z ∉ disc c a :=
  (isClosed_disc c a).isOpen_compl.mem_nhds hy

/-- **Periodic extension.** If `g` vanishes off the disc, then `g (x, rep c y)` is smooth. -/
theorem contDiff_perExt {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X × Sp 2 → E} (hg : ContDiff ℝ ∞ g) {c : Sp 2}
    {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1 / 2)
    (hz : ∀ y ∉ disc c (Real.cos (2 * Real.pi * r)), ∀ x, g (x, y) = 0) :
    ContDiff ℝ ∞ fun p : X × Sp 2 => g (p.1, rep c p.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x, y⟩
  have ht : Tendsto (Prod.snd : X × Sp 2 → Sp 2) (𝓝 (x, y)) (𝓝 y) := continuous_snd.tendsto _
  by_cases hy : y ∈ disc c (Real.cos (2 * Real.pi * r))
  · have h1 : ContDiff ℝ ∞ fun p : X × Sp 2 => g (p.1, p.2 - iv (rd c y)) :=
      hg.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually (eventually_rep h0 hr hy)] with p hp
    rw [hp]
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually (eventually_off hy)] with p hp
    exact hz _ (fun h => hp (rep_mem_disc.1 h)) _

/-! ## Admissible surfaces -/

/-- Smooth immersions of the plane, periodic up to the linear map `L`. -/
structure Adm (L : Mat 3 2) (S : Sp 2 → Tgt 3) : Prop where
  smooth : ContDiff ℝ ∞ S
  inj : ∀ y, Injective (fderiv ℝ S y)
  per : ∀ v y, S (y + iv v) = S y + L (iv v)

theorem Adm.fderiv_add {L : Mat 3 2} {S : Sp 2 → Tgt 3} (h : Adm L S) (v : Fin 2 → ℤ) (y : Sp 2) :
    fderiv ℝ S (y + iv v) = fderiv ℝ S y := by
  rw [← fderiv_comp_add_right (iv v)]
  have h1 : (fun x => S (x + iv v)) = fun x => S x + L (iv v) := funext fun x => h.per v x
  rw [h1, fderiv_add_const]

/-- The open disc. -/
def odisc (c : Sp 2) (a : ℝ) : Set (Sp 2) := {y | ∀ i, a < Real.cos (2 * Real.pi * (y i - c i))}

theorem isOpen_odisc (c : Sp 2) (a : ℝ) : IsOpen (odisc c a) := by
  have h : odisc c a = ⋂ i, {y : Sp 2 | a < Real.cos (2 * Real.pi * (y i - c i))} := by
    ext y; simp [odisc]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)

theorem mem_closedBall_of_disc {c y : Sp 2} {r : ℝ} (h0 : 0 ≤ r)
    (hy : y ∈ disc c (Real.cos (2 * Real.pi * r))) : rep c y ∈ closedBall c r := by
  rw [mem_closedBall, dist_pi_le_iff h0]
  exact fun i => by rw [Real.dist_eq]; exact abs_rep_le_of_mem_disc h0 hy i

/-- **One step.** The surface `S` is made equal to `P` near a small disc, without losing the set `A`
where they already agree. -/
theorem chain_step {L : Mat 3 2} {P S : Sp 2 → Tgt 3} (hP : Adm L P) (hS : Adm L S)
    {G : ℝ → Sp 2 → Mat 3 2} (hG : FHtpy (fderiv ℝ S) (fderiv ℝ P) G) {A : Set (Sp 2)}
    (hA : IsClosed A) (hAp : ∀ v y, y + iv v ∈ A ↔ y ∈ A)
    (hAG : ∀ y ∈ A, ∀ᶠ z in 𝓝 y, S z = P z ∧ ∀ t, G t z = fderiv ℝ P z) (c : Sp 2) {r : ℝ}
    (hr0 : 0 < r) (hr : r < 1 / 3) :
    ∃ (S' : Sp 2 → Tgt 3) (G' : ℝ → Sp 2 → Mat 3 2), Adm L S' ∧
      FHtpy (fderiv ℝ S') (fderiv ℝ P) G' ∧
      (∀ y ∉ disc c (Real.cos (2 * Real.pi * r)), S' y = S y) ∧
      ∀ y ∈ A ∪ disc c (Real.cos (2 * Real.pi * (r / 2))), ∀ᶠ z in 𝓝 y,
        S' z = P z ∧ ∀ t, G' t z = fderiv ℝ P z := by
  set a := Real.cos (2 * Real.pi * (7 * r / 8)) with ha
  set b := Real.cos (2 * Real.pi * (3 * r / 4)) with hb
  set b' := Real.cos (2 * Real.pi * (r / 2)) with hb'
  set a₁ := Real.cos (2 * Real.pi * r) with ha₁
  have hab : a < b := cos_lt (by linarith) (by linarith) (by linarith)
  have hbb : b < b' := cos_lt (by linarith) (by linarith) (by linarith)
  have haa : a₁ < a := cos_lt (by linarith) (by linarith) (by linarith)
  set κ := bump c a b with hκ
  have hκs : ContDiff ℝ ∞ κ := contDiff_bump c a b
  set f : Sp 2 → Tgt 3 := fun y => S y + κ y • (P y - S y) with hf
  set φ : Sp 2 → Mat 3 2 := fun y => G (κ y) y with hφ
  have hfs : ContDiff ℝ ∞ f := hS.smooth.add (hκs.smul (hP.smooth.sub hS.smooth))
  have hφs : ContDiff ℝ ∞ φ := hG.smooth.comp (hκs.prodMk contDiff_id)
  have hφp : ∀ v y, φ (y + iv v) = φ y := fun v y => by
    simp only [hφ, hκ, bump_add]; exact hG.per _ _ _
  have hf0 : ∀ y ∉ disc c a, f y = S y := fun y hy => by
    simp [hf, hκ, bump_eq_zero hab hy]
  have hφ0 : ∀ y ∉ disc c a, φ y = fderiv ℝ S y := fun y hy => by
    simp only [hφ, hκ, bump_eq_zero hab hy, hG.zero 0 le_rfl]
  have hsub : ∀ y ∉ odisc c a₁, y ∉ disc c a := fun y hy h => hy fun i => haa.trans_le (h i)
  have hsub1 : ∀ y ∉ disc c a₁, y ∉ odisc c a₁ := fun y hy h => hy fun i => (h i).le
  -- the set where nothing has to be done
  have hQ : ∀ y ∈ A ∪ disc c b', ∀ᶠ z in 𝓝 y, f z = P z ∧ φ z = fderiv ℝ P z ∧
      ∀ s, G (κ z + s * (1 - κ z)) z = fderiv ℝ P z := by
    rintro y (hy | hy)
    · filter_upwards [hAG y hy] with z hz
      exact ⟨by simp [hf, hz.1], hz.2 _, fun s => hz.2 _⟩
    · filter_upwards [eventually_mem_disc hbb hy] with z hz
      have h1 : κ z = 1 := bump_eq_one hab hz
      refine ⟨by simp [hf, h1], ?_, fun s => ?_⟩
      · simp only [hφ, h1, hG.one 1 le_rfl]
      · rw [h1, sub_self, mul_zero, add_zero, hG.one 1 le_rfl]
  have hol : ∀ y ∈ (odisc c a₁)ᶜ ∪ (A ∪ disc c b'), ∀ᶠ z in 𝓝 y, fderiv ℝ f z = φ z := by
    rintro y (hy | hy)
    · have h1 : ∀ᶠ z in 𝓝 y, z ∉ disc c a := eventually_off (hsub y hy)
      filter_upwards [h1, h1.eventually_nhds] with z hz hz'
      have h2 : f =ᶠ[𝓝 z] S := by filter_upwards [hz'] with w hw using hf0 w hw
      rw [h2.fderiv_eq, hφ0 z hz]
    · have h1 := hQ y hy
      filter_upwards [h1, h1.eventually_nhds] with z hz hz'
      have h2 : f =ᶠ[𝓝 z] P := by filter_upwards [hz'] with w hw using hw.1
      rw [h2.fderiv_eq, hz.2.1]
  obtain ⟨f', Φ, h1, h2, h3, h4, h5, h6, -, h8⟩ := immersion_extend hfs hφs (fun y => hG.inj _ _)
    ((isOpen_odisc c a₁).isClosed_compl.union (hA.union (isClosed_disc c b')))
    (isCompact_closedBall c r) (isCompact_closedBall c (5 * r / 4))
    ((closedBall_subset_ball (by linarith)).trans ball_subset_interior_closedBall) hol
  have hr1 : r < 1 / 2 := by linarith
  have hr2 : 0 ≤ r := hr0.le
  have hz1 : ∀ y ∉ disc c a₁, f' y = S y ∧ ∀ t, Φ t y = φ y := by
    intro y hy
    obtain ⟨e1, e2⟩ := (h6 y (Or.inl (hsub1 y hy))).self_of_nhds
    exact ⟨by rw [e1, hf0 y (hsub y (hsub1 y hy))], e2⟩
  have hs1 : ContDiff ℝ ∞ fun p : ℝ × Sp 2 => f' (rep c p.2) - S (rep c p.2) :=
    contDiff_perExt (g := fun p : ℝ × Sp 2 => f' p.2 - S p.2)
      ((h1.comp contDiff_snd).sub (hS.smooth.comp contDiff_snd)) hr2 hr1
      fun y hy _ => by simp only [(hz1 y hy).1, sub_self]
  have hs2 : ContDiff ℝ ∞ fun p : ℝ × Sp 2 => Φ p.1 (rep c p.2) - φ (rep c p.2) :=
    contDiff_perExt (g := fun p : ℝ × Sp 2 => Φ p.1 p.2 - φ p.2)
      (h2.sub (hφs.comp contDiff_snd)) hr2 hr1
      fun y hy t => by simp only [(hz1 y hy).2, sub_self]
  set S' : Sp 2 → Tgt 3 := fun y => S y + (f' (rep c y) - S (rep c y)) with hS'
  have hS's : ContDiff ℝ ∞ S' :=
    hS.smooth.add (hs1.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id))
  have hoff : ∀ y ∉ disc c a₁, ∀ᶠ z in 𝓝 y, S' z = S z ∧ ∀ t, Φ t (rep c z) = φ (rep c z) := by
    intro y hy
    filter_upwards [eventually_off hy] with z hz
    have h := hz1 (rep c z) fun h => hz (rep_mem_disc.1 h)
    exact ⟨by simp [hS', h.1], h.2⟩
  have hD : ∀ y, fderiv ℝ S' y = Φ 1 (rep c y) := by
    intro y
    by_cases hy : y ∈ disc c a₁
    · have e1 : S' =ᶠ[𝓝 y] fun z => f' (z - iv (rd c y)) + L (iv (rd c y)) := by
        filter_upwards [eventually_rep hr2 hr1 hy] with z hz
        have e2 := hS.per (rd c y) (z - iv (rd c y))
        rw [sub_add_cancel] at e2
        simp only [hS', hz, e2]
        abel
      have e3 := fderiv_comp_add_right (𝕜 := ℝ) (f := f') (x := y) (-(iv (rd c y)))
      simp only [← sub_eq_add_neg] at e3
      rw [e1.fderiv_eq, fderiv_add_const, e3]
      exact (h8 _ (mem_closedBall_of_disc hr2 hy)).self_of_nhds
    · have e1 := hoff y hy
      have e2 : S' =ᶠ[𝓝 y] S := by filter_upwards [e1] with z hz using hz.1
      rw [e2.fderiv_eq, e1.self_of_nhds.2, per_rep hφp, hφ0 y (hsub y (hsub1 y hy))]
  have hadm : Adm L S' := by
    refine ⟨hS's, fun y => by rw [hD]; exact h3 _ _, fun v y => ?_⟩
    simp only [hS', rep_add, hS.per]
    abel
  have hH1 : FHtpy (fderiv ℝ S') φ fun t y => φ y + (Φ (1 - t) (rep c y) - φ (rep c y)) := by
    have e : ∀ t y, φ y + (Φ (1 - t) (rep c y) - φ (rep c y)) = Φ (1 - t) (rep c y) :=
      fun t y => by rw [per_rep hφp]; abel
    refine ⟨?_, fun t y => ?_, fun t v y => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · exact (hφs.comp contDiff_snd).add
        (hs2.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
    · rw [e]; exact h3 _ _
    · rw [e, e, rep_add]
    · funext y; rw [e, h5 _ (by linarith), hD]
    · funext y; rw [e, h4 _ (by linarith), per_rep hφp]
  have hH2 : FHtpy φ (fderiv ℝ P)
      fun t y => G (κ y + Real.smoothTransition t * (1 - κ y)) y := by
    refine ⟨?_, fun t y => hG.inj _ _, fun t v y => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have e1 : ContDiff ℝ ∞ fun p : ℝ × Sp 2 => κ p.2 := hκs.comp contDiff_snd
      exact hG.smooth.comp ((e1.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_const.sub e1))).prodMk contDiff_snd)
    · simp only [hκ, bump_add]; exact hG.per _ _ _
    · funext y; simp [Real.smoothTransition.zero_of_nonpos ht, hφ]
    · funext y; simp [Real.smoothTransition.one_of_one_le ht, hG.one 1 le_rfl]
  refine ⟨S', _, hadm, hH1.trans hH2, fun y hy => ?_, fun y hy => ?_⟩
  · exact (hoff y hy).self_of_nhds.1
  · have hy' : rep c y ∈ A ∪ disc c b' := by
      rcases hy with hy | hy
      · exact Or.inl ((hAp (rd c y) _).1 (by rwa [rep_add_rd]))
      · exact Or.inr (rep_mem_disc.2 hy)
    have k1 := hQ y hy
    have k2 : ∀ᶠ z in 𝓝 y, S' z = P z ∧ ∀ t, Φ t (rep c z) = φ (rep c z) := by
      by_cases hy1 : y ∈ disc c a₁
      · have k3 : Tendsto (fun z => z - iv (rd c y)) (𝓝 y) (𝓝 (rep c y)) :=
          (continuous_id.sub continuous_const).tendsto y
        filter_upwards [eventually_rep hr2 hr1 hy1, k3.eventually (h6 _ (Or.inr hy')),
          k3.eventually (hQ _ hy')] with z z1 z2 z3
        refine ⟨?_, by rw [z1]; exact z2.2⟩
        have e2 := hS.per (rd c y) (z - iv (rd c y))
        have e3 := hP.per (rd c y) (z - iv (rd c y))
        rw [sub_add_cancel] at e2 e3
        simp only [hS', z1]
        rw [z2.1, z3.1, e2, e3]
        abel
      · have k4 : y ∈ A := by
          refine hy.resolve_right fun h => hy1 (disc_mono c ?_ h)
          linarith
        filter_upwards [hoff y hy1, hAG y k4] with z z1 z2
        exact ⟨z1.1.trans z2.1, z1.2⟩
    filter_upwards [k1, k2] with z z1 z2
    refine ⟨z2.1, fun t => ?_⟩
    beta_reduce
    rw [z2.2, z1.2.2, sub_self, add_zero, z1.2.1]
    abel

/-- The centers of the discs: the points `(i / n, k / n)` for `0 ≤ i, k < n`. -/
noncomputable def ctr (n j : ℕ) : Sp 2 := ![((j % n : ℕ) : ℝ) / n, ((j / n : ℕ) : ℝ) / n]

/-- The discs of radius `1 / (2n)` around the centers cover the plane. -/
theorem exists_ctr {n : ℕ} (hn : 0 < n) (y : Sp 2) :
    ∃ j < n ^ 2, y ∈ disc (ctr n j) (Real.cos (2 * Real.pi * (1 / n / 2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ∀ x : ℝ, ∃ i < n, ∃ v : ℤ, |x - v - (i : ℝ) / n| ≤ 1 / n / 2 := by
    intro x
    have h0 := Int.emod_nonneg (round (n * x)) hnz
    have h1 := Int.emod_lt_of_pos (round (n * x)) (show (0 : ℤ) < n by exact_mod_cast hn)
    refine ⟨(round (n * x) % n).toNat, by omega, round (n * x) / n, ?_⟩
    have h2 : (((round (n * x) % n).toNat : ℕ) : ℝ) = ((round (n * x) % n : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    have h3 : (n : ℝ) * ((round (n * x) / n : ℤ) : ℝ) + ((round (n * x) % n : ℤ) : ℝ)
        = round (n * x) := by exact_mod_cast Int.mul_ediv_add_emod (round (n * x)) n
    have h4 := abs_sub_round (n * x)
    rw [h2, show x - ((round (n * x) / n : ℤ) : ℝ) - ((round (n * x) % n : ℤ) : ℝ) / n
      = (n * x - round (n * x)) / n by rw [← h3]; field_simp; ring, abs_div, abs_of_pos hn',
      div_div, div_le_div_iff₀ hn' (by positivity)]
    nlinarith
  obtain ⟨i, hi, v, hv⟩ := key (y 0)
  obtain ⟨k, hk, w, hw⟩ := key (y 1)
  refine ⟨i + n * k, by nlinarith, ?_⟩
  refine mem_disc_of_abs ?_ ![v, w] fun l => ?_
  · rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have e1 : (i + n * k) % n = i := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    have e2 : (i + n * k) / n = k := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hi, zero_add]
    fin_cases l
    · simpa [ctr, e1] using hv
    · simpa [ctr, e2] using hw

/-- **The chain lemma.** See the header of the file. -/
theorem chain {L : Mat 3 2} {P₀ P₁ : Sp 2 → Tgt 3} (h₀ : Adm L P₀) (h₁ : Adm L P₁)
    {G : ℝ → Sp 2 → Mat 3 2} (hG : FHtpy (fderiv ℝ P₀) (fderiv ℝ P₁) G) {n : ℕ} (hn : 4 ≤ n) :
    ∃ S : ℕ → Sp 2 → Tgt 3, S 0 = P₀ ∧ (∀ j, Adm L (S j)) ∧ (∀ j, n ^ 2 ≤ j → S j = P₁) ∧
      ∀ j y, (∀ v, (1 : ℝ) / n < ‖y - (ctr n j + iv v)‖) → S (j + 1) y = S j y := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < 1 / n := by positivity
  have hr : (1 : ℝ) / n < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  let A : ℕ → Set (Sp 2) := fun j =>
    ⋃ i ∈ Finset.range j, disc (ctr n i) (Real.cos (2 * Real.pi * (1 / n / 2)))
  have hA : ∀ j, IsClosed (A j) := fun j =>
    isClosed_biUnion_finset fun i _ => isClosed_disc _ _
  have hAp : ∀ j v y, y + iv v ∈ A j ↔ y ∈ A j := fun j v y => by
    simp only [A, mem_iUnion, disc_add]
  have hAs : ∀ j, A (j + 1) = A j ∪ disc (ctr n j) (Real.cos (2 * Real.pi * (1 / n / 2))) := by
    intro j
    ext y
    simp only [A, mem_iUnion, Finset.mem_range, mem_union, exists_prop]
    constructor
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
      · exact Or.inl ⟨i, h', h⟩
      · exact Or.inr h
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨j, by omega, h⟩
  let Good : ℕ → (Sp 2 → Tgt 3) → Prop := fun j S => Adm L S ∧ ∃ G : ℝ → Sp 2 → Mat 3 2,
    FHtpy (fderiv ℝ S) (fderiv ℝ P₁) G ∧
      ∀ y ∈ A j, ∀ᶠ z in 𝓝 y, S z = P₁ z ∧ ∀ t, G t z = fderiv ℝ P₁ z
  have step : ∀ j (S : {S // Good j S}), ∃ S' : {S // Good (j + 1) S},
      ∀ y ∉ disc (ctr n j) (Real.cos (2 * Real.pi * (1 / n))), S'.1 y = S.1 y := by
    rintro j ⟨S, hS, G, hG, hAG⟩
    obtain ⟨S', G', k1, k2, k3, k4⟩ := chain_step h₁ hS hG (hA j) (hAp j) hAG (ctr n j) hr0 hr
    exact ⟨⟨S', k1, G', k2, by rw [hAs]; exact k4⟩, k3⟩
  choose next hnext using step
  let T : ∀ j, {S // Good j S} := fun j => Nat.rec ⟨P₀, h₀, G, hG, by simp [A]⟩ next j
  refine ⟨fun j => (T j).1, rfl, fun j => (T j).2.1, fun j hj => ?_, fun j y hy => ?_⟩
  · funext y
    obtain ⟨i, hi, hyi⟩ := exists_ctr (show 0 < n by omega) y
    obtain ⟨-, G', -, h⟩ := (T j).2
    exact (h y (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), hyi⟩)).self_of_nhds.1
  · refine hnext j (T j) y fun h => ?_
    refine absurd (hy (rd (ctr n j) y)) (not_lt.2 ?_)
    have h1 := mem_closedBall_of_disc hr0.le h
    rw [mem_closedBall, dist_eq_norm] at h1
    rwa [show y - (ctr n j + iv (rd (ctr n j) y)) = rep (ctr n j) y - ctr n j by rw [rep]; abel]

end DetCofPos
