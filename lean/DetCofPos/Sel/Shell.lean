import DetCofPos.Sel.Margin
import DetCofPos.Topology
import DetCofPos.Annulus.UnitMetric

/-!
# The shells `K_k`: the second step of Theorem 2.1 of [v2]

The closed cubes of the grid of step `1/n` that are close to `F = h (S_ρ)` form a set `Q`. The shell
`K` is the complement of the two components of `ℝ³ \ Q` that contain the inner and the outer sides
of the image of the band. It is again a union of closed cubes of the grid.

* `exists_fill`: the construction, for a set `F` that separates two connected sets.
* `exists_shell`: the shell for `h ∈ V(T)`. The proof uses the continuous inverse of `h` instead of
  the index of [v2]: the two sides of `F` are `{|h⁻¹| < ρ}` and `{|h⁻¹| > ρ}`.

The surface `F` is not yet replaced by a polyhedral sphere here.
-/

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- The open cube of the grid. -/
def openCube (n : ℕ) (z : Fin 3 → ℤ) : Set (Sp 3) :=
  {x | ∀ i, (z i : ℝ) / n < x i ∧ x i < ((z i : ℝ) + 1) / n}

variable {n : ℕ}

theorem exists_mem_gridCube (hn : 0 < n) (x : Sp 3) : ∃ z, x ∈ gridCube n z := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i => ⌊x i * n⌋, fun i => ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ h0]; exact Int.floor_le _
  · rw [le_div_iff₀ h0]; exact (Int.lt_floor_add_one _).le

theorem dist_le_of_mem_gridCube (hn : 0 < n) {z : Fin 3 → ℤ} {x y : Sp 3} (hx : x ∈ gridCube n z)
    (hy : y ∈ gridCube n z) : dist x y ≤ 1 / n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have e : ((z i : ℝ) + 1) / n = z i / n + 1 / n := by ring
  have h1 := hx i
  have h2 := hy i
  rw [e] at h1 h2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- An open cube meets no other closed cube of the grid. -/
theorem eq_of_mem_openCube (hn : 0 < n) {z z' : Fin 3 → ℤ} {x : Sp 3} (hx : x ∈ openCube n z)
    (hx' : x ∈ gridCube n z') : z' = z := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  funext i
  have h1 : (z i : ℝ) < z' i + 1 := (div_lt_div_iff_of_pos_right h0).1 ((hx i).1.trans_le (hx' i).2)
  have h2 : (z' i : ℝ) < z i + 1 := (div_lt_div_iff_of_pos_right h0).1 ((hx' i).1.trans_lt (hx i).2)
  have h3 : z i < z' i + 1 := by exact_mod_cast h1
  have h4 : z' i < z i + 1 := by exact_mod_cast h2
  omega

theorem openCube_eq (z : Fin 3 → ℤ) :
    openCube n z = univ.pi fun i => Ioo ((z i : ℝ) / n) (((z i : ℝ) + 1) / n) := by
  ext x; simp [openCube]

theorem gridCube_eq (z : Fin 3 → ℤ) :
    gridCube n z = univ.pi fun i => Icc ((z i : ℝ) / n) (((z i : ℝ) + 1) / n) := by
  ext x; simp only [gridCube, mem_univ_pi, mem_Icc]; rfl

theorem gridCube_subset_closure (hn : 0 < n) (z : Fin 3 → ℤ) :
    gridCube n z ⊆ closure (openCube n z) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [openCube_eq, gridCube_eq, closure_pi_set]
  refine pi_mono fun i _ => ?_
  rw [closure_Ioo (div_lt_div_of_pos_right (lt_add_one _) h0).ne]

theorem isClosed_gridCube (z : Fin 3 → ℤ) : IsClosed (gridCube n z) := by
  rw [gridCube_eq]; exact isClosed_set_pi fun _ _ => isClosed_Icc

theorem finite_gridCube (hn : 0 < n) {B : Set (Sp 3)} (hB : Bornology.IsBounded B) :
    {z | (gridCube n z ∩ B).Nonempty}.Finite := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨R, hR⟩ := hB.exists_norm_le
  refine (Set.Finite.pi' fun _ : Fin 3 => Set.finite_Icc (⌊-(R * n) - 1⌋) ⌈R * n⌉).subset ?_
  rintro z ⟨x, hx, hxB⟩ i
  have h1 := abs_le.1 ((norm_le_pi_norm x i).trans (hR x hxB))
  obtain ⟨h2, h3⟩ := hx i
  rw [div_le_iff₀ h0] at h2
  rw [le_div_iff₀ h0] at h3
  constructor
  · have : (⌊-(R * n) - 1⌋ : ℝ) ≤ z i := (Int.floor_le _).trans (by nlinarith [h1.1])
    exact_mod_cast this
  · have : (z i : ℝ) ≤ ⌈R * n⌉ := le_trans (by nlinarith [h1.2]) (Int.le_ceil _)
    exact_mod_cast this

/-- **Filling a union of cubes.** The set `F` separates `L`, on the bounded side, from the unbounded
set `U`, and the points at distance less than `6/n` from `F` are neither in `L` nor in `U`. Then
there is a union `K` of cubes of the grid of step `1/n` that contains the points at distance less
than `4/n` from `F`, whose complement has exactly two components, one containing `L` and the other
one containing `U`. -/
theorem exists_fill (hn : 0 < n) {F L U G₁ G₂ : Set (Sp 3)} (hL : IsConnected L)
    (hU : IsConnected U) (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂) (hG : Disjoint G₁ G₂)
    (hGF : Fᶜ ⊆ G₁ ∪ G₂) (hLG : L ⊆ G₁) (hUG : U ⊆ G₂) (hGb : Bornology.IsBounded G₁)
    (hUb : ¬ Bornology.IsBounded U) (hLU : Bornology.IsBounded (L ∪ U)ᶜ)
    (hF : ∀ y ∈ F, ball y (6 / n) ⊆ (L ∪ U)ᶜ) :
    ∃ K : Set (Sp 3), (∃ Z : Finset (Fin 3 → ℤ), K = ⋃ z ∈ Z, gridCube n z) ∧ K ⊆ (L ∪ U)ᶜ ∧
      IsConnected (inner K) ∧ IsConnected (outer K) ∧ L ⊆ inner K ∧ U ⊆ outer K ∧
      inner K ⊆ inner F ∧ outer K ⊆ outer F ∧ ∀ y ∈ F, ball y (4 / n) ⊆ K := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : (0 : ℝ) < 6 / n := by positivity
  have hFb : Bornology.IsBounded F := hLU.subset fun y hy => hF y hy (mem_ball_self h6)
  set Z₀ : Set (Fin 3 → ℤ) := {z | ∃ y ∈ F, (gridCube n z ∩ ball y (4 / n)).Nonempty} with hZ₀
  have hZf : Z₀.Finite := by
    refine (finite_gridCube hn (hFb.thickening (δ := 4 / n))).subset ?_
    rintro z ⟨y, hy, x, hx, hxy⟩
    exact ⟨x, hx, mem_thickening_iff.2 ⟨y, hy, hxy⟩⟩
  set Q : Set (Sp 3) := ⋃ z ∈ Z₀, gridCube n z with hQ
  have hQc : IsClosed Q := hZf.isClosed_biUnion fun z _ => isClosed_gridCube z
  have hFQ : ∀ y ∈ F, ball y (4 / n) ⊆ Q := fun y hy x hx => by
    obtain ⟨z, hz⟩ := exists_mem_gridCube hn x
    exact mem_biUnion (show z ∈ Z₀ from ⟨y, hy, x, hz, hx⟩) hz
  have hQLU : Q ⊆ (L ∪ U)ᶜ := by
    intro x hx
    obtain ⟨z, ⟨y, hy, x', hx', hy'⟩, hxz⟩ := mem_iUnion₂.1 hx
    refine hF y hy ?_
    have h1 := dist_le_of_mem_gridCube hn hxz hx'
    have h2 : dist x' y < 4 / n := hy'
    have h3 : (6 : ℝ) / n = 4 / n + 1 / n + 1 / n := by ring
    have h4 : (0 : ℝ) < 1 / n := by positivity
    exact mem_ball.2 (by linarith [dist_triangle x x' y])
  have hLQ : L ⊆ Qᶜ := fun x hx hxQ => hQLU hxQ (Or.inl hx)
  have hUQ : U ⊆ Qᶜ := fun x hx hxQ => hQLU hxQ (Or.inr hx)
  have hQG : Qᶜ ⊆ G₁ ∪ G₂ := fun x hx => hGF fun hxF =>
    hx (hFQ x hxF (mem_ball_self (by positivity)))
  obtain ⟨a, ha⟩ := hL.nonempty
  obtain ⟨b, hb⟩ := hU.nonempty
  set V := connectedComponentIn Qᶜ a with hV
  set W := connectedComponentIn Qᶜ b with hW
  have hVo : IsOpen V := hQc.isOpen_compl.connectedComponentIn
  have hWo : IsOpen W := hQc.isOpen_compl.connectedComponentIn
  have hLV : L ⊆ V := hL.isPreconnected.subset_connectedComponentIn ha hLQ
  have hUW : U ⊆ W := hU.isPreconnected.subset_connectedComponentIn hb hUQ
  have hVG : V ⊆ G₁ := isPreconnected_connectedComponentIn.subset_left_of_subset_union hG₁ hG₂ hG
    ((connectedComponentIn_subset _ _).trans hQG) ⟨a, hLV ha, hLG ha⟩
  have hWG : W ⊆ G₂ := isPreconnected_connectedComponentIn.subset_right_of_subset_union hG₁ hG₂ hG
    ((connectedComponentIn_subset _ _).trans hQG) ⟨b, hUW hb, hUG hb⟩
  have hVW : Disjoint V W := hG.mono hVG hWG
  set K : Set (Sp 3) := (V ∪ W)ᶜ with hK
  have hKc : Kᶜ = V ∪ W := compl_compl _
  have hQK : Q ⊆ K := fun x hx => by
    rintro (h | h)
    · exact connectedComponentIn_subset _ _ h hx
    · exact connectedComponentIn_subset _ _ h hx
  have hFK : F ⊆ K := fun y hy => hQK (hFQ y hy (mem_ball_self (by positivity)))
  have hKLU : K ⊆ (L ∪ U)ᶜ := compl_subset_compl.2 (union_subset_union hLV hUW)
  -- the two components of the complement of `K`
  have hin : inner K = V := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      rw [hKc] at hx hxb
      refine hx.resolve_right fun hxW => hUb (hxb.subset (hUW.trans ?_))
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxW subset_union_right
    · intro hx
      refine ⟨hKc ▸ Or.inl hx, ?_⟩
      rw [hKc]
      refine hGb.subset (isPreconnected_connectedComponentIn.subset_left_of_subset_union hG₁ hG₂ hG
        ((connectedComponentIn_subset _ _).trans (union_subset_union hVG hWG))
        ⟨x, mem_connectedComponentIn (Or.inl hx), hVG hx⟩)
  have hout : outer K = W := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      refine (hKc ▸ hx : x ∈ V ∪ W).resolve_left fun hxV => hxb ?_
      exact (hin.symm.subset hxV).2
    · intro hx
      refine ⟨hKc ▸ Or.inr hx, fun hxb => ?_⟩
      have : x ∈ inner K := ⟨hKc ▸ Or.inr hx, hxb⟩
      exact hVW.le_bot ⟨hin.subset this, hx⟩
  -- `K` is a union of cubes
  have hcube : ∀ x ∈ K, ∃ z, x ∈ gridCube n z ∧ gridCube n z ⊆ K := by
    intro x hx
    by_cases hxQ : x ∈ Q
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxQ
      exact ⟨z, hxz, (subset_biUnion_of_mem (u := fun z => gridCube n z) hz).trans hQK⟩
    obtain ⟨z, hz⟩ := exists_mem_gridCube hn x
    refine ⟨z, hz, fun y hy => ?_⟩
    by_cases hyQ : y ∈ Q
    · exact hQK hyQ
    have hzZ : z ∉ Z₀ := fun h => hxQ (mem_biUnion h hz)
    have hoQ : openCube n z ⊆ Qᶜ := fun u hu huQ => by
      obtain ⟨z', hz', hu'⟩ := mem_iUnion₂.1 huQ
      exact hzZ (eq_of_mem_openCube hn hu hu' ▸ hz')
    have hog : openCube n z ⊆ gridCube n z := fun u hu i => ⟨(hu i).1.le, (hu i).2.le⟩
    have hco : IsPreconnected (gridCube n z ∩ Qᶜ) := by
      refine IsPreconnected.subset_closure (s := openCube n z) ?_ (subset_inter hog hoQ)
        (inter_subset_left.trans (gridCube_subset_closure hn z))
      rw [openCube_eq]
      exact (convex_pi fun i _ => convex_Ioo _ _).isPreconnected
    have key : ∀ c, y ∈ connectedComponentIn Qᶜ c → x ∈ connectedComponentIn Qᶜ c := by
      intro c hyc
      rw [connectedComponentIn_eq hyc]
      exact hco.subset_connectedComponentIn ⟨hy, hyQ⟩ inter_subset_right ⟨hz, hxQ⟩
    rintro (h | h)
    · exact hx (Or.inl (key a h))
    · exact hx (Or.inr (key b h))
  have hKb : Bornology.IsBounded K := hLU.subset hKLU
  have hZ'f : {z | gridCube n z ⊆ K}.Finite := by
    refine (finite_gridCube hn hKb).subset fun z hz => ?_
    have hne : (gridCube n z).Nonempty := by
      refine ⟨fun i => (z i : ℝ) / n, fun i => ⟨le_rfl, ?_⟩⟩
      exact div_le_div_of_nonneg_right (by linarith) h0.le
    rwa [mem_ofPred_eq, inter_eq_left.2 hz]
  refine ⟨K, ⟨hZ'f.toFinset, ?_⟩, hKLU, ?_, ?_, ?_, ?_, ?_, ?_, fun y hy => (hFQ y hy).trans hQK⟩
  · ext x
    simp only [Set.Finite.mem_toFinset, mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun hx => (hcube x hx).imp fun z hz => ⟨hz.2, hz.1⟩, fun ⟨z, h1, h2⟩ => h1 h2⟩
  · rw [hin]; exact ⟨⟨a, hLV ha⟩, isPreconnected_connectedComponentIn⟩
  · rw [hout]; exact ⟨⟨b, hUW hb⟩, isPreconnected_connectedComponentIn⟩
  · rw [hin]; exact hLV
  · rw [hout]; exact hUW
  · intro x hx
    have hxV := hin.subset hx
    have hxF : x ∈ Fᶜ := fun h => hx.1 (hFK h)
    exact ⟨hxF, hGb.subset (isPreconnected_connectedComponentIn.subset_left_of_subset_union hG₁ hG₂
      hG ((connectedComponentIn_subset _ _).trans hGF)
      ⟨x, mem_connectedComponentIn hxF, hVG hxV⟩)⟩
  · exact fun x hx => ⟨fun h => hx.1 (hFK h), fun hb => hx.2 (hb.subset
      (connectedComponentIn_mono _ (compl_subset_compl.2 hFK)))⟩

/-! ## The two sides of the image of a sphere -/

variable {p : ℝ} {sc : CofExp} {q : ℝ} {T : ℝ≥0}

theorem rr_sub_ww (k : ℕ) : 4 / 5 < rr k - ww k ∧ rr (k + 1) + ww (k + 1) ≤ rr k - ww k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · have : rr k - ww k - 4 / 5 = (75 * (k + 1) - 6) / (1000 * ((k : ℝ) + 1) ^ 2) := by
      rw [rr, ww]; field_simp; ring
    have h2 : 0 < (75 * ((k : ℝ) + 1) - 6) / (1000 * ((k : ℝ) + 1) ^ 2) := by
      apply div_pos <;> nlinarith
    linarith
  · have : rr k - ww k - (rr (k + 1) + ww (k + 1)) =
        (75 * ((k : ℝ) + 1) * (k + 2) - 6 * (k + 2) ^ 2 - 6 * (k + 1) ^ 2) /
          (1000 * ((k : ℝ) + 1) ^ 2 * (k + 2) ^ 2) := by
      rw [rr, ww, rr, ww]; push_cast; field_simp; ring
    have h2 : 0 ≤ (75 * ((k : ℝ) + 1) * (k + 2) - 6 * (k + 2) ^ 2 - 6 * (k + 1) ^ 2) /
          (1000 * ((k : ℝ) + 1) ^ 2 * (k + 2) ^ 2) := by
      apply div_nonneg _ (by positivity)
      nlinarith
    linarith

/-- The points of a radius: `t x / |x|`. -/
theorem eN_div_smul {x : Sp 3} (hx : 0 < eN x) {t : ℝ} (ht : 0 ≤ t) : eN ((t / eN x) • x) = t := by
  rw [eN_smul, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hx.ne']

/-- **The shells `K_k`** (Section 2.2 of [v2]). For `n ≥ C w_k^(-1/β)` and every radius `ρ` in the
middle third of the band there is a shell `K` of step `1/n` in the image of the band. It surrounds
the image of `S_{4/5}` and of the next bands. It contains the points at distance less than `4/n`
from `h (S_ρ)`, and `h (S_ρ)` separates its two sides. -/
theorem exists_shell (hpq : Regime p sc q) (T : ℝ≥0) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ h ∈ VClass p sc q T (1 / 1000), ∀ (k n : ℕ) (ρ : ℝ), |ρ - rr k| ≤ ww k / 3 →
      C * ww k ^ (-(1 / betaR p sc q)) ≤ n →
      ∃ K : Set (Sp 3), IsShell n K ∧ K ⊆ h.toFun '' band (rr k) (ww k) ∧
        h.toFun '' sph (4 / 5) ⊆ inner K ∧
        h.toFun '' band (rr (k + 1)) (ww (k + 1)) ⊆ inner K ∧
        inner K ⊆ inner (h.toFun '' sph ρ) ∧ outer K ⊆ outer (h.toFun '' sph ρ) ∧
        ∀ y ∈ h.toFun '' sph ρ, ball y (4 / n) ⊆ K := by
  obtain ⟨c, hc, hc1, H⟩ := exists_margin hpq T
  refine ⟨6 / c, ?_, fun h hh k n ρ hρ hn => ?_⟩
  · rw [le_div_iff₀ hc]; linarith
  have hw := ww_pos k
  have hw1 := ww_le k
  obtain ⟨r1, r2⟩ := rr_mem k
  obtain ⟨r3, r4⟩ := rr_sub_ww k
  obtain ⟨p1, p2⟩ := abs_le.1 hρ
  have hwp : 0 < ww k ^ (-(1 / betaR p sc q)) := by positivity
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast h0
  -- the step is smaller than the margin
  have hstep : 6 / (n : ℝ) ≤ c * ww k ^ (1 / betaR p sc q) := by
    rw [Real.rpow_neg hw.le] at hn
    have hwq : 0 < ww k ^ (1 / betaR p sc q) := by positivity
    rw [div_le_iff₀ h0]
    calc (6 : ℝ) = c * ww k ^ (1 / betaR p sc q) * (6 / c * (ww k ^ (1 / betaR p sc q))⁻¹) := by
          field_simp
      _ ≤ _ := by gcongr
  obtain ⟨v, -, hinj, him, hcont, hvc, hv, hO, -⟩ :=
    VClass.lemma_inverse hpq ENNReal.coe_lt_top hh
  have hnear : ∀ x ∈ shellC, eN x - 1 / 1000 ≤ eN (h.toFun x) ∧ eN (h.toFun x) ≤ eN x + 1 / 1000 :=
    fun x hx => near_id (hh.2.1 x hx)
  -- the inverse and the radial coordinate on `Y`
  have hvY : ∀ y ∈ shellY, v y ∈ shellO h.toFun ∧ h.toFun (v y) = y ∧
      eN y - 1 / 1000 ≤ eN (v y) ∧ eN (v y) ≤ eN y + 1 / 1000 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := him.symm.subset hy
    obtain ⟨e1, e2⟩ := hnear x hx.1
    rw [hv x hx]
    exact ⟨hx, rfl, by linarith, by linarith⟩
  have hOmem : ∀ x : Sp 3, 77 / 100 ≤ eN x → eN x ≤ 94 / 100 → x ∈ shellO h.toFun :=
    fun x h1 h2 => hO ⟨by linarith, by linarith⟩
  have hcN : Continuous (eN : Sp 3 → ℝ) := continuous_eN
  -- the two open sides of the image of the sphere
  set G₁ : Set (Sp 3) := {y | eN y < 76 / 100} ∪ (shellY ∩ {y | eN (v y) < ρ}) with hG₁
  set G₂ : Set (Sp 3) := {y | 95 / 100 < eN y} ∪ (shellY ∩ {y | ρ < eN (v y)}) with hG₂
  set L : Set (Sp 3) := {y | eN y ≤ 78 / 100} ∪
    h.toFun '' {x | 77 / 100 ≤ eN x ∧ eN x ≤ rr k - ww k} with hLdef
  set U : Set (Sp 3) := {y | 93 / 100 ≤ eN y} ∪
    h.toFun '' {x | rr k + ww k ≤ eN x ∧ eN x ≤ 94 / 100} with hUdef
  have hoN : ContinuousOn (fun y => eN (v y)) shellY := hcN.comp_continuousOn hvc
  have hG₁o : IsOpen G₁ := (isOpen_lt hcN continuous_const).union
    (hoN.isOpen_inter_preimage isOpen_shellY isOpen_Iio)
  have hG₂o : IsOpen G₂ := (isOpen_lt continuous_const hcN).union
    (hoN.isOpen_inter_preimage isOpen_shellY isOpen_Ioi)
  have hdis : Disjoint G₁ G₂ := by
    rw [Set.disjoint_left]
    rintro y (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
    · have a1 : eN y < 76 / 100 := h1
      have a2 : 95 / 100 < eN y := h2
      linarith
    · have a1 : eN y < 76 / 100 := h1
      have a2 : ρ < eN (v y) := h2'
      linarith [(hvY y h2).2.2.2]
    · have a1 : eN (v y) < ρ := h1'
      have a2 : 95 / 100 < eN y := h2
      linarith [(hvY y h1).2.2.1]
    · have a1 : eN (v y) < ρ := h1'
      have a2 : ρ < eN (v y) := h2'
      linarith
  have hGF : (h.toFun '' sph ρ)ᶜ ⊆ G₁ ∪ G₂ := by
    intro y hy
    by_cases hy1 : eN y < 76 / 100
    · exact Or.inl (Or.inl hy1)
    by_cases hy2 : 95 / 100 < eN y
    · exact Or.inr (Or.inl hy2)
    have hyY : y ∈ shellY := ⟨by linarith, by linarith⟩
    rcases lt_trichotomy (eN (v y)) ρ with e | e | e
    · exact Or.inl (Or.inr ⟨hyY, e⟩)
    · exact absurd ⟨v y, e, (hvY y hyY).2.1⟩ hy
    · exact Or.inr (Or.inr ⟨hyY, e⟩)
  have hLG : L ⊆ G₁ := by
    rintro y (h1 | ⟨x, ⟨h1, h2⟩, rfl⟩)
    · have a1 : eN y ≤ 78 / 100 := h1
      by_cases hy1 : eN y < 76 / 100
      · exact Or.inl hy1
      have hyY : y ∈ shellY := ⟨by linarith, by linarith⟩
      refine Or.inr ⟨hyY, ?_⟩
      change eN (v y) < ρ
      linarith [(hvY y hyY).2.2.2]
    · have hx := hOmem x h1 (by linarith)
      refine Or.inr ⟨hx.2, ?_⟩
      change eN (v _) < ρ
      rw [hv x hx]; linarith
  have hUG : U ⊆ G₂ := by
    rintro y (h1 | ⟨x, ⟨h1, h2⟩, rfl⟩)
    · have a1 : 93 / 100 ≤ eN y := h1
      by_cases hy1 : 95 / 100 < eN y
      · exact Or.inl hy1
      have hyY : y ∈ shellY := ⟨by linarith, by linarith⟩
      refine Or.inr ⟨hyY, ?_⟩
      change ρ < eN (v y)
      linarith [(hvY y hyY).2.2.1]
    · have hx := hOmem x (by linarith) h2
      refine Or.inr ⟨hx.2, ?_⟩
      change ρ < eN (v _)
      rw [hv x hx]; linarith
  -- the radial segments
  have hseg : ∀ x : Sp 3, ∀ s t : ℝ, 77 / 100 ≤ s → t ≤ 94 / 100 → s ≤ eN x → eN x ≤ t →
      ∃ P : Set (Sp 3), IsPreconnected P ∧ h.toFun x ∈ P ∧
        (∀ u ∈ Icc s t, h.toFun ((u / eN x) • x) ∈ P) ∧
        P ⊆ h.toFun '' {x | s ≤ eN x ∧ eN x ≤ t} := by
    intro x s t hs ht h1 h2
    have hx0 : 0 < eN x := by linarith
    refine ⟨(fun u : ℝ => h.toFun ((u / eN x) • x)) '' Icc s t, ?_, ⟨eN x, ⟨h1, h2⟩, ?_⟩,
      fun u hu => ⟨u, hu, rfl⟩, ?_⟩
    · refine isPreconnected_Icc.image _ (hcont.comp (by fun_prop) fun u hu => ?_)
      have e := eN_div_smul hx0 (t := u) (by linarith [hu.1])
      exact hOmem _ (by rw [e]; linarith [hu.1]) (by rw [e]; linarith [hu.2])
    · simp only [div_self hx0.ne', one_smul]
    · rintro _ ⟨u, hu, rfl⟩
      have e := eN_div_smul hx0 (t := u) (by linarith [hu.1])
      exact ⟨_, ⟨by rw [e]; exact hu.1, by rw [e]; exact hu.2⟩, rfl⟩
  have hball : IsConnected {y : Sp 3 | eN y ≤ 78 / 100} := by
    have e : {y : Sp 3 | eN y ≤ 78 / 100} = toE ⁻¹' closedBall 0 (78 / 100) := by
      ext y; rw [mem_preimage, mem_closedBall_zero_iff, norm_toE]; rfl
    rw [e, ← toE.image_symm]
    exact ((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self (by norm_num)⟩).image _
      toE.symm.continuous.continuousOn
  have hLc : IsConnected L := by
    refine ⟨⟨0, Or.inl (by change eN 0 ≤ _; rw [eN_zero]; norm_num)⟩, ?_⟩
    refine isPreconnected_of_forall (0 : Sp 3) ?_
    rintro y (h1 | ⟨x, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨_, subset_union_left, by change eN 0 ≤ _; rw [eN_zero]; norm_num, h1,
        hball.isPreconnected⟩
    · obtain ⟨P, hP, hxP, huP, hPs⟩ := hseg x (77 / 100) (rr k - ww k) le_rfl (by linarith) h1 h2
      have hx0 : 0 < eN x := by linarith
      have e := eN_div_smul hx0 (t := 77 / 100) (by norm_num)
      have hm := hOmem ((77 / 100 / eN x) • x) e.ge (by rw [e]; norm_num)
      refine ⟨{y : Sp 3 | eN y ≤ 78 / 100} ∪ P, union_subset_union_right _ hPs,
        Or.inl (by change eN 0 ≤ _; rw [eN_zero]; norm_num), Or.inr hxP, ?_⟩
      refine hball.isPreconnected.union _ ?_ (huP _ ⟨le_rfl, h1.trans h2⟩) hP
      change eN _ ≤ 78 / 100
      linarith [(hnear _ hm.1).2]
  obtain ⟨b, hb⟩ : ∃ b : Sp 3, b ∈ {y : Sp 3 | 93 / 100 ≤ eN y} := by
    by_contra hcon
    push Not at hcon
    exact not_isBounded_far (93 / 100) (Bornology.isBounded_empty.subset fun y hy => hcon y hy)
  have hfar := isPreconnected_far (ρ := 93 / 100) (by norm_num)
  have hUc : IsConnected U := by
    refine ⟨⟨b, Or.inl hb⟩, isPreconnected_of_forall b ?_⟩
    rintro y (h1 | ⟨x, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨_, subset_union_left, hb, h1, hfar⟩
    · obtain ⟨P, hP, hxP, huP, hPs⟩ := hseg x (rr k + ww k) (94 / 100) (by linarith) le_rfl h1 h2
      have hx0 : 0 < eN x := by linarith
      have e := eN_div_smul hx0 (t := 94 / 100) (by norm_num)
      have hm := hOmem ((94 / 100 / eN x) • x) (by rw [e]; norm_num) e.le
      refine ⟨{y : Sp 3 | 93 / 100 ≤ eN y} ∪ P, union_subset_union_right _ hPs, Or.inl hb,
        Or.inr hxP, hfar.union _ ?_ (huP _ ⟨h1.trans h2, le_rfl⟩) hP⟩
      change 93 / 100 ≤ eN _
      linarith [(hnear _ hm.1).1]
  -- outside `L` and `U` there is exactly the image of the band
  have hbO : ∀ x ∈ band (rr k) (ww k), x ∈ shellO h.toFun ∧ rr k - ww k < eN x ∧
      eN x < rr k + ww k := by
    intro x hx
    obtain ⟨b1, b2⟩ := abs_lt.1 (show |eN x - rr k| < ww k from hx)
    exact ⟨hOmem x (by linarith) (by linarith), by linarith, by linarith⟩
  have hLU : (L ∪ U)ᶜ = h.toFun '' band (rr k) (ww k) := by
    ext y
    constructor
    · intro hy
      have y1 : 78 / 100 < eN y := not_le.1 fun h => hy (Or.inl (Or.inl h))
      have y2 : eN y < 93 / 100 := not_le.1 fun h => hy (Or.inr (Or.inl h))
      obtain ⟨-, e1, e2, e3⟩ := hvY y ⟨by linarith, by linarith⟩
      refine ⟨v y, show |eN (v y) - rr k| < ww k from abs_lt.2 ⟨?_, ?_⟩, e1⟩
      · by_contra hcon
        exact hy (Or.inl (Or.inr ⟨v y, ⟨by linarith, by linarith⟩, e1⟩))
      · by_contra hcon
        exact hy (Or.inr (Or.inr ⟨v y, ⟨by linarith, by linarith⟩, e1⟩))
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨b0, b1, b2⟩ := hbO x hx
      obtain ⟨e1, e2⟩ := hnear x b0.1
      rintro ((h1 | ⟨x', ⟨h1, h2⟩, he⟩) | (h1 | ⟨x', ⟨h1, h2⟩, he⟩))
      · have a1 : eN (h.toFun x) ≤ 78 / 100 := h1
        linarith
      · have := hinj (hOmem x' h1 (by linarith)) b0 he
        subst this; linarith
      · have a1 : 93 / 100 ≤ eN (h.toFun x) := h1
        linarith
      · have := hinj (hOmem x' (by linarith) h2) b0 he
        subst this; linarith
  have hbb : ∀ y ∈ h.toFun '' band (rr k) (ww k), eN y < 93 / 100 := by
    intro y hy
    rw [← hLU] at hy
    exact not_le.1 fun h => hy (Or.inr (Or.inl h))
  have hG₁b : G₁ ⊆ {y | eN y < 1} := by
    rintro y (h1 | ⟨h1, h1'⟩)
    · have a1 : eN y < 76 / 100 := h1
      change eN y < 1; linarith
    · change eN y < 1
      linarith [h1.2]
  obtain ⟨K, hK1, hK2, hK3, hK4, hK5, -, hK7, hK8, hK9⟩ := exists_fill hn0
    (F := h.toFun '' sph ρ) hLc hUc hG₁o hG₂o hdis hGF hLG hUG
    ((isBounded_eN_lt 1).subset hG₁b)
    (fun hb => not_isBounded_far (93 / 100) (hb.subset subset_union_left))
    (by rw [hLU]; exact (isBounded_eN_lt (93 / 100)).subset hbb)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hLU]
      exact (ball_subset_ball hstep).trans (H h hh k x (by rw [show eN x = ρ from hx]; exact hρ)))
  · rw [hLU] at hK2
    refine ⟨K, ⟨hK1, ?_, hK3, hK4⟩, hK2, ?_, ?_, hK7, hK8, hK9⟩
    · intro y hy
      have h1 := hbb y (hK2 hy)
      refine interior_maximal (s := bigCube) (t := {y : Sp 3 | eN y < 1}) (fun z hz i => ?_)
        (isOpen_lt hcN continuous_const) (by change eN y < 1; linarith)
      have a1 : eN z < 1 := hz
      linarith [abs_le_eN z i]
    · rintro _ ⟨x, hx, rfl⟩
      have a1 : eN x = 4 / 5 := hx
      exact hK5 (Or.inr ⟨x, ⟨by linarith, by linarith⟩, rfl⟩)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨b1, b2⟩ := abs_lt.1 (show |eN x - rr (k + 1)| < ww (k + 1) from hx)
      exact hK5 (Or.inr ⟨x, ⟨by linarith [(rr_sub_ww (k + 1)).1], by linarith⟩, rfl⟩)

end DetCofPos
