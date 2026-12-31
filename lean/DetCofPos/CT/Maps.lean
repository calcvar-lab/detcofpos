import DetCofPos.Analysis.Layers
import DetCofPos.CT.Position

/-!
# The source map `A` and the target map `Θ` of the proof of Theorem 1.2 of [CT]

Let `R k` be a sequence with `R 0 = 1/2` and `2 R (k+1) ≤ R k` (`Halving`).

* `sourceLayers`: the radial map `A`, equal to the identity for `|x| ≥ 0.94`, affine in `|x|` on
  each interval `[r_{k+1}, r_k]`, with `|A x| = R k` for `|x| = r_k`.
* `targetLayers`: the map `Θ`, equal to `ψ_*` outside `I_0` and to `λ_k (|ψ_k|) ψ_k / |ψ_k|` on
  `E_k`, where `λ_k` is affine from `[1, 2]` to `[R (k+1), R k]`.

Both are instances of `Layers`: they are bijections onto `ℝ³ \ {0}`, with explicit bi-Lipschitz
bounds on every layer.
-/

open MeasureTheory Filter Topology Set Function Metric
open scoped ENNReal NNReal

namespace DetCofPos

/-- A sequence of radii with `R 0 = 1/2`, divided by at least `2` at each step. -/
structure Halving (R : ℕ → ℝ) : Prop where
  zero : R 0 = 1 / 2
  pos : ∀ k, 0 < R k
  succ : ∀ k, 2 * R (k + 1) ≤ R k

namespace Halving

variable {R : ℕ → ℝ}

theorem anti (h : Halving R) : StrictAnti R :=
  strictAnti_nat_of_succ_lt fun k => by linarith [h.succ k, h.pos (k + 1)]

theorem le_half (h : Halving R) (k : ℕ) : R k ≤ 1 / 2 := by
  rw [← h.zero]; exact h.anti.antitone (Nat.zero_le k)

theorem le_pow (h : Halving R) (k : ℕ) : R k ≤ (1 / 2) ^ (k + 1) := by
  induction k with
  | zero => rw [h.zero]; norm_num
  | succ k ih => rw [pow_succ]; linarith [h.succ k]

theorem lim (h : Halving R) : Tendsto R atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num))
  exact squeeze_zero (fun k => (h.pos k).le) h.le_pow h1

end Halving

theorem null_annulus (s t : ℝ) : volume (annulus s t \ interior (annulus s t)) = 0 := by
  refine measure_mono_null (t := sph s ∪ sph t) (fun x hx => ?_)
    (measure_union_null (volume_sph s) (volume_sph t))
  by_contra hne
  rw [mem_union, not_or] at hne
  have h1 : s < eN x := lt_of_le_of_ne hx.1.1 fun h => hne.1 h.symm
  have h2 : eN x < t := lt_of_le_of_ne hx.1.2 hne.2
  refine hx.2 (mem_interior.2 ⟨{y | s < eN y} ∩ {y | eN y < t}, fun y hy => ⟨le_of_lt hy.1,
    le_of_lt hy.2⟩, (isOpen_lt continuous_const continuous_eN).inter
    (isOpen_lt continuous_eN continuous_const), h1, h2⟩)

theorem null_far (s : ℝ) : volume ({x : Sp 3 | s ≤ eN x} \ interior {x : Sp 3 | s ≤ eN x}) = 0 := by
  refine measure_mono_null (t := sph s) (fun x hx => ?_) (volume_sph s)
  by_contra hne
  have h1 : s < eN x := lt_of_le_of_ne hx.1 fun h => hne h.symm
  exact hx.2 (mem_interior.2 ⟨{y | s < eN y}, fun y (hy : s < eN y) => hy.le,
    isOpen_lt continuous_const continuous_eN, h1⟩)

/-! ### The source map -/

/-- The nodes `0.94, r_0, r_1, …`. -/
noncomputable def node (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 94 / 100
  | j + 1 => r j

/-- The layers `{|x| ≥ 0.94}`, `{r_0 ≤ |x| ≤ 0.94}`, `{r_{k+1} ≤ |x| ≤ r_k}`. -/
def srcF (r : ℕ → ℝ) : ℕ → Set (Sp 3)
  | 0 => {x | 94 / 100 ≤ eN x}
  | j + 1 => annulus (node r (j + 1)) (node r j)

/-- The maps on the layers. -/
noncomputable def srcf (r R : ℕ → ℝ) : ℕ → Sp 3 → Sp 3
  | 0 => fun x => x
  | j + 1 => radial (aff (node r (j + 1)) (node r j) (node R (j + 1)) (node R j))

/-- The lower constants. -/
noncomputable def srcℓ (R : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | k + 2 => R (k + 1)

/-- The upper constants. -/
noncomputable def srcL (r R : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 7
  | k + 2 => 2 * R k / (r k - r (k + 1))

theorem radial_apply_of_eq {g : ℝ → ℝ} {x : Sp 3} {t v : ℝ} (hx : eN x = t) (hg : g t = v) :
    radial g x = (v / t) • x := by rw [radial, hx, hg]

theorem sourceLayers {r R : ℕ → ℝ} (hr : StrictAnti r) (h0 : r 0 = 7 / 8) (hpos : ∀ k, 4 / 5 < r k)
    (hR : Halving R) : Layers (srcF r) (srcf r R) (node R) (srcℓ R) (srcL r R) (94 / 100) := by
  have nr : StrictAnti (node r) := strictAnti_nat_of_succ_lt fun j => by
    rcases j with - | j
    · change r 0 < 94 / 100; rw [h0]; norm_num
    · exact hr (Nat.lt_succ_self j)
  have nR : StrictAnti (node R) := strictAnti_nat_of_succ_lt fun j => by
    rcases j with - | j
    · change R 0 < 94 / 100; rw [hR.zero]; norm_num
    · exact hR.anti (Nat.lt_succ_self j)
  have pr : ∀ j, 4 / 5 < node r j := fun j => by
    rcases j with - | j
    · change (4 : ℝ) / 5 < 94 / 100; norm_num
    · exact hpos j
  have pR : ∀ j, 0 < node R j := fun j => by
    rcases j with - | j
    · change (0 : ℝ) < 94 / 100; norm_num
    · exact hR.pos j
  have hF : ∀ j, ∀ x ∈ srcF r j, node r j ≤ eN x := fun j x hx => by
    rcases j with - | j
    · exact hx
    · exact hx.1
  -- the radius of the image on an affine layer
  have heN : ∀ j, ∀ x ∈ srcF r (j + 1), eN (srcf r R (j + 1) x)
      = aff (node r (j + 1)) (node r j) (node R (j + 1)) (node R j) (eN x) := by
    intro j x hx
    have h1 : aff (node r (j + 1)) (node r j) (node R (j + 1)) (node R j) (eN x)
        ∈ Icc (node R (j + 1)) (node R j) := by
      rw [← aff_image (nr (Nat.lt_succ_self j)) (nR (Nat.lt_succ_self j))]; exact ⟨_, hx, rfl⟩
    exact eN_radial (by linarith [pr (j + 1), hx.1]) ((pR (j + 1)).le.trans h1.1)
  refine ⟨nR, pR, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_, fun j => ?_,
    fun i j hij x hi hj => ?_, fun j x hx hx' => ?_, fun j x hx he => ?_, fun x hx => ?_,
    fun x hx => ⟨le_of_lt hx, rfl⟩⟩
  · exact (tendsto_add_atTop_iff_nat 1).1 hR.lim
  · rcases j with - | j
    · exact isClosed_le continuous_const continuous_eN
    · exact (isCompact_annulus _ _).isClosed
  · rcases j with - | j
    · exact null_far _
    · exact null_annulus _ _
  · rcases j with - | - | k
    · exact one_pos
    · change (0 : ℝ) < 1 / 2; norm_num
    · exact hR.pos (k + 1)
  · rcases j with - | - | k
    · intro x _ y _
      change 1 * _ ≤ eN (x - y) ∧ eN (x - y) ≤ 1 * _
      rw [one_mul]; exact ⟨le_rfl, le_rfl⟩
    · change Bi (1 / 2) 7 (radial (aff (r 0) (94 / 100) (R 0) (94 / 100)))
        (annulus (r 0) (94 / 100))
      rw [h0, hR.zero]
      exact radial_aff_bi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · change Bi (R (k + 1)) (2 * R k / (r k - r (k + 1)))
        (radial (aff (r (k + 1)) (r k) (R (k + 1)) (R k))) (annulus (r (k + 1)) (r k))
      have a1 := hpos (k + 1)
      have a2 : r k ≤ 7 / 8 := by rw [← h0]; exact hr.antitone (Nat.zero_le k)
      have a3 := hr (Nat.lt_succ_self k)
      have a4 := hR.succ k
      have a5 := hR.pos (k + 1)
      have a6 := hR.pos k
      have ht : 0 < r k - r (k + 1) := by linarith
      have ht1 : r k - r (k + 1) ≤ 1 := by linarith
      refine radial_aff_bi (by linarith) a3 (by linarith) a5.le ?_ ?_ ?_ ?_
      · nlinarith
      · rw [div_mul_cancel₀ _ ht.ne']; linarith
      · nlinarith
      · have h2 : 2 * R k ≤ 2 * R k / (r k - r (k + 1)) := by
          rw [le_div_iff₀ ht]; nlinarith
        nlinarith
  · change (fun x : Sp 3 => x) '' _ = _
    rw [image_id']; rfl
  · exact radial_aff_image (by linarith [pr (j + 1)]) (nr (Nat.lt_succ_self j)) (pR (j + 1))
      (nR (Nat.lt_succ_self j))
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h1 := hF i x hi
    have h2 : eN x ≤ node r k := hj.2
    have h3 : node r k < node r i := nr (by omega)
    linarith
  · have h1 : eN x = node r j := le_antisymm hx'.2 (hF j x hx)
    have h2 := pr j
    have e2 : srcf r R (j + 1) x = (node R j / node r j) • x :=
      radial_apply_of_eq h1 (aff_right (nr (Nat.lt_succ_self j)) _ _)
    rw [e2]
    rcases j with - | j
    · change x = ((94 / 100 : ℝ) / (94 / 100)) • x
      rw [div_self (by norm_num), one_smul]
    · exact radial_apply_of_eq h1 (aff_left _ _ _ _)
  · have h1 : eN x = node r j := by
      rcases j with - | j
      · exact he
      · rw [heN j x hx] at he
        have h2 : (0 : ℝ) < (node R j - node R (j + 1)) / (node r j - node r (j + 1)) :=
          div_pos (sub_pos.2 (nR (Nat.lt_succ_self j))) (sub_pos.2 (nr (Nat.lt_succ_self j)))
        rw [aff] at he
        have h3 : (node R j - node R (j + 1)) / (node r j - node r (j + 1)) *
            (eN x - node r (j + 1)) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd h4 h2.ne'
        · linarith
    exact ⟨by rw [h1]; exact (nr (Nat.lt_succ_self j)).le, h1.le⟩
  · obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hx
    have hex : ∃ i, node r i ≤ eN x := ⟨j₀, hF j₀ x hj₀⟩
    classical
    set i := Nat.find hex with hi
    have h1 : node r i ≤ eN x := Nat.find_spec hex
    refine ⟨i, {y | node r (i + 1) < eN y} ∩ {y | ∀ k, i = k + 1 → eN y < node r k}, ?_,
      ⟨(nr (Nat.lt_succ_self i)).trans_le h1, fun k hk => not_le.1 (Nat.find_min hex
        (by omega))⟩, fun y hy => ?_⟩
    · refine (isOpen_lt continuous_const continuous_eN).inter ?_
      rcases hik : i with - | k
      · convert isOpen_univ using 1
        ext y; simp
      · convert isOpen_lt continuous_eN (continuous_const (y := node r k)) using 1
        ext y; simp
    · by_cases h2 : node r i ≤ eN y
      · refine Or.inl ?_
        have h3 := hy.2
        rcases hik : i with - | k
        · rw [hik] at h2; exact h2
        · rw [hik] at h2; exact ⟨h2, (h3 k hik).le⟩
      · exact Or.inr ⟨le_of_lt hy.1, (not_le.1 h2).le⟩

/-! ### The target map -/

namespace SphereSystem

variable {h : Sp 3 → Sp 3} {b M : ℝ}

/-- The maps on the pieces. -/
noncomputable def tgtf (Z : SphereSystem h b M) (R : ℕ → ℝ) : ℕ → Sp 3 → Sp 3
  | 0 => Z.ψs
  | k + 1 => fun y => radial (aff 1 2 (R (k + 1)) (R k)) (Z.ψ k y)

/-- The lower constants. -/
noncomputable def tgtℓ (Z : SphereSystem h b M) (R : ℕ → ℝ) : ℕ → ℝ
  | 0 => Z.Ds⁻¹
  | k + 1 => R (k + 1) * (Z.D k)⁻¹

/-- The upper constants. -/
noncomputable def tgtL (Z : SphereSystem h b M) (R : ℕ → ℝ) : ℕ → ℝ
  | 0 => Z.Ds
  | k + 1 => R k * Z.D k

section Target

variable (Z : SphereSystem h b M) (hS : ∀ k, Z.S (k + 1) ⊆ inner (Z.S k))

include hS in
theorem inner_anti {i j : ℕ} (hij : i ≤ j) : inner (Z.S j) ⊆ inner (Z.S i) := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact (Z.inner_succ_subset hS j).trans ih

include hS in
theorem S_subset_piece (j : ℕ) : Z.S j ⊆ Z.piece j ∩ Z.piece (j + 1) := by
  intro x hx
  have h1 : x ∉ inner (Z.S j) := fun h' => h'.1 hx
  refine ⟨?_, Or.inr hx, fun h' => h1 (Z.inner_succ_subset hS j h')⟩
  rcases j with - | j
  · exact h1
  · exact ⟨Or.inl (hS j hx), h1⟩

theorem notMem_inner_of_piece {j : ℕ} {x : Sp 3} (hx : x ∈ Z.piece j) : x ∉ inner (Z.S j) := by
  rcases j with - | j
  · exact hx
  · exact hx.2

theorem mem_S_of_piece {j : ℕ} {x : Sp 3} (hx : x ∈ Z.piece j) (hx' : x ∈ Z.piece (j + 1)) :
    x ∈ Z.S j := hx'.1.resolve_left (Z.notMem_inner_of_piece hx)

theorem eN_ψ_out {k : ℕ} {x : Sp 3} (hx : x ∈ Z.S k) : eN (Z.ψ k x) = 2 := by
  have : Z.ψ k x ∈ sph 2 := by rw [← Z.ψ_out k]; exact ⟨x, hx, rfl⟩
  exact this

theorem eN_ψ_in {k : ℕ} {x : Sp 3} (hx : x ∈ Z.S (k + 1)) : eN (Z.ψ k x) = 1 := by
  have : Z.ψ k x ∈ sph 1 := by rw [← Z.ψ_in k]; exact ⟨x, hx, rfl⟩
  exact this

include hS in
theorem volume_S (k : ℕ) : volume (Z.S k) = 0 := by
  refine (Z.ψ_lip k).volume_null (Z.D_one k) (fun x hx => (Z.S_subset_piece hS k hx).2) ?_
  rw [Z.ψ_out k]; exact volume_sph 2

include hS in
theorem null_piece (j : ℕ) : volume (Z.piece j \ interior (Z.piece j)) = 0 := by
  rcases j with - | k
  · refine measure_mono_null (t := Z.S 0) (fun x hx => ?_) (Z.volume_S hS 0)
    by_contra hne
    refine hx.2 (mem_interior.2 ⟨outer (Z.S 0), fun y hy => ?_, isOpen_outer (Z.isClosed_S 0), ?_⟩)
    · rw [← compl_inner_union] at hy; exact fun h' => hy (Or.inl h')
    · rw [← compl_inner_union]; exact fun h' => h'.elim hx.1 hne
  · refine measure_mono_null (t := Z.S k ∪ Z.S (k + 1)) (fun x hx => ?_)
      (measure_union_null (Z.volume_S hS k) (Z.volume_S hS (k + 1)))
    by_contra hne
    rw [mem_union, not_or] at hne
    refine hx.2 (mem_interior.2 ⟨inner (Z.S k) ∩ outer (Z.S (k + 1)), fun y hy => ⟨Or.inl hy.1, ?_⟩,
      (isOpen_inner (Z.isClosed_S k)).inter (isOpen_outer (Z.isClosed_S (k + 1))),
      hx.1.1.resolve_right hne.1, ?_⟩)
    · have h1 := hy.2
      rw [← compl_inner_union] at h1; exact fun h' => h1 (Or.inl h')
    · rw [← compl_inner_union]; exact fun h' => h'.elim hx.1.2 hne.2

include hS in
theorem targetLayers {R : ℕ → ℝ} (hR : Halving R) (h0 : ∀ y ∈ Z.S 0, eN y < 93 / 100) :
    Layers Z.piece (Z.tgtf R) R (Z.tgtℓ R) (Z.tgtL R) (93 / 100) := by
  have hann : ∀ k, ∀ y ∈ Z.piece (k + 1), eN (Z.ψ k y) ∈ Icc (1 : ℝ) 2 := by
    intro k y hy
    have : Z.ψ k y ∈ annulus 1 2 := by rw [← Z.ψ_image k]; exact ⟨y, hy, rfl⟩
    exact this
  have hRlt : ∀ k, R (k + 1) < R k := fun k => hR.anti (Nat.lt_succ_self k)
  refine ⟨hR.anti, hR.pos, hR.lim, Z.isClosed_piece, Z.null_piece hS, fun j => ?_, fun j => ?_, ?_,
    fun k => ?_, fun i j hij x hi hj => ?_, fun j x hx hx' => ?_, fun j x hx he => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · rcases j with - | k
    · exact inv_pos.2 (by linarith [Z.Ds_one])
    · exact mul_pos (hR.pos _) (inv_pos.2 (by linarith [Z.D_one k]))
  · rcases j with - | k
    · exact Z.ψs_lip
    · have hb : Bi (R (k + 1)) (R k) (radial (aff 1 2 (R (k + 1)) (R k)))
          {z | eN z ∈ Icc (1 : ℝ) 2} := by
        have a1 := hR.succ k
        have a2 := hR.pos (k + 1)
        exact radial_aff_bi one_pos one_lt_two (hRlt k) a2.le (by linarith) (by linarith)
          (by linarith) (by linarith)
      intro x hx y hy
      have h1 := Z.ψ_lip k x hx y hy
      have h2 := hb _ (hann k x hx) _ (hann k y hy)
      have a2 := hR.pos (k + 1)
      have a3 := hR.pos k
      change R (k + 1) * (Z.D k)⁻¹ * _ ≤ eN (radial _ (Z.ψ k x) - radial _ (Z.ψ k y)) ∧
        eN (radial _ (Z.ψ k x) - radial _ (Z.ψ k y)) ≤ R k * Z.D k * _
      constructor
      · calc R (k + 1) * (Z.D k)⁻¹ * eN (x - y) = R (k + 1) * ((Z.D k)⁻¹ * eN (x - y)) := by ring
          _ ≤ R (k + 1) * eN (Z.ψ k x - Z.ψ k y) := by gcongr; exact h1.1
          _ ≤ _ := h2.1
      · calc _ ≤ R k * eN (Z.ψ k x - Z.ψ k y) := h2.2
          _ ≤ R k * (Z.D k * eN (x - y)) := by gcongr; exact h1.2
          _ = _ := by ring
  · rw [hR.zero]; exact Z.ψs_image
  · have h1 : Z.tgtf R (k + 1) = radial (aff 1 2 (R (k + 1)) (R k)) ∘ Z.ψ k := rfl
    rw [h1, image_comp]
    change _ '' (Z.ψ k '' gap (Z.S k) (Z.S (k + 1))) = _
    rw [Z.ψ_image k]
    exact radial_aff_image one_pos one_lt_two (hR.pos _) (hRlt k)
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    have h1 : x ∈ inner (Z.S m) := by
      rcases hj.1 with h2 | h2
      · exact Z.inner_succ_subset hS m h2
      · exact hS m h2
    exact Z.notMem_inner_of_piece hi (Z.inner_anti hS (by omega) h1)
  · have hxS := Z.mem_S_of_piece hx hx'
    have e2 : Z.tgtf R (j + 1) x = (R j / 2) • Z.ψ j x :=
      radial_apply_of_eq (Z.eN_ψ_out hxS) (aff_right one_lt_two _ _)
    rw [e2]
    rcases j with - | k
    · rw [Z.ψ_zero x hxS, hR.zero, smul_smul]
      norm_num
      rfl
    · have e1 : Z.tgtf R (k + 1) x = (R (k + 1) / 1) • Z.ψ k x :=
        radial_apply_of_eq (Z.eN_ψ_in hxS) (aff_left _ _ _ _)
      rw [e1, Z.ψ_succ k x hxS, smul_smul]
      congr 1; ring
  · refine (Z.S_subset_piece hS j ?_).2
    rcases j with - | k
    · have h1 : (4 : ℝ) • Z.ψs x ∈ sph 2 := by
        change eN _ = 2
        have he' : eN (Z.ψs x) = R 0 := he
        rw [eN_smul, he', hR.zero, abs_of_pos (by norm_num)]; norm_num
      rw [← Z.ψ_out 0] at h1
      obtain ⟨y, hy, hye⟩ := h1
      rw [Z.ψ_zero y hy] at hye
      have h2 : Z.ψs y = Z.ψs x := smul_right_injective _ (by norm_num : (4 : ℝ) ≠ 0) hye
      rwa [← Z.ψs_injOn (fun h' => h'.1 hy) hx h2]
    · have h1 := hann k x hx
      have h2 : eN (Z.tgtf R (k + 1) x) = aff 1 2 (R (k + 1)) (R k) (eN (Z.ψ k x)) := by
        refine eN_radial (by linarith [h1.1]) ?_
        have h3 : aff 1 2 (R (k + 1)) (R k) (eN (Z.ψ k x)) ∈ Icc (R (k + 1)) (R k) := by
          rw [← aff_image one_lt_two (hRlt k)]; exact ⟨_, h1, rfl⟩
        exact (hR.pos _).le.trans h3.1
      rw [h2, aff] at he
      have h3 : (R k - R (k + 1)) * (eN (Z.ψ k x) - 1) = 0 := by
        have : (R k - R (k + 1)) / (2 - 1) = R k - R (k + 1) := by norm_num
        rw [this] at he; linarith
      have h4 : eN (Z.ψ k x) = 1 := by
        rcases mul_eq_zero.1 h3 with h5 | h5
        · linarith [hRlt k]
        · linarith
      have h5 : Z.ψ k x ∈ Z.ψ k '' Z.S (k + 1) := by rw [Z.ψ_in k]; exact h4
      obtain ⟨y, hy, hye⟩ := h5
      rwa [← Z.ψ_injOn k (Z.S_subset_piece hS (k + 1) hy).1 hx hye]
  · obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hx
    have hex : ∃ i, x ∉ inner (Z.S i) := ⟨j₀, Z.notMem_inner_of_piece hj₀⟩
    classical
    have hsplit : ∀ i, ∀ y, y ∉ inner (Z.S (i + 1)) → (∀ k, i = k + 1 → y ∈ inner (Z.S k)) →
        y ∈ Z.piece i ∪ Z.piece (i + 1) := by
      intro i y h1 h2
      by_cases h3 : y ∈ inner (Z.S i)
      · exact Or.inr (mem_piece_succ h3 h1)
      · refine Or.inl ?_
        rcases i with - | k
        · exact h3
        · exact mem_piece_succ (h2 k rfl) h3
    have h1 : x ∉ inner (Z.S (Nat.find hex)) := Nat.find_spec hex
    have hout : x ∈ outer (Z.S (Nat.find hex + 1)) := by
      rw [← compl_inner_union]
      rintro (h' | h')
      · exact h1 (Z.inner_succ_subset hS _ h')
      · exact h1 (hS _ h')
    have hout' : ∀ i, ∀ y ∈ outer (Z.S i), y ∉ inner (Z.S i) := fun i y hy h' => by
      rw [← compl_inner_union] at hy; exact hy (Or.inl h')
    rcases hi : Nat.find hex with - | k
    · rw [hi] at hout
      exact ⟨0, outer (Z.S 1), isOpen_outer (Z.isClosed_S 1), hout, fun y hy =>
        hsplit 0 y (hout' 1 y hy) fun k hk => absurd hk (by omega)⟩
    · rw [hi] at hout
      have h2 : x ∈ inner (Z.S k) := not_not.1 (Nat.find_min hex (m := k) (by omega))
      refine ⟨k + 1, inner (Z.S k) ∩ outer (Z.S (k + 2)), (isOpen_inner (Z.isClosed_S k)).inter
        (isOpen_outer (Z.isClosed_S (k + 2))), ⟨h2, hout⟩, fun y hy =>
        hsplit (k + 1) y (hout' (k + 2) y hy.2) fun k' hk' => ?_⟩
      obtain rfl : k' = k := by omega
      exact hy.1
  · refine ⟨not_mem_inner_of_far (ρ := 93 / 100) (by norm_num) h0 (le_of_lt hx), ?_⟩
    exact Z.ψs_id x (le_of_lt hx)

end Target

end SphereSystem

end DetCofPos
