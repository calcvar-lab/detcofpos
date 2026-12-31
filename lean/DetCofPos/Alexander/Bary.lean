import DetCofPos.Alexander.Lens
import DetCofPos.Alexander.Arc

/-!
# The barycentre of a simplex and its coordinate

`σ` is a simplex of `K`. `bar σ` is its barycentre and `beta K σ x` is `#σ` times the smallest
barycentric coordinate of `x` at the vertices of `σ`. This is the coordinate of `x` at `bar σ` in
the stellar subdivision of `K` at `bar σ`, but no subdivision is built.

* `star K σ` is the union of the simplices that contain `σ`, and `link K σ` is the part of it where
  `beta K σ` vanishes. For a vertex this is the usual link. In general it is the join of the
  boundary of `σ` and of the usual link of `σ`.
* `mem_star_iff`: the star is the cone over the link, with vertex `bar σ`.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `#σ` times the smallest coordinate at the vertices of `σ`. -/
noncomputable def beta (K : SimplicialComplex ℝ E) (σ : Finset E) (x : E) : ℝ :=
  if h : σ.Nonempty then (σ.card : ℝ) * σ.inf' h (coord K x) else 0

/-- The barycentre. -/
noncomputable def bar (σ : Finset E) : E := ∑ v ∈ σ, (σ.card : ℝ)⁻¹ • v

variable {K F : SimplicialComplex ℝ E} {σ s t : Finset E} {x y : E}

theorem beta_le {v : E} (hv : v ∈ σ) : beta K σ x ≤ σ.card * coord K x v := by
  rw [beta, dif_pos ⟨v, hv⟩]
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hv) (Nat.cast_nonneg _)

theorem exists_beta (hσ : σ.Nonempty) (x : E) : ∃ v ∈ σ, beta K σ x = σ.card * coord K x v := by
  obtain ⟨v, hv, e⟩ := Finset.exists_mem_eq_inf' hσ (coord K x)
  exact ⟨v, hv, by rw [beta, dif_pos hσ, e]⟩

theorem beta_eq {v : E} (hv : v ∈ σ) (h : ∀ u ∈ σ, coord K x v ≤ coord K x u) :
    beta K σ x = σ.card * coord K x v := by
  obtain ⟨u, hu, e⟩ := exists_beta (K := K) ⟨v, hv⟩ x
  refine le_antisymm (beta_le hv) ?_
  rw [e]
  exact mul_le_mul_of_nonneg_left (h u hu) (Nat.cast_nonneg _)

theorem beta_nonneg (K : SimplicialComplex ℝ E) (σ : Finset E) (x : E) : 0 ≤ beta K σ x := by
  rcases σ.eq_empty_or_nonempty with h | h
  · rw [beta, dif_neg (by simp [h])]
  · obtain ⟨u, -, e⟩ := exists_beta (K := K) h x
    rw [e]
    exact mul_nonneg (Nat.cast_nonneg _) (coord_nonneg K x u)

theorem beta_zero {v : E} (hv : v ∈ σ) (h : coord K x v = 0) : beta K σ x = 0 :=
  le_antisymm (by simpa [h] using beta_le (K := K) (x := x) hv) (beta_nonneg K σ x)

/-- `beta` vanishes on the simplices that do not contain `σ`. -/
theorem beta_zero_of_not_subset (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E))
    (h : ¬ σ ⊆ s) : beta K σ x = 0 := by
  obtain ⟨v, hv, hvs⟩ := Finset.not_subset.1 h
  exact beta_zero hv (coord_eq_zero hs hx hvs)

theorem beta_lip {R : ℝ} (hc : Ctrl K R s) (hs : s ∈ K.faces) (hx : x ∈ convexHull ℝ (s : Set E))
    (hy : y ∈ convexHull ℝ (s : Set E)) : |beta K σ x - beta K σ y| ≤ s.card * R * ‖x - y‖ := by
  classical
  have h0 := (hc x hx y hy).2
  have hsum : 0 ≤ ∑ v ∈ s, |coord K x v - coord K y v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcard : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  by_cases hσs : σ ⊆ s
  · rcases σ.eq_empty_or_nonempty with h | h
    · simp only [beta, h, Finset.not_nonempty_empty, dif_neg, not_false_eq_true, sub_self, abs_zero]
      rw [mul_assoc]
      exact mul_nonneg hcard (hsum.trans h0)
    · have key : ∀ x' y' : E, ∑ v ∈ s, |coord K x' v - coord K y' v| ≤ R * ‖x - y‖ →
          beta K σ x' - beta K σ y' ≤ s.card * R * ‖x - y‖ := by
        intro x' y' h1
        obtain ⟨u, hu, e⟩ := exists_beta (K := K) h y'
        have h2 := beta_le (K := K) (x := x') hu
        have h3 := Finset.single_le_sum (f := fun v => |coord K x' v - coord K y' v|)
          (fun _ _ => abs_nonneg _) (hσs hu)
        have h4 : coord K x' u - coord K y' u ≤ R * ‖x - y‖ :=
          (le_abs_self _).trans (h3.trans h1)
        have h5 : (σ.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card hσs
        have h6 : 0 ≤ R * ‖x - y‖ := hsum.trans h0
        calc beta K σ x' - beta K σ y' ≤ σ.card * (coord K x' u - coord K y' u) := by
              rw [e]; linarith
          _ ≤ σ.card * (R * ‖x - y‖) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
          _ ≤ s.card * (R * ‖x - y‖) := mul_le_mul_of_nonneg_right h5 h6
          _ = _ := by ring
      have h7 := key x y h0
      have h8 := key y x (by
        rw [show ∑ v ∈ s, |coord K y v - coord K x v| = ∑ v ∈ s, |coord K x v - coord K y v| from
          Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
        exact h0)
      exact abs_le.2 ⟨by linarith, h7⟩
  · rw [beta_zero_of_not_subset hs hx hσs, beta_zero_of_not_subset hs hy hσs, sub_self, abs_zero,
      mul_assoc]
    exact mul_nonneg hcard (hsum.trans h0)

/-! ### The barycentre -/

open Classical in
theorem isWeight_bar (hσ : σ.Nonempty) :
    IsWeight σ (fun v => if v ∈ σ then (σ.card : ℝ)⁻¹ else 0) (bar σ) := by
  have h0 : (σ.card : ℝ) ≠ 0 := by exact_mod_cast hσ.card_pos.ne'
  refine ⟨fun v => ?_, fun v hv => if_neg hv, ?_, ?_⟩
  · split_ifs <;> positivity
  · rw [Finset.sum_congr rfl fun v hv => if_pos hv, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ h0]
  · rw [bar]
    exact Finset.sum_congr rfl fun v hv => by rw [if_pos hv]

theorem bar_mem (hσ : σ.Nonempty) : bar σ ∈ convexHull ℝ (σ : Set E) := (isWeight_bar hσ).mem

theorem coord_bar (hσ : σ ∈ K.faces) {v : E} (hv : v ∈ σ) :
    coord K (bar σ) v = (σ.card : ℝ)⁻¹ := by
  classical
  rw [coord_eq hσ (isWeight_bar (K.nonempty_of_mem_faces hσ))]
  exact if_pos hv

/-! ### Star and link -/

/-- The closed star of `σ`. -/
def star (K : SimplicialComplex ℝ E) (σ : Finset E) : Set E :=
  {x | ∃ s ∈ K.faces, σ ⊆ s ∧ x ∈ convexHull ℝ (s : Set E)}

/-- The part of the star opposite to `bar σ`. -/
def link (K : SimplicialComplex ℝ E) (σ : Finset E) : Set E :=
  {x | ∃ s ∈ K.faces, σ ⊆ s ∧ ∃ t ∈ K.faces, t ⊆ s ∧ ¬ σ ⊆ t ∧ x ∈ convexHull ℝ (t : Set E)}

theorem link_subset_star : link K σ ⊆ star K σ := fun _ ⟨s, hs, hσ, _, _, hts, _, hx⟩ =>
  ⟨s, hs, hσ, hull_mono hts hx⟩

theorem star_subset : star K σ ⊆ K.space := fun _ ⟨s, hs, _, hx⟩ =>
  SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx⟩

theorem star_mono (hF : F.faces ⊆ K.faces) : star F σ ⊆ star K σ :=
  fun _ ⟨s, hs, h⟩ => ⟨s, hF hs, h⟩

theorem link_mono (hF : F.faces ⊆ K.faces) : link F σ ⊆ link K σ :=
  fun _ ⟨s, hs, h, t, ht, h'⟩ => ⟨s, hF hs, h, t, hF ht, h'⟩

theorem beta_link {k : E} (hk : k ∈ link K σ) : beta K σ k = 0 := by
  obtain ⟨_, _, _, t, ht, _, h, hk⟩ := hk
  exact beta_zero_of_not_subset ht hk h

theorem beta_join (hσ : σ ∈ K.faces) {k : E} (hk : k ∈ link K σ) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) : beta K σ ((1 - r) • bar σ + r • k) = 1 - r := by
  have hne := K.nonempty_of_mem_faces hσ
  have hc : (σ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  obtain ⟨v, hv, e⟩ := exists_beta (K := K) hne k
  rw [beta_link hk] at e
  have e : coord K k v = 0 := (mul_eq_zero.1 e.symm).resolve_left hc
  obtain ⟨s, hs, hσs, hks⟩ := link_subset_star hk
  have hcomb : ∀ u ∈ σ, coord K ((1 - r) • bar σ + r • k) u =
      (1 - r) * (σ.card : ℝ)⁻¹ + r * coord K k u := fun u hu => by
    rw [coord_combo hs (hull_mono hσs (bar_mem hne)) hks (by linarith) h0 (by ring),
      coord_bar hσ hu]
  rw [beta_eq hv fun u hu => ?_, hcomb v hv, e]
  · field_simp; ring
  · rw [hcomb v hv, hcomb u hu, e]
    nlinarith [mul_nonneg h0 (coord_nonneg K k u)]

/-- A point of a simplex `s ⊇ σ` is `bar σ`, or lies on a segment from `bar σ` to a point of a face
of `s` that does not contain `σ`. -/
theorem split_at_bar (hs : s ∈ K.faces) (hσn : σ.Nonempty) (hσs : σ ⊆ s)
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    (beta K σ x = 1 ∧ x = bar σ) ∨ (beta K σ x < 1 ∧ ∃ t ∈ K.faces, t ⊆ s ∧ ¬ σ ⊆ t ∧
      ∃ k ∈ convexHull ℝ (t : Set E), x = beta K σ x • bar σ + (1 - beta K σ x) • k) := by
  classical
  have hc : (0 : ℝ) < σ.card := by exact_mod_cast hσn.card_pos
  have hw := coord_weight hs hx
  set b := beta K σ x with hb
  -- the weights of `x - b • bar σ`
  set w : E → ℝ := fun u => coord K x u - b * (if u ∈ σ then (σ.card : ℝ)⁻¹ else 0) with hwdef
  have w0 : ∀ u, 0 ≤ w u := fun u => by
    simp only [hwdef]
    split_ifs with h
    · have := beta_le (K := K) (x := x) h
      rw [← div_eq_mul_inv, sub_nonneg, div_le_iff₀ hc, mul_comm]; exact this
    · simpa using coord_nonneg K x u
  have hbw := isWeight_bar hσn
  have hbs := hbw.mono hσs
  have wsum : ∑ u ∈ s, w u = 1 - b := by
    simp only [hwdef]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.sum, hbs.sum, mul_one]
  have wbar : ∑ u ∈ s, w u • u = x - b • bar σ := by
    simp only [hwdef, sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hw.bary, hbs.bary]
  have hb1 : 0 ≤ 1 - b := wsum ▸ Finset.sum_nonneg fun u _ => w0 u
  rcases hb1.eq_or_lt with h | h
  · left
    have h1 : ∀ u ∈ s, w u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ => w0 u).1 (wsum.trans h.symm)
    rw [Finset.sum_eq_zero fun u hu => by rw [h1 u hu, zero_smul]] at wbar
    have h2 : b = 1 := by linarith
    refine ⟨h2, ?_⟩
    rw [sub_eq_zero.1 wbar.symm, h2, one_smul]
  · right
    obtain ⟨v, hv, e⟩ := exists_beta (K := K) hσn x
    have hv0 : w v = 0 := by
      simp only [hwdef, if_pos hv, hb, e]; field_simp; ring
    have hsum' : ∑ u ∈ s.erase v, w u = 1 - b := by
      rw [← wsum, ← Finset.sum_erase_add _ _ (hσs hv), hv0, add_zero]
    have hbar' : ∑ u ∈ s.erase v, w u • u = x - b • bar σ := by
      rw [← wbar, ← Finset.sum_erase_add _ _ (hσs hv), hv0, zero_smul, add_zero]
    have hne' : (s.erase v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro h'
      rw [h', Finset.sum_empty] at hsum'; linarith
    refine ⟨by linarith, s.erase v, K.down_closed hs (Finset.erase_subset _ _) hne',
      Finset.erase_subset _ _, fun h' => Finset.notMem_erase v s (h' hv),
      (1 - b)⁻¹ • (x - b • bar σ), ?_, ?_⟩
    · rw [← hbar', Finset.smul_sum]
      simp only [smul_smul]
      refine (convex_convexHull ℝ _).sum_mem (fun u _ => ?_) ?_ fun u hu =>
        subset_convexHull ℝ _ (Finset.mem_coe.2 hu)
      · exact mul_nonneg (inv_nonneg.2 hb1) (w0 u)
      · rw [← Finset.mul_sum, hsum', inv_mul_cancel₀ h.ne']
    · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]; module

/-- The star is the cone over the link. -/
theorem mem_star_iff (hσ : σ ∈ K.faces) (hne : (link K σ).Nonempty) {x : E} :
    x ∈ star K σ ↔ ∃ r ∈ Icc (0 : ℝ) 1, ∃ k ∈ link K σ, x = (1 - r) • bar σ + r • k := by
  have hσn := K.nonempty_of_mem_faces hσ
  constructor
  · rintro ⟨s, hs, hσs, hx⟩
    rcases split_at_bar hs hσn hσs hx with ⟨-, e⟩ | ⟨h1, t, ht, hts, hσt, k, hk, e⟩
    · obtain ⟨k, hk⟩ := hne
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, k, hk, by rw [e]; simp⟩
    · refine ⟨1 - beta K σ x, ⟨by linarith, by linarith [beta_nonneg K σ x]⟩, k,
        ⟨s, hs, hσs, t, ht, hts, hσt, hk⟩, ?_⟩
      rwa [sub_sub_cancel]
  · rintro ⟨r, ⟨h0, h1⟩, k, ⟨s, hs, hσs, t, -, hts, -, hk⟩, rfl⟩
    exact ⟨s, hs, hσs, convex_convexHull ℝ _ (hull_mono hσs (bar_mem hσn)) (hull_mono hts hk)
      (by linarith) h0 (by ring)⟩

theorem mem_link_of_beta (hσ : σ ∈ K.faces) (hne : (link K σ).Nonempty) (hx : x ∈ star K σ)
    (h : beta K σ x = 0) : x ∈ link K σ := by
  obtain ⟨r, ⟨r0, r1⟩, k, hk, rfl⟩ := (mem_star_iff hσ hne).1 hx
  rw [beta_join hσ hk r0 r1] at h
  have : r = 1 := by linarith
  subst this
  simpa using hk

theorem mem_star_of_beta (hF : F.faces ⊆ K.faces) (hx : x ∈ F.space) (h : beta K σ x ≠ 0) :
    x ∈ star F σ := by
  obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 hx
  by_cases hw : σ ⊆ s
  · exact ⟨s, hs, hw, hx⟩
  · exact absurd (beta_zero_of_not_subset (hF hs) hx hw) h

end DetCofPos.Alexander
