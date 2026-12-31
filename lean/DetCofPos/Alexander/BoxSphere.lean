import DetCofPos.Alexander.VertexLink
import DetCofPos.Alexander.VertexCut

/-!
# The boundary of a box is a triangulated sphere

Tools for Step 4 of Section 4 of [Alex].

* `isSphCx_boxBd`: if the upper face of a box and the union of its five other faces are subcomplexes
  of `T`, the boundary of the box is a triangulated sphere in `T`. The two charts are explicit.
* `boxGauge o ρ p`: the gauge of the box, seen from an interior point `p`. The box is the set where
  it is at most one, and its boundary is the set where it is equal to one.
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

variable {T : SimplicialComplex ℝ (Sp 3)} {o ρ p : Sp 3}

/-! ### The unit disc and the square -/

/-- The point of `Dbl ℝ` given by a point of the plane. The square is sent onto the unit disc. -/
noncomputable def sqd (s t : ℝ) : Dbl ℝ := pt ((s + t) / 2) ((s - t) / 2)

theorem abs_add_abs (a b : ℝ) : |a| + |b| = max |a + b| |a - b| := by
  refine le_antisymm ?_ (max_le (abs_add_le _ _) (abs_sub _ _))
  have a1 := le_abs_self (a + b)
  have a2 := neg_abs_le (a + b)
  have a3 := le_abs_self (a - b)
  have a4 := neg_abs_le (a - b)
  rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases b with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
    rw [h1, h2] <;>
    first
    | exact le_max_of_le_left (by linarith)
    | exact le_max_of_le_right (by linarith)

theorem norm_sqd (s t : ℝ) : ‖sqd s t‖ = max |s| |t| := by
  rw [sqd, norm_dbl, pt_fst, pt_snd, Real.norm_eq_abs, abs_add_abs]
  congr 1 <;> congr 1 <;> ring

theorem sqd_inj {s t s' t' : ℝ} (h : sqd s t = sqd s' t') : s = s' ∧ t = t' := by
  have h1 : (s + t) / 2 = (s' + t') / 2 := congrArg (fun q : Dbl ℝ => q.fst) h
  have h2 : (s - t) / 2 = (s' - t') / 2 := congrArg (fun q : Dbl ℝ => q.snd) h
  constructor <;> linarith

theorem sqd_surj (w : Dbl ℝ) : sqd (w.fst + w.snd) (w.fst - w.snd) = w :=
  dbl_ext (by rw [sqd, pt_fst]; ring) (by rw [sqd, pt_snd]; ring)

theorem continuousOn_sqd {X : Set (Sp 3)} {f g : Sp 3 → ℝ} (hf : ContinuousOn f X)
    (hg : ContinuousOn g X) : ContinuousOn (fun x => sqd (f x) (g x)) X :=
  continuous_pt.comp_continuousOn
    (((hf.add hg).div_const 2).prodMk ((hf.sub hg).div_const 2))

/-! ### Normalised coordinates -/

/-- The normalised coordinates in a box. -/
noncomputable def nc (o ρ : Sp 3) (k : Fin 3) (x : Sp 3) : ℝ := (x k - o k) / ρ k

theorem continuous_nc (o ρ : Sp 3) (k : Fin 3) : Continuous (nc o ρ k) := by unfold nc; fun_prop

theorem mem_box_iff_nc (hρ : ∀ k, 0 < ρ k) {x : Sp 3} :
    x ∈ box o ρ Finset.univ ↔ ∀ k, |nc o ρ k x| ≤ 1 := by
  constructor
  · rintro ⟨h, -⟩ k
    rw [nc, abs_div, abs_of_pos (hρ k), div_le_one (hρ k)]
    exact h k (Finset.mem_univ k)
  · intro h
    refine ⟨fun k _ => ?_, fun k hk => absurd (Finset.mem_univ k) hk⟩
    have := h k
    rwa [nc, abs_div, abs_of_pos (hρ k), div_le_one (hρ k)] at this

theorem mem_side_iff_nc (hρ : ∀ k, 0 < ρ k) {x : Sp 3} {k : Fin 3} {ε : Bool} :
    x ∈ side o ρ k ε ↔ x ∈ box o ρ Finset.univ ∧ nc o ρ k x = sg ε := by
  refine and_congr_right fun _ => ?_
  rw [nc, div_eq_iff (hρ k).ne']
  constructor <;> intro h <;> linarith

/-- The point with given normalised coordinates. -/
noncomputable def ofNc (o ρ u : Sp 3) : Sp 3 := fun k => o k + ρ k * u k

theorem nc_ofNc (hρ : ∀ k, 0 < ρ k) (u : Sp 3) (k : Fin 3) : nc o ρ k (ofNc o ρ u) = u k := by
  change (o k + ρ k * u k - o k) / ρ k = u k
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hρ k).ne']

theorem eq_of_nc (hρ : ∀ k, 0 < ρ k) {x y : Sp 3} (h : ∀ k, nc o ρ k x = nc o ρ k y) : x = y := by
  funext k
  have := h k
  rw [nc, nc, div_left_inj' (hρ k).ne'] at this
  linarith

/-! ### The two charts -/

/-- The union of the faces of a box, except the upper one. -/
def boxRest (o ρ : Sp 3) : Set (Sp 3) := {x | ∃ k ε, (k, ε) ≠ (2, true) ∧ x ∈ side o ρ k ε}

theorem mem_boxRest_iff (hρ : ∀ k, 0 < ρ k) {x : Sp 3} :
    x ∈ boxRest o ρ ↔ x ∈ box o ρ Finset.univ ∧
      (nc o ρ 2 x = -1 ∨ max |nc o ρ 0 x| |nc o ρ 1 x| = 1) := by
  constructor
  · rintro ⟨k, ε, hne, hx⟩
    obtain ⟨hb, e⟩ := (mem_side_iff_nc hρ).1 hx
    have b := (mem_box_iff_nc hρ).1 hb
    have hs : |sg ε| = 1 := by rcases sg_cases ε with h | h <;> rw [h] <;> simp
    refine ⟨hb, ?_⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · right
      rw [e, hs, max_eq_left (b 1)]
    · right
      rw [e, hs, max_eq_right (b 0)]
    · left
      cases ε
      · rw [e]; simp [sg]
      · exact absurd rfl hne
  · rintro ⟨hb, h | h⟩
    · exact ⟨2, false, by decide, (mem_side_iff_nc hρ).2 ⟨hb, by rw [h]; simp [sg]⟩⟩
    · rcases max_choice |nc o ρ 0 x| |nc o ρ 1 x| with k | k
      · rw [k] at h
        rcases (abs_eq zero_le_one).1 h with h' | h'
        · exact ⟨0, true, by decide, (mem_side_iff_nc hρ).2 ⟨hb, by rw [h']; simp [sg]⟩⟩
        · exact ⟨0, false, by decide, (mem_side_iff_nc hρ).2 ⟨hb, by rw [h']; simp [sg]⟩⟩
      · rw [k] at h
        rcases (abs_eq zero_le_one).1 h with h' | h'
        · exact ⟨1, true, by decide, (mem_side_iff_nc hρ).2 ⟨hb, by rw [h']; simp [sg]⟩⟩
        · exact ⟨1, false, by decide, (mem_side_iff_nc hρ).2 ⟨hb, by rw [h']; simp [sg]⟩⟩

theorem boxBd_eq (o ρ : Sp 3) : boxBd o ρ = side o ρ 2 true ∪ boxRest o ρ := by
  ext x
  constructor
  · rintro ⟨k, ε, h⟩
    by_cases e : (k, ε) = (2, true)
    · left
      rw [Prod.mk.injEq] at e
      rw [← e.1, ← e.2]; exact h
    · exact Or.inr ⟨k, ε, e, h⟩
  · rintro (h | ⟨k, ε, -, h⟩)
    exacts [⟨2, true, h⟩, ⟨k, ε, h⟩]

/-- The chart of the upper face. -/
noncomputable def topMap (o ρ : Sp 3) (x : Sp 3) : Dbl ℝ := sqd (nc o ρ 0 x) (nc o ρ 1 x)

/-- The chart of the five other faces. The lateral faces are sent to a ring. -/
noncomputable def restMap (o ρ : Sp 3) (x : Sp 3) : Dbl ℝ :=
  sqd ((3 + nc o ρ 2 x) / 4 * nc o ρ 0 x) ((3 + nc o ρ 2 x) / 4 * nc o ρ 1 x)

theorem top_chart (hρ : ∀ k, 0 < ρ k) :
    ContinuousOn (topMap o ρ) (side o ρ 2 true) ∧ InjOn (topMap o ρ) (side o ρ 2 true) ∧
      topMap o ρ '' side o ρ 2 true = closedBall 0 1 := by
  refine ⟨continuousOn_sqd (continuous_nc o ρ 0).continuousOn (continuous_nc o ρ 1).continuousOn,
    ?_, Subset.antisymm ?_ fun w hw => ?_⟩
  · intro x hx y hy e
    obtain ⟨e0, e1⟩ := sqd_inj e
    have e2 : nc o ρ 2 x = nc o ρ 2 y := by
      rw [((mem_side_iff_nc hρ).1 hx).2, ((mem_side_iff_nc hρ).1 hy).2]
    refine eq_of_nc (o := o) hρ fun k => ?_
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    exacts [e0, e1, e2]
  · rintro _ ⟨x, hx, rfl⟩
    have b := (mem_box_iff_nc hρ).1 ((mem_side_iff_nc hρ).1 hx).1
    rw [mem_closedBall_zero_iff, topMap, norm_sqd]
    exact max_le (b 0) (b 1)
  · have hw1 := mem_closedBall_zero_iff.1 hw
    rw [← sqd_surj w, norm_sqd] at hw1
    refine ⟨ofNc o ρ ![w.fst + w.snd, w.fst - w.snd, 1],
      (mem_side_iff_nc hρ).2 ⟨(mem_box_iff_nc hρ).2 fun k => ?_, ?_⟩, ?_⟩
    · rw [nc_ofNc hρ]
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · exact (le_max_left _ _).trans hw1
      · exact (le_max_right _ _).trans hw1
      · simp
    · rw [nc_ofNc hρ]; simp [sg]
    · rw [topMap, nc_ofNc hρ, nc_ofNc hρ]
      exact sqd_surj w

theorem norm_restMap (hρ : ∀ k, 0 < ρ k) {x : Sp 3} (hx : x ∈ box o ρ Finset.univ) :
    ‖restMap o ρ x‖ = (3 + nc o ρ 2 x) / 4 * max |nc o ρ 0 x| |nc o ρ 1 x| := by
  have b := abs_le.1 ((mem_box_iff_nc hρ).1 hx 2)
  have hc : 0 ≤ (3 + nc o ρ 2 x) / 4 := by linarith
  rw [restMap, norm_sqd, abs_mul, abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc]

/-- The height of a point is given by the norm of its image. -/
theorem restMap_height (hρ : ∀ k, 0 < ρ k) {x : Sp 3} (hx : x ∈ boxRest o ρ) :
    nc o ρ 2 x = max (-1) (4 * ‖restMap o ρ x‖ - 3) := by
  obtain ⟨hb, h⟩ := (mem_boxRest_iff hρ).1 hx
  have b := (mem_box_iff_nc hρ).1 hb
  rw [norm_restMap hρ hb]
  rcases h with h | h
  · have : max |nc o ρ 0 x| |nc o ρ 1 x| ≤ 1 := max_le (b 0) (b 1)
    rw [h, max_eq_left (by linarith)]
  · have := abs_le.1 (b 2)
    rw [h, mul_one, max_eq_right (by linarith)]
    ring

theorem rest_chart (hρ : ∀ k, 0 < ρ k) :
    ContinuousOn (restMap o ρ) (boxRest o ρ) ∧ InjOn (restMap o ρ) (boxRest o ρ) ∧
      restMap o ρ '' boxRest o ρ = closedBall 0 1 := by
  have c2 := (continuous_nc o ρ 2).continuousOn (s := boxRest o ρ)
  refine ⟨continuousOn_sqd
    (((continuousOn_const.add c2).div_const 4).mul (continuous_nc o ρ 0).continuousOn)
    (((continuousOn_const.add c2).div_const 4).mul (continuous_nc o ρ 1).continuousOn),
    ?_, Subset.antisymm ?_ fun w hw => ?_⟩
  · intro x hx y hy e
    have e2 : nc o ρ 2 x = nc o ρ 2 y := by
      rw [restMap_height hρ hx, restMap_height hρ hy, e]
    obtain ⟨e0, e1⟩ := sqd_inj e
    rw [e2] at e0 e1
    have b := abs_le.1 ((mem_box_iff_nc hρ).1 ((mem_boxRest_iff hρ).1 hy).1 2)
    have c0 : (3 + nc o ρ 2 y) / 4 ≠ 0 := by
      have : 0 < (3 + nc o ρ 2 y) / 4 := by linarith
      exact this.ne'
    refine eq_of_nc (o := o) hρ fun k => ?_
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    exacts [mul_left_cancel₀ c0 e0, mul_left_cancel₀ c0 e1, e2]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hb, -⟩ := (mem_boxRest_iff hρ).1 hx
    have b := (mem_box_iff_nc hρ).1 hb
    have b2 := abs_le.1 (b 2)
    have m1 : max |nc o ρ 0 x| |nc o ρ 1 x| ≤ 1 := max_le (b 0) (b 1)
    have m0 : 0 ≤ max |nc o ρ 0 x| |nc o ρ 1 x| := le_max_of_le_left (abs_nonneg _)
    rw [mem_closedBall_zero_iff, norm_restMap hρ hb]
    nlinarith
  · have hw1 := mem_closedBall_zero_iff.1 hw
    rw [← sqd_surj w, norm_sqd] at hw1
    set s₀ := w.fst + w.snd with hs₀
    set t₀ := w.fst - w.snd with ht₀
    set ν := max |s₀| |t₀| with hν
    have ls : |s₀| ≤ ν := le_max_left _ _
    have lt : |t₀| ≤ ν := le_max_right _ _
    by_cases hc : ν ≤ 1 / 2
    · refine ⟨ofNc o ρ ![2 * s₀, 2 * t₀, -1], (mem_boxRest_iff hρ).2
        ⟨(mem_box_iff_nc hρ).2 fun k => ?_, Or.inl (by rw [nc_ofNc hρ]; simp)⟩, ?_⟩
      · rw [nc_ofNc hρ]
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl
        · change |2 * s₀| ≤ 1
          rw [abs_mul, abs_two]; linarith
        · change |2 * t₀| ≤ 1
          rw [abs_mul, abs_two]; linarith
        · simp
      · rw [restMap, nc_ofNc hρ, nc_ofNc hρ, nc_ofNc hρ, ← sqd_surj w]
        change sqd ((3 + -1) / 4 * (2 * s₀)) ((3 + -1) / 4 * (2 * t₀)) = sqd s₀ t₀
        congr 1 <;> ring
    · have ν0 : 0 < ν := by linarith
      refine ⟨ofNc o ρ ![s₀ / ν, t₀ / ν, 4 * ν - 3], (mem_boxRest_iff hρ).2
        ⟨(mem_box_iff_nc hρ).2 fun k => ?_, Or.inr ?_⟩, ?_⟩
      · rw [nc_ofNc hρ]
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl
        · change |s₀ / ν| ≤ 1
          rw [abs_div, abs_of_pos ν0, div_le_one ν0]; exact ls
        · change |t₀ / ν| ≤ 1
          rw [abs_div, abs_of_pos ν0, div_le_one ν0]; exact lt
        · change |4 * ν - 3| ≤ 1
          exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [nc_ofNc hρ, nc_ofNc hρ]
        change max |s₀ / ν| |t₀ / ν| = 1
        rw [abs_div, abs_div, abs_of_pos ν0, max_div_div_right ν0.le, ← hν, div_self ν0.ne']
      · rw [restMap, nc_ofNc hρ, nc_ofNc hρ, nc_ofNc hρ, ← sqd_surj w]
        change sqd ((3 + (4 * ν - 3)) / 4 * (s₀ / ν)) ((3 + (4 * ν - 3)) / 4 * (t₀ / ν)) = sqd s₀ t₀
        congr 1 <;> field_simp <;> ring

/-! ### The sphere -/

/-- Two subcomplexes of `T` are compared by their spaces. -/
theorem faces_sub_of_space {X Y : SimplicialComplex ℝ (Sp 3)} (hX : X.faces ⊆ T.faces)
    (hY : Y.faces ⊆ T.faces) (h : X.space ⊆ Y.space) : X.faces ⊆ Y.faces := fun _ hs =>
  mem_of_bar hY (hX hs) (h (bar_mem_space hs))

/-- **The boundary of a box is a triangulated sphere**, if its upper face and the union of its
other faces are subcomplexes of `T`. -/
theorem isSphCx_boxBd (hT : T.faces.Finite) (hρ : ∀ k, 0 < ρ k)
    {F D : SimplicialComplex ℝ (Sp 3)} (hF : F.faces ⊆ T.faces) (hD : D.faces ⊆ T.faces)
    (hFs : F.space = side o ρ 2 true) (hDs : D.space = boxRest o ρ) :
    ∃ Q, IsSphCx T Q ∧ Q.space = boxBd o ρ := by
  obtain ⟨ct, it, st⟩ := top_chart (o := o) hρ
  obtain ⟨cr, ir, sr⟩ := rest_chart (o := o) hρ
  rw [← hFs] at ct it st
  rw [← hDs] at cr ir sr
  have dF := isDiscCx_bdryCx hF (nonempty_sqChart_dbl (isCompact_space (hT.subset hF)) ct it st)
  have dD := isDiscCx_bdryCx hD (nonempty_sqChart_dbl (isCompact_space (hT.subset hD)) cr ir sr)
  -- the two boundaries are the upper rim
  have bF : ∀ x, x ∈ (bdryCx F).space ↔ x ∈ box o ρ Finset.univ ∧ nc o ρ 2 x = 1 ∧
      max |nc o ρ 0 x| |nc o ρ 1 x| = 1 := by
    intro x
    have top : x ∈ F.space ↔ x ∈ box o ρ Finset.univ ∧ nc o ρ 2 x = 1 := by
      rw [hFs, mem_side_iff_nc hρ]; simp [sg]
    constructor
    · intro hx
      have hxF := space_mono dF.bdSub hx
      have := (dF.mem_bdry_iff hT ct it st hxF).1 hx
      rw [topMap, norm_sqd] at this
      exact ⟨(top.1 hxF).1, (top.1 hxF).2, this⟩
    · rintro ⟨h1, h2, h3⟩
      have hxF := top.2 ⟨h1, h2⟩
      refine (dF.mem_bdry_iff hT ct it st hxF).2 ?_
      rw [topMap, norm_sqd]; exact h3
  have bD : ∀ x, x ∈ (bdryCx D).space ↔ x ∈ box o ρ Finset.univ ∧ nc o ρ 2 x = 1 ∧
      max |nc o ρ 0 x| |nc o ρ 1 x| = 1 := by
    intro x
    constructor
    · intro hx
      have hxD := space_mono dD.bdSub hx
      have := (dD.mem_bdry_iff hT cr ir sr hxD).1 hx
      rw [hDs] at hxD
      obtain ⟨hb, -⟩ := (mem_boxRest_iff hρ).1 hxD
      have b := (mem_box_iff_nc hρ).1 hb
      have b2 := abs_le.1 (b 2)
      have m1 : max |nc o ρ 0 x| |nc o ρ 1 x| ≤ 1 := max_le (b 0) (b 1)
      have m0 : 0 ≤ max |nc o ρ 0 x| |nc o ρ 1 x| := le_max_of_le_left (abs_nonneg _)
      rw [norm_restMap hρ hb] at this
      have e1 : max |nc o ρ 0 x| |nc o ρ 1 x| = 1 := by nlinarith
      rw [e1, mul_one] at this
      exact ⟨hb, by linarith, e1⟩
    · rintro ⟨h1, h2, h3⟩
      have hxD : x ∈ D.space := hDs ▸ (mem_boxRest_iff hρ).2 ⟨h1, Or.inr h3⟩
      refine (dD.mem_bdry_iff hT cr ir sr hxD).2 ?_
      rw [norm_restMap hρ h1, h2, h3]; norm_num
  have same : bdryCx F = bdryCx D := by
    have a1 := dF.bdSub.trans dF.sub
    have a2 := dD.bdSub.trans dD.sub
    exact SimplicialComplex.ext (Subset.antisymm
      (faces_sub_of_space a1 a2 fun x hx => (bD x).2 ((bF x).1 hx))
      (faces_sub_of_space a2 a1 fun x hx => (bF x).2 ((bD x).1 hx)))
  rw [← same] at dD
  refine ⟨joinCx T F D, isSphCx_join dF dD fun s hs hs' => ?_, ?_⟩
  · refine mem_of_bar (dF.bdSub.trans dF.sub) (hF hs) ((bF _).2 ?_)
    have h1 := bar_mem_space hs
    have h2 := bar_mem_space hs'
    rw [hFs, mem_side_iff_nc hρ] at h1
    rw [hDs, mem_boxRest_iff hρ] at h2
    have e : nc o ρ 2 (bar s) = 1 := by rw [h1.2]; simp [sg]
    refine ⟨h1.1, e, h2.2.resolve_left fun k => ?_⟩
    rw [e] at k; norm_num at k
  · rw [space_of_iff fun _ => mem_joinCx hF hD, hFs, hDs, boxBd_eq]

/-! ### The gauge of a box -/

/-- The gauge of a box, seen from the point `p`. -/
noncomputable def boxGauge (o ρ p x : Sp 3) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 × Bool => offFam o ρ p i x

theorem continuous_boxGauge (o ρ p : Sp 3) : Continuous (boxGauge o ρ p) :=
  Continuous.finset_sup'_apply _ fun i _ => by unfold offFam; fun_prop

theorem boxGauge_hom (x : Sp 3) {t : ℝ} (ht : 0 ≤ t) :
    boxGauge o ρ p (p + t • (x - p)) = t * boxGauge o ρ p x := by
  have h : ∀ i, offFam o ρ p i (p + t • (x - p)) = t * offFam o ρ p i x := by
    intro i
    unfold offFam
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left]
    ring
  unfold boxGauge
  simp only [h]
  exact (Finset.apply_sup'_eq_sup'_comp _ (fun a => t * a)
    fun a b => mul_max_of_nonneg a b ht).symm

variable {m : ℝ}

theorem mem_box_iff_gauge (hm : 0 < m) (hp : ∀ k, |p k - o k| + m ≤ ρ k) {x : Sp 3} :
    x ∈ box o ρ Finset.univ ↔ boxGauge o ρ p x ≤ 1 := by
  have w := fun i => hm.trans_le (margin_pos hp i)
  rw [boxGauge, Finset.sup'_le_iff]
  constructor
  · rintro ⟨hx, -⟩ ⟨k, ε⟩ -
    have h := abs_le.1 (hx k (Finset.mem_univ k))
    change sg ε * (x k - p k) / (ρ k - sg ε * (p k - o k)) ≤ 1
    rw [div_le_one (w (k, ε))]
    rcases sg_cases ε with e | e <;> rw [e] <;> linarith
  · intro h
    refine ⟨fun k _ => abs_le.2 ⟨?_, ?_⟩, fun k hk => absurd (Finset.mem_univ k) hk⟩
    · have := h (k, false) (Finset.mem_univ _)
      rw [offFam, div_le_one (w (k, false))] at this
      simp only [sg] at this
      norm_num at this
      linarith
    · have := h (k, true) (Finset.mem_univ _)
      rw [offFam, div_le_one (w (k, true))] at this
      simp only [sg] at this
      norm_num at this
      linarith

theorem mem_boxBd_iff_gauge (hm : 0 < m) (hp : ∀ k, |p k - o k| + m ≤ ρ k) {x : Sp 3} :
    x ∈ boxBd o ρ ↔ x ∈ box o ρ Finset.univ ∧ boxGauge o ρ p x = 1 := by
  constructor
  · rintro ⟨k, ε, hx⟩
    have hx' : x ∈ faceOf (box o ρ Finset.univ) (offFam o ρ p) (k, ε) := by
      rw [face_off hm hp]; exact hx
    refine ⟨hx'.1, le_antisymm ((mem_box_iff_gauge hm hp).1 hx'.1) ?_⟩
    have := Finset.le_sup' (fun i : Fin 3 × Bool => offFam o ρ p i x) (Finset.mem_univ (k, ε))
    rwa [hx'.2] at this
  · rintro ⟨hb, h1⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin 3 × Bool => offFam o ρ p i x)
    have hx' : x ∈ faceOf (box o ρ Finset.univ) (offFam o ρ p) i := ⟨hb, hi ▸ h1⟩
    rw [face_off hm hp] at hx'
    exact ⟨i.1, i.2, hx'⟩

end DetCofPos.Alexander
