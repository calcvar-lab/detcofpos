import DetCofPos.Sel.GridTop

/-!
# The filling given by a topological sphere has no first cohomology

* `GridTop.exists_dep`: the depths in the cubes can be chosen.
* `GridTop.exists_potential`: if `F` is an embedded sphere, a function on the pieces of the faces
  that has a potential at each point of the edges has a potential on the pieces of the cubes. This
  is the hypothesis of `GridFaces.kTriv`; it comes from `exists_cube_potential`.
* `GridTop.kTriv`: the filling of the grid has no first cohomology.

This ends step (4e) of the proof of Theorem 2.1 of [v2] without the theorem of Bing.
-/

open Set Topology

namespace DetCofPos

/-- The lattice point with coordinates `y` in the cube `z`. -/
def unl (m : ℤ) (z y : Lat) : Lat := fun l => y l + m * z l

theorem loc_unl (m : ℤ) (z y : Lat) : loc m z (unl m z y) = y := by funext l; simp [loc, unl]
theorem unl_loc (m : ℤ) (z x : Lat) : unl m z (loc m z x) = x := by funext l; simp [loc, unl]

theorem unl_nb (m : ℤ) (z y : Lat) (δ : Fin 3 × Bool) :
    unl m z (nb y δ) = nb (unl m z y) δ := by
  funext l
  by_cases hl : l = δ.1
  · subst hl; simp only [unl]; rw [nb_self, nb_self]; simp only [unl]; split_ifs <;> ring
  · rw [nb_ne _ _ hl]; simp only [unl]; rw [nb_ne _ _ hl]

/-- A piece of a face is connected in the boundary of the cube. -/
theorem GridFaces.piece_conn {m D D' : ℤ} (𝓖 : GridFaces m D D') {z : Lat} {s : Fin 3 × Bool}
    {c : 𝓖.ι (fz z s) s.1} {x x' : Lat} (hx : loc m (fz z s) x ∈ 𝓖.PF (fz z s) s.1 c)
    (hx' : loc m (fz z s) x' ∈ 𝓖.PF (fz z s) s.1 c) :
    Conn (𝓖.cube z).B (loc m z x) (loc m z x') := by
  have := 𝓖.conn (fz z s) s.1 c _ hx _ hx'
    {u | u ∈ 𝓖.PF (fz z s) s.1 c ∧
      Conn (𝓖.cube z).B (loc m z x) (loc m z (unl m (fz z s) u))}
    ⟨hx, by rw [unl_loc]; exact Conn.refl _ _⟩ fun u hu δ hδ => ⟨hδ, hu.2.trans (by
      have h1 : loc m (fz z s) (unl m (fz z s) (nb u δ)) ∈ 𝓖.PF (fz z s) s.1 c := by
        rw [loc_unl]; exact hδ
      have h2 := (𝓖.piece_mem h1).2
      rw [unl_nb, loc_nb] at h2 ⊢
      exact Conn.step h2)⟩
  have h := this.2
  rwa [unl_loc] at h

/-- Two inner points of edges with the same position in the space. -/
theorem np_inj {m : ℤ} {z z' : Lat} {i i' : Fin 3} {p p' : ℤ} (h0 : 0 < p) (h1 : p < m)
    (h0' : 0 < p') (h1' : p' < m) (e : np m z i p = np m z' i' p') : z = z' ∧ i = i' ∧ p = p' := by
  have hm : 0 < m := by omega
  have hi : i = i' := by
    by_contra hne
    have := congrFun e i
    simp only [np, if_true, if_neg hne] at this
    rcases cell_eq (m := m) (a := z i) (b := z' i) (u := p) (by omega) (by omega) h0.le h1
      with h | h
    · rw [h] at this; omega
    · omega
  subst hi
  have hz : z = z' := funext fun l => by
    have := congrFun e l
    by_cases hl : l = i
    · subst hl
      simp only [np, if_true] at this
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : m * (z l + 1) ≤ m * z' l := mul_le_mul_of_nonneg_left (by omega) hm.le
        rw [mul_add, mul_one] at this; omega
      · have : m * (z' l + 1) ≤ m * z l := mul_le_mul_of_nonneg_left (by omega) hm.le
        rw [mul_add, mul_one] at this; omega
    · simp only [np, if_neg hl, add_zero] at this
      exact mul_left_cancel₀ hm.ne' this
  subst hz
  refine ⟨rfl, rfl, ?_⟩
  have := congrFun e i
  simp only [np, if_true] at this; omega

/-- The coordinates in a face. -/
noncomputable def co (n : ℕ) (z : Lat) (k : Fin 3) (x : Sp 3) : ℝ × ℝ :=
  (n * x (fi k) - z (fi k), n * x (fj k) - z (fj k))

theorem co_fp {n : ℕ} (hn : 0 < n) (z : Lat) (k : Fin 3) (y : ℝ × ℝ) :
    co n z k (fp n z k y) = y := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine Prod.ext ?_ ?_
  · simp only [co, fp, if_true]; rw [mul_div_cancel₀ _ h0]; ring
  · simp only [co, fp, (fi_ne_fj k).symm, if_true, if_false]; rw [mul_div_cancel₀ _ h0]; ring

theorem fp_co {n : ℕ} (hn : 0 < n) {z : Lat} {k : Fin 3} {x : Sp 3} (h : n * x k = z k) :
    fp n z k (co n z k x) = x := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  funext l
  simp only [fp, co]
  rw [div_eq_iff h0]
  rcases fin3_dir k l with rfl | rfl | rfl
  · rw [if_neg (fi_ne _).symm, if_neg (fj_ne _).symm]; linarith
  · rw [if_pos rfl]; ring
  · rw [if_neg (fi_ne_fj k).symm, if_pos rfl]; ring

theorem mem_gridCube' {n : ℕ} (hn : 0 < n) {z : Lat} {x : Sp 3} :
    x ∈ gridCube n z ↔ ∀ l, (z l : ℝ) ≤ n * x l ∧ n * x l ≤ z l + 1 := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine forall_congr' fun l => ?_
  rw [div_le_iff₀ h0, le_div_iff₀ h0, mul_comm (x l)]

/-- The points of the face `s` of a cube. -/
theorem fp_mem_cube {n : ℕ} (hn : 0 < n) (z : Lat) (s : Fin 3 × Bool) {y : ℝ × ℝ}
    (hy : y ∈ rect 0 1 0 1) : fp n (fz z s) s.1 y ∈ gridCube n z := by
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hy
  rw [mem_gridCube' hn]
  intro l
  obtain ⟨k, σ⟩ := s
  simp only [fp]
  rw [mul_div_cancel₀ _ h0]
  rcases fin3_dir k l with h | h | h
  · subst h
    rw [if_neg (fi_ne _).symm, if_neg (fj_ne _).symm]
    cases σ
    · simp only [fz, Bool.false_eq_true, if_false]; constructor <;> linarith
    · simp only [fz, if_true, up_self]; push_cast; constructor <;> linarith
  · have e : fz z (k, σ) l = z l := by
      cases σ
      · simp [fz]
      · simp only [fz, if_true]; exact up_ne _ (by rw [h]; exact fi_ne k)
    rw [e, if_pos h]; constructor <;> linarith
  · have e : fz z (k, σ) l = z l := by
      cases σ
      · simp [fz]
      · simp only [fz, if_true]; exact up_ne _ (by rw [h]; exact fj_ne k)
    rw [e, if_neg (by rw [h]; exact (fi_ne_fj k).symm), if_pos h]; constructor <;> linarith

/-- A point of the two cubes on the sides of a face. -/
theorem face_coord {n : ℕ} (hn : 0 < n) {a : Lat} {k : Fin 3} {x : Sp 3} (h : x ∈ gridCube n a)
    (h' : x ∈ gridCube n (dn a k)) : n * x k = a k ∧ co n a k x ∈ rect 0 1 0 1 := by
  rw [mem_gridCube' hn] at h h'
  have h1 := (h' k).2
  rw [GridFaces.dn_self] at h1; push_cast at h1
  refine ⟨le_antisymm (by linarith) (h k).1, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [co]
  · linarith [(h (fi k)).1]
  · linarith [(h (fi k)).2]
  · linarith [(h (fj k)).1]
  · linarith [(h (fj k)).2]

namespace GridTop

variable {n w : ℕ} (𝓣 : GridTop n w)

theorem mm_pos (w : ℕ) : 0 < mm w := by simp only [mm]; omega

theorem pos_mem' {z : Lat} {i : Fin 3} {t : ℝ} (h : t ∈ 𝓣.Ed z i) :
    0 < 𝓣.pos z i t ∧ 𝓣.pos z i t < mm w := by
  have := 𝓣.pos_mem h; simp only [DF] at this; omega

/-- The lattice point of a point of `F` on the boundary of a face. -/
noncomputable def ept (z : Lat) (k : Fin 3) (p : Fin 4 × ℝ) : Lat :=
  np (mm w) (fe z k p.1).1 (fe z k p.1).2 (𝓣.pos (fe z k p.1).1 (fe z k p.1).2 (rv p.1 p.2))

theorem ept_mem_Γ {z : Lat} {k : Fin 3} {p : Fin 4 × ℝ} (hp : p ∈ (𝓣.ft z k).E)
    {c : (𝓣.ft z k).Cp} (hc : edgePt p.1 p.2 ∈ c.1) :
    loc (mm w) z (𝓣.ept z k p) ∈ (𝓣.faces.Q z k).Γ c := by
  have h := 𝓣.pos_mem' (𝓣.mem_E.1 hp)
  rw [ept, loc_np (mm w) z k p.1 h.1 h.2]
  exact ⟨_, ⟨p, hp, hc, rfl⟩, rfl⟩

theorem ept_mem {z : Lat} {k : Fin 3} {p : Fin 4 × ℝ} (hp : p ∈ (𝓣.ft z k).E)
    {c : (𝓣.ft z k).Cp} (hc : edgePt p.1 p.2 ∈ c.1) :
    loc (mm w) z (𝓣.ept z k p) ∈ 𝓣.faces.PF z k c := by
  have h := 𝓣.ept_mem_Γ hp hc
  exact (Pattern.P_boundary (𝓣.faces.hd z k) ((𝓣.faces.Q z k).sub c h)).2 h

/-- **The depths in the cubes.** -/
theorem exists_dep : ∃ e, 𝓣.faces.IsDep e := by
  classical
  have key : ∀ z, ∃ e : Comps (𝓣.faces.cube z).B → ℤ, (𝓣.faces.cube z).pat.IsDepth e := by
    intro z
    have fin := Comps.finite (𝓣.faces.cube z).B_finite
    have := Fintype.ofFinite (Comps (𝓣.faces.cube z).B)
    -- each component contains a point on an edge
    let A : Type := Σ s : Fin 3 × Bool, (𝓣.ft (fz z s) s.1).E
    have fA : ∀ s : Fin 3 × Bool, Finite (𝓣.ft (fz z s) s.1).E := fun s => 𝓣.finite_E _ _
    have cA : Nat.card A ≤ 24 * w := by
      have : Nat.card A = ∑ s : Fin 3 × Bool, Nat.card (𝓣.ft (fz z s) s.1).E := Nat.card_sigma
      rw [this]
      refine (Finset.sum_le_card_nsmul _ _ (4 * w) fun s _ => ?_).trans ?_
      · rw [Nat.card_coe_set_eq]; exact 𝓣.ncard_E _ _
      · simp [Fintype.card_prod]; omega
    let φ : A → Comps (𝓣.faces.cube z).B := fun q => Comps.of
      (𝓣.faces.piece_mem (𝓣.ept_mem q.2.2 (FaceTop.mem_of q.2.2))).2
    have hφ : Function.Surjective φ := by
      intro C
      obtain ⟨y, hy⟩ := C.ne
      have hyB := C.sub hy
      obtain ⟨s, hs⟩ := CubeFaces.exists_onF ((𝓣.faces.cube z).B_sub hyB)
      rw [← loc_unl (mm w) z y] at hs hyB hy
      obtain ⟨c, hc⟩ := (𝓣.faces.mem_B hs).1 hyB
      obtain ⟨p, hp, e⟩ : ∃ p, ∃ hp : p ∈ (𝓣.ft (fz z s) s.1).E, c = (𝓣.ft (fz z s) s.1).of hp := by
        obtain ⟨p, hp, e⟩ := c.2; exact ⟨p, hp, Subtype.ext e⟩
      refine ⟨⟨s, p, hp⟩, Comps.eq_of _ _ (x := loc (mm w) z (unl (mm w) z y)) ?_ hy⟩
      refine (Comps.mem_iff _ (Comps.mem_of _)).2 ?_
      exact 𝓣.faces.piece_conn (𝓣.ept_mem hp (FaceTop.mem_of hp)) (e ▸ hc)
    have cC := (Nat.card_le_card_of_surjective φ hφ).trans cA
    rw [Nat.card_eq_fintype_card] at cC
    obtain ⟨d, h1, h2⟩ := (𝓣.faces.cube z).pat.exists_depth
    exact ⟨d, fun c => (h1 c).1, fun c => by have := h1 c; simp only [DD]; omega, h2⟩
  choose e he using key
  exact ⟨e, he⟩

/-- A point of `F` inside an edge, in the two cubes of a face: it is a point of the boundary of the
face, and its lattice point is the same. -/
theorem exists_pt {a z' : Lat} {k i : Fin 3} {t : ℝ} (ht : t ∈ 𝓣.Ed z' i)
    (h : gp n z' i t ∈ gridCube n a) (h' : gp n z' i t ∈ gridCube n (dn a k)) :
    ∃ p, p ∈ (𝓣.ft a k).E ∧ edgePt p.1 p.2 = co n a k (gp n z' i t) ∧
      𝓣.ept a k p = np (mm w) z' i (𝓣.pos z' i t) := by
  have hn := 𝓣.hn
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm := mm_pos w
  obtain ⟨hk, -⟩ := face_coord hn h h'
  have hp := 𝓣.pos_mem' ht
  obtain ⟨t0, t1⟩ := ht.1
  have g := (mem_gridCube' hn).1 h
  have v : ∀ l, n * gp n z' i t l = z' l + if l = i then t else 0 := fun l => by
    simp only [gp]; rw [mul_div_cancel₀ _ h0]
  have hik : i ≠ k := by
    rintro rfl
    rw [v, if_pos rfl] at hk
    have h1 : ((z' i : ℤ) : ℝ) < a i := by linarith
    have h2 : ((a i : ℤ) : ℝ) < z' i + 1 := by linarith
    have h3 : z' i < a i := by exact_mod_cast h1
    have h4 : a i < z' i + 1 := by exact_mod_cast h2
    omega
  have hi : z' i = a i := by
    have h1 := g i
    rw [v, if_pos rfl] at h1
    have h2 : ((a i : ℤ) : ℝ) < z' i + 1 := by linarith
    have h3 : ((z' i : ℤ) : ℝ) < a i + 1 := by linarith
    have h4 : a i < z' i + 1 := by exact_mod_cast h2
    have h5 : z' i < a i + 1 := by exact_mod_cast h3
    omega
  have hz : ∀ l, l ≠ i → z' l = a l ∨ z' l = a l + 1 := fun l hl => by
    have h1 := g l
    rw [v, if_neg hl, add_zero] at h1
    have h2 : a l ≤ z' l := by exact_mod_cast h1.1
    have h3 : z' l ≤ a l + 1 := by exact_mod_cast h1.2
    omega
  have hzk : z' k = a k := by
    rw [v, if_neg hik.symm, add_zero] at hk; exact_mod_cast hk
  have hB : loc (mm w) a (np (mm w) z' i (𝓣.pos z' i t)) ∈ InB (fI k) (mm w) 0 := by
    intro l
    by_cases hl : l = k
    · subst hl
      rw [if_neg fun h => mem_fI.1 h rfl]
      simp only [loc, np, if_neg hik.symm, hzk]; ring
    · rw [if_pos (mem_fI.2 hl)]
      by_cases hli : l = i
      · subst hli; simp only [loc, np, if_true, hi]; omega
      · simp only [loc, np, if_neg hli]
        rcases hz l hli with h | h <;> rw [h]
        · omega
        · rw [mul_add, mul_one]; omega
  obtain ⟨σ, hσ⟩ := exists_side hp.1 hp.2 hB
  have e1 : fp n a k (edgePt σ (rv σ t)) = gp n z' i t := by rw [fp_edgePt, hσ, rv_rv]
  refine ⟨(σ, rv σ t), ?_, ?_, ?_⟩
  · rw [𝓣.mem_E]; simp only; rw [hσ, rv_rv]; exact ht
  · rw [← e1, co_fp hn]
  · simp only [ept]; rw [hσ, rv_rv]

/-- The point of `F` with coordinates `y` in a face. -/
theorem fp_mem_F {z : Lat} {k : Fin 3} {c : (𝓣.ft z k).Cp} {y : ℝ × ℝ} (hy : y ∈ c.1) :
    fp n z k y ∈ 𝓣.F ∧ y ∈ rect 0 1 0 1 := by
  have := c.sub hy; exact ⟨this.2, this.1⟩

theorem continuous_fp (n : ℕ) (z : Lat) (k : Fin 3) : Continuous (fp n z k) := by
  refine continuous_pi fun l => ?_
  unfold fp
  split_ifs <;> fun_prop

/-- A lattice point of the pattern of a face is the lattice point of a point of `F`. -/
theorem exists_ept {z x : Lat} {k : Fin 3} {c : (𝓣.ft z k).Cp}
    (h : loc (mm w) z x ∈ (𝓣.faces.Q z k).Γ c) :
    ∃ p ∈ (𝓣.ft z k).E, edgePt p.1 p.2 ∈ c.1 ∧ x = 𝓣.ept z k p := by
  obtain ⟨_, ⟨p, hp, hc, rfl⟩, e⟩ := h
  refine ⟨p, hp, hc, ?_⟩
  have h1 := 𝓣.pos_mem' (𝓣.mem_E.1 hp)
  have h2 := (loc_np (mm w) z k p.1 h1.1 h1.2).trans e
  rw [← unl_loc (mm w) z x, ← h2, unl_loc]; rfl

/-- Two points of `F` on the edges with the same lattice point are equal. -/
theorem ept_inj {z z' : Lat} {k k' : Fin 3} {p p' : Fin 4 × ℝ} (hp : p ∈ (𝓣.ft z k).E)
    (hp' : p' ∈ (𝓣.ft z' k').E) (e : 𝓣.ept z k p = 𝓣.ept z' k' p') :
    fp n z k (edgePt p.1 p.2) = fp n z' k' (edgePt p'.1 p'.2) := by
  rw [fp_edgePt, fp_edgePt]
  have h := 𝓣.mem_E.1 hp; have h' := 𝓣.mem_E.1 hp'
  have h1 := 𝓣.pos_mem' h; have h1' := 𝓣.pos_mem' h'
  obtain ⟨e1, e2, e3⟩ := np_inj h1.1 h1.2 h1'.1 h1'.2 e
  rw [← e1, ← e2] at e3 h' ⊢
  rw [𝓣.pos_inj h h' e3]

/-- **The potential on the pieces of the cubes**, near a set `R` without cocycles: `R` meets only
the cubes of `Z'` and contains the part of the surface in the cubes of `Z`. -/
theorem exists_potential_on {R : Set (Sp 3)} (hR : CocTriv R) (hRF : R ⊆ 𝓣.F) {Z Z' : Set Lat}
    (hRZ : ∀ x ∈ R, ∀ z, x ∈ gridCube n z → z ∈ Z')
    (hZ : ∀ z ∈ Z, ∀ x ∈ 𝓣.F, x ∈ gridCube n z → x ∈ R) (G : ∀ z k, (𝓣.ft z k).Cp → ZMod 2)
    (hG : ∀ x ∈ 𝓣.N1, ∃ τ : Lat → ZMod 2, ∀ z ∈ Z', ∀ k, dn z k ∈ Z' → ∀ c,
      loc (mm w) z x ∈ 𝓣.faces.PF z k c → τ z + τ (dn z k) = G z k c) :
    ∃ σ : ∀ z, Comps (𝓣.faces.cube z).B → ZMod 2, ∀ z ∈ Z, ∀ k, dn z k ∈ Z → ∀ c x C C',
      loc (mm w) z x ∈ 𝓣.faces.PF z k c → loc (mm w) z x ∈ C.1 → loc (mm w) (dn z k) x ∈ C'.1 →
        σ z C + σ (dn z k) C' = G z k c := by
  classical
  have hn := 𝓣.hn
  have h0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- the function on the faces
  have hg : ∀ z k, ∃ g : ℝ × ℝ → ZMod 2, ContinuousOn g (𝓣.ft z k).F ∧
      ∀ (c : (𝓣.ft z k).Cp), ∀ y ∈ c.1, g y = G z k c := by
    intro z k
    let v : ℝ × ℝ → ZMod 2 := fun y =>
      if h : ∃ c : (𝓣.ft z k).Cp, y ∈ c.1 then G z k h.choose else 0
    have hv : ∀ (c : (𝓣.ft z k).Cp), ∀ y ∈ c.1, v y = G z k c := fun c y hy => by
      have h : ∃ c : (𝓣.ft z k).Cp, y ∈ c.1 := ⟨c, hy⟩
      simp only [v, dif_pos h]; rw [FaceTop.Cp.eq_of _ c h.choose_spec hy]
    obtain ⟨g, g1, g2⟩ := exists_comp_fun (𝓣.ft z k).hF
      (E := (fun p : Fin 4 × ℝ => edgePt p.1 p.2) '' (𝓣.ft z k).E) ((𝓣.finite_E z k).image _)
      (by rintro _ ⟨p, hp, rfl⟩; exact hp.2) (v := v) (by
        rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ e
        rw [hv _ _ (FaceTop.mem_of hp), hv ((𝓣.ft z k).of hp) _ (by
          change _ ∈ connectedComponentIn _ _
          rw [e]; exact mem_connectedComponentIn hp'.2)])
    refine ⟨g, g1, fun c y hy => ?_⟩
    obtain ⟨p, hp, e⟩ := c.2
    have h1 : edgePt p.1 p.2 ∈ c.1 := by rw [e]; exact mem_connectedComponentIn hp.2
    rw [g2 _ ⟨p, hp, rfl⟩ y (by rw [← e]; exact hy), hv c _ h1]
  choose g g1 g2 using hg
  let Gf : Lat → Fin 3 → Sp 3 → ZMod 2 := fun z k x => g (up z k) k (co n (up z k) k x)
  have inF : ∀ a k x, x ∈ 𝓣.F → x ∈ gridCube n a → x ∈ gridCube n (dn a k) →
      co n a k x ∈ (𝓣.ft a k).F := fun a k x hx h h' => by
    obtain ⟨h1, h2⟩ := face_coord hn h h'
    exact ⟨h2, by rw [fp_co hn h1]; exact hx⟩
  obtain ⟨s, s1, s2⟩ := exists_cube_potential_on hn hR Gf (fun z k => by
    refine (g1 (up z k) k).comp (t := (𝓣.ft (up z k) k).F) ?_ ?_
    · refine Continuous.continuousOn ?_
      unfold co; fun_prop
    · rintro x ⟨⟨h1, h2⟩, h3⟩
      exact inF _ _ _ (hRF h3) h2 (by rw [dn_up]; exact h1)) (by
    intro z i j hij x hx hz hz2
    have hxR := hx
    replace hx := hRF hx
    have c1 := (mem_gridCube' hn).1 hz
    have c2 := (mem_gridCube' hn).1 hz2
    obtain ⟨l, hli, hlj, hl⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ j ∧ ∀ o, o = i ∨ o = j ∨ o = l := by
      clear c1 c2 hz hz2; revert i j; decide
    have ei : ((up (up z i) j i : ℤ) : ℝ) = z i + 1 := by
      rw [up_ne _ hij, up_self]; push_cast; rfl
    have ej : ((up (up z i) j j : ℤ) : ℝ) = z j + 1 := by
      rw [up_self, up_ne _ hij.symm]; push_cast; rfl
    have el : up (up z i) j l = z l := by rw [up_ne _ hlj, up_ne _ hli]
    have xi : n * x i = z i + 1 := le_antisymm (c1 i).2 (by rw [← ei]; exact (c2 i).1)
    have xj : n * x j = z j + 1 := le_antisymm (c1 j).2 (by rw [← ej]; exact (c2 j).1)
    -- the point on the edge
    have hx' : ∀ t, n * x l = z l + t → x = gp n (up (up z i) j) l t := fun t h => by
      funext o
      simp only [gp]
      rw [eq_div_iff h0, mul_comm]
      rcases hl o with rfl | rfl | rfl
      · rw [if_neg hli.symm, xi, ei, add_zero]
      · rw [if_neg hlj.symm, xj, ej, add_zero]
      · rw [if_pos rfl, h, el]
    obtain ⟨t, ht⟩ : ∃ t, n * x l = z l + t := ⟨n * x l - z l, by ring⟩
    have xe := hx' t ht
    have t0 : 0 ≤ t := by linarith [(c1 l).1]
    have t1 : t ≤ 1 := by linarith [(c1 l).2]
    have hEd : t ∈ 𝓣.Ed (up (up z i) j) l := by
      refine ⟨⟨lt_of_le_of_ne t0 ?_, lt_of_le_of_ne t1 ?_⟩, by rw [← xe]; exact hx⟩
      · rintro rfl
        refine 𝓣.vert (up (up z i) j) ?_
        convert hx using 1
        rw [xe]; funext o; simp [gp]
      · rintro rfl
        refine 𝓣.vert (up (up (up z i) j) l) ?_
        convert hx using 1
        rw [xe]; funext o; simp only [gp]; rw [up_cast]
    obtain ⟨τ, hτ⟩ := hG _ ⟨_, _, t, hEd, rfl⟩
    have fv : ∀ a k, x ∈ gridCube n a → x ∈ gridCube n (dn a k) →
        g a k (co n a k x) = τ a + τ (dn a k) := by
      intro a k h h'
      have za := hRZ x hxR _ h
      have za' := hRZ x hxR _ h'
      rw [xe] at h h' ⊢
      obtain ⟨p, hp, q1, q2⟩ := 𝓣.exists_pt hEd h h'
      rw [← q1, g2 a k _ _ (FaceTop.mem_of hp)]
      exact (hτ a za k za' _ (by rw [← q2]; exact 𝓣.ept_mem hp (FaceTop.mem_of hp))).symm
    have m1 : x ∈ gridCube n (up z i) := (mem_gridCube' hn).2 fun o => by
      rcases hl o with rfl | rfl | rfl
      · rw [up_self]; push_cast; constructor <;> linarith
      · rw [up_ne _ hij.symm]; exact c1 _
      · rw [up_ne _ hli]; exact c1 _
    have m2 : x ∈ gridCube n (up z j) := (mem_gridCube' hn).2 fun o => by
      rcases hl o with rfl | rfl | rfl
      · rw [up_ne _ hij]; exact c1 _
      · rw [up_self]; push_cast; constructor <;> linarith
      · rw [up_ne _ hlj]; exact c1 _
    simp only [Gf]
    rw [fv (up z i) i m1 (by rw [dn_up]; exact hz), fv _ j hz2 (by rw [dn_up]; exact m1),
      fv (up z j) j m2 (by rw [dn_up]; exact hz),
      fv (up (up z j) i) i (by rw [← up_comm z hij]; exact hz2) (by rw [dn_up]; exact m2),
      dn_up, dn_up, dn_up, dn_up, ← up_comm z hij]
    exact (by decide : ∀ p q u v : ZMod 2, p + q + (u + p) + (v + q + (u + v)) = 0) _ _ _ _)
  -- the potential is constant on a piece of a face
  have cst : ∀ z ∈ Z, ∀ s' (c : (𝓣.ft (fz z s') s'.1).Cp), ∀ y ∈ c.1, ∀ y' ∈ c.1,
      s z (fp n (fz z s') s'.1 y) = s z (fp n (fz z s') s'.1 y') := by
    intro z hz s' c y hy y' hy'
    refine (c.isPreconnected.image _ (continuous_fp n _ _).continuousOn).constant
      ((s1 z).mono ?_) (mem_image_of_mem _ hy) (mem_image_of_mem _ hy')
    rintro _ ⟨u, hu, rfl⟩
    have := 𝓣.fp_mem_F hu
    exact ⟨fp_mem_cube hn z s' this.2, hZ z hz _ this.1 (fp_mem_cube hn z s' this.2)⟩
  -- the value at a lattice point of the boundary of a cube
  have hV : ∀ z ∈ Z, ∀ y, ∃ v : ZMod 2, ∀ s' (c : (𝓣.ft (fz z s') s'.1).Cp), y ∈ OnF (mm w) s' →
      flatL s'.1 y ∈ 𝓣.faces.PF (fz z s') s'.1 c → ∀ u ∈ c.1,
        s z (fp n (fz z s') s'.1 u) = v := by
    intro z hz y
    by_cases hne : ∃ s', ∃ c : (𝓣.ft (fz z s') s'.1).Cp, y ∈ OnF (mm w) s' ∧
      flatL s'.1 y ∈ 𝓣.faces.PF (fz z s') s'.1 c
    swap
    · exact ⟨0, fun s' c h h' => absurd ⟨s', c, h, h'⟩ hne⟩
    obtain ⟨s₀, c₀, h1, h2⟩ := hne
    obtain ⟨u₀, hu₀⟩ : c₀.1.Nonempty := by
      obtain ⟨p, hp, e⟩ := c₀.2; exact ⟨_, by rw [e]; exact mem_connectedComponentIn hp.2⟩
    refine ⟨s z (fp n (fz z s₀) s₀.1 u₀), fun s' c h1' h2' u hu => ?_⟩
    by_cases hs : s' = s₀
    · subst hs
      have : c = c₀ := by
        by_contra hcc
        exact Pattern.nonadj (𝓣.faces.hd _ _) hcc h2' h2 (KAdj.refl _)
      subst this
      exact cst z hz s' c u hu u₀ hu₀
    · -- the point is on an edge
      have hk : s'.1 ≠ s₀.1 := fun e => hs (Prod.ext e (by
        have a1 := h1.2; have a2 := h1'.2
        have := mm_pos w
        rw [e, a1] at a2
        cases b1 : s'.2 <;> cases b2 : s₀.2 <;> simp_all))
      have onE : ∀ (s₁ s₂ : Fin 3 × Bool) (c : (𝓣.ft (fz z s₁) s₁.1).Cp), y ∈ OnF (mm w) s₁ →
          y ∈ OnF (mm w) s₂ → s₁.1 ≠ s₂.1 → flatL s₁.1 y ∈ 𝓣.faces.PF (fz z s₁) s₁.1 c →
          ∃ p ∈ (𝓣.ft (fz z s₁) s₁.1).E, edgePt p.1 p.2 ∈ c.1 ∧
            unl (mm w) z y = 𝓣.ept (fz z s₁) s₁.1 p := by
        intro s₁ s₂ c o1 o2 hne hP
        have hL : flatL s₁.1 y ∈ Lay (fI s₁.1) (mm w) 0 :=
          ⟨flatL_mem o1.1, s₂.1, mem_fI.2 hne.symm, by
            rw [flatL_ne hne.symm, o2.2]; split_ifs <;> omega⟩
        have hΓ := (Pattern.P_boundary (𝓣.faces.hd _ _) hL).1 hP
        rw [← loc_unl (mm w) z y] at o1
        rw [← loc_unl (mm w) z y, flatL_loc o1] at hΓ
        exact 𝓣.exists_ept hΓ
      obtain ⟨p, hp, q1, q2⟩ := onE s' s₀ c h1' h1 hk h2'
      obtain ⟨p', hp', q1', q2'⟩ := onE s₀ s' c₀ h1 h1' hk.symm h2
      rw [cst z hz s' c u hu _ q1, cst z hz s₀ c₀ u₀ hu₀ _ q1',
        𝓣.ept_inj hp hp' (q2.symm.trans q2')]
  choose! V hV using hV
  have hm1 : 1 < mm w := by simp only [mm]; omega
  have locV : ∀ z ∈ Z, LocN (𝓣.faces.cube z).B (V z) := by
    intro z hz y hy δ hδ
    obtain ⟨s', o1, o2⟩ := exists_onF_pair hm1 ((𝓣.faces.cube z).B_sub hy)
      ((𝓣.faces.cube z).B_sub hδ)
    obtain ⟨c, hc⟩ := ((𝓣.faces.cube z).mem_B o1).1 hy
    obtain ⟨c', hc'⟩ := ((𝓣.faces.cube z).mem_B o2).1 hδ
    have hcc : c = c' := by
      by_contra hcc
      refine Pattern.nonadj (𝓣.faces.hd _ _) hcc hc hc' fun l => ?_
      by_cases hl : l = s'.1
      · subst hl; rw [flatL_self, flatL_self]; simp
      · rw [flatL_ne hl, flatL_ne hl]; exact kAdj_nb y δ l
    subst hcc
    obtain ⟨p, hp, e⟩ := (show (𝓣.ft (fz z s') s'.1).Cp from c).2
    have hu : edgePt p.1 p.2 ∈ (show (𝓣.ft (fz z s') s'.1).Cp from c).1 := by
      rw [e]; exact mem_connectedComponentIn hp.2
    rw [← hV z hz y s' c o1 hc _ hu, ← hV z hz _ s' c o2 hc' _ hu]
  refine ⟨fun z C => V z C.ne.some, fun z hz k hz' c x C C' hx hC hC' => ?_⟩
  have vC : ∀ z ∈ Z, ∀ (C : Comps (𝓣.faces.cube z).B), ∀ y ∈ C.1, V z C.ne.some = V z y :=
    fun z hz C y hy => (C.conn C.ne.some_mem hy).eq (C.sub C.ne.some_mem) (locV z hz)
  beta_reduce
  rw [vC z hz C _ hC, vC _ hz' C' _ hC']
  obtain ⟨p, hp, e⟩ := c.2
  have hu : edgePt p.1 p.2 ∈ c.1 := by rw [e]; exact mem_connectedComponentIn hp.2
  -- the values in the two cubes
  have val : ∀ z' ∈ Z, ∀ s' (a : Lat), fz z' s' = a → ∀ c : (𝓣.ft a s'.1).Cp,
      loc (mm w) a x ∈ 𝓣.faces.PF a s'.1 c → ∀ u ∈ c.1,
        V z' (loc (mm w) z' x) = s z' (fp n a s'.1 u) := by
    rintro z' hz' s' _ rfl c hc u hu
    have o1 := (𝓣.faces.piece_mem hc).1
    exact (hV z' hz' _ s' c o1 (by rw [flatL_loc o1]; exact hc) u hu).symm
  rw [val z hz (k, false) z (GridFaces.fz_false z k) c hx _ hu,
    val (dn z k) hz' (k, true) z (GridFaces.fz_dn z k) c hx _ hu]
  have hFu := 𝓣.fp_mem_F hu
  have b1 := fp_mem_cube hn z (k, false) hFu.2
  have b2 := fp_mem_cube hn (dn z k) (k, true) hFu.2
  rw [GridFaces.fz_false] at b1
  rw [GridFaces.fz_dn] at b2
  have h3 := s2 (dn z k) k _ (hZ z hz _ hFu.1 b1) b2 (by rw [up_dn]; exact b1)
  simp only [Gf] at h3
  rw [up_dn, co_fp hn, g2 z k c _ hu] at h3
  rw [add_comm]; exact h3

/-- **The potential on the pieces of the cubes**, for a topological sphere. -/
theorem exists_potential {ρ : ℝ} (hρ : 0 < ρ) {f : Sp 3 → Sp 3} (hf : ContinuousOn f (sph ρ))
    (hi : InjOn f (sph ρ)) (hF : 𝓣.F = f '' sph ρ) (G : ∀ z k, (𝓣.ft z k).Cp → ZMod 2)
    (hG : ∀ x ∈ 𝓣.N1, ∃ τ : Lat → ZMod 2, ∀ z k c, loc (mm w) z x ∈ 𝓣.faces.PF z k c →
      τ z + τ (dn z k) = G z k c) :
    ∃ σ : ∀ z, Comps (𝓣.faces.cube z).B → ZMod 2, ∀ z k c x C C',
      loc (mm w) z x ∈ 𝓣.faces.PF z k c → loc (mm w) z x ∈ C.1 → loc (mm w) (dn z k) x ∈ C'.1 →
        σ z C + σ (dn z k) C' = G z k c := by
  obtain ⟨σ, h⟩ := 𝓣.exists_potential_on (cocTriv_sphere hρ hf hi) hF.ge (Z := univ) (Z' := univ)
    (fun _ _ _ _ => mem_univ _) (fun _ _ x hx _ => hF ▸ hx) G fun x hx => by
      obtain ⟨τ, h⟩ := hG x hx
      exact ⟨τ, fun z _ k _ c => h z k c⟩
  exact ⟨σ, fun z k c x C C' => h z (mem_univ _) k (mem_univ _) c x C C'⟩

/-- **The filling of the grid has no first cohomology, locally.** -/
theorem kTriv_on {R : Set (Sp 3)} (hR : CocTriv R) (hRF : R ⊆ 𝓣.F) {Z Z' : Set Lat} (hZZ : Z ⊆ Z')
    (hRZ : ∀ x ∈ R, ∀ z, x ∈ gridCube n z → z ∈ Z')
    (hZ : ∀ z ∈ Z, ∀ x ∈ 𝓣.F, x ∈ gridCube n z → x ∈ R)
    {e : ∀ z, Comps (𝓣.faces.cube z).B → ℤ} (he : 𝓣.faces.IsDep e) :
    ∀ a, IsKCoc {x | x ∈ 𝓣.faces.N e ∧ ∃ z ∈ Z', loc (mm w) z x ∈ InB Finset.univ (mm w) 0} a →
      IsKCob {x | x ∈ 𝓣.faces.N e ∧ ∀ z, loc (mm w) z x ∈ InB Finset.univ (mm w) 0 → z ∈ Z} a :=
  GridFaces.kTriv_on he hZZ fun G hG => 𝓣.exists_potential_on hR hRF hRZ hZ G hG

/-- **The filling of the grid given by a sphere has no first cohomology.** -/
theorem kTriv {ρ : ℝ} (hρ : 0 < ρ) {f : Sp 3 → Sp 3} (hf : ContinuousOn f (sph ρ))
    (hi : InjOn f (sph ρ)) (hF : 𝓣.F = f '' sph ρ) {e : ∀ z, Comps (𝓣.faces.cube z).B → ℤ}
    (he : 𝓣.faces.IsDep e) : KTriv (𝓣.faces.N e) :=
  GridFaces.kTriv he fun G hG => 𝓣.exists_potential hρ hf hi hF G hG

end GridTop

end DetCofPos
