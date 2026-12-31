import DetCofPos.Alexander.FloorLift
import DetCofPos.Alexander.MultiLift
import DetCofPos.Alexander.WindowImage

/-!
# One map separates the events of all the windows

After step 4, the surface `S'` has a floor at the bottom and a floor at the top of each active
window (`HasFloors`). The zone of the window `i` is `α i ≤ z ≤ β i`. It is cut at the height
`(a i + b i) / 2`: the lower half contains the floor at the height `a i`, and the upper half the
floor at the height `b i`.

`exists_tower_lift` gives one map `L`, equal to a vertical displacement `lft` in each half zone and
to the identity elsewhere. Its distortion and its number of rational pieces are sums over the
zones: the displacements are glued, and not composed. In each half zone, the image of the surface
is the image by the displacement of the floor (`IsSepFloor`).
-/

open Set Metric Geometry

namespace DetCofPos.Alexander

/-- **One map separates the events of all the active windows.** -/
theorem exists_tower_lift {T S' : SimplicialComplex ℝ (Sp 3)} {N R₀ Q₀ : ℝ} {k k₀ : ℕ}
    (g : Good T N R₀) (hQ₀ : 1 ≤ Q₀) (rc : RatCx Q₀ k T) (hS' : S'.faces ⊆ T.faces)
    (hcard : (T.faces.ncard : ℝ) + 1 ≤ Q₀) (hk : 4 * k₀ + 7 ≤ k)
    {C : Set (Sp 2)} (cC : IsCompact C) (vC : Convex ℝ C) {lo hi : ℝ}
    (hT : T.space = wall C lo hi) {n : ℕ} {I : Finset ℕ} (hI : ∀ i ∈ I, i ≤ n)
    {S V : Set (Sp 3)} {D : ℕ → Set (Sp 2)} {α a b β : ℕ → ℝ}
    (ord : ∀ i ≤ n, α i < a i ∧ a i < b i ∧ b i < β i) (nx : ∀ i < n, β i ≤ α (i + 1))
    (hlo : ∀ i ≤ n, lo ≤ α i) (hhi : ∀ i ≤ n, β i ≤ hi)
    (fl : ∀ i ∈ I, HasFloors S V (D i) (α i) (a i) (b i) (β i))
    (hS : ∀ i ∈ I, ∀ x : Sp 3, α i ≤ x 2 → x 2 ≤ β i →
      (x ∈ S'.space ↔ x ∈ removed S V (D i) (a i) (b i)))
    (wt : ∀ i ∈ I, Wt Q₀ k₀ (α i) ∧ Wt Q₀ k₀ (a i) ∧ Wt Q₀ k₀ (b i) ∧ Wt Q₀ k₀ (β i)) :
    ∃ L : Sp 3 → Sp 3,
      IsDist (1 + ((2 * (n + 1) : ℕ) : ℝ) * (5 * N * R₀)) L (wall C lo hi) (wall C lo hi) ∧
      IsRatPW Q₀ (18 * k + 5) (1 + ((2 * (n + 1) : ℕ) : ℝ) * (5 * T.faces.ncard + 1)) L
        (wall C lo hi) ∧
      (∀ x, hor (L x) = hor x) ∧
      (∀ y : Sp 3, (∀ i ∈ I, y 2 ≤ α i ∨ β i ≤ y 2) → (y ∈ L '' S'.space ↔ y ∈ S'.space)) ∧
      (∀ i ∈ I, ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)) (ε : ℝ) (e : Sp 2 → ℝ),
        IsSepFloor (sect S (a i)) (cut (sect V (a i)) (sect S (a i)) (D i)) S'.space Q₀
          (4 * k₀ + 6) (α i) (a i) ((a i + b i) / 2) m Q ε e ∧
        ∀ y : Sp 3, α i ≤ y 2 → y 2 ≤ (a i + b i) / 2 →
          (y ∈ L '' S'.space ↔ y ∈ lft e (α i) ((a i + b i) / 2) '' S'.space)) ∧
      ∀ i ∈ I, ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)) (ε : ℝ) (e : Sp 2 → ℝ),
        IsSepFloor (cut (sect V (b i)) (sect S (b i)) (D i)) (sect S (b i)) S'.space Q₀
          (4 * k₀ + 6) ((a i + b i) / 2) (b i) (β i) m Q ε e ∧
        ∀ y : Sp 3, (a i + b i) / 2 ≤ y 2 → y 2 ≤ β i →
          (y ∈ L '' S'.space ↔ y ∈ lft e ((a i + b i) / 2) (β i) '' S'.space) := by
  classical
  obtain ⟨mid, hmid⟩ : ∃ mid : ℕ → ℝ, ∀ i, mid i = (a i + b i) / 2 := ⟨_, fun _ => rfl⟩
  simp only [← hmid]
  have md : ∀ i ≤ n, a i < mid i ∧ mid i < b i := fun i hi => by
    have := (ord i hi).2.1
    rw [hmid]
    constructor <;> linarith
  have inT : ∀ s : ℝ, lo ≤ s → s ≤ hi → ∀ p ∈ C, emb (pt p s) ∈ T.space := fun s h1 h2 p hp => by
    rw [hT]
    exact ⟨by rw [hor_emb]; exact hp, h1, h2⟩
  have e46 : 2 * (2 * k₀ + 2) + 2 = 4 * k₀ + 6 := by ring
  -- the floor at the bottom of each active window
  have exB : ∀ i, ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)) (ε : ℝ) (e : Sp 2 → ℝ), i ∈ I →
      IsSepFloor (sect S (a i)) (cut (sect V (a i)) (sect S (a i)) (D i)) S'.space Q₀
        (4 * k₀ + 6) (α i) (a i) (mid i) m Q ε e ∧
      ∀ lo hi : ℝ, lo ≤ α i → mid i ≤ hi →
        IsDist (5 * N * R₀) (lft e (α i) (mid i)) (wall C lo hi) (wall C lo hi) ∧
        IsRatPW Q₀ (18 * k + 5) (5 * T.faces.ncard) (lft e (α i) (mid i)) (wall C lo hi) :=
    fun i => by
      by_cases hi' : i ∈ I
      · have hin := hI i hi'
        obtain ⟨w1, w2, w3, w4⟩ := wt i hi'
        have k0 := w1.pos
        have wm : Wt Q₀ (2 * k₀ + 2) (mid i) := by
          rw [hmid]; exact ((w2.add w3).div (Wt.two hQ₀)).mono hQ₀ (by omega)
        obtain ⟨o1, o2, o3⟩ := ord i hin
        obtain ⟨m1, m2⟩ := md i hin
        obtain ⟨m, Q, ε, e, h1, h2⟩ := exists_floor_lift (k₀ := 2 * k₀ + 2) g hQ₀ rc hS' hcard
          (by omega) o1 m1 (fun x h1 h2 => hS i hi' x h1 (by linarith))
          ((fl i hi').2 (mid i) m2)
          (inT (a i) (by linarith [hlo i hin]) (by linarith [hhi i hin])) cC vC
          (w2.mono hQ₀ (by omega)) (w1.mono hQ₀ (by omega)) wm
        rw [e46] at h1
        exact ⟨m, Q, ε, e, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun _ => ∅, 0, fun _ => 0, fun h => absurd h hi'⟩
  choose mB QB εB eB hB using exB
  -- the floor at the top of each active window
  have exT : ∀ i, ∃ (m : ℕ) (Q : ℕ → Set (Sp 2)) (ε : ℝ) (e : Sp 2 → ℝ), i ∈ I →
      IsSepFloor (cut (sect V (b i)) (sect S (b i)) (D i)) (sect S (b i)) S'.space Q₀
        (4 * k₀ + 6) (mid i) (b i) (β i) m Q ε e ∧
      ∀ lo hi : ℝ, lo ≤ mid i → β i ≤ hi →
        IsDist (5 * N * R₀) (lft e (mid i) (β i)) (wall C lo hi) (wall C lo hi) ∧
        IsRatPW Q₀ (18 * k + 5) (5 * T.faces.ncard) (lft e (mid i) (β i)) (wall C lo hi) :=
    fun i => by
      by_cases hi' : i ∈ I
      · have hin := hI i hi'
        obtain ⟨w1, w2, w3, w4⟩ := wt i hi'
        have k0 := w1.pos
        have wm : Wt Q₀ (2 * k₀ + 2) (mid i) := by
          rw [hmid]; exact ((w2.add w3).div (Wt.two hQ₀)).mono hQ₀ (by omega)
        obtain ⟨o1, o2, o3⟩ := ord i hin
        obtain ⟨m1, m2⟩ := md i hin
        obtain ⟨m, Q, ε, e, h1, h2⟩ := exists_floor_lift (k₀ := 2 * k₀ + 2) g hQ₀ rc hS' hcard
          (by omega) m2 o3 (fun x h1 h2 => hS i hi' x (by linarith) h2)
          ((fl i hi').1 (mid i) m1 m2)
          (inT (b i) (by linarith [hlo i hin]) (by linarith [hhi i hin])) cC vC
          (w3.mono hQ₀ (by omega)) wm (w4.mono hQ₀ (by omega))
        rw [e46] at h1
        exact ⟨m, Q, ε, e, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun _ => ∅, 0, fun _ => 0, fun h => absurd h hi'⟩
  choose mT QT εT eT hT' using exT
  -- the zones
  have e1 : ∀ i, 2 * i / 2 = i := fun i => by omega
  have e2 : ∀ i, (2 * i + 1) / 2 = i := fun i => by omega
  have e3 : ∀ i, 2 * i % 2 = 0 := fun i => by omega
  have e4 : ∀ i, (2 * i + 1) % 2 = 1 := fun i => by omega
  obtain ⟨za, hza, hza'⟩ : ∃ za : ℕ → ℝ,
      (∀ i ∈ I, za (2 * i) = α i ∧ za (2 * i + 1) = mid i) ∧
      (∀ i ∉ I, za (2 * i) = mid i ∧ za (2 * i + 1) = mid i) :=
    ⟨fun l => if l / 2 ∈ I then (if l % 2 = 0 then α (l / 2) else mid (l / 2)) else mid (l / 2),
      fun i hi' => by simp [e1, e2, e3, e4, hi'], fun i hi' => by simp [e1, e2, hi']⟩
  obtain ⟨zb, hzb, hzb'⟩ : ∃ zb : ℕ → ℝ,
      (∀ i ∈ I, zb (2 * i) = mid i ∧ zb (2 * i + 1) = β i) ∧
      (∀ i ∉ I, zb (2 * i) = mid i ∧ zb (2 * i + 1) = mid i) :=
    ⟨fun l => if l / 2 ∈ I then (if l % 2 = 0 then mid (l / 2) else β (l / 2)) else mid (l / 2),
      fun i hi' => by simp [e1, e2, e3, e4, hi'], fun i hi' => by simp [e1, e2, hi']⟩
  obtain ⟨ze, hze⟩ : ∃ ze : ℕ → Sp 2 → ℝ, ∀ i, ze (2 * i) = eB i ∧ ze (2 * i + 1) = eT i :=
    ⟨fun l => if l % 2 = 0 then eB (l / 2) else eT (l / 2), fun i => by simp [e1, e2, e3, e4]⟩
  have par : ∀ l : ℕ, ∃ i, l = 2 * i ∨ l = 2 * i + 1 := fun l => ⟨l / 2, by omega⟩
  have zab : ∀ l < 2 * (n + 1), za l ≤ zb l := by
    intro l hl
    obtain ⟨i, rfl | rfl⟩ := par l
    · have hin : i ≤ n := by omega
      by_cases hi' : i ∈ I
      · rw [(hza i hi').1, (hzb i hi').1]; linarith [(ord i hin).1, (md i hin).1]
      · rw [(hza' i hi').1, (hzb' i hi').1]
    · have hin : i ≤ n := by omega
      by_cases hi' : i ∈ I
      · rw [(hza i hi').2, (hzb i hi').2]; linarith [(ord i hin).2.2, (md i hin).2]
      · rw [(hza' i hi').2, (hzb' i hi').2]
  have zstep : ∀ l, l + 1 < 2 * (n + 1) → zb l ≤ za (l + 1) := by
    intro l hl
    obtain ⟨i, rfl | rfl⟩ := par l
    · by_cases hi' : i ∈ I
      · rw [(hzb i hi').1, (hza i hi').2]
      · rw [(hzb' i hi').1, (hza' i hi').2]
    · have e : 2 * i + 1 + 1 = 2 * (i + 1) := by ring
      rw [e]
      have hin : i < n := by omega
      have h1 : zb (2 * i + 1) ≤ β i := by
        by_cases hi' : i ∈ I
        · rw [(hzb i hi').2]
        · rw [(hzb' i hi').2]; linarith [(md i hin.le).2, (ord i hin.le).2.2]
      have h2 : α (i + 1) ≤ za (2 * (i + 1)) := by
        by_cases hi' : i + 1 ∈ I
        · rw [(hza (i + 1) hi').1]
        · rw [(hza' (i + 1) hi').1]; linarith [(md (i + 1) hin).1, (ord (i + 1) hin).1]
      linarith [nx i hin]
  have hz : ∀ i j, i < j → j < 2 * (n + 1) → zb i ≤ za j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun h => zstep i h
    | succ j hj ih =>
      exact fun h => ((ih (by omega)).trans (zab j (by omega))).trans (zstep j h)
  -- the displacement of each zone
  have one : (1 : ℝ) ≤ 5 * N * R₀ := by nlinarith [g.one_le, g.one_le']
  have nc : (0 : ℝ) ≤ T.faces.ncard := Nat.cast_nonneg _
  have triv : ∀ (e : Sp 2 → ℝ) (c lo hi : ℝ),
      IsDist (5 * N * R₀) (lft e c c) (wall C lo hi) (wall C lo hi) ∧
      IsRatPW Q₀ (18 * k + 5) (5 * T.faces.ncard + 1) (lft e c c) (wall C lo hi) :=
    fun e c lo hi => by
      rw [lft_self]
      exact ⟨(isDist_id_wall cC vC lo hi).mono one,
        (isRatPW_id hQ₀ _).mono hQ₀ (by omega) (by linarith) subset_rfl⟩
  have hd : ∀ l < 2 * (n + 1), ∀ lo hi : ℝ, lo ≤ za l → zb l ≤ hi →
      IsDist (5 * N * R₀) (lft (ze l) (za l) (zb l)) (wall C lo hi) (wall C lo hi) ∧
      IsRatPW Q₀ (18 * k + 5) (5 * T.faces.ncard + 1) (lft (ze l) (za l) (zb l))
        (wall C lo hi) := by
    intro l hl lo' hi' h1 h2
    obtain ⟨i, rfl | rfl⟩ := par l
    · by_cases hi' : i ∈ I
      · rw [(hza i hi').1] at h1 ⊢
        rw [(hzb i hi').1] at h2 ⊢
        rw [(hze i).1]
        obtain ⟨d1, d2⟩ := (hB i hi').2 lo' _ h1 h2
        exact ⟨d1, d2.mono hQ₀ le_rfl (by linarith) subset_rfl⟩
      · rw [(hza' i hi').1, (hzb' i hi').1]; exact triv _ _ _ _
    · by_cases hi' : i ∈ I
      · rw [(hza i hi').2] at h1 ⊢
        rw [(hzb i hi').2] at h2 ⊢
        rw [(hze i).2]
        obtain ⟨d1, d2⟩ := (hT' i hi').2 lo' _ h1 h2
        exact ⟨d1, d2.mono hQ₀ le_rfl (by linarith) subset_rfl⟩
      · rw [(hza' i hi').2, (hzb' i hi').2]; exact triv _ _ _ _
  have lo_le : ∀ l < 2 * (n + 1), lo ≤ za l := by
    intro l hl
    obtain ⟨i, rfl | rfl⟩ := par l
    all_goals
      have hin : i ≤ n := by omega
      have := hlo i hin
      have := (ord i hin).1
      have := (md i hin).1
      by_cases hi' : i ∈ I
    · rw [(hza i hi').1]; linarith
    · rw [(hza' i hi').1]; linarith
    · rw [(hza i hi').2]; linarith
    · rw [(hza' i hi').2]; linarith
  have le_hi : ∀ l < 2 * (n + 1), zb l ≤ hi := by
    intro l hl
    obtain ⟨i, rfl | rfl⟩ := par l
    all_goals
      have hin : i ≤ n := by omega
      have := hhi i hin
      have := (ord i hin).2.2
      have := (md i hin).2
      by_cases hi' : i ∈ I
    · rw [(hzb i hi').1]; linarith
    · rw [(hzb' i hi').1]; linarith
    · rw [(hzb i hi').2]; linarith
    · rw [(hzb' i hi').2]; linarith
  have lohi : lo ≤ hi := by
    have := hlo 0 (Nat.zero_le n)
    have := hhi 0 (Nat.zero_le n)
    obtain ⟨o1, o2, o3⟩ := ord 0 (Nat.zero_le n)
    linarith
  obtain ⟨L1, L2⟩ := mlft_isDist hQ₀ (w := 18 * k + 5) (by omega) cC vC ze za zb (2 * (n + 1))
    zab hz hd lo hi lo_le le_hi lohi
  refine ⟨mlft (2 * (n + 1)) ze za zb, L1, L2, fun x => hor_mlft, fun y hy => ?_,
    fun i hi' => ?_, fun i hi' => ?_⟩
  · refine mem_mlft_image_fix hz fun l hl => ?_
    obtain ⟨i, rfl | rfl⟩ := par l
    · have hin : i ≤ n := by omega
      by_cases hi' : i ∈ I
      · rw [(hza i hi').1, (hzb i hi').1]
        exact (hy i hi').imp id fun c => by linarith [(md i hin).2, (ord i hin).2.2]
      · rw [(hza' i hi').1, (hzb' i hi').1]; exact le_total _ _
    · have hin : i ≤ n := by omega
      by_cases hi' : i ∈ I
      · rw [(hza i hi').2, (hzb i hi').2]
        exact (hy i hi').imp (fun c => by linarith [(md i hin).1, (ord i hin).1]) id
      · rw [(hza' i hi').2, (hzb' i hi').2]; exact le_total _ _
  · refine ⟨mB i, QB i, εB i, eB i, (hB i hi').1, fun y h1 h2 => ?_⟩
    have hin := hI i hi'
    have := mem_mlft_image_zone (e := ze) (X := S'.space) hz (k := 2 * i) (by omega) (y := y)
      (by rw [(hza i hi').1]; exact h1) (by rw [(hzb i hi').1]; exact h2)
    rwa [(hza i hi').1, (hzb i hi').1, (hze i).1] at this
  · refine ⟨mT i, QT i, εT i, eT i, (hT' i hi').1, fun y h1 h2 => ?_⟩
    have hin := hI i hi'
    have := mem_mlft_image_zone (e := ze) (X := S'.space) hz (k := 2 * i + 1) (by omega) (y := y)
      (by rw [(hza i hi').2]; exact h1) (by rw [(hzb i hi').2]; exact h2)
    rwa [(hza i hi').2, (hzb i hi').2, (hze i).2] at this

end DetCofPos.Alexander
