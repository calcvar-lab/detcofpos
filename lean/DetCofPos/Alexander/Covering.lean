import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cocycles modulo two on a simply connected space

* `exists_section`: let `U i` be open sets that cover a simply connected, locally path-connected
  space `X`, and let `c i j` be locally constant functions on `U i ∩ U j` with values in `Bool` and
  with the cocycle relation. Then `c i j` is the difference of two locally constant functions, on
  `U i` and on `U j`.

The cocycle defines a covering of `X` with two sheets, and a covering of `X` has a section.
-/

open Set Topology

namespace DetCofPos.Alexander

theorem exists_section {X ι : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) (c : ι → ι → X → Bool)
    (hc : ∀ i j, ContinuousOn (c i j) (U i ∩ U j)) (h0 : ∀ i, ∀ x ∈ U i, c i i x = false)
    (h1 : ∀ i j k, ∀ x ∈ U i ∩ U j ∩ U k, (c i j x ^^ c j k x) = c i k x) :
    ∃ s : ι → X → Bool, (∀ i, ContinuousOn (s i) (U i)) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, s j x = (s i x ^^ c i j x) := by
  choose idx hidx using hcov
  let Z : FiberBundleCore ι X Bool :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := idx
      mem_baseSet_at := hidx
      coordChange := fun i j x a => a ^^ c i j x
      coordChange_self := fun i x hx a => by simp [h0 i x hx]
      continuousOn_coordChange := fun i j => by
        have h2 : Continuous fun p : Bool × Bool => (p.1 ^^ p.2) := continuous_of_discreteTopology
        exact h2.comp_continuousOn (continuousOn_snd.prodMk
          ((hc i j).comp continuousOn_fst fun p hp => hp.1))
      coordChange_comp := fun i j k x hx a => by rw [Bool.xor_assoc, h1 i j k x hx] }
  have hcover : IsCoveringMap Z.proj :=
    FiberBundle.isCoveringMap (F := Bool) (E := Z.Fiber)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨g, ⟨-, hg⟩, -⟩ := hcover.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀
    (⟨x₀, false⟩ : Z.TotalSpace) rfl
  have hg : ∀ x, (g x).1 = x := fun x => congrFun hg x
  refine ⟨fun i x => (Z.localTriv i (g x)).2, fun i => ?_, fun i j x hx => ?_⟩
  · refine continuousOn_snd.comp (t := univ) (((Z.localTriv i).continuousOn_toFun).comp
      g.continuous.continuousOn fun x hx => ?_) fun _ _ => mem_univ _
    exact (Z.mem_localTriv_source i _).2 (by rw [← Z.baseSet_at, hg]; exact hx)
  · simp only [Z.localTriv_apply]
    rw [hg]
    have h2 := h1 (idx x) i j x ⟨⟨hidx x, hx.1⟩, hx.2⟩
    change (_ ^^ c (idx x) j x) = ((_ ^^ c (idx x) i x) ^^ c i j x)
    rw [← h2]
    exact (Bool.xor_assoc _ _ _).symm

end DetCofPos.Alexander
