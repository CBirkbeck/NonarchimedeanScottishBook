module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-! # Closed algebraically closed subfields and topological generators -/
open Polynomial Topology

namespace ScottishBookTame
variable {K : Type*} [Field K]

theorem range_algClosed [IsAlgClosed K] (f : K →+* K) : IsAlgClosed f.fieldRange := by
  apply IsAlgClosed.of_ringEquiv K _ (RingEquiv.ofBijective f.rangeRestrictField ?_)
  refine ⟨f.rangeRestrictField.injective, ?_⟩
  rintro ⟨a, b, rfl⟩
  exact ⟨b, rfl⟩

theorem mem_of_alg (H : Subfield K) [IsAlgClosed H] {L : Subfield K} (hl : L ≤ H)
    {z : K} (hz : IsAlgebraic L z) : z ∈ H := by
  obtain ⟨P, hP, h⟩ := hz
  let j := Subfield.inclusion hl
  have hne : P.map j ≠ 0 := (Polynomial.map_ne_zero_iff j.injective).2 hP
  have hroot : ((P.map j).map H.subtype).IsRoot z := by
    rw [Polynomial.map_map, IsRoot, eval_map]
    exact h
  obtain ⟨u, hu⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hne hroot
  exact hu ▸ u.property

theorem alg_mem (H : Subfield K) [IsAlgClosed H] {t : K} (ht : t ∈ H)
    {z : K} (hz : IsAlgebraic (Subfield.closure ({t} : Set K)) z) : z ∈ H :=
  mem_of_alg H (Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr ht)) hz

theorem surj_of_generator [TopologicalSpace K] [IsAlgClosed K] (t : K)
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z})
    (f : K →+* K) (hf : IsClosed (f.fieldRange : Set K)) (ht : t ∈ f.fieldRange) :
    Function.Surjective f := by
  let := range_algClosed f
  intro a
  exact hf.closure_subset_iff.mpr (fun _ hz => alg_mem f.fieldRange ht hz) (hd a)

end ScottishBookTame
