module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Topology.Order.Compact

/-!
# Taking the maximum over a compact family of field absolute values
-/

public section

namespace ScottishBookUniform


/-- The pointwise maximum of a continuous compact family of multiplicative
seminorms on a field is a submultiplicative ring norm. -/
theorem exists_sup_norm {A : Type*} {ι : Type*} [Field A] [TopologicalSpace ι] [CompactSpace ι]
    [Nonempty ι] (v : ι → MulRingSeminorm A) (hc : ∀ a, Continuous (fun i => v i a)) :
    ∃ M : RingNorm A, ∀ a : A, IsGreatest (Set.range (fun i => v i a)) (M a) := by
  choose i _ hi using fun a =>
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (hc a).continuousOn
  have h (a : A) (j : ι) : v j a ≤ v (i a) a := hi a (Set.mem_univ j)
  let M : RingNorm A :=
    { toFun := fun a => v (i a) a
      map_zero' := map_zero _
      add_le' := fun a b => (map_add_le_add _ _ _).trans (add_le_add (h a _) (h b _))
      mul_le' := fun a b => (map_mul _ _ _).le.trans
        (mul_le_mul (h a _) (h b _) (apply_nonneg _ _) (apply_nonneg _ _))
      neg' := fun a => by
        rw [map_neg_eq_map]
        exact le_antisymm (h a _) (by simpa only [map_neg_eq_map] using h (-a) (i a))
      eq_zero_of_map_eq_zero' := fun _ => (map_eq_zero _).mp }
  refine ⟨M, fun a => ⟨⟨i a, rfl⟩, ?_⟩⟩
  rintro _ ⟨j, rfl⟩
  exact h a j

end ScottishBookUniform
