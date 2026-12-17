module

public import LocalPerfectoid.Questions.Q20.Double
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Module topology on an arbitrary double

The identity for multiplication uses only linear maps and the scalar action.
There is no finiteness or closedness condition on the ideal.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Double

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

private theorem topological_aux {B : Type} [CommRing B] [Algebra A B]
    [TopologicalSpace B] [IsModuleTopology A B] (l r : B →ₗ[A] A)
    (h : ∀ x y : B, x * y = l x • y + r y • x - algebraMap A B (l x * r y)) :
    IsTopologicalRing B := by
  have := IsModuleTopology.isTopologicalAddGroup A B
  have hl := IsModuleTopology.continuous_of_linearMap l
  have hr := IsModuleTopology.continuous_of_linearMap r
  have hd := IsModuleTopology.continuous_of_linearMap (Algebra.linearMap A B)
  refine { continuous_mul := ?_ }
  have hu := hl.comp (continuous_fst (Y := B))
  have hv := hr.comp (continuous_snd (X := B))
  change Continuous (fun z : B × B ↦ z.1 * z.2)
  simp_rw [h]
  exact ((hu.smul continuous_snd).add (hv.smul continuous_fst)).sub (hd.comp (hu.mul hv))

/-- The A-module topology makes the double along any ideal a topological ring. -/
theorem module_ring (J : Ideal A) :
    letI := moduleTopology A (ring A J)
    IsTopologicalRing (ring A J) := by
  let := moduleTopology A (ring A J)
  have : IsModuleTopology A (ring A J) := ⟨rfl⟩
  let l := ((AlgHom.fst A A A).comp (ring A J).val).toLinearMap
  let r := ((AlgHom.snd A A A).comp (ring A J).val).toLinearMap
  apply topological_aux l r
  intro x y
  apply Subtype.ext
  change (x.val.1 * y.val.1, x.val.2 * y.val.2) =
    (x.val.1 * y.val.1 + y.val.2 * x.val.1 - x.val.1 * y.val.2,
     x.val.1 * y.val.2 + y.val.2 * x.val.2 - x.val.1 * y.val.2)
  exact Prod.ext (by dsimp; ring) (by dsimp; ring)

end ScottishTwenty.Ordinary.Double
end
