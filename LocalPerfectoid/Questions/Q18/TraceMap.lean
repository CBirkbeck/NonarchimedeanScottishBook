module

public import LocalPerfectoid.Questions.Q18.TraceModulus
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.AdjoinRoot.Basic

/-! # Arbitrary scalar extension of trace witnesses -/

@[expose] public section

namespace ScottishEighteen
open TensorProduct
noncomputable section

variable {C D : Type} [CommRing C] [CommRing D]

/-- A trace witness specializes under every homomorphism respecting the
integral subrings. In particular the map may have a nontrivial kernel. -/
theorem HasTrace.map (p : ℕ) {R : Subring C} {S : Subring D}
    (f : C →+* D) (hr : ∀ x ∈ R, f x ∈ S) {π a : C} (h : HasTrace p R π a) :
    HasTrace p S (f π) (f a) := by
  obtain ⟨x, hx, ht⟩ := h
  by_cases hb : ∃ s : Finset (testRing p π a), Nonempty (Module.Basis s C (testRing p π a))
  · obtain ⟨s, ⟨b⟩⟩ := hb
    let := Module.Free.of_basis b
    let := f.toAlgebra
    let g : R →+* S := (f.comp R.subtype).codRestrict S fun x ↦ hr x x.property
    let e : D ⊗[C] testRing p π a ≃ₐ[D] testRing p (f π) (f a) :=
      (AdjoinRoot.algebraTensorAlgEquiv D (testPoly p π a)).trans
        (AdjoinRoot.algEquivOfEq D _ _ (by
          change (testPoly p π a).map f = testPoly p (f π) (f a)
          simp [testPoly]))
    let i : testRing p π a →ₐ[C] D ⊗[C] testRing p π a := Algebra.TensorProduct.includeRight
    refine ⟨e ((1 : D) ⊗ₜ[C] x), IsIntegral.map_of_comp_eq g
      (e.toAlgHom.toRingHom.comp i.toRingHom) ?_ hx, ?_⟩
    · ext r
      change algebraMap D _ (f (r : C)) = e (i (algebraMap C _ (r : C)))
      rw [i.commutes, IsScalarTower.algebraMap_apply C D, e.commutes]
      rfl
    · rw [Algebra.trace_eq_of_algEquiv, TauCeti.Algebra.trace_baseChange_tmul, ht]
      rfl
  · rw [Algebra.trace_eq_zero_of_not_exists_basis C hb, LinearMap.zero_apply] at ht
    exact ⟨0, isIntegral_zero, by rw [map_zero, ← ht, map_zero]⟩

end
end ScottishEighteen
