module
public import LocalPerfectoid.Questions.Q20.TraceIntegral
public import Mathlib.RingTheory.Discriminant

/-! # Integral control of basis coordinates by the inverse trace matrix -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Polynomial Matrix

set_option maxHeartbeats 800000

variable {R S O : Type} [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra R S] [Algebra O S] [IsScalarTower O R S]
    {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integral_coordinates [IsReduced R] (b : Module.Basis ι R S)
    (h : IsUnit (Algebra.discr R b)) (hb : ∀ i, IsIntegral O (b i))
    {a : R} (ha : ∀ i j, IsIntegral O (a * ((Algebra.traceMatrix R b)⁻¹ i j)))
    {x : S} (hx : IsIntegral O x) (i : ι) : IsIntegral O (a * b.equivFun x i) := by
  let N := Algebra.traceMatrix R b
  have hh : IsUnit N.det := h
  have he : b.equivFun x = N⁻¹ *ᵥ (fun j ↦ Algebra.trace R S (x * b j)) := by
    rw [← Algebra.traceMatrix_of_basis_mulVec,mulVec_mulVec,N.nonsing_inv_mul hh,one_mulVec]
  rw [he,mulVec,dotProduct,Finset.mul_sum]
  apply IsIntegral.sum
  intro j _
  rw [← mul_assoc]
  exact (ha i j).mul (trace_integral b (hx.mul (hb j)))

end ScottishTwenty.Ordinary
end
