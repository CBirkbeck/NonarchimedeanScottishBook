module
public import LocalPerfectoid.Questions.Q32.NilLocalAlgebra

/-! # Continuous dual coordinates over a product of fields -/
@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [T2Space B] [Algebra K B] [ContinuousSMul K B] [Module.Finite K B]
    {ι : Type*} [Fintype ι]

/-- Use the coordinates over K separately on each idempotent summand.
There is no constant rank assumption on the different summands. -/
theorem split_coordinates (i : (ι → K) →ₐ[K] B) (r : B →ₐ[K] (ι → K))
    (hr : ∀ x, r (i x) = x) (hn : ∀ y, IsNilpotent (y - i (r y))) :
    ∃ d : SplitNil (ι → K) B (Fin (Module.finrank K B)), d.inc = i.toRingHom := by
  classical
  let v := Module.finBasis K B
  let e (q : ι) : ι → K := Pi.single q 1
  have mul (q : ι) (x : ι → K) : i (e q) * i x = x q • i (e q) := by
    rw [← map_mul,← map_smul]
    congr 1
    ext j
    by_cases h : j = q
    · subst j; simp [e]
    · simp [e,Pi.single_eq_of_ne h]
  let l (j : Fin (Module.finrank K B)) : B →+ (ι → K) :=
    { toFun := fun y q => v.coord j (i (e q) * y)
      map_zero' := by ext q; simp
      map_add' := fun x y => by ext q; simp [mul_add] }
  refine ⟨⟨i.toRingHom,r.toRingHom,i.toLinearMap.continuous_of_finiteDimensional,
    r.toLinearMap.continuous_of_finiteDimensional, hr, hn, v, l, ?_, ?_, ?_⟩, rfl⟩
  · intro j
    exact continuous_pi fun q => (v.coord j).continuous_of_finiteDimensional.comp
      (continuous_const.mul continuous_id)
  · intro j x y
    ext q
    change v.coord j (i (e q) * (i x * y)) = x q * v.coord j (i (e q) * y)
    rw [← mul_assoc,mul,smul_mul_assoc,map_smul,smul_eq_mul]
  · intro y
    have he : ∑ q, e q = 1 := by
      ext j
      simp [e,Finset.sum_apply,Pi.single_apply]
    have eq (q : ι) : i (e q) * (∑ j, i (l j y) * v j) = i (e q) * y := by
      rw [Finset.mul_sum]
      simp_rw [← mul_assoc,mul,smul_mul_assoc,← mul_smul_comm]
      rw [← Finset.mul_sum]
      have h : (∑ j, l j y q • v j) = i (e q) * y := v.sum_repr (i (e q) * y)
      rw [h,← mul_assoc,← map_mul,show e q * e q = e q by
        ext j; by_cases h' : j = q <;> simp [e,h']]
    have H := Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) (fun q _ => eq q)
    simp only [← Finset.sum_mul,← map_sum,he,map_one,one_mul] at H
    exact H

end LocalPerfectoid.ScottishBook
