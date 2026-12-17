module
public import LocalPerfectoid.Questions.Q21.TameRoot

/-! # The monogenic extension away from the branch locus -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber TensorProduct

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
  {d : ℕ} (b : Module.Basis (Fin d) A R) {t : R} {z : A}
  (hb : ∀ i, b i = t ^ i.val) (ht : t ^ d = algebraMap A R z)

include hb ht in
theorem etale_basis (hd : IsUnit (d : A)) (hz : IsUnit z) :
    Algebra.Etale A R := by
  have : Module.Finite A R := Module.Finite.of_basis b
  have : Module.Free A R := Module.Free.of_basis b
  have hu := hd.mul hz
  rw [Algebra.etale_iff_projectiveTraceForm_bijective]
  constructor
  · intro x y h
    apply b.repr.injective
    ext i
    have he := DFunLike.congr_fun h (t ^ (d - i.val))
    rw [Algebra.projectiveTraceForm_apply, Algebra.projectiveTraceForm_apply,
      Algebra.projectiveTrace_eq_trace, mul_comm x, mul_comm y,
      trace_coord b hb ht, trace_coord b hb ht] at he
    exact hz.mul_left_cancel (hd.mul_left_cancel he)
  · intro f
    refine ⟨∑ i, (f (b i) * ↑hu.unit⁻¹) • t ^ (d - i.val), ?_⟩
    apply b.ext
    intro j
    rw [Algebra.projectiveTraceForm_apply, Algebra.projectiveTrace_eq_trace,
      Finset.sum_mul]
    simp only [smul_mul_assoc, map_sum, map_smul, trace_pair b hb ht]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, smul_eq_mul, mul_assoc, hu.val_inv_mul, mul_one]
    · intro i _ hi
      rw [ite_eq_right hi, smul_zero]
    · simp

include hb ht in
theorem etale_tensor (D : Type*) [CommRing D] [Algebra A D]
    (hd : IsUnit (d : A)) (hz : IsUnit (algebraMap A D z)) :
    Algebra.Etale D (D ⊗[A] R) := by
  let u : R →ₐ[A] D ⊗[A] R := Algebra.TensorProduct.includeRight
  apply etale_basis (b.baseChange D) (t := u t) _ _ _ hz
  · intro i
    rw [Module.Basis.baseChange_apply, hb, ← map_pow]
    rfl
  · rw [← map_pow, ht, u.commutes, IsScalarTower.algebraMap_apply A D (D ⊗[A] R)]
  · simpa only [map_natCast] using hd.map (algebraMap A D)

end ScottishTwentyOne.TameRoot
end
