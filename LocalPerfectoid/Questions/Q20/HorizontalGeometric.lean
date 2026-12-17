module
public import LocalPerfectoid.Questions.Q20.HorizontalFiber
public import LocalPerfectoid.Questions.Q20.UnramifiedCriterion
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced

/-! # Arbitrary field-valued fibres of integral algebras

Each reduced algebraic fibre over a perfect residue field is a union
of finite étale algebras. It therefore remains reduced after any field
extension, with no algebraicity condition on that extension.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TensorProduct TauCeti TauCeti.Huber TauCeti.Perfectoid

set_option maxHeartbeats 2200000

private theorem integral_tensor_reduced (k : Type) [Field k] [PerfectField k]
    (R : Type) [CommRing R] [Algebra k R] [Algebra.IsIntegral k R] [IsReduced R]
    (K : Type*) [Field K] [Algebra k K] : IsReduced (K ⊗[k] R) := by
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro C hC
  have := (Subalgebra.fg_iff_finiteType _).mp hC
  have : Module.Finite k C := Algebra.IsIntegral.finite
  have : IsReduced C := isReduced_of_injective C.val Subtype.val_injective
  have : IsArtinianRing C := .of_finite k C
  let _ (m : MaximalSpectrum C) : Field (C ⧸ m.asIdeal) := Ideal.Quotient.field _
  have : Algebra.Etale k C := (Algebra.Etale.iff_exists_algEquiv_prod k C).mpr
    ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi C).restrictScalars k,
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
  exact Algebra.FormallyUnramified.isReduced_of_field K _

variable (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] {B : Type} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]

include p

/-- A reduced fibre at the kernel gives reducedness over any field
receiving the chosen map, even for arbitrary transcendence degree. -/
theorem field_of_reduced_fiber (K : Type*) [Field K] [Algebra A K]
    (h : letI := RingHom.ker_isPrime (algebraMap A K)
         IsReduced ((RingHom.ker (algebraMap A K)).Fiber B)) :
    IsReduced (K ⊗[A] B) := by
  let q := RingHom.ker (algebraMap A K)
  have : q.IsPrime := RingHom.ker_isPrime _
  have hu : q.primeCompl ≤ Submonoid.comap (algebraMap A K) (IsUnit.submonoid K) :=
    fun _ ha ↦ isUnit_iff_ne_zero.mpr ha
  let φ := Ideal.ResidueField.lift q (algebraMap A K) le_rfl hu
  let := φ.toAlgebra
  have : IsScalarTower A q.ResidueField K := IsScalarTower.of_algebraMap_eq fun y ↦
    (Ideal.ResidueField.lift_algebraMap q (algebraMap A K) le_rfl hu y).symm
  have : IsReduced (q.Fiber B) := h
  have := Descent.perfect_residue p q
  have : IsReduced (K ⊗[q.ResidueField] q.Fiber B) :=
    integral_tensor_reduced q.ResidueField (q.Fiber B) K
  let e := Algebra.TensorProduct.cancelBaseChange A q.ResidueField K K B
  exact isReduced_of_injective e.symm e.symm.injective

/-- Field-valued fibres in any universe, including transcendental
extensions of the residue fields. -/
theorem fields_of_reduced_fibers (h : ∀ q : Ideal A, [q.IsPrime] → IsReduced (q.Fiber B))
    (K : Type*) [Field K] [Algebra A K] : IsReduced (K ⊗[A] B) := by
  have := RingHom.ker_isPrime (algebraMap A K)
  exact field_of_reduced_fiber p K (h (RingHom.ker (algebraMap A K)))

/-- Every field-valued fibre in which p is nonzero is reduced. -/
theorem horizontal_field (hB : SwanSeminormal B) (K : Type*) [Field K] [Algebra A K]
    (hp : (p:K) ≠ 0) : IsReduced (K ⊗[A] B) := by
  have := RingHom.ker_isPrime (algebraMap A K)
  apply field_of_reduced_fiber p
  apply horizontal_fiber p hB
  rw [RingHom.mem_ker,map_natCast]
  exact hp

/-- In particular, reduced algebraic fibres imply geometric reducedness
for an integral algebra over a complete perfectoid Tate ring. -/
theorem geometric_of_reduced_fibers (h : ∀ q : Ideal A, [q.IsPrime] → IsReduced (q.Fiber B)) :
    Algebra.IsGeometricallyReduced A B := by
  constructor
  intro q _
  exact fields_of_reduced_fibers p h _

end ScottishTwenty.Ordinary
end
