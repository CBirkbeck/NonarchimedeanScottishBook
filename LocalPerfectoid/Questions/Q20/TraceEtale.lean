module
public import LocalPerfectoid.Questions.Q20.TraceReduced
public import LocalPerfectoid.Questions.Q20.TraceTensor
public import LocalPerfectoid.Questions.Q20.TraceRadical
public import LocalPerfectoid.Questions.Q20.TraceAfter
public import TauCeti.RingTheory.Etale.Discriminant
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Finite étaleness on the locus of a maximal trace minor -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct

set_option maxHeartbeats 2000000

private theorem etale_of_reduced {K R : Type} [Field K] [PerfectField K] [CommRing R]
    [Algebra K R] [Module.Finite K R] [IsReduced R] : Algebra.Etale K R := by
  have : IsArtinianRing R := .of_finite K R
  let _ (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field _
  exact (Algebra.Etale.iff_exists_algEquiv_prod K R).mpr
    ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi R).restrictScalars K,
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

variable {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsReduced B] (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]
    [SMulCommClass G A B]
    (t : B →ₗ[A] A) (ht : ∀ x, algebraMap A B (t x) = ∑ g : G, g • x)
    (b : ι → B) (hb : Submodule.span A (Set.range b) = ⊤) {r : ℕ}

include ht hb in
/-- A reduced algebra is finite free and étale where a trace minor
becomes invertible, the next minors vanish and the group order is a unit.
The group trace need not agree with the ordinary algebra trace. -/
theorem etale_unit (hg : IsUnit (Fintype.card G : B))
    (u v : Fin r → ι) (h : IsUnit (minor t b u v))
    (hl : ∀ u' v' : Fin (r+1) → ι, minor t b u' v' = 0) :
    Algebra.Etale A B := by
  obtain ⟨a,ha⟩ := minor_basis t b hb (group_radical G t ht hg) u v h hl
  apply TauCeti.Algebra.etale_of_isUnit_discr a
  by_contra hn
  obtain ⟨m,hm,hdm⟩ := exists_max_ideal_of_mem_nonunits hn
  let K := AlgebraicClosure m.ResidueField
  let _ : Algebra A K := ((algebraMap m.ResidueField K).comp
    (algebraMap A m.ResidueField)).toAlgebra
  have hzero : algebraMap A K (Algebra.discr A a) = 0 := by
    change algebraMap m.ResidueField K (algebraMap A m.ResidueField (Algebra.discr A a)) = 0
    rw [Ideal.algebraMap_residueField_eq_zero.mpr hdm,map_zero]
  apply (TauCeti.Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange a K).mpr _ hzero
  obtain ⟨_,_,s,hs,hst⟩ := trace_tensor G ht K
  let j := (Algebra.TensorProduct.includeRight : B →ₐ[A] K ⊗[A] B).toRingHom
  have hu := h.map (algebraMap A K)
  rw [minor_map t b s _ j hst] at hu
  have : IsReduced (K ⊗[A] B) :=
    reduced_of_minor G s hs (j ∘ b) u v hu (a.baseChange K)
      (fun i ↦ by rw [Module.Basis.baseChange_apply,ha];rfl)
  have : Module.Finite K (K ⊗[A] B) := Module.Finite.of_basis (a.baseChange K)
  exact etale_of_reduced

include ht hb in
/-- The next minors may vanish only after multiplying by p times the
group order. Over the indicated open locus any base change is étale,
even with zero divisors in the original algebra. -/
theorem etale_of_minor (u v : Fin r → ι) (p : ℕ)
    (hl : ∀ u' v' : Fin (r+1) → ι, (p:A) * (Fintype.card G : A) * minor t b u' v' = 0)
    (S : Type) [CommRing S] [Algebra A S]
    (hd : IsUnit (algebraMap A S ((p:A) * (Fintype.card G : A) * minor t b u v))) :
    Algebra.Etale S (S ⊗[A] B) := by
  refine etale_after A B _ ?_ S hd
  intro R _ _ _ he
  obtain ⟨_,_,s,hs,hst⟩ := trace_tensor G ht R
  let j := (Algebra.TensorProduct.includeRight : B →ₐ[A] R ⊗[A] B).toRingHom
  rw [map_mul] at he
  have h₁ := isUnit_of_mul_isUnit_left he
  have h₂ := isUnit_of_mul_isUnit_right he
  rw [minor_map t b s _ j hst] at h₂
  have hg : IsUnit (Fintype.card G : R ⊗[A] B) := by
    rw [map_mul,map_natCast,map_natCast] at h₁
    simpa only [map_natCast] using (isUnit_of_mul_isUnit_right h₁).map
      (algebraMap R (R ⊗[A] B))
  refine etale_unit G s hs (j ∘ b) (tensor_span b hb R) hg u v h₂ ?_
  intro u' v'
  have hq := congrArg (algebraMap A R) (hl u' v')
  rw [map_mul,map_zero,minor_map t b s _ j hst] at hq
  exact h₁.mul_right_inj.mp (hq.trans (mul_zero _).symm)

end ScottishTwenty.Shell
end
