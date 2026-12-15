module

public import LocalPerfectoid.Questions.Q25.ClosureTest
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.ClosedIdeal

/-! # The remaining input in the standard quotient-norm formulation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

section Quotient

variable {C B : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
    [CommRing B] [Algebra C B] {n : ℕ} (v : ↥(Disc.Tate (Fin n) C) →ₐ[C] B)

theorem of_quotient_norm (hs : Surjective v)
    (h : ∀ t, ‖Ideal.Quotient.mk (RingHom.ker v.toRingHom) t‖ = supSeminorm C (v t))
    (b : B) (hb : supSeminorm C b ≤ 1) :
    ∃ t, supSeminorm C t ≤ 1 ∧ v t = b := by
  obtain ⟨x,rfl⟩ := hs b
  let J := RingHom.ker v.toRingHom
  obtain ⟨t,ht,he⟩ := J.exists_mk_eq_and_norm_eq_isRestricted_subring (Ideal.Quotient.mk J x)
  refine ⟨t,isAffinoidAlgebra_tate.supSeminorm_le_norm t |>.trans
    (he.trans_le ((h x).trans_le hb)),sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact RingHom.mem_ker.mp (Ideal.Quotient.eq.mp ht)

/-- The classical quotient-norm theorem for reduced strict affinoids
over a fixed ground field. -/
def QuotientNorm (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L]
    [CompleteSpace L] : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra L R] [Nontrivial R] [IsReduced R],
    IsAffinoidAlgebra L R →
    ∃ (m : ℕ) (q : ↥(Disc.Tate (Fin m) L) →ₐ[L] R), Surjective q ∧
      ∀ t, ‖Ideal.Quotient.mk (RingHom.ker q.toRingHom) t‖ = supSeminorm L (q t)

theorem integral_lifts (H : QuotientNorm C) [Nontrivial B] [IsReduced B]
    (hB : IsAffinoidAlgebra C B) :
    ∃ (m : ℕ) (q : ↥(Disc.Tate (Fin m) C) →ₐ[C] B), ∀ b, supSeminorm C b ≤ 1 →
      ∃ t, supSeminorm C t ≤ 1 ∧ q t = b := by
  obtain ⟨m,q,hs,h⟩ := H B hB
  exact ⟨m,q,of_quotient_norm q hs h⟩

end Quotient

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A)
    (hf : f.Finite) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]

local notation "ℭ" => CompletedAlgClosure K

set_option maxHeartbeats 350000 in
include hf in
/-- Sufficiency for every strict affinoid over the given perfectoid
field reduces to the classical distinguished-presentation theorem over
its completed algebraic closure, BGR 6.4.3. No dynamics occur in that input. -/
theorem criterion_of_algebraically_closed
    (H : QuotientNorm ℭ) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  obtain ⟨n,π,hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  have := (closure_reduction π hπ f hf p).1
  have := y_reduced π
  obtain ⟨m,v,hv⟩ := integral_lifts (C := ℭ) (B := Y π) H (y_affinoid π)
  exact closure_test π hπ f hf p v hv

end ScottishTwentyFive.Eventual.Geometric
end
