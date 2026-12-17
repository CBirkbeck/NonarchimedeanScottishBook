module
public import LocalPerfectoid.Questions.Q20.CycloTopology

/-! # Perfectoidness of the cyclotomic extension with its module topology -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] [Nontrivial A]
    [UniformSpace (Ext p A)] [IsUniformAddGroup (Ext p A)] [IsTopologicalRing (Ext p A)]
    [IsTateRing (Ext p A)] [CompleteSpace (Ext p A)] [T2Space (Ext p A)]
    [IsModuleTopology A (Ext p A)]

local notation "E" => Ext p A
local notation "T" => powerBoundedSubring (E)

theorem tate (hu : IsUnit (p : A)) : IsPerfectoidTateRing p (E) := by
  have := finite p A
  have : Module.Free A (E) :=
    Module.Free.of_basis (AdjoinRoot.powerBasis' (cyclotomic.monic p A)).basis
  have : Algebra.Etale A (E) := etale_adjoinRoot_cyclotomic hu
  have := IsPerfectoidTateRing.isUniform p (R := A)
  have : IsUniform (E) := IsUniform.of_isModuleTopology_of_etale (A := A)
  have : IsIntegralPerfectoid p (T) := by
    rw [pb_eq p hu]
    exact integral p hu
  obtain ⟨s, hse, _⟩ := bounded_integral p hu
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  have hv' : IsPseudoUniformizer (s v : E) := by
    rw [hse]
    exact hv.map (continuous_algebraMap A (E))
  have hd' := map_dvd s hd
  rw [map_pow, map_natCast] at hd'
  apply IsPerfectoidTateRing.of_surjective (s v) hv' hd'
  intro x
  obtain ⟨y, hy⟩ := IsIntegralPerfectoid.frobenius_surjective (p := p)
    (Ideal.Quotient.mk (Ideal.span {(p : T)}) x)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨z, hd'.trans ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_pow]
  exact hy.symm

end ScottishTwenty.Cyclo
end
