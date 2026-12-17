module
public import LocalPerfectoid.Questions.Q20.SwanOrdinary
public import LocalPerfectoid.Questions.Q20.EnvelopeTopology

/-! # Continuity of scalar functionals on an integral extension -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
open scoped Pointwise

variable {A S : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
    [IsUniform A] [CommRing S] [UniformSpace S] [IsTopologicalRing S] [Algebra A S]
    {π : powerBoundedSubring A} (hπ : IsPseudoUniformizer (π : A))
    (H : (𝓝 (0 : S)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter S π) S n : Set S))

local notation "O" => powerBoundedSubring A

include hπ H in
/-- A scalar functional carrying integral elements to integral elements
is continuous for the topology defined by the integral lattice. -/
theorem interp_continuous (τ : S →ₗ[A] A)
    (hτ : ∀ x : S, IsIntegral (O) x → IsIntegral (O) (τ x)) :
    Continuous τ := by
  have hA := hπ.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer _
    (isOpen_powerBoundedSubring _) IsUniform.isBounded_powerBoundedSubring hπ π.property)
  apply continuous_of_continuousAt_zero τ
  rw [ContinuousAt, map_zero]
  apply (H.tendsto_iff hA).mpr
  intro n _
  refine ⟨n, trivial, ?_⟩
  intro x hx
  obtain ⟨b, rfl⟩ := (Envelope.mem_nhd n x).mp hx
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral (hτ b.val b.property)
  rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition, Set.mem_smul_set]
  refine ⟨c, c.property, ?_⟩
  rw [← map_pow, ← Algebra.smul_def, map_smul]
  exact congrArg ((π : A) ^ n • ·) hc

include hπ H in
theorem interp_base : Continuous (algebraMap A S) := by
  have hA := hπ.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer _
    (isOpen_powerBoundedSubring _) IsUniform.isBounded_powerBoundedSubring hπ π.property)
  apply continuous_of_continuousAt_zero (algebraMap A S)
  rw [ContinuousAt, map_zero]
  apply (hA.tendsto_iff H).mpr
  intro n _
  refine ⟨n, trivial, ?_⟩
  intro x hx
  rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition, Set.mem_smul_set] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  refine (Envelope.mem_nhd n _).mpr ⟨algebraMap (O) (plus A S) ⟨a, ha⟩, ?_⟩
  change algebraMap A S (π : A) ^ n * algebraMap A S a = algebraMap A S ((π : A) ^ n * a)
  rw [map_mul, map_pow]

include hπ H in
theorem interp_tower (D : Type) [CommRing D] [TopologicalSpace D] [Algebra A D]
    [IsModuleTopology A D] [Algebra D S] [IsScalarTower A D S] :
    Continuous (algebraMap D S) := by
  apply IsModuleTopology.continuous_of_ringHom (R := A)
  rw [← IsScalarTower.algebraMap_eq]
  exact interp_base hπ H

end ScottishTwenty.Ordinary
end
