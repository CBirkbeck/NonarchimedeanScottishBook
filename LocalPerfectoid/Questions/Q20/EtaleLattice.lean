module
public import LocalPerfectoid.Questions.Q20.KummerPerfect
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
public import TauCeti.RingTheory.Huber.ModuleTopology.Uniform
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable

/-! # Relative Frobenius on the integral closure in a finite étale algebra -/

@[expose] public section
namespace ScottishTwenty
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
open scoped nonZeroDivisors

namespace Content

variable {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [TopologicalSpace B] [IsTopologicalRing B]
    [IsTateRing B] [IsModuleTopology A B]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B

/-- The ring used to define the uniform completion is the integral subring of the
canonical finite Huber pair, also when it differs from the power-bounded subring. -/
theorem plus_integral : IsRingOfIntegralElements (T).toSubring := by
  let P : Pair A := ⟨S, isRingOfIntegralElements_powerBoundedSubring A⟩
  let Q := P.finiteAlgebra B
  have he : (T).toSubring = Q.plus := by
    unfold Q
    rw [Pair.finiteAlgebra_plus]
    apply le_antisymm
    · have : IsIntegrallyClosedIn (integralClosure (P.plus.map (algebraMap A B)) B).toSubring B :=
        inferInstance
      apply Subring.integralClosure_le_iff.mpr
      intro x
      change algebraMap A B x.val ∈
        (integralClosure ((S).map (algebraMap A B)) B).toSubring
      exact isIntegral_algebraMap (A := B)
        (x := (⟨_, x.val, x.property, rfl⟩ : (S).map (algebraMap A B)))
    · apply Subring.integralClosure_subring_le_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      exact isIntegral_algebraMap (A := B) (x := (⟨x, hx⟩ : S))
  exact he.symm ▸ Q.isRingOfIntegralElements

end Content

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Projective A B]
    [Algebra.Etale A B] {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
local notation "S" => powerBoundedSubring A
local notation "T" => plus A B
local notation "j" => algebraMap (S) (T)

theorem lattice_perfectoid (h : ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p) :
    IsIntegralPerfectoid p (T) := by
  let _ := moduleTopology A B
  let _ := IsModuleTopology.isTopologicalAddGroup A B
  let _ := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have : IsModuleTopology A B := ⟨rfl⟩
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing A _
  have : IsTateRing B := IsTateRing.of_isModuleTopology (A := A)
  have := IsPerfectoidTateRing.isUniform p (R := A)
  have : IsUniform B := IsUniform.of_isModuleTopology_of_etale (A := A)
  obtain ⟨hc, ht⟩ := (isNaturallyComplete_iff (A := A) (M := B)).mp
    IsNaturallyComplete.of_projective
  have hl := Content.plus_integral (A := A) (B := B)
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  have hu : IsPseudoUniformizer ((j v).val) := hv.map (continuous_algebraMap A B)
  have : IsAdicComplete (Ideal.span {j v}) (T) := hl.isAdicComplete_span_singleton (j v) hu
  have hr : j v ∈ (T)⁰ := mem_nonZeroDivisors_of_injective
    (show Function.Injective
      (algebraMap (T) B) from Subtype.val_injective) hu.isUnit.mem_nonZeroDivisors
  have hd' := map_dvd j hd
  rw [map_pow, map_natCast] at hd'
  apply IsIntegralPerfectoid.of_bijective_frobeniusModPow (hdvd := hd') hr
  constructor
  · rw [frobeniusModPow_injective_iff]
    intro x hx
    exact (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero
      (show IsUnit (algebraMap (T) B (j v)) from hu.isUnit)).mp hx
  · rw [frobeniusModPow_surjective_iff]
    intro x
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, hd'.trans hy⟩

end ScottishTwenty
end
