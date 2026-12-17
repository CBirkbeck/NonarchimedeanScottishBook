module
public import LocalPerfectoid.Questions.Q25.Stationary

/-! # Necessity with no distinguished presentation or scalar extension -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Affinoid
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Topology

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] [IsReduced A] [IsTateRing A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "onPB" => f.powerBoundedMap hA hA
local notation "red" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
local notation "τ" => AlgHom.toRingHom (f.reductionMap hA hA)

include hf hi in
/-- Every uniformly complete presentation with dense global sections
satisfies the generic test if it is perfectoid. -/
theorem of_presentation {B : Type*} [CommRing B] [UniformSpace B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniformAddGroup B]
    {ι : ℕ → A →+* B} (P : Presentation onPB ι) (H : IsPerfectoidTateRing p B) :
    Condition hA f p := by
  have := IsPerfectoidTateRing.isUniform p (R := B)
  obtain ⟨v, hv, hd, _, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := K) (p := p)
  let C := (Algebra.ofId K A).powerBoundedMap isAffinoidAlgebra_self hA
  let w := C v
  have hw : IsPseudoUniformizer (w : A) := by
    rw [show (w : A) = algebraMap K A v.val from
      (Algebra.ofId K A).coe_powerBoundedMap isAffinoidAlgebra_self hA v]
    exact hv.map (continuous_algebraMap K A)
  have he : onPB w = w := by
    apply Subtype.ext
    simp only [w, C, AlgHom.coe_powerBoundedMap, Algebra.ofId_apply, AlgHom.commutes]
  have hdiv : w ^ p ∣ (p : powerBoundedSubring A) := by
    simpa only [map_pow, map_natCast] using map_dvd C hd
  have hz : red w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_topologicallyNilpotentIdeal.mpr hw.isTopologicallyNilpotent)
  have comm (n : ℕ) (a : powerBoundedSubring A) :
      red ((onPB ^ n) a) = (τ ^ n) (red a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      exact (f.reductionMap_mk hA hA _).symm.trans (congrArg τ ih)
  rw [← reduction_criterion hA f hf hi p, surjective_power_iff]
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨n, y, b, hb⟩ := (P.perfectoid_iff p w hw he hdiv).mp H a
  refine ⟨n, red y, sub_eq_zero.mp ?_⟩
  have h := congrArg red hb
  rw [map_sub, comm, map_pow, map_mul, map_pow, hz, zero_pow hp.out.ne_zero, zero_mul] at h
  exact h

theorem necessary {π : A} (hπ : IsPseudoUniformizer π)
    (H : IsPerfectoidTateRing p (Limit hA f hf hi hπ)) : Condition hA f p :=
  of_presentation hA f hf hi p (presentation hA f hf hi hπ) H

end ScottishTwentyFive.Affinoid
end
