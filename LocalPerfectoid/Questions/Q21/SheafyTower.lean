module
public import LocalPerfectoid.Questions.Q21.StableRoot
public import LocalPerfectoid.Questions.Q21.Propagate
public import LocalPerfectoid.Questions.Q21.BranchDivisor
public import LocalPerfectoid.Questions.Q21.TwentyOneIntegral
public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform

/-! # Stable uniformity and sheafiness of the completed finite étale tower -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

omit [CompleteSpace K] in
theorem inducing_Z (i : ℕ) : IsInducing (fun a : B p c ↦ Z p c i * a) := by
  have h : Isometry (fun a : B p c ↦ Z p c i * a) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_Z, one_mul]
  exact h.isEmbedding.isInducing

variable [CharP K p] [PerfectRing K p]

theorem stable_base (s : K) (hs : IsPseudoUniformizer s) (he : c = s ^ p) :
    IsStablyUniform (B p c) := by
  have : PerfectRing (B p c) p :=
    isPerfectoidTateRing_iff_perfectRing.mp (perfectoid_base_charP p c s hs he)
  exact isStablyUniform_of_perfectRing (CharP.cast_eq_zero (B p c) p)

/-- The uniform completed limit of the finite étale tower is stably uniform. -/
theorem stable_limit (s : K) (hs : IsPseudoUniformizer s) (he : c = s ^ p) : IsStablyUniform
    (A p c) := by
  have := stable_base p c s hs he
  have hd : IsUnit ((p + 1 : ℕ) : B p c) := by
    rw [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, zero_add]
    exact isUnit_one
  exact TameRoot.stable p hd (inducing_Z p c 0) (splits p c) (TameRoot.propagates _)

/-- The original structure presheaf on the completed limit is a sheaf
for every ring of integral elements and every compatible presentation. -/
theorem sheafy_limit (s : K) (hs : IsPseudoUniformizer s) (he : c = s ^ p) :
    IsSheafyRing (A p c) ∧
      ∀ S : Subring (A p c), IsRingOfIntegralElements S → IsSheafyForEveryPresentation S := by
  have := stable_limit p c s hs he
  exact ⟨isSheafyRing_of_isStablyUniform, fun _ ↦ isSheafyForEveryPresentation_of_isStablyUniform⟩

end ScottishTwentyOne.Gauss
end
