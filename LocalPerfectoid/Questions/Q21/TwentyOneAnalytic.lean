module
public import LocalPerfectoid.Questions.Q21.TwentyOneAffinoid
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Comp

/-! # The finite stage topologies are affinoid topologies -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber UniformSpace Polynomial Topology
open TauCeti.MvPowerSeries

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)] (i : ℕ)

local notation "RL" => (L p c i)
local notation "E" => D p c i

theorem relative_finite_type : IsStrictlyTopologicallyFiniteType (algebraMap RL E) := by
  let t : E := parameter p (first p c i)
  have ht : IsPowerBounded t := by
    apply IsPowerBounded.of_pow (Nat.succ_ne_zero p)
    rw [show t ^ (p + 1) = algebraMap RL E (first p c i) from relation p _]
    exact (IsPowerBounded.of_norm_le_one (show ‖first p c i‖ ≤ 1 from (norm_Z p c 0).le))
      |>.map_of_isTateRing (continuous_ramified p _).continuousAt
  have hφ : Continuous (algebraMap RL E) := continuous_ramified p _
  let b : Fin 1 → E := fun _ ↦ t
  have hb : ∀ j, IsPowerBounded (b j) := fun _ ↦ ht
  let ψ : _root_.MvPowerSeries.IsRestricted.subring (R := RL) (fun _ : Fin 1 ↦ 1) →ₐ[RL] E :=
    { restrictedLift hφ hb with commutes' := restrictedLift_algebraMap hφ hb }
  have hs : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top]
    apply top_unique
    rw [← AdjoinRoot.adjoinRoot_eq_top (f := X ^ (p + 1) - C (first p c i))]
    apply Algebra.adjoin_le
    rintro _ rfl
    exact ⟨_, restrictedLift_X hφ hb 0⟩
  let e := restrictedMvPowerSeriesCompletionGaussAlgEquiv (n := 1) (R := RL)
  have hc' : Continuous (ψ.comp e.toAlgHom) := by
    have hcψ : Continuous ψ := continuous_restrictedLift hφ hb
    simpa [e] using hcψ.comp continuous_restrictedMvPowerSeriesCompletionGaussEquiv
  have : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact isStrictlyTopologicallyFiniteType_of_surjective (ψ.comp e.toAlgHom) hc'.continuousAt
    (hs.comp e.surjective)

theorem topologically_finite_type [CompleteSpace K] :
    IsTopologicallyFiniteType (algebraMap K E) := by
  rw [IsScalarTower.algebraMap_eq K RL E]
  exact (relative_finite_type p c i).isTopologicallyFiniteType.comp
    (affinoid_L p c i).isTopologicallyFiniteType

end ScottishTwentyOne.Gauss
