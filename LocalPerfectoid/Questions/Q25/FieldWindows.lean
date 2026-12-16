module
public import LocalPerfectoid.Questions.Q25.FiniteWindows

/-! # Testing a dynamical tower over a perfectoid field on the original space -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

set_option maxHeartbeats 1800000

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}

variable {Z : AdicSpace.{0}} (f : Z ⟶ Z) (p : ℕ) [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] (S : Pair K) (Q : PairOfDefinition K)
    (hQ : Q.ringOfDefinition ≤ S.plus) (g : Z.obj ⟶ aff S Q hQ)

include g in
/-- Existence tested on the affinoid inverse images in the original space. -/
theorem field_windows_iff (hf : TowerCover f.hom) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      WindowTest f.hom p :=
  window_iff p Z.property.isSheafy (HasParameters.of_field p S Q hQ g) hf

include g in
/-- In the quasicompact case one finite cover suffices. Its congruences
involve elements of finite stages only. -/
theorem field_finite_iff [CompactSpace Z.obj] (hf : TowerCover f.hom) :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      FiniteWindowCover f.hom p :=
  finite_windows_iff f.hom p Z.property.isSheafy (HasParameters.of_field p S Q hQ g) hf


end ScottishTwentyFive.Eventual.Rigid
end
