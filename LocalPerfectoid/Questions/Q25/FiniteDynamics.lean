module
public import LocalPerfectoid.Questions.Q25.StrongTower
public import LocalPerfectoid.Questions.Q25.StrongFinite
public import LocalPerfectoid.Questions.Q25.FieldWindows
public import LocalPerfectoid.Questions.Q25.LocalExistence

/-! # Finite endomorphisms of locally noetherian analytic adic spaces -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite Varying

set_option maxHeartbeats 1800000

variable {Z : AdicSpace.{0}} (f : Z ⟶ Z) (hx : Z.IsLocallyNoetherianAnalytic)
    (hf : AdicSpace.IsFinite f)

include hx hf in
/-- No compatible presentations of the iterates are needed as input. -/
theorem finite_towerCover : TowerCover f.hom :=
  towerCover_of_strong f.hom hx (fun a _ ↦ finite_on_strong f hf a)

variable (p : ℕ) [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsPerfectoidField p K] (S : Pair K) (Q : PairOfDefinition K)
    (hQ : Q.ringOfDefinition ≤ S.plus) (g : Z.obj ⟶ aff S Q hQ)

include hx hf g in
/-- Existence tested on the affinoid inverse images in the original space. -/
theorem problem25 :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      WindowTest f.hom p :=
  window_iff p Z.property.isSheafy (HasParameters.of_field p S Q hQ g) (finite_towerCover f hx hf)

include hx hf g in
/-- In the quasicompact case one finite cover suffices. Its congruences
involve elements of finite stages only. -/
theorem problem25_compact [CompactSpace Z.obj] :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y), TildeCover T ∧ IsPerfectoidSpace p Y) ↔
      FiniteWindowCover f.hom p :=
  finite_windows_iff f.hom p Z.property.isSheafy (HasParameters.of_field p S Q hQ g) (finite_towerCover f hx hf)


include hx hf g

theorem problem25_universal :
    (∃ (Y : PreAdicSpace.{0}) (T : PathCone f.hom Y), TildeCover T ∧ IsPerfectoidSpace p Y ∧
      ∀ (W : PreAdicSpace.{0}), IsPerfectoidSpace p W → ∀ L : ℕ → (W ⟶ Z.obj),
        (∀ n, L (n+1) ≫ f.hom = L n) → ∃! k : W ⟶ Y, ∀ n, k ≫ T.level n = L n) ↔
      WindowTest f.hom p :=
  (universal_uniform_iff p f hx.isAnalytic).trans
    ((analytic_uniform_iff p f hx.isAnalytic).symm.trans (problem25 f hx hf p S Q hQ g))

/-- Comparison for an already specified sheafy tilde-limit that
admits any stably uniform affinoid cover. -/
theorem problem25_model {Y : PreAdicSpace.{0}} (T : PathCone f.hom Y)
    (hY : isSheafy Y) (ht : TildeCover T) (hu : StableOpens Y) :
    IsPerfectoidSpace p Y ↔ WindowTest f.hom p :=
  model_iff_windows _ p T Z.property.isSheafy (HasParameters.of_field p S Q hQ g)
    (finite_towerCover f hx hf) hY ht hu

end ScottishTwentyFive.Eventual.Rigid
end
