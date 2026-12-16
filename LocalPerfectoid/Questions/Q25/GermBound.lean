module
public import LocalPerfectoid.Questions.Q25.PointBound

/-! # Valuations of pulled-back analytic sections on arbitrary ambient opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

set_option maxHeartbeats 1800000

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)


open CategoryTheory Opposite

variable {X Z : PreAdicSpace.{0}}

/-- Evaluate through the stalk valuation of a pre-adic space. -/
def vleAt (X : PreAdicSpace.{0}) (U : Opens X)
    (a b : X.toRingPresheafedSpace.presheaf.obj (op U)) (x : X) (hx : x ∈ U) : Prop :=
  (X.stalkValuation x).valuation (X.toRingPresheafedSpace.presheaf.germ U x hx a) ≤
    (X.stalkValuation x).valuation (X.toRingPresheafedSpace.presheaf.germ U x hx b)

local notation "I" => presentationLimitPreAdicSpaceTopIso Q S.plus
  S.isRingOfIntegralElements.isPowerBounded_of_mem hQ

theorem top_vle (a b : SpaceSections (aff S Q hQ)) (z : spa S.plus) :
    z.val.valuation ((I).hom.val a) ≤ z.val.valuation ((I).hom.val b) ↔
    vleAt (aff S Q hQ) ⊤ a b z (Opens.mem_top _) := by
  have he : z.val = ValuationSpectrum.comap (I).inv.val
      (ValuationSpectrum.comap
        ((aff S Q hQ).toRingPresheafedSpace.presheaf.germ ⊤ z (Opens.mem_top _)).hom
          ((aff S Q hQ).stalkValuation z)) := by
    have h := base_eq_comap_presentationLimitAppTop Q S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hQ (𝟙 _) z
    rw [presentationLimitAppTop_id] at h
    exact h
  rw [valuation_le_iff,he,comap_vle]
  erw [comap_vle,presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply,
    presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply,←valuation_le_iff]
  exact Iff.rfl

theorem induced_vle (g : Z ⟶ X) (U : Opens X) (hU : ⊤ ≤ (Opens.map g.base).obj U)
    (a b : X.toRingPresheafedSpace.presheaf.obj (op U)) (z : Z) :
    vleAt Z ⊤ (induced g U hU a) (induced g U hU b) z (Opens.mem_top _) ↔
      vleAt X U a b (g.base z) (hU (Opens.mem_top _)) := by
  have he (t : X.toRingPresheafedSpace.presheaf.obj (op U)) :
      g.stalkMap z (X.toRingPresheafedSpace.presheaf.germ U (g.base z)
        (hU (Opens.mem_top _)) t) =
      Z.toRingPresheafedSpace.presheaf.germ ⊤ z (Opens.mem_top _) (induced g U hU t) := by
    erw [g.stalkMap_germ_apply U z (hU (Opens.mem_top _)) t,
      ←TopCat.Presheaf.germ_res_apply Z.toRingPresheafedSpace.presheaf (homOfLE hU)
        z (Opens.mem_top _)]
    rfl
  unfold vleAt
  erw [←he,←he,g.stalkValuation_eq_comap,valuation_le_iff,valuation_le_iff,comap_vle]

abbrev pullToChart (g : aff S Q hQ ⟶ X) (U : Opens X) (hU : ⊤ ≤ (Opens.map g.base).obj U) :=
  (I).hom.val.comp (induced g U hU)

theorem pull_vle (g : aff S Q hQ ⟶ X) (U : Opens X) (hU : ⊤ ≤ (Opens.map g.base).obj U)
    (a b : X.toRingPresheafedSpace.presheaf.obj (op U)) (z : spa S.plus) :
    z.val.valuation (pullToChart S Q hQ g U hU a) ≤
        z.val.valuation (pullToChart S Q hQ g U hU b) ↔
    vleAt X U a b (g.base z) (hU (Opens.mem_top _)) :=
  (top_vle S Q hQ _ _ z).trans (induced_vle g U hU a b z)

end ScottishTwentyFive.Eventual.Rigid
end
