module
public import LocalPerfectoid.Questions.Q16.CyclicAction

/-! # The same twisted involution on the two full perfectoid sites -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space

open CategoryTheory Limits TauCeti TauCeti.Perfectoid ScottishSixteen.Twisted
open Orbit

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

variable {p : ℕ} [Fact p.Prime] {J : GrothendieckTopology (Aff p)}

/-- Send the involution of adic spaces to the associated sheaf on
affinoid tests and then extend along the basis equivalence. -/
def cyclic (T : AdicSpace.{0} ⥤ Sheaf J (Type 1))
    {X : AdicSpace.{0}} (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    Multiplicative (ZMod 2) →* End ((basisEquiv J).functor.obj (T.obj X)) :=
  along (basisEquiv J) (involutionAction (T.map σ)
    (by rw [← Functor.map_comp,hσ,CategoryTheory.Functor.map_id]))

theorem cyclic_generator (T : AdicSpace.{0} ⥤ Sheaf J (Type 1))
    {X : AdicSpace.{0}} (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (cyclic T σ hσ (Multiplicative.ofAdd 1)).asHom =
      (basisEquiv J).functor.map (T.map σ) :=
  congrArg (basisEquiv J).functor.map (involutionAction_generator (T.map σ)
    (by rw [← Functor.map_comp,hσ,CategoryTheory.Functor.map_id]))

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [IsPerfectoidField p F]

/-- A single geometric action realizes both support criteria as group
colimits on the sites of all perfectoid spaces. -/
theorem cyclic_both (I : Sys) (hI : SupportIdeal I) :
    ∃ (σ : actionSpace F p I ⟶ actionSpace F p I) (hσ : σ ≫ σ = 𝟙 _),
      Outcomes Diamond (cyclic (pSpace p) σ hσ) (HasTop I) (HasTop (orth I)) ∧
      Outcomes Diamond (cyclic (space p) σ hσ) (HasTop I) (HasTop (orth I)) := by
  obtain ⟨σ,hσ,⟨u,hu⟩,⟨v,hv⟩,hp,hw,hp',hw'⟩ := Etale.both_sites p F I hI
  refine ⟨σ,hσ,?_,?_⟩
  · have h : (pSpace p).map σ ≫ (pSpace p).map σ = 𝟙 _ := by
      rw [← Functor.map_comp,hσ,CategoryTheory.Functor.map_id]
    exact Outcomes.transfer (Etale.diamonds p) Diamond (basisEquiv _) pro_iff
      (fun e ↦ Etale.diamond_iso e)
      (involution_outcomes (Etale.diamonds p) (Etale.actionMap p F σ) h
        (fun e ↦ Etale.diamond_iso e) hu hp hp')
  · have h : (space p).map σ ≫ (space p).map σ = 𝟙 _ := by
      rw [← Functor.map_comp,hσ,CategoryTheory.Functor.map_id]
    exact Outcomes.transfer (diamonds p) Diamond (basisEquiv _) v_iff
      (fun e ↦ diamond_iso e)
      (involution_outcomes (diamonds p) (actionMap p F σ) h
        (fun e ↦ diamond_iso e) hv hw hw')

end ScottishSixteen.Support.Perf.Space
end
