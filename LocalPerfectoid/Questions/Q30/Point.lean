module

public import LocalPerfectoid.Questions.Q30.Example
public import Mathlib.Topology.Sheaves.Sheafify

/-! # Support and the ordinary associated sheaf at the outer Gauss point -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TopologicalSpace CategoryTheory

theorem sheaf_stalk {X : TopCat.{0}} (G : X.Presheaf CommRingCat.{0}) (x : X)
    (h : ¬ IsNoetherianRing (G.stalk x)) :
    ¬ IsNoetherianRing (TopCat.Presheaf.stalk (X := X) (C := CommRingCat.{0})
      (CategoryTheory.sheafify (Opens.grothendieckTopology X) G) x) := by
  let f := (TopCat.Presheaf.stalkFunctor CommRingCat x).map
    (toSheafify (Opens.grothendieckTopology X) G)
  have : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat G
  intro hn
  apply h
  refine isNoetherianRing_of_surjective _ _ (inv f).hom
    (fun z ↦ ⟨f z, (asIso f).hom_inv_id_apply z⟩) (H := ?_)
  exact hn

variable (F : Type) [Field F]

local instance : NontriviallyNormedField (Fibre F Radii.b) := field Radii.irrational_b

def x : spa (powerBoundedSubring (A F)) :=
  point (fun _ hx ↦ mem_powerBoundedSubring.mp hx)
    (inputs F).coordinates.ρ (inputs F).coordinates.continuous_scalar

theorem support : (x F).val.supp = ⊥ := by
  unfold x point
  dsimp only
  rw [supp_comap, supp_eq_valuation_supp]
  ext z
  rw [Ideal.mem_comap, Valuation.mem_supp_iff, Ideal.mem_bot]
  exact (map_eq_zero _).trans (map_eq_zero_iff _ faithful)

abbrev associated (P : PairOfDefinition (A F)) :
    (TopCat.of ↥(spa (powerBoundedSubring (A F)))).Presheaf CommRingCat.{0} :=
  CategoryTheory.sheafify (Opens.grothendieckTopology ↥(spa (powerBoundedSubring (A F))))
    (presentationLimitPresheafInCommRingCat P (powerBoundedSubring (A F)))

theorem associated_stalk (P : PairOfDefinition (A F)) :
    ¬ IsNoetherianRing ((associated F P).stalk (x F)) :=
  sheaf_stalk _ _ (stalk P (fun _ hx ↦ mem_powerBoundedSubring.mp hx))

end ScottishThirty.Annulus
end
