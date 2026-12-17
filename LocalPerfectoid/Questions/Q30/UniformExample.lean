module
public import LocalPerfectoid.Questions.Q30.UniformStalk
public import LocalPerfectoid.Questions.Q30.SupportX
public import LocalPerfectoid.Questions.Q30.Paired

/-!
# The uniform example with the paired correction variables

This result uses the actual completed rational sections at the Gauss
point of X = 0. It includes the associated sheaf of rings. Strong
noetherianity of this new ring is a separate assertion.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation
open Annulus Radii TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TopologicalSpace

abbrev family : Weights (ZMod 2) := Paired.weights
abbrev bounds : ∀ i u, ‖family i u‖ ≤ 1 := Paired.weights_le

abbrev B := Ring family bounds
abbrev x := boundaryPoint family bounds
abbrev parameter := discX family bounds

theorem uniform_stalk (P : PairOfDefinition B) :
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P
      (powerBoundedSubring B)).stalk x) :=
  stalk family bounds (fun i j n ↦ Paired.weights_letter i j n)
    (fun i j ↦ Paired.weights_odd i j (.initial 0)) P
    (fun _ h ↦ mem_powerBoundedSubring.mp h)

abbrev associated (P : PairOfDefinition B) :
    (TopCat.of ↥(spa (powerBoundedSubring B))).Presheaf CommRingCat.{0} :=
  CategoryTheory.sheafify (Opens.grothendieckTopology ↥(spa (powerBoundedSubring B)))
    (presentationLimitPresheafInCommRingCat P (powerBoundedSubring B))

theorem uniform_associated_stalk (P : PairOfDefinition B) :
    ¬IsNoetherianRing ((associated P).stalk x) :=
  Annulus.sheaf_stalk _ _ (uniform_stalk P)

theorem char_two : CharP B 2 := by
  have : Nontrivial (Base (ZMod 2)) := NormOneClass.nontrivial
  let : CharP (Base (ZMod 2)) 2 :=
    charP_of_injective_ringHom (c (k := Residue (ZMod 2)) a b).injective 2
  have hc : Function.Injective (Disc.C (R := Base (ZMod 2))) := by
    intro x y h
    simpa using congrArg (Disc.entry 0) h
  let : CharP (ambient (ZMod 2)) 2 := charP_of_injective_ringHom hc 2
  exact (horizontal family bounds).subtype.charP Subtype.val_injective 2

/-- The closed uniform deformation in characteristic two, with its
specified rank-one point and nonzero principal support. -/
theorem uniform_example :
    IsDomain B ∧ CharP B 2 ∧ CompleteSpace B ∧ IsTateRing B ∧ IsUniform B ∧
    Nonempty x.val.valuation.RankOne ∧ parameter ≠ 0 ∧
    x.val.supp = Ideal.span {parameter} ∧ x.val.supp.height = 1 ∧
    Nonempty (PairOfDefinition B) ∧
    ∀ P : PairOfDefinition B,
      ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P
        (powerBoundedSubring B)).stalk x) ∧
      ¬IsNoetherianRing ((associated P).stalk x) :=
  ⟨domain family bounds, char_two, inferInstance, inferInstance, uniform family bounds,
    boundary_rank family bounds, discX_ne_zero family bounds,
    support_X family bounds (fun _ h ↦ mem_powerBoundedSubring.mp h),
    by rw [show x.val.supp = Ideal.span {parameter} from
        support_X family bounds (fun _ h ↦ mem_powerBoundedSubring.mp h), height_X],
    IsHuberRing.nonempty_pairOfDefinition, fun P ↦ ⟨uniform_stalk P, uniform_associated_stalk P⟩⟩

end ScottishThirty.Deformation
end
