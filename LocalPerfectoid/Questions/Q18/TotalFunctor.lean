module
public import LocalPerfectoid.Questions.Q18.AdicAll
public import LocalPerfectoid.Questions.Q18.FrameFunctor

/-! # Representing the compatible frame sheaf by the adic total space -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsStablyUniform R]
    (S : Pair R) {B : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, B n ⟶ B (n+1))
    (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)
    (hT : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- The functor of maps over the base from the full small analytic étale site. -/
def TotalMaps.presheaf : (Etale S)ᵒᵖ ⥤ Type where
  obj U := TotalMaps S t hs hπ U.unop hT
  map a := TypeCat.ofHom (TotalMaps.pull a.unop)
  map_id U := by
    ext w : 3
    exact Subtype.ext (Category.id_comp w.val)
  map_comp a b := by
    ext w : 3
    exact Subtype.ext (Category.assoc (Site.adic b.unop) (Site.adic a.unop) w.val)

/-- The identification with cones uses the canonical projections. -/
def adicAllIso : TotalMaps.presheaf S t hs hπ hT ≅ MorphismFamily.presheaf S t :=
  NatIso.ofComponents (fun U ↦ (adicAll S t hs hπ hT U.unop).toIso)
    (fun u ↦ by
      ext v : 3
      exact adicAll_natural S t hs hπ hT u.unop v)

theorem adicAllIso_apply (U : Etale S) (v : TotalMaps S t hs hπ U hT) (i : ℕ) :
    stageMap S U _ ((show MorphismFamily S t U from
      (adicAllIso S t hs hπ hT).hom.app (op U) v).val i) =
    v.val ≫ comapOfPair (sheafy S (B i)) hT (projection t S hs hπ i) :=
  adicAll_apply S t hs hπ hT U v i

end ScottishEighteen.Affinoid
end
