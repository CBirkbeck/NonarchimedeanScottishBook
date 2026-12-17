module

public import LocalPerfectoid.Questions.Q18.AdicTotal
public import LocalPerfectoid.Questions.Q18.TotalEquiv

/-! # Naturality on uniform affinoid test objects -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 280000

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsStablyUniform R]
    (S : Pair R) {B : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, B n ⟶ B (n+1))
    (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)
    {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T2Space A]
    (D : Pair A) (hD : IsSheafyForEveryPresentation D.plus)
    (a : S.Hom D) (U : Etale S) (e : space U ≅ ofPair D hD)
    (he : e.hom ≫ comapOfPair
      (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hD a = U.obj.hom)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- An affinoid identification already supplies the required map of Huber pairs. -/
def testBase : S.Hom D :=
  ofPairHomEquiv
    (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hD
    (e.inv ≫ U.obj.hom)

theorem testBase_triangle : e.hom ≫ comapOfPair
    (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hD
    (testBase S D hD U e) = U.obj.hom := by
  rw [testBase,comapOfPair_ofPairHomEquiv]
  exact e.hom_inv_id_assoc _

variable [IsUniform A] (hTotal : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus)

/-- The canonical cone is universal on complete Hausdorff uniform sheafy
affinoid test objects. It suffices for the target to be sheafy. -/
def adicCone : TotalMaps S t hs hπ U hTotal ≃ MorphismFamily S t U :=
  (adicTotal S t hs hπ D hD a U e he hTotal).symm.trans
    ((totalEquiv t S hs hπ D a).trans (adicFamilies S t D hD a U e he).symm)

/-- The comparison at level i is composition with the canonical projection,
so it does not depend on the chosen chart. -/
theorem adicCone_apply (v : TotalMaps S t hs hπ U hTotal) (i : ℕ) :
    stageMap S U _ ((adicCone S t hs hπ D hD a U e he hTotal v).val i) =
      v.val ≫ comapOfPair (sheafy S (B i)) hTotal (projection t S hs hπ i) := by
  rw [adicCone,Equiv.trans_apply,Equiv.trans_apply,adicFamilies_symm_apply,
    totalEquiv_apply,adicTotal_symm_apply,comapOfPair_comp (sheafy S (B i)) hTotal hD,
    comapOfPair_ofPairHomEquiv,← Category.assoc,Iso.hom_inv_id_assoc]

section
variable {S t hs hπ U hTotal} {V : Etale S}

/-- Precomposition with a map of test objects. -/
def TotalMaps.pull (u : V ⟶ U) (v : TotalMaps S t hs hπ U hTotal) :
    TotalMaps S t hs hπ V hTotal :=
  ⟨Site.adic u ≫ v.val, by rw [Category.assoc,v.property]; exact Over.w u.hom⟩

end

variable {A' : Type} [CommRing A'] [UniformSpace A'] [IsUniformAddGroup A']
    [IsTopologicalRing A'] [IsHuberRing A'] [IsUniform A'] [CompleteSpace A'] [T2Space A']
    (D' : Pair A') (hD' : IsSheafyForEveryPresentation D'.plus)
    (a' : S.Hom D') (V : Etale S) (e' : space V ≅ ofPair D' hD')
    (he' : e'.hom ≫ comapOfPair
      (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements)
      hD' a' = V.obj.hom)

theorem adicCone_natural (u : V ⟶ U) (v : TotalMaps S t hs hπ U hTotal) :
    adicCone S t hs hπ D' hD' a' V e' he' hTotal (TotalMaps.pull u v) =
      MorphismFamily.pull u (adicCone S t hs hπ D hD a U e he hTotal v) := by
  apply Subtype.ext
  funext i
  apply Site.ext
  change stageMap S V _ ((adicCone S t hs hπ D' hD' a' V e' he' hTotal
      (TotalMaps.pull u v)).val i) =
    Site.adic u ≫ stageMap S U _ ((adicCone S t hs hπ D hD a U e he hTotal v).val i)
  rw [adicCone_apply,adicCone_apply]
  exact Category.assoc (Site.adic u) v.val _

end ScottishEighteen.Affinoid
end
