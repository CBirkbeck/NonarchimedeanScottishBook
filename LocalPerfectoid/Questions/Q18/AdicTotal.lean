module

public import LocalPerfectoid.Questions.Q18.AdicFamilies
public import LocalPerfectoid.Shared.PerfectoidStable

/-! # The completed cover as an adic target over the base -/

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
    [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] [T0Space A]
    (D : Pair A) (hD : IsSheafyForEveryPresentation D.plus)
    (a : S.Hom D) (U : Etale S) (e : space U ≅ ofPair D hD)
    (he : e.hom ≫ comapOfPair
      (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hD a = U.obj.hom)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- The trace condition supplies a sheafy pair for the whole tower. -/
theorem sheafyTotal {p : ℕ} [Fact p.Prime]
    (hc : TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap t)) :
    IsSheafyForEveryPresentation (totalPair t S hs hπ).plus := by
  have := (Successive.criterion t S hs hπ p).mpr hc
  have := LocalPerfectoid.ScottishBook.Step.stable p (Total t S hs hπ)
  exact isSheafyForEveryPresentation_of_isStablyUniform
    (totalPair t S hs hπ).isRingOfIntegralElements

/-- Maps to the limit in adic spaces over the given base. -/
abbrev TotalMaps (hTotal : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus) :=
  {v : space U ⟶ ofPair (totalPair t S hs hπ) hTotal // v ≫ comapOfPair
    (isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements) hTotal
      (totalBase t S hs hπ) = U.obj.hom}

/-- Huber's bijection over the base for the completed tower. -/
def adicTotal (hTotal : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus) :
    TotalHom t S hs hπ D a ≃ TotalMaps S t hs hπ U hTotal where
  toFun g := ⟨e.hom ≫ comapOfPair hTotal hD g.val,by
    rw [Category.assoc,← comapOfPair_comp,g.property]
    exact he⟩
  invFun v := ⟨ofPairHomEquiv hTotal hD (e.inv ≫ v.val),by
    have hS := isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements
    have h : (e.inv ≫ v.val) ≫ comapOfPair hS hTotal (totalBase t S hs hπ) =
        comapOfPair hS hD a := by
      rw [Category.assoc,v.property,← he]
      exact e.inv_hom_id_assoc _
    have h' := congrArg (ofPairHomEquiv hS hD) h
    rw [ofPairHomEquiv_comp,ofPairHomEquiv_comapOfPair,ofPairHomEquiv_comapOfPair] at h'
    exact h'⟩
  left_inv g := by
    apply Subtype.ext
    change ofPairHomEquiv hTotal hD (e.inv ≫ e.hom ≫ comapOfPair hTotal hD g.val) = g.val
    rw [Iso.inv_hom_id_assoc,ofPairHomEquiv_comapOfPair]
  right_inv v := by
    apply Subtype.ext
    change e.hom ≫ comapOfPair hTotal hD (ofPairHomEquiv hTotal hD (e.inv ≫ v.val)) = v.val
    rw [comapOfPair_ofPairHomEquiv,Iso.hom_inv_id_assoc]

theorem adicTotal_apply (hTotal : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus)
    (g : TotalHom t S hs hπ D a) :
    (adicTotal S t hs hπ D hD a U e he hTotal g).val =
      e.hom ≫ comapOfPair hTotal hD g.val := rfl

theorem adicTotal_symm_apply (hTotal : IsSheafyForEveryPresentation (totalPair t S hs hπ).plus)
    (v : TotalMaps S t hs hπ U hTotal) :
    ((adicTotal S t hs hπ D hD a U e he hTotal).symm v).val =
      ofPairHomEquiv hTotal hD (e.inv ≫ v.val) := rfl

end ScottishEighteen.Affinoid
end
