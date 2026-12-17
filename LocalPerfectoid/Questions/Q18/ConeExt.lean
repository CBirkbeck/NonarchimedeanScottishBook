module

public import LocalPerfectoid.Questions.Q18.TotalHom
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.GlobalSections

/-! # The finite stages jointly detect morphisms from sheafy pre-adic spaces -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid.Successive

open CategoryTheory TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

private theorem dense_ext {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsUniformAddGroup (A i)] [∀ i, IsTopologicalRing (A i)] [∀ i, IsHuberRing (A i)]
    [∀ i, CompleteSpace (A i)] [∀ i, T0Space (A i)]
    {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsHuberRing C] [CompleteSpace C] [T0Space C]
    (D : ∀ i, Pair (A i)) (T : Pair C)
    (hD : ∀ i, IsSheafyForEveryPresentation (D i).plus)
    (hT : IsSheafyForEveryPresentation T.plus)
    (j : ∀ i, (D i).Hom T) (hd : Dense (⋃ i, Set.range (j i).toRingHom))
    {Z : PreAdicSpace.{0}} (hZ : PreAdicSpace.isSheafy Z)
    {u v : Z ⟶ (ofPair T hT).obj}
    (h : ∀ i, u ≫ (comapOfPair (hD i) hT (j i)).hom =
      v ≫ (comapOfPair (hD i) hT (j i)).hom) : u = v := by
  obtain ⟨Q,hQ,-⟩ := hT.exists_compatible_isSheaf
  let e := PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation T hT Q hQ)
  apply (cancel_mono e.hom).mp
  apply presentationLimitAppTop_injective Q T.plus
    T.isRingOfIntegralElements.isPowerBounded_of_mem hQ hZ
  apply RingHom.ext
  intro x
  refine closure_minimal ?_ (isClosed_eq (continuous_presentationLimitAppTop _ _ _ _ _)
    (continuous_presentationLimitAppTop _ _ _ _ _)) (hd x)
  intro y hy
  obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp hy
  obtain ⟨P,hP,-⟩ := (hD i).exists_compatible_isSheaf
  let m := presentationLimitPreAdicSpacePairComap P Q hP hQ (hT.isSheaf Q hQ) (j i)
  have hm : e.hom ≫ m =
      (comapOfPair (hD i) hT (j i)).hom ≫ (ofPairIsoOfPresentation (D i) (hD i) P hP).hom.hom := by
    unfold m
    rw [← comapOfPresentation_hom (D i) P hP ((hD i).isSheaf P hP)]
    exact congrArg (fun g ↦ g.hom)
      (ofPairIsoOfPresentation_hom_comapOfPresentation (hD i) hT P hP Q hQ (j i))
  have he : (u ≫ e.hom) ≫ m = (v ≫ e.hom) ≫ m := by
    rw [Category.assoc,Category.assoc,hm,← Category.assoc,← Category.assoc,h]
  have eq := congrArg (presentationLimitAppTop P (D i).plus
    (D i).isRingOfIntegralElements.isPowerBounded_of_mem hP) he
  unfold m at eq
  erw [presentationLimitAppTop_comp_pairComap,presentationLimitAppTop_comp_pairComap] at eq
  exact DFunLike.congr_fun eq a

variable {R : Type} [CommRing R] {B : ℕ → CommAlgCat.FiniteEtale.{0} R}
    (f : ∀ n, B n ⟶ B (n+1))
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [IsStablyUniform R] (S : Pair R)
    (hs : ∀ n, Function.Surjective (adicMap S (f n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- Morphisms into a sheafy completed tower agree if their projections
agree at every stage. The source need only be a sheafy pre-adic space. -/
theorem cone_ext (hT : IsSheafyForEveryPresentation (totalPair f S hs hπ).plus)
    {Z : PreAdicSpace.{0}} (hZ : PreAdicSpace.isSheafy Z)
    {u v : Z ⟶ (ofPair (totalPair f S hs hπ) hT).obj}
    (h : ∀ i, u ≫ (comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i)).hom =
      v ≫ (comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i)).hom) : u = v := by
  exact dense_ext (fun i ↦ pair S (B i)) (totalPair f S hs hπ) (fun i ↦ sheafy S (B i)) hT
    (projection f S hs hπ) (Analytic.dense (ringMap f) (embedding f S hs)
      (first_unit (B := B) hπ)) hZ h

end ScottishEighteen.Affinoid.Successive
end
