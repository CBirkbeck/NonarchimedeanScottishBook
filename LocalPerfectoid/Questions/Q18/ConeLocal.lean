module
public import LocalPerfectoid.Questions.Q18.ConeAdic
public import LocalPerfectoid.Questions.Q25.PathMap

/-! # Compatible adic maps from a perfectoid test space lift locally -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid.Successive

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Site Patch

variable {R : Type} [CommRing R] {B : ℕ → CommAlgCat.FiniteEtale.{0} R}
    (f : ∀ n, B n ⟶ B (n+1))
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [IsStablyUniform R] (S : Pair R)
    (hs : ∀ n, Function.Surjective (adicMap S (f n)).left.hom.base)
    {π : R} (hπ : IsPseudoUniformizer π)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

local instance (i : ℕ) : IsUniform (B i).obj := IsStablyUniform.isUniform

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 350000

open TauCeti.AdicSpace ScottishTwentyFive.Eventual.Rigid ScottishBook.Question26

variable (hT : IsSheafyForEveryPresentation (totalPair f S hs hπ).plus)
    {Z : AdicSpace.{0}} (L : ∀ i, Z ⟶ ofPair (pair S (B i)) (sheafy S (B i)))
    (hL : ∀ i j (h : i ≤ j),
      L j ≫ comapOfPair (sheafy S (B i)) (sheafy S (B j)) (Affinoid.lift S (seq f i j h)) = L i)

include hL in
theorem cone_local {q : ℕ} (hZ : IsPerfectoidSpace q Z.obj) (z : Z.obj) :
    ∃ (W : PreAdicSpace.{0}) (w : W ⟶ Z.obj), PreAdicSpace.IsOpenImmersion w ∧
      z ∈ Set.range w.base ∧ ∃ g : W ⟶ (ofPair (totalPair f S hs hπ) hT).obj,
        ∀ i, g ≫ (comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i)).hom =
          w ≫ (L i).hom := by
  obtain ⟨C,_,_,_,_,_,_,_,hC,D,hD,Q,hQ,w,hw,hz⟩ := perfect_chart_at q hZ z
  have : Fact q.Prime := ⟨hZ.1⟩
  have : IsUniform C := IsPerfectoidTateRing.isUniform q
  let e := ofPairIsoOfPresentation D hD Q hQ
  let j : ofPresentation D Q hQ (hD.isSheaf Q hQ) ⟶ Z := ObjectProperty.homMk w
  let M (i : ℕ) := e.hom ≫ j ≫ L i
  have hm (i k : ℕ) (h : i ≤ k) :
      M k ≫ comapOfPair (sheafy S (B i)) (sheafy S (B k)) (Affinoid.lift S (seq f i k h)) = M i := by
    unfold M
    rw [Category.assoc,Category.assoc,hL]
  obtain ⟨G,hG,-⟩ := cone_adic f S hs hπ D hD hT M hm
  refine ⟨_,w,hw,hz,(e.inv ≫ G).hom,fun i ↦ ?_⟩
  have he : (e.inv ≫ G) ≫ comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i) =
      j ≫ L i := by
    rw [Category.assoc,hG]
    unfold M
    rw [Iso.inv_hom_id_assoc]
  exact congrArg (fun u ↦ u.hom) he

end ScottishEighteen.Affinoid.Successive
end
