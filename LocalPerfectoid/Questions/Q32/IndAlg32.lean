module

public import LocalPerfectoid.Questions.Q32.IndAlg32Step
public import LocalPerfectoid.Questions.Q32.IndTop32

/-!
# Problem 32. The induction step for one prime ideal

Let J be prime in T and finite over S in the sense that M = T/J is
a finite S-module. Embed M in finitely many copies of S/(J ∩ S).
Flatness over S and closedness of extended ideals give a closed embedding
on base change. Thus strict injectivity of a single scalar on D/(J ∩ S)D
gives strict injectivity on D ⊗[S] M, which controls both the topology of
the quotient D/JD and the exactness of base change at the inclusion of J.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.IndAlg32

open TensorProduct Topology TauCeti TauCeti.Huber

set_option maxHeartbeats 1400000 in
theorem step {S T D : Type} [CommRing S] [CommRing T] [Algebra S T] [IsNoetherianRing S]
    [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [IsTateRing D] [T2Space D] [CompleteSpace D] [Algebra S D] [Algebra T D]
    [IsScalarTower S T D] [Module.Flat S D]
    (hc : ∀ I : Ideal S, IsClosed (I.map (algebraMap S D) : Set D))
    (J : Ideal T) [J.IsPrime] [Module.Finite S (T ⧸ J)] (t f : T) (hf : f ∈ J)
    (hp : f ∈ Algebra.adjoin S ({t} : Set T))
    (ht : ∀ u : T, ∃ a ∈ Algebra.adjoin S ({t} : Set T), f ∣ u - a)
    (hstrict : let L := (J.comap (algebraMap S T)).map (algebraMap S D)
               IsClosedEmbedding fun x : D ⧸ L => Ideal.Quotient.mk L (algebraMap T D f) * x) :
    IsClosed (J.map (algebraMap T D) : Set D) ∧ Function.Injective (J.subtype.rTensor D) := by
  obtain ⟨F,G,g,hex,hg,h₁,h₂⟩ := presentation J t f hf hp ht
  obtain ⟨ι,hι,i,hi⟩ := prime_embedding S J
  let I := J.comap (algebraMap S T)
  let : TopologicalSpace (D ⊗[S] (T ⧸ J)) := moduleTopology D _
  let : TopologicalSpace (D ⊗[S] (ι → S ⧸ I)) := moduleTopology D _
  let : TopologicalSpace (D ⊗[T] (T ⊗[S] (T ⧸ J))) := moduleTopology D _
  have hi' := IndTop32.closedEmbedding_baseChange D i hi hc
  obtain ⟨d⟩ := pi_equiv D I ι
  let e := (TensorProduct.AlgebraTensorModule.cancelBaseChange S T D D (T ⧸ J)
    ).toContinuousLinearEquivOfIsModuleTopology
  let j := d.toLinearEquiv.toLinearMap.comp ((i.baseChange D).comp e.toLinearEquiv.toLinearMap)
  have hj : IsClosedEmbedding j :=
    d.toHomeomorph.isClosedEmbedding.comp (hi'.comp e.toHomeomorph.isClosedEmbedding)
  exact ideal_step J F G g hex hg f h₁ h₂ (strict_scalar _ hstrict j hj)

end LocalPerfectoid.ScottishBook.IndAlg32
