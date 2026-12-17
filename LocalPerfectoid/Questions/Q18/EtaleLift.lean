module
public import LocalPerfectoid.Questions.Q18.Universal
public import LocalPerfectoid.Questions.Q18.RefineTest

/-! # The completed tower on every object of the small analytic étale site -/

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

open TauCeti.AdicSpace

/-- Every small étale test admits an open cover by stably uniform affinoids. -/
theorem uniform_chart (U : Etale S) (z : (space U).obj) :
    ∃ (D : Chart) (k : D.XSpace ⟶ space U), IsStablyUniform D.R ∧
      PreAdicSpace.IsOpenImmersion k.hom ∧ z ∈ Set.range k.hom.base := by
  have hid := Chart.map_id (std S)
  have ho : PreAdicSpace.IsOpenImmersion (Chart.map (A := std S) (B := std S)
      (Pair.Hom.id (std S).pair)) := by rw [hid]; infer_instance
  obtain ⟨_,_,D,_,_,_,_,k,_,hD,_,_,_,hk,hz,_,_⟩ :=
    test_chart (S := S) (A := std S) ho (Site.etale U) z (by
      rw [hid]
      exact ⟨_,PreAdicSpace.id_base_apply _ _⟩)
  exact ⟨D,k,hD,hk,hz⟩

theorem etale_lift (hT : IsSheafyForEveryPresentation (totalPair f S hs hπ).plus)
    (U : Etale S)
    (L : ∀ i, space U ⟶ ofPair (pair S (B i)) (sheafy S (B i)))
    (hL : ∀ i j (h : i ≤ j),
      L j ≫ comapOfPair (sheafy S (B i)) (sheafy S (B j)) (Affinoid.lift S (seq f i j h)) = L i) :
    ∃! F : space U ⟶ ofPair (totalPair f S hs hπ) hT, ∀ i,
      F ≫ comapOfPair (sheafy S (B i)) hT (projection f S hs hπ i) = L i := by
  refine glue_adic f S hs hπ hT L ?_
  intro z
  obtain ⟨D,k,hD,hk,hz⟩ := uniform_chart S U z
  have : IsUniform D.R := IsStablyUniform.isUniform
  obtain ⟨g,hg,-⟩ := cone_adic f S hs hπ D.pair D.sheaf hT (fun i ↦ k ≫ L i)
    (fun i j h ↦ by rw [Category.assoc,hL])
  exact ⟨_,k.hom,hk,hz,g.hom,fun i ↦ congrArg (fun l ↦ l.hom) (hg i)⟩

end ScottishEighteen.Affinoid.Successive
end
