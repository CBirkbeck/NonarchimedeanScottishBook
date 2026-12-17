module
public import LocalPerfectoid.Questions.Q18.DenseImages
public import LocalPerfectoid.Questions.Q18.EtaleFactor
public import LocalPerfectoid.Questions.Q18.TotalEquiv

/-! # Ascent through a map to an arbitrary finite étale tower -/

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

/-- The trace test holds as soon as the structural map into the
completed union factors continuously through a perfectoid Tate ring.
No compatibility with maps to individual finite levels is required. -/
theorem perfectoid_of_factor (p : ℕ) [Fact p.Prime]
    {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] (s : R →+* A) (u : A →+* Total f S hs hπ)
    (hc : Continuous s) (hu : Continuous u)
    (he : u.comp s = (totalBase f S hs hπ).toRingHom) :
    IsPerfectoidTateRing p (Total f S hs hπ) := by
  let v (i : ℕ) := (projection f S hs hπ i).toRingHom
  have hd : Dense (⋃ i, Set.range (v i)) := Analytic.dense (ringMap f)
    (embedding f S hs) (first_unit (B := B) hπ)
  refine dense_perfectoid_images p _ hd ?_
  intro y hy
  obtain ⟨i,x,rfl⟩ := Set.mem_iUnion.mp hy
  have eq : u.comp s = (v i).comp (algebraMap R (B i).obj) := by
    rw [he, ← projection_base f S hs hπ i, Pair.Hom.toRingHom_comp,baseMap,
      Pair.finiteAlgebra.algebraHom_toRingHom]
  obtain ⟨E,_,_,_,_,_,_,_,hE,_,j,k,_,_,hk,_,_,hj⟩ := etale_square p s u (v i) hc hu eq
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hE,k,hk,j x,DFunLike.congr_fun hj x⟩

end ScottishEighteen.Affinoid.Successive
end
