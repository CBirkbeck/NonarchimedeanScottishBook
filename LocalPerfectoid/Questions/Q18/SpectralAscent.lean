module
public import LocalPerfectoid.Questions.Q18.SpectralTotal

/-! # Perfectoid ascent along morphisms over nonuniform bases -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid.Successive

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {R : Type} [CommRing R] {B : ℕ → CommAlgCat.FiniteEtale.{0} R}
    (f : ∀ n, B n ⟶ B (n+1)) (ef : ∀ n, Epi (f n).op)

variable [UniformSpace R] [IsTopologicalRing R] [IsTateRing R] (S : Pair R)
    {π : R} (hπ : IsPseudoUniformizer π)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 300000

variable {C : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, C n ⟶ C (n+1))
    (et : ∀ n, Epi (t n).op)
    (u : ∀ n, B n ⟶ C n) (hu : ∀ n, f n ≫ u (n+1) = u n ≫ t n)

include hu in
theorem spectral_lift :
    ∃! g : (spectralPair f ef S hπ).Hom (spectralPair t et S hπ),
      ∀ i, g.comp (spectralProjection f ef S hπ i) =
        (spectralProjection t et S hπ i).comp (Affinoid.lift S (u i)) := by
  have := Analytic.uniform_col (ringMap t) (embedding_epi t et) (first_unit (B := C) hπ)
  refine Analytic.limitPair_lift (ringMap f) (embedding_epi f ef) (first_unit (B := B) hπ)
    (pairs (B := B) S) (transition_plus f S) (spectralPair t et S hπ)
    (fun i ↦ (spectralProjection t et S hπ i).comp (Affinoid.lift S (u i))) ?_
  intro i j h
  rw [← pairMap_ring f S,← Pair.Hom.toRingHom_comp,Pair.Hom.comp_assoc,
    compose_lift,seq_natural f t u hu h,← compose_lift,← Pair.Hom.comp_assoc,
    spectralProjection_comp]

include hu in
/-- The spectral completion functor sends any compatible algebra map of
finite étale towers to an implication on perfectoidness. -/
theorem spectral_ascent (p : ℕ) [Fact p.Prime]
    (hp : IsPerfectoidTateRing p (SpectralTotal f ef hπ)) :
    IsPerfectoidTateRing p (SpectralTotal t et hπ) := by
  let S : Pair R := ⟨_,isRingOfIntegralElements_powerBoundedSubring R⟩
  obtain ⟨g,hg,-⟩ := spectral_lift f ef S hπ t et u hu
  let v (i : ℕ) := (spectralProjection t et S hπ i).toRingHom
  have hd : Dense (⋃ i, Set.range (v i)) := Analytic.dense (ringMap t)
    (embedding_epi t et) (first_unit (B := C) hπ)
  have := Analytic.uniform_col (ringMap t) (embedding_epi t et) (first_unit (B := C) hπ)
  refine dense_perfectoid_images p _ hd ?_
  intro y hy
  obtain ⟨i,x,rfl⟩ := Set.mem_iUnion.mp hy
  let s := (spectralProjection f ef S hπ i).comp (baseMap S (B i))
  have eq : g.toRingHom.comp s.toRingHom = (v i).comp (algebraMap R (C i).obj) := by
    unfold s
    rw [← Pair.Hom.toRingHom_comp,← Pair.Hom.comp_assoc,hg,
      Pair.Hom.comp_assoc,lift_comp,Pair.Hom.toRingHom_comp,baseMap,
      Pair.finiteAlgebra.algebraHom_toRingHom]
  obtain ⟨E,_,_,_,_,_,_,_,hE,_,j,k,_,_,hk,_,_,hj⟩ :=
    etale_square p s.toRingHom g.toRingHom (v i) s.continuous_toRingHom g.continuous_toRingHom eq
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hE,k,hk,j x,DFunLike.congr_fun hj x⟩

end ScottishEighteen.Affinoid.Successive
end
