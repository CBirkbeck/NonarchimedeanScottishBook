module
public import LocalPerfectoid.Questions.Q18.TowerMap
public import LocalPerfectoid.Questions.Q18.UniformTrace

/-! # Finite étale towers over arbitrary Tate rings -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid.Successive

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {R : Type} [CommRing R] {B : ℕ → CommAlgCat.FiniteEtale.{0} R}
    (f : ∀ n, B n ⟶ B (n + 1)) (ef : ∀ n, Epi (f n).op)

include ef in
theorem seq_epi (i j : ℕ) (h : i ≤ j) : Epi (seq f i j h).op := by
  induction h with
  | refl => rw [seq_id, op_id]; infer_instance
  | @step j h ih =>
    rw [seq_succ _ h, op_comp]
    have := ef j
    infer_instance

variable [UniformSpace R] [IsTopologicalRing R] [IsTateRing R] (S : Pair R)
    {π : R} (hπ : IsPseudoUniformizer π)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate

include ef in
theorem embedding_epi (i j : ℕ) (h : i ≤ j) : IsEmbedding (ringMap f i j h) := by
  let S : Pair R := ⟨_, isRingOfIntegralElements_powerBoundedSubring R⟩
  have := seq_epi f ef i j h
  obtain ⟨hf, he, hff⟩ := Frames.faithfully_finite (R := CommRingCat.of R) (seq f i j h)
  let g := ringMap f i j h
  let := g.toAlgebra
  have hm := (lift_etale S (seq f i j h)).isModuleTopology
  rw [pairMap_ring] at hm
  have : Module.Finite (B i).obj (B j).obj := hf
  have : Algebra.Etale (B i).obj (B j).obj := he
  have : IsModuleTopology (B i).obj (B j).obj := hm
  have : Module.FaithfullyFlat (B i).obj (B j).obj := hff
  have : Module.FinitePresentation (B i).obj (B j).obj :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective (B i).obj (B j).obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨r, hr⟩ := ScottishNine.linear_splitting (B i).obj (B j).obj
  have hl : Function.LeftInverse r g := by
    intro a
    change r (algebraMap (B i).obj (B j).obj a) = a
    rw [← mul_one (algebraMap _ _ a), ← Algebra.smul_def, r.map_smul, hr, smul_eq_mul, mul_one]
  exact IsEmbedding.of_leftInverse hl (IsModuleTopology.continuous_of_linearMap r)
    (continuous_algebraMap (B i).obj (B j).obj)

abbrev SpectralTotal :=
  Analytic.Limit (ringMap f) (embedding_epi f ef) (first_unit (B := B) hπ)

abbrev spectralPair : Pair (SpectralTotal f ef hπ) :=
  Analytic.limitPair (ringMap f) (embedding_epi f ef) (first_unit (B := B) hπ)
    (pairs (B := B) S) (transition_plus f S)

abbrev spectralProjection (i : ℕ) : (pairs (B := B) S i).Hom (spectralPair f ef S hπ) :=
  Analytic.stageHom (ringMap f) (embedding_epi f ef) (first_unit (B := B) hπ)
    (pairs (B := B) S) (transition_plus f S) i

theorem spectralProjection_comp (i j : ℕ) (h : i ≤ j) :
    (spectralProjection f ef S hπ j).comp (Affinoid.lift S (seq f i j h)) =
      spectralProjection f ef S hπ i := by
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp, pairMap_ring]
  exact Analytic.compatible (ringMap f) (embedding_epi f ef) (first_unit (B := B) hπ) i j h

end ScottishEighteen.Affinoid.Successive
end
