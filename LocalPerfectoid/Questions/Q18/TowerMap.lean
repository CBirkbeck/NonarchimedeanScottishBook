module
public import LocalPerfectoid.Questions.Q18.FactorTower

/-! # Perfectoid ascent along arbitrary morphisms of finite étale towers -/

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

variable {C : ℕ → CommAlgCat.FiniteEtale.{0} R} (t : ∀ n, C n ⟶ C (n+1))
    (ht : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
    (u : ∀ n, B n ⟶ C n) (hu : ∀ n, f n ≫ u (n+1) = u n ≫ t n)

omit [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R]
    [T2Space R] [IsStablyUniform R] in
include hu in
theorem seq_natural {i j : ℕ} (h : i ≤ j) :
    seq f i j h ≫ u j = u i ≫ seq t i j h := by
  induction h with
  | refl => rw [seq_id,seq_id,Category.comp_id,Category.id_comp]
  | step h ih => rw [seq_succ f h,seq_succ t h,Category.assoc,hu,
      ← Category.assoc,ih,Category.assoc]

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsStablyUniform R] in
theorem compose_lift {X Y Z : CommAlgCat.FiniteEtale.{0} R} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Affinoid.lift S b).comp (Affinoid.lift S a) = Affinoid.lift S (a ≫ b) := by
  apply Pair.Hom.ext
  simp only [Affinoid.lift,Pair.Hom.toRingHom_comp,Pair.finiteAlgebra.lift_toRingHom]
  rfl

/-- A compatible family of maps to the second completed union. -/
def mapFamily (hu : ∀ n, f n ≫ u (n+1) = u n ≫ t n) :
    PairFamily S f (totalPair t S ht hπ) (totalBase t S ht hπ) := by
  refine ⟨fun i ↦ (projection t S ht hπ i).comp (Affinoid.lift S (u i)), ?_, ?_⟩
  · intro i
    rw [Pair.Hom.comp_assoc,lift_comp,projection_base]
  · intro i j h
    rw [Pair.Hom.comp_assoc,compose_lift,seq_natural f t u hu h,
      ← compose_lift,← Pair.Hom.comp_assoc,projection_comp]

include hu in
/-- For the spectral completions of two towers, no surjectivity or
flatness is required of the maps between the towers. -/
theorem perfectoid_of_map (p : ℕ) [Fact p.Prime]
    (hp : IsPerfectoidTateRing p (Total f S hs hπ)) :
    IsPerfectoidTateRing p (Total t S ht hπ) := by
  let a := totalBase f S hs hπ
  let b := totalBase t S ht hπ
  let g := (totalEquiv f S hs hπ (totalPair t S ht hπ) b).symm (mapFamily f S hπ t ht u hu)
  have he := congrArg Pair.Hom.toRingHom g.property
  rw [Pair.Hom.toRingHom_comp] at he
  exact perfectoid_of_factor t S ht hπ p a.toRingHom g.val.toRingHom
    a.continuous_toRingHom g.val.continuous_toRingHom he

end ScottishEighteen.Affinoid.Successive
end
