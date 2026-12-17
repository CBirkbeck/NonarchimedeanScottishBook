module
public import LocalPerfectoid.Questions.Q18.SuccessiveLimit

/-! # Maps over the base into the tower of finite étale covers -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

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

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsHuberRing A]

/-- Compatible points of the finite stages over the given base point. -/
abbrev PairFamily (t : ∀ n, B n ⟶ B (n+1)) (D : Pair A) (a : S.Hom D) :=
  {v : ∀ i, (pair S (B i)).Hom D //
    (∀ i, (v i).comp (baseMap S (B i)) = a) ∧
    ∀ i j (h : i ≤ j), (v j).comp (Affinoid.lift S (Successive.seq t i j h)) = v i}

namespace Successive

/-- The structural map of the completed tower. -/
abbrev totalBase : S.Hom (totalPair f S hs hπ) :=
  (projection f S hs hπ 0).comp (baseMap S (B 0))

theorem projection_base (i : ℕ) :
    (projection f S hs hπ i).comp (baseMap S (B i)) = totalBase f S hs hπ := by
  unfold totalBase
  rw [← projection_comp f S hs hπ 0 i (Nat.zero_le _), Pair.Hom.comp_assoc, lift_comp]

variable (D : Pair A) (a : S.Hom D)

abbrev TotalHom :=
  {g : (totalPair f S hs hπ).Hom D // g.comp (totalBase f S hs hπ) = a}

/-- Restriction to the original finite étale algebras. -/
def restrictTotal (g : TotalHom f S hs hπ D a) : PairFamily S f D a :=
  ⟨fun i ↦ g.val.comp (projection f S hs hπ i),
    fun i ↦ by rw [Pair.Hom.comp_assoc, projection_base, g.property],
    fun i j h ↦ by rw [Pair.Hom.comp_assoc, projection_comp]⟩

end Successive
end ScottishEighteen.Affinoid
end
