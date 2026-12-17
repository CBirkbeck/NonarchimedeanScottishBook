module
public import LocalPerfectoid.Questions.Q18.TotalHom
public import LocalPerfectoid.Questions.Q18.PairLift

/-! # The universal property of the completed pair over the base -/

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

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsHuberRing A] [IsUniform A] [CompleteSpace A] [T2Space A]
  (D : Pair A) (a : S.Hom D)

/-- Every compatible family of points over the base has a unique
extension over the same base, including for nonmaximal plus rings. -/
theorem unique_total (v : PairFamily S f D a) :
    ∃! g : TotalHom f S hs hπ D a, restrictTotal f S hs hπ D a g = v := by
  have hv (i j : ℕ) (h : i ≤ j) :
      (v.val j).toRingHom.comp (ringMap f i j h) = (v.val i).toRingHom := by
    rw [← pairMap_ring f S, ← Pair.Hom.toRingHom_comp, v.property.2]
  obtain ⟨F,hF,hu⟩ := Analytic.limitPair_lift (ringMap f) (embedding f S hs)
    (first_unit (B := B) hπ) (pairs (B := B) S) (transition_plus f S) D v.val hv
  have he (i : ℕ) : F.comp (projection f S hs hπ i) = v.val i := hF i
  have hb : F.comp (totalBase f S hs hπ) = a := by
    rw [totalBase, ← Pair.Hom.comp_assoc, he, v.property.1]
  refine ⟨⟨F,hb⟩, Subtype.ext (funext he), ?_⟩
  intro g hg
  exact Subtype.ext (hu g.val (fun i ↦ congrArg (fun y : PairFamily S f D a ↦ y.val i) hg))

/-- The completed pair represents compatible finite-level points on
all complete Hausdorff uniform Huber pairs over the base. -/
def totalEquiv : TotalHom f S hs hπ D a ≃ PairFamily S f D a :=
  Equiv.ofBijective (restrictTotal f S hs hπ D a)
    ⟨fun _ _ h ↦ (unique_total f S hs hπ D a _).unique h rfl,
      fun v ↦ (unique_total f S hs hπ D a v).exists⟩

theorem totalEquiv_apply (g : TotalHom f S hs hπ D a) (i : ℕ) :
    (totalEquiv f S hs hπ D a g).val i = g.val.comp (projection f S hs hπ i) := rfl

theorem totalEquiv_symm_apply (v : PairFamily S f D a) (i : ℕ) :
    ((totalEquiv f S hs hπ D a).symm v).val.comp (projection f S hs hπ i) = v.val i := by
  rw [← totalEquiv_apply, Equiv.apply_symm_apply]

end ScottishEighteen.Affinoid.Successive
end
