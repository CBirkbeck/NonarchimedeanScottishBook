module

public import LocalPerfectoid.Questions.Q18.System
public import LocalPerfectoid.Questions.Q18.RestrictEpi

/-! # Frame towers of sheaves split by finite étale covers -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber CategoryTheory AlgebraicGeometry
open Matrix Opposite FibreSite

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]

/-- The analytic tower of a system of abelian sheaves on the full small
étale site, when each finite level is split by a finite étale cover.
No compatibility between the trivializing covers or bases is required. -/
theorem etale_frame_tower (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n + 1) ⟶ L n)
    (hl : ∀ n, HasLocalLifts (f n))
    (h : ∀ n, SplitByFinite (L n) (Frames.Vectors p d n))
    {π : A} (hπ : IsPseudoUniformizer π) (hp : IsUnit (p : A) ∨ (p : A) = 0) :
    ∃ (ρ : Aut (geometricFibre S x) →* GL (Fin d) ℤ_[p])
      (hc : ∀ i j, Continuous fun g ↦ ρ g i j)
      (φ : ∀ n U, (U ⟶ stage S x ρ hc n) ≃ Frame (geometricFibre S x) (onFinite x (L n)) p d n U),
      (∀ n (U V : Covers S) (u : V ⟶ U) (a : U ⟶ stage S x ρ hc n),
        φ n V (u ≫ a) = restrictFrame u (φ n U a)) ∧
      (∀ n U (a : U ⟶ stage S x ρ hc (n + 1)) j,
        (φ n U (a ≫ project S x ρ hc n (n + 1) (Nat.le_succ _))).val j =
          (f n).hom.app (op ((inclusion S).obj U)) ((φ (n + 1) U a).val j)) ∧
      (∀ n, AdicSpace.IsFiniteEtale (stage S x ρ hc n).obj.hom ∧
        Function.Surjective (stage S x ρ hc n).obj.hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (project S x ρ hc i j hij).hom.left ∧
        Function.Surjective (project S x ρ hc i j hij).hom.left.hom.base) ∧
      (Perfectoid.IsPerfectoidTateRing p (completed S x ρ hc hπ) ↔ TraceCriterion p
        (fun i ↦ ↥(algebra S x ρ hc i).obj)
        (Frames.map x (algebraic S x ρ) (entries S x ρ hc))) := by
  have : ∀ n, Epi ((restrictSheaves S x).map (f n)) :=
    fun n ↦ epi_restrict x (f n) (hl n) (h (n + 1)) (h n)
  exact frame_tower S x (fun n ↦ onFinite x (L n)) (fun n ↦ (restrictSheaves S x).map (f n))
    (fun n ↦ fibre_finite x (h n)) hπ hp

end ScottishEighteen.Affinoid
end
