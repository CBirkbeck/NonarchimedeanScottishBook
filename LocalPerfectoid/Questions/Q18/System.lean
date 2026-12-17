module

public import LocalPerfectoid.Questions.Q18.Represent

/-! # The frame tower and trace criterion on the finite étale site -/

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

/-- Construct the finite étale frame tower and test perfectoidness of its
completion from a system of sheaves on the finite étale site. The input
requires only the individual finite fibre types and epimorphic transitions. -/
theorem frame_tower (L : ℕ → Sheaf (finiteSite S x) AddCommGrpCat.{0})
    (f : ∀ n, L (n + 1) ⟶ L n) [∀ n, Epi (f n)]
    (h : ∀ n, Nonempty (Frames.Vectors p d n ≃+ Fibre (geometricFibre S x) (L n)))
    {π : A} (hπ : IsPseudoUniformizer π) (hp : IsUnit (p : A) ∨ (p : A) = 0) :
    ∃ (ρ : Aut (geometricFibre S x) →* GL (Fin d) ℤ_[p])
      (hc : ∀ i j, Continuous fun g ↦ ρ g i j)
      (φ : ∀ n U, (U ⟶ stage S x ρ hc n) ≃ Frame (geometricFibre S x) (L n) p d n U),
      (∀ n (U V : Covers S) (u : V ⟶ U) (a : U ⟶ stage S x ρ hc n),
        φ n V (u ≫ a) = restrictFrame u (φ n U a)) ∧
      (∀ n U (a : U ⟶ stage S x ρ hc (n + 1)) j,
        (φ n U (a ≫ project S x ρ hc n (n + 1) (Nat.le_succ _))).val j =
          (f n).hom.app (op U) ((φ (n + 1) U a).val j)) ∧
      (∀ n, AdicSpace.IsFiniteEtale (stage S x ρ hc n).obj.hom ∧
        Function.Surjective (stage S x ρ hc n).obj.hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (project S x ρ hc i j hij).hom.left ∧
        Function.Surjective (project S x ρ hc i j hij).hom.left.hom.base) ∧
      (Perfectoid.IsPerfectoidTateRing p (completed S x ρ hc hπ) ↔ TraceCriterion p
        (fun i ↦ ↥(algebra S x ρ hc i).obj)
        (Frames.map x (algebraic S x ρ) (entries S x ρ hc))) := by
  obtain ⟨ρ, e, hc, he, hf⟩ := local_system (geometricFibre S x) L f h
  exact ⟨ρ, hc, fun n ↦ represent S x ρ hc (L n) (e n) (he n),
    fun n _ _ ↦ represent_pre S x ρ hc (L n) (e n) (he n),
    fun n ↦ represent_post S x ρ hc (L n) (e n) (he n) (L (n + 1)) (f n) (e (n + 1))
      (he (n + 1)) (hf n),
    fun n ↦ ⟨etale_cover S _, onto_base S x ρ hc n⟩,
    fun i j hij ↦ ⟨finite_transition S x ρ hc i j hij, onto_transition S x ρ hc i j hij⟩,
    perfectoid_iff S x ρ hc hπ hp⟩

end ScottishEighteen.Affinoid
end
