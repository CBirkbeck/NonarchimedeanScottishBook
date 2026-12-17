module

public import LocalPerfectoid.Questions.Q18.FrameRepresent

/-! # The frame tower represents frames on the small étale site -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber CategoryTheory AlgebraicGeometry
open Matrix Opposite FibreSite Site

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]

/-- Frames of a finite local system are represented on every small étale
test object by the finite étale analytic tower. The maps correspond to
coefficient reduction on tuples of sections. -/
theorem full_frame_tower (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n + 1) ⟶ L n)
    (hl : ∀ n, HasLocalLifts (f n))
    (h : ∀ n, Site.FiniteLocal (L n) (Frames.Vectors p d n))
    {π : A} (hπ : IsPseudoUniformizer π) (hp : IsUnit (p : A) ∨ (p : A) = 0) :
    ∃ (ρ : Aut (geometricFibre S x) →* GL (Fin d) ℤ_[p])
      (hc : ∀ i j, Continuous fun g ↦ ρ g i j)
      (φ : ∀ n U, (U ⟶ (inclusion S).obj (stage S x ρ hc n)) ≃ FullFrame (L n) p d n U),
      (∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ (inclusion S).obj (stage S x ρ hc n)),
        φ n V (u ≫ a) = pullFrame u (φ n U a)) ∧
      (∀ n U (a : U ⟶ (inclusion S).obj (stage S x ρ hc (n + 1))) j,
        (φ n U (a ≫ (inclusion S).map (project S x ρ hc n (n + 1) (Nat.le_succ _)))).val j =
          (f n).hom.app (op U) ((φ (n + 1) U a).val j)) ∧
      (∀ n, AdicSpace.IsFiniteEtale (stage S x ρ hc n).obj.hom ∧
        Function.Surjective (stage S x ρ hc n).obj.hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (project S x ρ hc i j hij).hom.left ∧
        Function.Surjective (project S x ρ hc i j hij).hom.left.hom.base) ∧
      (Perfectoid.IsPerfectoidTateRing p (completed S x ρ hc hπ) ↔ TraceCriterion p
        (fun i ↦ ↥(algebra S x ρ hc i).obj)
        (Frames.map x (algebraic S x ρ) (entries S x ρ hc))) := by
  obtain ⟨ρ, hc, φ, nat, proj, h₁, h₂, h₃⟩ := local_frame_tower S x L f hl h hπ hp
  let D n := algebra S x ρ hc n
  let w n := universalFrame x (C := D n) (h n) (φ n)
  refine ⟨ρ, hc, fun n ↦ fullEquiv x (C := D n) (h n) (φ n) (nat n), ?_, ?_, h₁, h₂, h₃⟩
  · intro n U V u a
    refine Subtype.ext (funext fun j ↦ ?_)
    change (L n).obj.map (u ≫ a).op ((w n).val j) =
      (L n).obj.map u.op ((L n).obj.map a.op ((w n).val j))
    rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
  · intro n U a j
    let r := project S x ρ hc n (n + 1) (Nat.le_succ _)
    have hnat := nat n _ _ r (𝟙 _)
    rw [Category.comp_id] at hnat
    have hf := proj n _ (𝟙 _) j
    rw [Category.id_comp, hnat] at hf
    have he : (L n).obj.map ((inclusion S).map r).op ((w n).val j) =
        (f n).hom.app (op ((inclusion S).obj (stage S x ρ hc (n + 1)))) ((w (n + 1)).val j) := hf
    change (L n).obj.map (a ≫ (inclusion S).map r).op ((w n).val j) =
      (f n).hom.app (op U) ((L (n + 1)).obj.map a.op ((w (n + 1)).val j))
    rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply, he,
      ← AddCommGrpCat.comp_apply, ← (f n).hom.naturality, AddCommGrpCat.comp_apply]

end ScottishEighteen.Affinoid
end
