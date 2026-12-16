module
public import LocalPerfectoid.Questions.Q18.RankCoordinates

/-! # Variable rank frame towers from sheaf quotients -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] (S : Pair R)
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] {p : ℕ} [Fact p.Prime]
attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable


/-- It suffices to trivialize arbitrarily high levels through each point.
Both the levels and the local ranks may depend on the point. -/
def CofinalFree {S : Pair R} (L : ℕ → AbSheaf (S := S)) (p : ℕ) : Prop :=
  ∀ (x : (overBase S).obj) (i : ℕ), ∃ (m : ℕ) (_ : i ≤ m)
    (U : Etale S) (u : (space U).obj) (d : ℕ), U.obj.hom.hom.base u = x ∧
      Nonempty (Trivialization (L m) U (Frames.Vectors p d m))

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
theorem reduce_down {S : Pair R} (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n)
    (hq : ∀ n, IsReductionQuotient (f n) p n)
    {U : Etale S} {d i m : ℕ} (him : i ≤ m)
    (h : Nonempty (Trivialization (L m) U (Frames.Vectors p d m))) :
    Nonempty (Trivialization (L i) U (Frames.Vectors p d i)) := by
  refine Nat.decreasingInduction (n := m) ?_ h him
  rintro n _ ⟨e⟩
  obtain ⟨_,g,-⟩ := ReducedCoordinates.reduction (hq (n+1)).annihilator (hq n) e
  exact ⟨g⟩

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
/-- Local coefficient reduction follows from the categorical quotients,
even if the supplied source trivializations have different ranks. -/
theorem variable_reduction_of_quotient {S : Pair R} (L : ℕ → AbSheaf (S := S))
    (f : ∀ n, L (n+1) ⟶ L n) (h : CofinalFree L p)
    (hq : ∀ n, IsReductionQuotient (f n) p n) (n : ℕ) :
    VariableReduction (f n) p n := by
  intro x
  obtain ⟨m,hm,U,u,d,hu,he⟩ := h x (n+1)
  obtain ⟨e⟩ := reduce_down L f hq hm he
  exact ⟨U,u,d,hu,ReducedCoordinates.reduction (hq (n+1)).annihilator (hq n) e⟩

set_option maxHeartbeats 1200000 in
/-- The full frame functor at every level of a locally finite free system
on the small analytic étale site is represented by a finite étale pair.
The transitions are finite étale surjections. The trace criterion for
their completed union needs no connectedness or geometric base point. -/
theorem cofinal_quotient_frame_tower (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n)
    (h : CofinalFree L p) (hq : ∀ n, IsReductionQuotient (f n) p n) :
    ∃ (B : ℕ → CommAlgCat.FiniteEtale.{0} R) (t : ∀ n, B n ⟶ B (n+1))
      (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
      (φ : ∀ n U, (U ⟶ obj (standard S (B n))) ≃ RankFrame (L n) p n U),
      (∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ obj (standard S (B n))),
        φ n V (u ≫ a) = rankPull u (φ n U a)) ∧
      (∀ n U (a : U ⟶ obj (standard S (B (n+1)))) j,
        (φ n U (a ≫ transition t S n (n+1) (Nat.le_succ _))).val j =
          (f n).hom.app (op U) ((φ (n+1) U a).val j)) ∧
      (∀ n, AdicSpace.IsFiniteEtale (Affinoid.adic S (B n)).hom ∧
        Function.Surjective (Affinoid.adic S (B n)).hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (Site.adic (transition t S i j hij)) ∧
        Function.Surjective (base (transition t S i j hij))) ∧
      (∀ {π : R} (hπ : IsPseudoUniformizer π),
        Perfectoid.IsPerfectoidTateRing p (Total t S hs hπ) ↔
          TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap t)) := by
  exact variable_frame_tower S L f (variable_reduction_of_quotient L f h hq)

end ScottishEighteen.Affinoid
end
