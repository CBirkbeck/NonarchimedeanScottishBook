module

public import Mathlib.RingTheory.Ideal.Operations

/-! # Principal radical descent for scalar functionals -/

@[expose] public section
namespace ScottishTwenty.Content

/-- Scalar functionals take radicals of extended principal ideals back
into those radicals, tested at every prime of the base. -/
def Full (S T : Type) [CommRing S] [CommRing T] [Algebra S T] : Prop :=
  ∀ (q : Ideal S) [q.IsPrime] (l : T →ₗ[S] S) (d : S), d ∈ q →
    ∀ v : T, v ∈ (Ideal.span {algebraMap S T d}).radical → l v ∈ q

end ScottishTwenty.Content
end
