module

public import LocalPerfectoid.Shared.Obstruction

/-!
# Real-valued seminorms and the rank-one part of the question
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction

open TauCeti.Huber

structure Ultra {A : Type*} [CommRing A] (v : A → ℝ) : Prop where
  zero : v 0 = 0
  one : v 1 = 1
  nonneg : ∀ a, 0 ≤ v a
  mul : ∀ a b, v (a*b) = v a * v b
  sub : ∀ a b, v (a-b) ≤ max (v a) (v b)

variable {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B]

def IntegralVal {A : Type*} [CommRing A] [TopologicalSpace A] (v : A → ℝ) : Prop :=
  Ultra v ∧ ∀ a, IsPowerBounded a → v a ≤ 1

/-- At rank one, uniqueness is with the absolute value on the source fixed.
Density expresses the approximation of arbitrary elements by fractions from
the source. The strict inequality entails that the denominator has nonzero value. -/
structure RankPreserving (f : A →+* B) (u : Aˣ) : Prop where
  unique : ∀ v : A → ℝ, IntegralVal v → 0 < v u → v u < 1 →
    ∃! w : B → ℝ, IntegralVal w ∧ ∀ a, w (f a) = v a
  approx : ∀ w : B → ℝ, IntegralVal w → 0 < w (f u) → w (f u) < 1 →
    ∀ b : B, ∀ ε : ℝ, 0 < ε → ∃ a c : A, w (b * f c - f a) < ε * w (f c)

end LocalPerfectoid.ScottishBook.Obstruction
