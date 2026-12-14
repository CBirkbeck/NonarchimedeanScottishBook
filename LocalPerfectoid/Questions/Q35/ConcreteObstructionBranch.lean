module
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionRank
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.RingTheory.Polynomial.GaussNorm

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction
open TauCeti.Huber Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

structure DiscVal (v : K[X] → ℝ) : Prop extends Ultra v where
  c : ∀ a, v (C a) = ‖a‖
  x : v X ≤ 1

variable {A : Type} [CommRing A] [TopologicalSpace A]

/-- Two polynomial discs which agree on the indicated finite subset. -/
structure Branch (u : Aˣ) (w : A) (π : K) where
  S : Finset K
  size : ∀ a ∈ S, ‖a‖ = ‖π‖
  sep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ‖a-b‖ = ‖π‖
  left : A →+* K[X]
  right : A →+* K[X]
  lu : left u = C π
  ru : right u = C π
  lw : left w = X
  rw : right w = X
  agree : ∀ a ∈ S, ∀ z, (left z).eval a = (right z).eval a
  bound : ∀ v : K[X] → ℝ, DiscVal v → ∀ z, IsPowerBounded z →
    v (left z) ≤ 1 ∧ v (right z) ≤ 1

end LocalPerfectoid.ScottishBook.Obstruction
