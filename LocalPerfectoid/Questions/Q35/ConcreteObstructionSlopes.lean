module
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionApprox
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionCount

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction.Paths

open Filter Topology Set

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

structure Slopes (ε : ℝ) (g : K → ℝ → ℝ) (F : Finset K) : Prop where
  cont : ∀ a : K, ‖a‖ ≤ 1 → ContinuousOn (g a) (Icc 0 1)
  upper : ∀ a : K, ‖a‖ ≤ 1 → ∀ r ∈ Icc (0:ℝ) 1, g a r ≤ 1
  lower : ∀ a : K, ‖a‖ ≤ 1 → ∀ r ∈ Icc (0:ℝ) 1, ε ≤ g a r
  eq : ∀ a b : K, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ∀ r ∈ Icc (0:ℝ) 1, dist a b ≤ r → g a r = g b r
  flat : ∀ a : K, ‖a‖ ≤ 1 → ε < g a 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), g a s = g a 0
  law : ∀ a : K, ‖a‖ ≤ 1 → ∀ r : ℝ, 0 < r → r < 1 → ε < g a r →
    ∃ p q : Multiset K, (∀ x ∈ q, x ∈ F) ∧
    (∀ᶠ s in 𝓝[>] r, g a s * (s/r) ^ cnt q a r = g a r * (s/r) ^ cnt p a r) ∧
    ∀ b : K, ‖b‖ ≤ 1 → dist a b ≤ r →
      ∀ᶠ s in 𝓝[<] r, g b s * (s/r) ^ inside q b r = g a r * (s/r) ^ inside p b r

end LocalPerfectoid.ScottishBook.Obstruction.Paths
