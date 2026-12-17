module

public import LocalPerfectoid.Questions.Q40.NodeTower
public import LocalPerfectoid.Questions.Q40.NodeInjective
public import LocalPerfectoid.Questions.Q40.RootParameter
import TauCeti.RingTheory.Perfectoid.Pair

/-!
# Constructing the nodal power tower for a prescribed equation

The plus ring may be smaller than the ring of power-bounded elements.
The transition in the first coordinate absorbs a single principal unit
at level zero, so the first equation is exactly the input equation.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Node
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped nonZeroDivisors

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    {A : Subring R} (hA : IsRingOfIntegralElements A)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p R]

include hA in
theorem tower_of_parameter (hpr : IsUnit (p : R)) (a : A) (ha : IsUnit (a : R)) :
    ∃ (q u : ℕ → A) (d : ∀ i : ℕ, q i = u i * q (i + 1) ^ p),
      q 0 = a ∧ (∀ i, IsUnit (q i : R)) ∧ (∀ i, IsUnit (u i)) ∧
      IsTopologicallyNilpotent ((u 0 : R) - 1) ∧ (∀ i, u (i + 1) = 1) ∧
      (∀ i j h, (transition p q u d i j h).Finite) ∧
      (∀ i j h, Function.Injective (transition p q u d i j h)) ∧
      HasLimit p q u d := by
  have := hA.isIntegralPerfectoid (p := p)
  have hr : (p : A) ∈ A⁰ := by
    apply mem_nonZeroDivisors_of_injective A.subtype_injective
    rw [map_natCast]
    exact hpr.mem_nonZeroDivisors
  obtain ⟨v, t, he, ht, hv⟩ := root_parameter hA p a ha
  let q : ℕ → A := fun n ↦ if n = 0 then a else t n
  let u : ℕ → A := fun n ↦ if n = 0 then v.val else 1
  have d (n : ℕ) : q n = u n * q (n + 1) ^ p := by
    cases n with
    | zero => simpa [q, u, ht 0] using he
    | succ n => simp [q, u, ht]
  have hq (n : ℕ) : IsUnit (q n : R) := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      rw [d n, Subring.coe_mul, Subring.coe_pow] at ih
      exact (isUnit_pow_iff hp.out.ne_zero).mp (isUnit_of_mul_isUnit_right ih)
  have hu (n : ℕ) : IsUnit (u n) := by
    cases n with
    | zero => exact v.isUnit
    | succ n => exact isUnit_one
  exact ⟨q, u, d, rfl, hq, hu, hv, fun _ ↦ rfl, finite p q u d hp.out.pos hu,
    injective p q u d hp.out.pos hu, tower p q u d hr⟩

end ScottishForty.Node
end
