module
public import LocalPerfectoid.Questions.Q18.TwoRoots
public import LocalPerfectoid.Questions.Q18.TraceGeneral
public import LocalPerfectoid.Questions.Q18.LateRoots

/-! # Trace witnesses and Frobenius congruences on arbitrary finite stages -/

@[expose] public section
noncomputable section
namespace ScottishEighteen

open ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)

variable (p : ℕ) [hpr : Fact p.Prime]

/-- The auxiliary parameter may first appear arbitrarily late in the tower. -/
def PowerTest : Prop :=
  ∃ n, ∃ v : A n, IsPseudoUniformizer v ∧
    (∃ e ∈ (S n).plus, (p : A n) = v ^ p * e) ∧ RootsAt S σ p n v p

omit [DirectedSystem A (σ · · ·)] in
include hp in
theorem powerTest_of_trace (ht : PlusTraceCriterion p S σ) :
    PowerTest S σ p := by
  obtain ⟨n, v, hv, ⟨e, he, hpe⟩, hr⟩ := ht
  have hv' := (S n).isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
    hv.isTopologicallyNilpotent
  refine ⟨n, v, hv, ⟨v ^ (p + 2) * e, (S n).plus.mul_mem ((S n).plus.pow_mem hv' _) he, ?_⟩, ?_⟩
  · rw [hpe, ← mul_assoc, ← pow_add, show p + (p + 2) = 2 * p + 2 by omega]
  intro i h a ha
  obtain ⟨j, hj, htj⟩ := hr i h a ha
  let t := σ n j (h.trans hj)
  have hR := (S j).isRingOfIntegralElements.isIntegrallyClosedIn
  refine ⟨j, hj, trace_to_root_general p (S j).plus ?_ (hp _ _ _ v hv')
    (hv.isUnit.map t) (hp n j (h.trans hj) e he) ?_ (hp _ _ _ a ha) htj⟩
  · intro x hx
    obtain ⟨r, hr⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hx
    exact (show (r : A j) = x from hr) ▸ r.property
  · rw [← map_natCast t p, hpe, map_mul, map_pow]

theorem perfectoid_of_powerTest (ht : PowerTest S σ p) :
    IsPerfectoidTateRing p (Limit S σ hc hp hπ) := by
  obtain ⟨n, v, hv, hd, hr⟩ := ht
  exact (perfectoid_iff_rootsAt S σ hc hp hπ p n v hv hd).mpr hr

theorem perfectoid_of_plus_trace (ht : PlusTraceCriterion p S σ) :
    IsPerfectoidTateRing p (Limit S σ hc hp hπ) :=
  perfectoid_of_powerTest S σ hc hp hπ p (powerTest_of_trace S σ hp p ht)

end ScottishEighteen
end
