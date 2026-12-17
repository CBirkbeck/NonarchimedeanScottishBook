module

public import LocalPerfectoid.Questions.Q40.Components
public import LocalPerfectoid.Questions.Q40.Monomial

/-! # Perfectoidness from bounded Laurent terms on separate components -/

@[expose] public section
noncomputable section
namespace ScottishForty.Monomial
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {R B : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]

/-- The idempotents need not lie in the base or belong to a fixed partition.
Only the product on the indicated component needs to be power-bounded. -/
theorem perfectoid_of_supported (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p R]
    (ρ : R →+* B) (hρ : Continuous ρ)
    (hd : Dense {x : powerBoundedSubring B |
      ∃ (n : ℕ) (a : Fin n → R) (e : Fin n → B) (u : Fin n → Bˣ),
        (∀ i, IsIdempotentElem (e i)) ∧
        (∀ i, IsPowerBounded (e i * (ρ (a i) * (u i : B) ^ p))) ∧
        x.val = ∑ i, e i * (ρ (a i) * (u i : B) ^ p)}) :
    IsPerfectoidTateRing p B := by
  apply perfectoid p ρ hρ
  apply hd.mono
  rintro x ⟨n, a, e, u, he, hb, hx⟩
  choose b c v w hv hw h using fun i ↦
    supported p hp.out.ne_zero ρ hρ (a i) (e i) (he i) (u i) (hb i)
  refine ⟨n + n, Fin.append b c, Fin.append v w, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa only [Fin.append_left] using hv j
    · simpa only [Fin.append_right] using hw j
  · rw [hx, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ h i

end ScottishForty.Monomial
end
