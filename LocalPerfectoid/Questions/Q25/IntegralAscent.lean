module

public import LocalPerfectoid.Questions.Q25.DeepRoots

/-! # Ascent of the special-fibre condition under integral homomorphisms

For a reduced Nagata target the finite simultaneous normalization bounds
the number of powers needed to return from the generic fields to the
ring. Neither endomorphism has to be injective.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual
open Polynomial Function TauCeti TauCeti.Huber TauCeti.Perfectoid

section Algebra

variable {D E : Type} [CommRing D] [CommRing E] (σ : D →+* D) (τ : E →+* E)
    (q : D →+* E) (hc : ∀ a, q (σ a) = τ (q a)) (p : ℕ) [hp : Fact p.Prime]

include hc in
/-- An integral element gains arbitrarily deep roots in all generic
fields after a common iterate, without any separability assumption. -/
theorem integral_roots (H : Surjective (fun x : Tower σ ↦ x ^ p))
    (x : E) (hx : q.IsIntegralElem x) (m : ℕ) :
    ∃ n : ℕ, ∀ (L : Type) [Field L] [CharP L p] (a : E →+* L),
      ∃ y : L, a ((τ ^ n) x) = y ^ (p ^ m) := by
  obtain ⟨P, hP, hz⟩ := hx
  obtain ⟨n, hn⟩ := deep_coefficients p σ H P (P.natDegree + m)
  have hcomm (u : D) : q ((σ ^ n) u) = (τ ^ n) (q u) := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' τ]
      exact (hc _).trans (congrArg τ ih)
  refine ⟨n, ?_⟩
  intro L _ _ a
  let g := a.comp (τ ^ n)
  apply deep_root p (P.map (g.comp q)) (hP.map _) (g x) _ m
  · intro i
    obtain ⟨y, hy⟩ := hn i
    refine ⟨a (q y), ?_⟩
    rw [hP.natDegree_map, coeff_map, RingHom.comp_apply]
    change a ((τ ^ n) (q _)) = _
    rw [← hcomm, hy, map_pow, map_pow]
  · rw [eval_map, ← hom_eval₂, hz, map_zero]

variable [IsReduced E] [Nontrivial E] [Ring.IsNagata E] [CharP E p]

local instance prime (i : minimalPrimes E) : i.val.IsPrime := i.property.1.1

local instance fieldChar (i : minimalPrimes E) : CharP (Generic.L i) p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap E (Generic.L i)), CharP.cast_eq_zero E p, map_zero])

include hc in
theorem integral_ascent (hq : q.IsIntegral)
    (H : Surjective (fun x : Tower σ ↦ x ^ p)) :
    Surjective (fun x : Tower τ ↦ x ^ p) := by
  have : Nontrivial (Generic.Total E) := (Generic.faithful (D := E)).nontrivial
  have : CharP (Generic.Total E) p :=
    (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (algebraMap E (Generic.Total E)), CharP.cast_eq_zero E p, map_zero])
  have := Generic.finite_normalization (D := E)
  obtain ⟨e, he⟩ := Components.uniform_height (D := E) (S := Generic.Total E) p
  rw [surjective_power_iff]
  intro x
  obtain ⟨n, hn⟩ := integral_roots σ τ q hc p H x (hq x) (e + 1)
  choose z hz using fun i : minimalPrimes E ↦ hn (Generic.L i) (algebraMap E (Generic.L i))
  have hpow : algebraMap E (Generic.Total E) ((τ ^ n) x) = z ^ (p ^ (e + 1)) :=
    funext hz
  obtain ⟨y, hy⟩ := he z (e + 1) ⟨_, hpow⟩
  refine ⟨n, y, Generic.faithful ?_⟩
  rw [hpow, map_pow, hy, ← pow_mul, pow_succ]

end Algebra

end ScottishTwentyFive.Eventual
end
