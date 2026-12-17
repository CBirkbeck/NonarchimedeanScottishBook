module
public import LocalPerfectoid.Questions.Q20.ContentCompletion

/-! # Frobenius and finite unramified lattices -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Perfectoid TauCeti.Huber Kummer

variable {S R : Type} [CommRing S] [CommRing R] [Algebra S R] {p : ℕ} [hp : Fact p.Prime]

include S in
theorem lattice_roots [IsIntegralPerfectoid p S] [Module.Finite S R]
    [Algebra.FormallyUnramified S R] (x : R) : ∃ y, (p : R) ∣ x - y ^ p := by
  let I := Ideal.span {(p : R)}
  let f := Ideal.Quotient.mk I
  cases subsingleton_or_nontrivial (R ⧸ I) with
  | inl hv => exact ⟨0, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hv.elim _ _))⟩
  | inr hv =>
    have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
    obtain ⟨D⟩ := data_of_integral p S
    obtain ⟨b, hb⟩ := unramified_roots D.surj (f x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_pow] at hb
    exact ⟨y, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hb.symm)⟩

end ScottishTwenty.Content
end
