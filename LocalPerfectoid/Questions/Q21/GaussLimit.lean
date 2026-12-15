module
public import LocalPerfectoid.Questions.Q21.Tilde
public import LocalPerfectoid.Questions.Q21.TwentyOneEmbedding

/-! # The inverse limit of the ramified tower -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss

open ScottishTwentyOne.Tilde TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

/-- The canonical comparison identifies the adic spectrum with the
topological inverse limit. Every rational subset is pulled back from
a finite stage. -/
theorem limit_comparison :
    (∃ e : Space (A p c) ≃ₜ Compatible (incl p c) (incl_continuous p c),
      ∀ x i, (e x).val i = pull (inclA p c i) (inclA_continuous p c i) x) ∧
      Descends (inclA p c) (inclA_embedding p c) :=
  comparison (incl p c) (incl_continuous p c) (inclA p c) (inclA_embedding p c)
    (incl_compat p c) (inclA_integral p c) (dense_inclA p c)

end ScottishTwentyOne.Gauss
end
