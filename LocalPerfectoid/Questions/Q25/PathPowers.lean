module

public import LocalPerfectoid.Questions.Q25.TwentyFiveSpa

/-! # A pointwise fraction condition on an adic path -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

/-- At each compatible adic path, approximate each bounded element at the
initial level by a high power of a fraction from a single later level.
The strict inequality forces the denominator to survive at the point. -/
def PathPowers {A : Type} [NormedCommRing A] [IsUltrametricDist A] (f : A →+* A) (p : ℕ) : Prop :=
  ∀ (x : Isometric.compatible f) (a : powerBoundedSubring A) (m : ℕ),
    ∃ (n : ℕ) (u v : A), (x.val n).val.valuation ((f ^ n) a.val * v ^ (p ^ m) - u ^ (p ^ m)) <
      (x.val n).val.valuation (v ^ (p ^ m))

end ScottishTwentyFive.Eventual.Local
end
