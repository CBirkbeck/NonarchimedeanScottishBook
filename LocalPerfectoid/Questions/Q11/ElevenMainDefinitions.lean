module

public import LocalPerfectoid.Questions.Q11.ElevenSeparated
public import LocalPerfectoid.Questions.Q11.ElevenCompatibility

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

open TauCeti
namespace ScottishEleven
universe u
variable {K L : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {d : ℕ}

/-- Closed diagonal of the ambient affinoid. -/
def SeparatedDisc (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (d : ℕ) : Prop :=
  ∃ (P : Type u) (_ : CommRing P) (_ : Algebra K P) (i j : Disc K d →ₐ[K] P)
    (δ : P →ₐ[K] Disc K d), AffinoidProduct i j ∧
    δ.comp i = AlgHom.id K (Disc K d) ∧ δ.comp j = AlgHom.id K (Disc K d) ∧
    Function.Surjective δ

/-- Verification of scalar extension on a Laurent atlas. Each component has the
universal mapping property, the inclusion squares commute, and the two maps
to each overlap commute with scalar extension. -/
def ScalarExtension (C : ℕ → Chart K d) (L : Type u) [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] : Prop :=
  IsBaseChange K L (Chart.coeffMap (K := K) (d := d) L) ∧
    (∀ i, IsBaseChange K L ((C i).extend L) ∧
      ∀ a, (C i).extend L ((C i).inclusion a) =
        ((C i).baseChange L).inclusion (Chart.coeffMap L a)) ∧
    ∀ i j, IsBaseChange K L (((C i).inter (C j)).extend L) ∧
      ((C i).inter (C j)).baseChange L = ((C i).baseChange L).inter ((C j).baseChange L) ∧
      (C i).Compatible ((C i).inter (C j)) L ∧ (C j).Compatible ((C i).inter (C j)) L

end ScottishEleven
end
