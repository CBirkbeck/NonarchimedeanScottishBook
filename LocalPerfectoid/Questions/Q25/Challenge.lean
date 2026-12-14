module

public import LocalPerfectoid.Questions.Q25.PointField

@[expose] public section
noncomputable section

namespace ScottishBook.Question25
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.MvPowerSeries ScottishTwentyFive.Disc
open scoped NormedField Valued
universe u v

local instance {I K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] :
    IsTateRing (Tate I K) := IsTateRing.of_normedAlgebra K (Tate I K)

/-- Finite flat self-maps of a closed polydisc. Test the completed Gauss
field by differentiating the d-th iterate on the special fibre. -/
def Statement : Prop :=
  ∀ {I : Type u} {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Fintype I] (F : ↥(Tate I K) →ₐ[K] ↥(Tate I K))
    (hfin : F.Finite) (hflat : F.toRingHom.Flat) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K],
    IsPerfectoidField p (pointField F hfin hflat) ↔
      ∀ a i : I, MvPolynomial.pderiv i
        (((specialFibre F hfin hflat).toRingHom ^ Fintype.card I) (MvPolynomial.X a)) = 0

end ScottishBook.Question25
end
