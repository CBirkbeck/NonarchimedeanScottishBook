module

public import LocalPerfectoid.Questions.Q25.PointField

/-!
# Problem 25: the Gauss point of a limit along an endomorphism

The target concerns a finite flat self-map of a closed polydisc over a
perfectoid field. The completed residue field at the Gauss point of the limit is
perfectoid if and only if the Jacobian matrix of the `d`-th iterate vanishes on
the special fibre, where `d` is the dimension. This is a partial result: it does
not decide whether the limit is a perfectoid space.

## The problem as posed

Problem 25 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Kiran
Kedlaya, 22 September 2016 (wording lightly edited):

Let `X` be a rigid analytic space over a perfectoid field `K`, and let `f : X → X`
be a finite flat morphism. Under what conditions is the inverse limit along `f`,
as a tilde-limit, a perfectoid space?

## What was known before

The limit is perfectoid for the `p`-th power map on a toric variety and for
multiplication by `p` on an abelian variety; for the latter see Blakestad et al.
Kedlaya notes that even the one-dimensional case would be of interest.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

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
