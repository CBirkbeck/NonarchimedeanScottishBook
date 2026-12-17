module

public import LocalPerfectoid.Questions.Q27.PairAffine
public import LocalPerfectoid.Questions.Q27.BranchFlat
public import TauCeti.RingTheory.Affinoid.Subdomain.Flat
public import TauCeti.RingTheory.Affinoid.FunctionAlgebra
public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basic
import TauCeti.RingTheory.Affinoid.Continuity
import TauCeti.Analysis.Normed.Group.Quotient

/-! # Every affinoid subdomain of the double is reduced -/

public section
namespace ScottishTwentySeven.Pair
open TauCeti TauCeti.Huber

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (d : K) [hd : Fact (0 < ‖d‖ ∧ ‖d‖ < 1)]

theorem subdomain_reduced {B : Type} [CommRing B] [Algebra K B]
    {φ : A d →ₐ[K] B} {U : Set (MaximalSpectrum (A d))}
    (h : IsAffinoidSubdomainMap φ U) : IsReduced B := by
  have := principal K
  have := h.isAffinoidAlgebra.isNoetherianRing
  have := h.isAffinoidAlgebra.isJacobsonRing
  refine reduced_for_branch (diag d).toRingHom (diag_regular d) φ.toRingHom
    (h.flat (affinoid d)) ?_ (diag d (sep d)) (diag_regular d _ (sep_ne_zero d))
    (fun q _ hn ↦ two_branches d φ.toRingHom q hn)
  intro q hq
  have e := h.map_maximalSpectrumComap_asIdeal (affinoid d) ⟨q,hq⟩
  rw [IsAffinoidAlgebra.maximalSpectrumComap_asIdeal] at e
  exact e

theorem uniform_fraction_of_subdomain_reduced
    {R : Type} [NormedCommRing R] [NormedAlgebra K R] [IsUltrametricDist R] [CompleteSpace R]
    (hR : IsAffinoidAlgebra K R)
    (hr : ∀ {B : Type} [CommRing B] [Algebra K B]
      {φ : R →ₐ[K] B} {U : Set (MaximalSpectrum R)}, IsAffinoidSubdomainMap φ U → IsReduced B)
    {m : ℕ} {s : R} {f : Fin m → R}
    (h : Ideal.span (insert s (Set.range f)) = ⊤) : IsUniform (RationalFraction s f) := by
  have he := RationalFraction.isAffinoidSubdomainMap (K := K) (A := R) (g := s) (f := f) hR h
  have : IsReduced (RationalFraction s f) :=
    hr (B := RationalFraction s f) (φ := IsScalarTower.toAlgHom K R (RationalFraction s f))
      (U := rationalDomain K s f) he
  have := (hR.isRestricted_subring (τ := Fin m)).isClosed_ideal (rationalIdeal s f)
  have : IsUltrametricDist (RationalFraction s f) :=
    Submodule.Quotient.instIsUltrametricDist (rationalIdeal s f)
  exact IsAffinoidAlgebra.isUniform (K := K) (A := RationalFraction s f)
    (RationalFraction.isAffinoidAlgebra hR s f)

end ScottishTwentySeven.Pair
