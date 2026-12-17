module

public import LocalPerfectoid.Questions.Q25.StableFibre
public import LocalPerfectoid.Questions.Q25.PointField

/-!
# Problem 25: perfectoid limits along a finite self-map

`AffinoidStatement` settles the problem for finite endomorphisms of strict affinoid algebras
over a perfectoid field. The limit is perfectoid exactly when every element of the canonical
reduction becomes a `p`-th power after some iterate of the reduced map, and one explicit iterate
decides this. Flatness is not needed.

`Statement` concerns the Gauss point of a closed polydisc of dimension `d` with a finite flat
self-map. The completed residue field at the Gauss point of the limit is perfectoid if and only
if the Jacobian matrix of the `d`-th iterate vanishes on the special fibre.

Neither statement covers general rigid spaces.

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

/-! ## Strict affinoids

For a finite endomorphism `f` of a strict affinoid algebra `A` let `D` be the canonical
reduction `A°/A°°` and `u` the induced endomorphism. The limit is perfectoid exactly when every
element of `D` becomes a `p`-th power after some iterate of `u`.

This can be decided by one iterate. Replace `D` by its quotient by the elements which some iterate
of `u` makes nilpotent. It suffices that the `N`-th iterate takes values in `p`-th powers in the
residue field of every minimal prime, where `N` is the number of minimal primes times the largest
`p`-rank of these fields.
-/

/-- The inverse limit of the spectrum along `f`, as a space of compatible sequences. -/
def InverseLimit {A : Type} [NormedCommRing A] [IsUltrametricDist A] (f : A →+* A) :
    Set (ℕ → ValuationSpectrum.spa (powerBoundedSubring A)) :=
  {w | ∀ i j, i ≤ j → ValuationSpectrum.comap (f ^ (j - i)) (w j).val = (w i).val}

/-- A perfectoid affinoid tilde-limit of the tower with all transition maps equal to `f`: the
images of `A` at all levels have dense union and the spectrum is the inverse limit. -/
def AffinoidLimit {A : Type} [NormedCommRing A] [IsUltrametricDist A] (f : A →+* A) (p : ℕ)
    [Fact p.Prime] : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (S : Pair B) (ι : ℕ → A →+* B),
      IsPerfectoidTateRing p B ∧ IsSheafyForEveryPresentation S.plus ∧
      (∀ i, Continuous (ι i)) ∧
      (∀ i a, a ∈ powerBoundedSubring A → ι i a ∈ S.plus) ∧
      (∀ i x, ι (i + 1) (f x) = ι i x) ∧ Dense (⋃ i, Set.range (ι i)) ∧
      ∃ e : ValuationSpectrum.spa S.plus ≃ₜ InverseLimit f,
        ∀ x i, ((e x).val i).val = ValuationSpectrum.comap (ι i) x.val

/-- The `N`-th iterate takes values in `p`-th powers at every minimal prime. -/
def GenericPowers (p : ℕ) [Fact p.Prime] {D : Type} [CommRing D] [CharP D p] [Ring.IsNagata D]
    (u : D →+* D) : Prop :=
  ∀ (q : minimalPrimes D) (a : D), ∃ b : FractionRing (D ⧸ q.val),
    algebraMap D (FractionRing (D ⧸ q.val)) ((u ^ ScottishTwentyFive.Generic.steps p D) a) = b ^ p

open ScottishTwentyFive in
/-- The limit is perfectoid exactly when every element of the reduction becomes a `p`-th power,
and this is decided by the bounded test. There `Eventual.equations u n` is the ideal of elements
which the `n`-th iterate makes nilpotent, `n` is any stage at which these ideals are stable and
`Eventual.next u n` is the endomorphism of the quotient. -/
def AffinoidStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A), f.Finite →
    ∀ [IsPerfectoidField p K],
      letI := hA.isNagata_canonicalReduction
      letI := Affinoid.reduction_nontrivial hA
      letI : CharP 𝓀[K] p := residue_char p
      let u := f.reductionMap hA hA
      (AffinoidLimit f.toRingHom p ↔ ∀ a, ∃ (n : ℕ) (b : _), (u ^ n) a = b ^ p) ∧
      (AffinoidLimit f.toRingHom p ↔
        ∀ n, Eventual.equations u n = Eventual.equations u (n + 1) →
          letI := Eventual.char u p n
          GenericPowers p (Eventual.next u n).toRingHom)

end ScottishBook.Question25
end
