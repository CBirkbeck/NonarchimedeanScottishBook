module

public import TauCeti.RingTheory.RegularLocalRing.OfQuotient
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import TauCeti.RingTheory.Spectrum.Prime.Noetherian
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.RingTheory.RegularLocalRing.Locus
public import LocalPerfectoid.Questions.Q37.ThirtySevenExcellentSpread

/-!
# From regularity on dense opens of irreducible closed sets to an open regular locus

Nagata's criterion applies because regularity passes to localizations. Along
the closure of a regular prime, a finite generating set of the expected size
spreads out to a principal open. The dimension bound then lifts regularity
from the prime quotient to the original ring.
-/

public section
namespace ScottishThirtySeven
open TauCeti.Excellence

variable {R : Type} [CommRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
private theorem regular_stable : StableUnderGeneralization (regularLocus R) := by
  intro p q hqp hp
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := mem_regularLocus.mp hp
  have hle : q.asIdeal ≤ p.asIdeal := (PrimeSpectrum.le_iff_specializes q p).mpr hqp
  let S := Localization.AtPrime p.asIdeal
  obtain ⟨Q, rfl⟩ : q ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [PrimeSpectrum.localization_comap_range S p.asIdeal.primeCompl]
    exact Set.disjoint_left.mpr (fun _ hx hy => hx (hle hy))
  rw [← Set.mem_preimage, Submonoid.preimage_comap_regularLocus p.asIdeal.primeCompl,
    regularLocus_eq_univ]
  exact Set.mem_univ Q

private theorem lift_quotient (p : Ideal R) [p.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] (P : PrimeSpectrum (R ⧸ p))
    (hP : P ∈ regularLocus (R ⧸ p))
    (hle : (p.map (algebraMap R (Localization.AtPrime
      (P.asIdeal.comap (Ideal.Quotient.mk p))))).spanFinrank ≤
        (IsLocalRing.maximalIdeal (Localization.AtPrime p)).spanFinrank) :
    PrimeSpectrum.comap (Ideal.Quotient.mk p) P ∈ regularLocus R := by
  let q := P.asIdeal.comap (Ideal.Quotient.mk p)
  let S := Localization.AtPrime q
  let J := p.map (algebraMap R S)
  have hloc : IsLocalization P.asIdeal.primeCompl (S ⧸ J) := by
    rw [← P.asIdeal.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ p) q.primeCompl)
      (S ⧸ p.map (algebraMap R S)))
  have : IsRegularLocalRing (Localization.AtPrime P.asIdeal) := mem_regularLocus.mp hP
  have : IsRegularLocalRing (S ⧸ J) :=
    IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv P.asIdeal.primeCompl
      (Localization.AtPrime P.asIdeal) (S ⧸ J)).toRingEquiv
  have hpq : p ≤ q := by
    intro x hx
    change Ideal.Quotient.mk p x ∈ P.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.zero_mem _
  have hheight : J.height = p.height :=
    IsLocalization.height_map_of_disjoint q.primeCompl p
      (Set.disjoint_left.mpr fun _ hx hy => hx (hpq hy))
  refine mem_regularLocus.mpr (J.isRegularLocalRing_of_quotient_of_spanFinrank_le hle ?_)
  rw [add_comm, IsRegularLocalRing.spanFinrank_maximalIdeal,
    IsLocalization.AtPrime.ringKrullDim_eq_height p, ← hheight]
  exact J.height_add_ringKrullDim_quotient_le

/-- A noetherian ring has open regular locus when every prime quotient
has a nonempty basic open contained in its regular locus. -/
theorem open_of_quot (R : Type) [CommRing R] [IsNoetherianRing R]
    (h : ∀ (p : Ideal R) [p.IsPrime], ∃ x : R ⧸ p, x ≠ 0 ∧
      ∀ q : PrimeSpectrum (R ⧸ p), x ∉ q.asIdeal → q ∈ regularLocus (R ⧸ p)) :
    IsOpen (regularLocus R) := by
  apply PrimeSpectrum.isOpen_of_stableUnderGeneralization_of_exists_notMem regular_stable
  intro p hp
  have : IsRegularLocalRing (Localization.AtPrime p.asIdeal) := mem_regularLocus.mp hp
  obtain ⟨x, hx, hreg⟩ := h p.asIdeal
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, ha, hspan⟩ := spread_p p.asIdeal
  refine ⟨a * b, fun hab => (p.isPrime.mem_or_mem hab).elim ha
    (fun hb => hx (Ideal.Quotient.eq_zero_iff_mem.mpr hb)), ?_⟩
  intro q hpq hab
  have hq : q.asIdeal = (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).comap
      (Ideal.Quotient.mk p.asIdeal) := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, sup_eq_left.mpr hpq]
  let P : PrimeSpectrum (R ⧸ p.asIdeal) :=
    ⟨q.asIdeal.map (Ideal.Quotient.mk p.asIdeal), Ideal.map_isPrime_of_surjective
      Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩
  have he : q = PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal) P := PrimeSpectrum.ext hq
  rw [he] at hab ⊢
  apply lift_quotient
  · apply hreg
    exact fun hb => hab (Ideal.mul_mem_left _ _ hb)
  · apply hspan (PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal) P).asIdeal
    exact fun ha' => hab (Ideal.mul_mem_right _ _ ha')

end ScottishThirtySeven
