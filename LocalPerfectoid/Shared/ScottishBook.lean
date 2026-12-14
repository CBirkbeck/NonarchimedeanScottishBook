import LocalPerfectoid.Shared.Solution
import LocalPerfectoid.Shared.Descent
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.RationalOpen
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Perfect
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph
import TauCeti.RingTheory.Perfectoid.PerfectRing

/-!
# Scottish Book, Problem 2, uniform case

Starting only with the rational-cover statement, exhibit the *restrictions*
of the pre-adic spectrum as sheafy affinoid perfectoid spaces. We use
isomorphisms of pre-adic spaces including their structure presheaves and
stalk valuations. Sheafiness of the original presentation is not assumed.
-/


open CategoryTheory TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace LocalPerfectoid.ScottishBook

/-- We require an actual isomorphism of pre-adic spaces and an actual
sheaf on the model. We also require a nonzero perfect chart in characteristic p. -/
def HasPerfectoidModel (p : ℕ) (X : PreAdicSpace.{0}) : Prop :=
  ∃ (B : Type) (_r : CommRing B) (_nt : Nontrivial B) (_ch : CharP B p)
    (_u : UniformSpace B) (_a : IsUniformAddGroup B) (_i : IsTopologicalRing B)
    (_t : IsTateRing B) (_c : CompleteSpace B) (_s : T2Space B)
    (Bplus : Subring B) (hB : IsRingOfIntegralElements Bplus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ Bplus),
    IsPerfectoidTateRing p B ∧ PerfectRing B p ∧ IsUniform B ∧ IsSheafyRing B ∧
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf Q Bplus) ∧
    Nonempty (X ≅ presentationLimitPreAdicSpace Q Bplus hB.isPowerBounded_of_mem hQ)

/-- An open cover in the category of pre-adic spaces. Every point must
lie in a rational open with a nonzero sheafy perfectoid affinoid model. -/
def Covered (p : ℕ) {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] (P : PairOfDefinition A) : Prop :=
  let B := powerBoundedSubring A
  let X := presentationLimitPreAdicSpace P B
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring
  PreAdicSpace.isPreAdic X ∧
  ∃ U : Fin 8 → Opens ↥(spa B),
    (⨆ i, U i) = ⊤ ∧ (∀ i, U i ∈ spaRationalOpens B) ∧
    ∀ i, (U i : Set ↥(spa B)).Nonempty →
      HasPerfectoidModel p (X.restrict (Opens.isOpenEmbedding (X := X.toTopCat) (U i)))

set_option maxHeartbeats 1600000 in
/-- On a nonempty chart, the completed localisation cannot be the zero
ring. Its plus ring is the canonical completed integral subring. -/
theorem model_of_ratLoc {p : ℕ} (hp : p.Prime)
    {A : Type} [CommRing A] [CharP A p] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] (P : PairOfDefinition A)
    (T : Finset A) (s : A) (hs : Ideal.span (T : Set A) = ⊤)
    (h : P.HasDenominatorPower T s (Localization.Away s))
    (hf : IsPerfectoidTateRing p (ratLoc P T s h))
    (x : spa (powerBoundedSubring A)) (hx : x ∈ spaBasicOpen (powerBoundedSubring A) T s) :
    let B := powerBoundedSubring A
    let X := presentationLimitPreAdicSpace P B
      (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
      P.le_powerBoundedSubring
    HasPerfectoidModel p (X.restrict (Opens.isOpenEmbedding
      (X := X.toTopCat) (spaBasicOpen B T s))) := by
  have : Fact p.Prime := ⟨hp⟩
  let B := powerBoundedSubring A
  have hb : ∀ ⦃a⦄, a ∈ B → IsPowerBounded a :=
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
  have hP : P.ringOfDefinition ≤ B := P.le_powerBoundedSubring
  let S := Localization.Away s
  let R := ratLoc P T s h
  let C : Subring R := P.completedPlusSubring B T s S h
  have hc : IsRingOfIntegralElements C :=
    P.isRingOfIntegralElements_completedPlusSubring B (fun j _ ↦ hP j.property) hb T s S h
  let Q : PairOfDefinition R := P.completionLocalization T s S h
  have hQ : Q.ringOfDefinition ≤ C :=
    P.completionLocalization_ringOfDefinition_le_completedPlusSubring B hP T s S h
  have hne : (spa C).Nonempty := by
    let e := spaCompletedLocalizationHomeomorph P B hP T s S h
    exact ⟨_, (e.symm ⟨x, hx⟩).property⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp
    (fun hz ↦ hne.ne_empty ((spa_eq_empty_iff_subsingleton C hc).mpr hz))
  have hp0 : (p : R) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (algebraMap A (ratLoc P T s h)) (CharP.cast_eq_zero A p)
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
  have hpr : PerfectRing R p := isPerfectoidTateRing_iff_perfectRing.mp hf
  have hsh := isSheafyRing_of_perfectRing hp0
  have ho : IsOpen (Ideal.span (T : Set A) : Set A) := by simp [hs]
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, C, hc, Q, hQ, hf, hpr,
    IsPerfectoidTateRing.isUniform p, hsh,
    isSheaf_presentationLimitPresheaf_of_isSheafyRing Q hc hQ hsh,
    ⟨restrictSpaBasicOpenIso P B T s S h hb hP ho⟩⟩

/-- The stronger open-cover formulation follows from the statement in
Problem.lean. In particular no hypotheses on restrictions are added. -/
def UniformCounterexample (p : ℕ) : Prop :=
    ∃ (A : Type) (_r : CommRing A) (_d : IsDomain A) (_ch : CharP A p)
      (_us : UniformSpace A) (_a : IsUniformAddGroup A) (_i : IsTopologicalRing A)
      (_t : IsTateRing A) (_c : CompleteSpace A) (_s : T2Space A),
      IsRingOfIntegralElements (powerBoundedSubring A) ∧
      IsUniform A ∧ (spa (powerBoundedSubring A)).Nonempty ∧
      (∃ z : A, ¬ ∃ y : A, y ^ p = z) ∧
      (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q A) ∧
      (¬ IsStablyUniform A) ∧
      ∃ P : PairOfDefinition A, Covered p P ∧
        ¬ Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (powerBoundedSubring A)))
          (presentationLimitPresheaf P (powerBoundedSubring A))

/-- The uniform variant of Problem 2 has a negative answer for each prime. -/
theorem uniform_counterexample (p : ℕ) (hp : p.Prime) : UniformCounterexample p := by
  obtain ⟨A, r, dom, ch, us, a, i, t, c, s, hu, hz, hn, hne, T, d, hs, hf, hcov⟩ :=
    solution p hp
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨hns, hnst⟩ := not_sheaf_and_not_stably_uniform p hp P hz T d hs hf hcov
  refine ⟨A, r, dom, ch, us, a, i, t, c, s, isRingOfIntegralElements_powerBoundedSubring A,
    hu, hne, hz, hn, hnst, P, ?_, hns⟩
  refine ⟨isPreAdic_presentationLimitPreAdicSpace P (powerBoundedSubring A)
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring,
    fun j ↦ spaBasicOpen (powerBoundedSubring A) (T j) (d j), ?_, ?_, ?_⟩
  · apply eq_top_iff.mpr
    intro x _
    have hx := Set.mem_of_mem_of_subset x.property hcov.le
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Opens.mem_iSup.mpr ⟨j, mem_spaBasicOpen.mpr hj⟩
  · intro j
    apply spaBasicOpen_mem_spaRationalOpens
    simp [hs j]
  · rintro j ⟨x, hx⟩
    obtain ⟨h, hperf⟩ := hf P j
    exact model_of_ratLoc hp P (T j) (d j) (hs j) h hperf x hx

/-- A closed instance with no parameters. -/
theorem uniform_counterexample_two : UniformCounterexample 2 :=
  uniform_counterexample 2 Nat.prime_two

end LocalPerfectoid.ScottishBook
