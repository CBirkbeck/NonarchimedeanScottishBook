module
public import LocalPerfectoid.Shared.MixedResults
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
public import LocalPerfectoid.Shared.PerfectoidStable
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.RationalOpen
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph

/-!
# Mixed-characteristic geometry for Problems 2, 24 and 28

On each nonempty chart in the eight-member cover, the restriction of
the original pre-adic space is isomorphic to a nonzero perfectoid affinoid
with the completed integral subring and a sheaf of functions. These models
are stably uniform. The global ring is uniform and fails perfectoidness
at every prime.

The same general theorem on rational localisation gives stably uniform
perfectoid source and target for the nonflat localisation in characteristic zero.
-/

@[expose] public section
open LocalPerfectoid.Sparse
open CategoryTheory TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace LocalPerfectoid.ScottishBook

/-- An affinoid model of a restriction as a pre-adic space. The coefficient
field maps continuously into the local model through the given global ring. -/
def HasMixedModel (p : ℕ) [Fact p.Prime] {K A : Type} [NontriviallyNormedField K]
    [CommRing A] [TopologicalSpace A] (σ : K →+* A) (X : PreAdicSpace.{0}) : Prop :=
  ∃ (B : Type) (_r : CommRing B) (_nt : Nontrivial B) (_ch : CharZero B)
    (_u : UniformSpace B) (_a : IsUniformAddGroup B) (_i : IsTopologicalRing B)
    (_t : IsTateRing B) (_c : CompleteSpace B) (_s : T2Space B)
    (ι : A →+* B) (Bplus : Subring B) (hB : IsRingOfIntegralElements Bplus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ Bplus),
    Continuous ι ∧ Continuous (ι.comp σ) ∧ Function.Injective (ι.comp σ) ∧
    IsPerfectoidTateRing p B ∧ IsStablyUniform B ∧ IsSheafyRing B ∧
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf Q Bplus) ∧
    Nonempty (X ≅ presentationLimitPreAdicSpace Q Bplus hB.isPowerBounded_of_mem hQ)

/-- An open cover in the category of pre-adic spaces. Every point must
lie in a rational open with a nonzero sheafy perfectoid affinoid model. -/
def MixedCovered (p : ℕ) [Fact p.Prime] {K A : Type} [NontriviallyNormedField K]
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] (σ : K →+* A) (P : PairOfDefinition A) : Prop :=
  let B := powerBoundedSubring A
  let X := presentationLimitPreAdicSpace P B
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring
  PreAdicSpace.isPreAdic X ∧
  ∃ U : Fin 8 → Opens ↥(spa B),
    (⨆ i, U i) = ⊤ ∧ (∀ i, U i ∈ spaRationalOpens B) ∧
    ∀ i, (U i : Set ↥(spa B)).Nonempty →
      HasMixedModel p σ (X.restrict (Opens.isOpenEmbedding (X := X.toTopCat) (U i)))

set_option maxHeartbeats 1600000 in
/-- On a nonempty chart, the completed localisation cannot be the zero
ring. Its plus ring is the canonical completed integral subring. -/
theorem mixed_model_of_ratLoc {p : ℕ} [Fact p.Prime]
    {K A : Type} [NontriviallyNormedField K] [CharZero K] [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] (σ : K →+* A) (hσ : Continuous σ)
    (P : PairOfDefinition A) (T : Finset A) (s : A) (hs : Ideal.span (T : Set A) = ⊤)
    (h : P.HasDenominatorPower T s (Localization.Away s))
    (hf : IsPerfectoidTateRing p (ratLoc P T s h))
    (x : spa (powerBoundedSubring A)) (hx : x ∈ spaBasicOpen (powerBoundedSubring A) T s) :
    let B := powerBoundedSubring A
    let X := presentationLimitPreAdicSpace P B
      (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
      P.le_powerBoundedSubring
    HasMixedModel p σ (X.restrict (Opens.isOpenEmbedding
      (X := X.toTopCat) (spaBasicOpen B T s))) := by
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
    exact ⟨_, (e.symm ⟨x, mem_spaBasicOpen.mp hx⟩).property⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp
    (fun hz ↦ hne.ne_empty ((spa_eq_empty_iff_subsingleton C hc).mpr hz))
  let ι : A →+* R := P.toCompletionLoc T s S h
  have hi : Continuous ι := P.continuous_toCompletionLoc T s S h
  have hσ' := (ι.comp σ).injective
  have : CharZero R := charZero_of_injective_ringHom hσ'
  have hst := Step.stable p R
  have hsh : IsSheafyRing R := isSheafyRing_of_isStablyUniform
  have ho : IsOpen (Ideal.span (T : Set A) : Set A) := by simp [hs]
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ι, C, hc, Q, hQ, hi,
    hi.comp hσ, hσ', hf, hst, hsh,
    isSheaf_presentationLimitPresheaf_of_isSheafyRing Q hc hQ hsh,
    ⟨restrictSpaBasicOpenIso P B T s S h hb hP ho⟩⟩

/-- The geometric cover, with the field and the chosen embedding fixed. -/
def MixedGeometricOver (p : ℕ) [Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharZero R)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R)
    (σ : K →+* R), Isometry σ ∧ IsUniform R ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    (spa (powerBoundedSubring R)).Nonempty ∧ ∀ P : PairOfDefinition R, MixedCovered p σ P

theorem problem2_mixed_geometric_over (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    (hp : ‖(p : K)‖ < 1) : MixedGeometricOver p K := by
  obtain ⟨A,r,d,ch,u,cm,t,σ,hσ,hu,hn,hne,c,hf,hcov⟩ := problem2_mixed_over p K hp
  refine ⟨A,r,d,ch,u,cm,t,σ,hσ,hu,hn,hne,fun P ↦ ?_⟩
  refine ⟨isPreAdic_presentationLimitPreAdicSpace P (powerBoundedSubring A)
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring,
    fun j ↦ spaBasicOpen (powerBoundedSubring A) (c j).nums (c j).den, ?_, ?_, ?_⟩
  · apply eq_top_iff.mpr
    intro x _
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_of_mem_of_subset x.property hcov.le)
    exact Opens.mem_iSup.mpr ⟨j,mem_spaBasicOpen.mpr hj⟩
  · intro j
    apply spaBasicOpen_mem_spaRationalOpens
    simp [(c j).span]
  · rintro j ⟨x,hx⟩
    exact mixed_model_of_ratLoc σ hσ.continuous P (c j).nums (c j).den (c j).span
      ((c j).hden P) (hf P j) x hx

theorem problem2_mixed_geometric (p : ℕ) [Fact p.Prime] : MixedGeometricOver p ℂ_[p] :=
  problem2_mixed_geometric_over p ℂ_[p] (norm_p_Complex_lt_one p)

theorem problem2_geometric_C2 : MixedGeometricOver 2 ℂ_[2] := problem2_mixed_geometric 2

/-- Mixed-characteristic Problems 28 and 24 with a specified coefficient field. -/
def StableVanishingOver (p : ℕ) (K : Type) [NontriviallyNormedField K] : Prop :=
  ∃ (B : Type) (_r : NormedCommRing B) (_d : IsDomain B) (_ch : CharZero B)
    (_u : IsUltrametricDist B) (_c : CompleteSpace B) (_t : IsTateRing B),
    IsPerfectoidTateRing p B ∧ IsStablyUniform B ∧ IsSheafyRing B ∧
    ∃ (σ : K →+* B) (z : B) (T : Finset B) (s : B),
      Isometry σ ∧ z ≠ 0 ∧ Isometry (fun a : B ↦ z * a) ∧
      IsClosed (Ideal.span ({z} : Set B) : Set B) ∧
      Ideal.span (T : Set B) = ⊤ ∧ IsUnit s ∧
      (rationalSubset (powerBoundedSubring B) T s).Nonempty ∧
      ∀ P : PairOfDefinition B,
        ∃ h : P.HasDenominatorPower T s (Localization.Away s),
          Nontrivial (ratLoc P T s h) ∧ CharZero (ratLoc P T s h) ∧
          IsPerfectoidTateRing p (ratLoc P T s h) ∧
          IsStablyUniform (ratLoc P T s h) ∧ IsSheafyRing (ratLoc P T s h) ∧
          algebraMap B (ratLoc P T s h) z = 0 ∧
          ¬ Module.Flat B (ratLoc P T s h)

theorem problem28_stable_over (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    (hp : ‖(p : K)‖ < 1) : StableVanishingOver p K := by
  obtain ⟨B,r,d,ch,u,cm,t,hpB,σ,z,T,s,hσ,hz,hi,hc,ht,hs,hn,hl⟩ := problem28_over p K hp
  have hst := Step.stable p B
  refine ⟨B,r,d,ch,u,cm,t,hpB,hst,isSheafyRing_of_isStablyUniform,
    σ,z,T,s,hσ,hz,hi,hc,ht,hs,hn,fun P ↦ ?_⟩
  obtain ⟨h,hne,hv,hflat⟩ := hl P
  let c : RationalChart B := ⟨s,T,ht⟩
  have hpR : IsPerfectoidTateRing p (ratLoc P T s h) := Step.rational p c P
  have hstR := Step.stable p (ratLoc P T s h)
  have hchR : CharZero (ratLoc P T s h) :=
    charZero_of_injective_ringHom ((algebraMap B (ratLoc P T s h)).comp σ).injective
  exact ⟨h,hne,hchR,hpR,hstR,isSheafyRing_of_isStablyUniform,hv,hflat⟩

/-- Nonflat completed rational localisation over the p-adic complex numbers,
with stably uniform perfectoid rings on both sides. -/
theorem problem28_stable_Cp (p : ℕ) [Fact p.Prime] : StableVanishingOver p ℂ_[p] :=
  problem28_stable_over p ℂ_[p] (norm_p_Complex_lt_one p)

theorem problem28_stable_C2 : StableVanishingOver 2 ℂ_[2] := problem28_stable_Cp 2

end LocalPerfectoid.ScottishBook
