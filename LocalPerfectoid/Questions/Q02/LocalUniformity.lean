module

public import LocalPerfectoid.Shared.AdicFibreUniform
public import LocalPerfectoid.Shared.PerfectoidStable

/-!
# Sheafiness and stable uniformity under a perfectoid rational cover

Let `(A, A⁺)` be a complete Hausdorff Tate Huber pair. If its completed rational
localisations on a finite rational cover are perfectoid, its original structure
presheaf is a sheaf if and only if `A` is stably uniform. No characteristic,
uniformity or reducedness assumption is imposed on `A`.

For the forward implication, intersect an arbitrary rational open with the
cover. Each intersection has a uniform section ring. The topological sheaf
condition gives the induced topology from the product of these section rings,
so boundedness of power-bounded elements descends. This proves uniformity of
every rational section ring. The reverse implication is the existing stable
uniformity criterion for sheafiness.

The intermediate descent result allows any rational cover by stably uniform
coordinate rings. The final theorem specializes it to a finite perfectoid
cover. It identifies two extra hypotheses in Question 2; it does not assert
that a sheafy mixed-characteristic presentation is perfectoid.

The mathematical reduction appears in Kedlaya--Liu, *Relative p-adic Hodge
theory: Foundations*, Remark 2.8.11. The proof here uses the actual topological
sheaf condition through `LocalPerfectoid.Fibres.uniform_glue`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid
open TauCeti.ValuationSpectrum

namespace LocalPerfectoid.ScottishBook

section RationalSections

variable {A : Type} [CommRing A] [UniformSpace A]
  [IsTopologicalRing A] [IsTateRing A]

/-- Every rational subopen of a stably uniform rational chart has uniform
sections, with the topology of the original presentation. -/
theorem uniform_sections_below_stably_uniform
    (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (T : Finset A) (s : A) (hT : IsOpen (Ideal.span (T : Set A) : Set A))
    (hden : P.HasDenominatorPower T s (Localization.Away s))
    (hstable : IsStablyUniform (ratLoc P T s hden))
    (V : Opens ↥(spa Aplus)) (hV : V ∈ spaRationalOpens Aplus)
    (hle : V ≤ spaBasicOpen Aplus T s) :
    IsUniform (presentationLimit (P := P) Aplus V) := by
  let S := Localization.Away s
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T s S hden
  have hs : IsStablyUniform (UniformSpace.Completion S) := hstable
  have hloc := (isStablyUniform_iff_forall_isUniform_presentationLimit
    (P.completionLocalization T s S hden)
    (P.isPowerBounded_of_mem_completedPlusSubring Aplus hAplus T s S hden)).mp hs
  let e := presentationLimitLocIso P Aplus T s S hden hAplus hT V hV hle
  exact (Iso.isUniform_iff (TopCommRingCat.isCompleteSeparated.ι.mapIso e)).mpr
    (hloc _ (locOpensComap_mem_spaRationalOpens P Aplus T s S hden hV))

end RationalSections

section Descent

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

/-- A sheafy complete Tate presentation covered by stably uniform rational
coordinate rings is stably uniform. The cover may have any index type. -/
theorem stably_uniform_of_sheafy_rational_cover
    (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (hs : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus))
    {ι : Type} (T : ι → Finset A) (d : ι → A)
    (hT : ∀ i, IsOpen (Ideal.span (T i : Set A) : Set A))
    (hloc : ∀ i, ∃ h : P.HasDenominatorPower (T i) (d i) (Localization.Away (d i)),
      IsStablyUniform (ratLoc P (T i) (d i) h))
    (hcov : spa Aplus = ⋃ i, rationalSubset Aplus (T i) (d i)) :
    IsStablyUniform A := by
  refine (isStablyUniform_iff_forall_isUniform_presentationLimit P hAplus).mpr ?_
  intro V hV
  let U := fun i ↦ spaBasicOpen Aplus (T i) (d i)
  have hU (i : ι) : U i ∈ spaRationalOpens Aplus :=
    spaBasicOpen_mem_spaRationalOpens (hT i)
  refine Fibres.uniform_glue P hs V (fun i ↦ V ⊓ U i) (fun _ ↦ inf_le_left) ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
      (hcov ▸ x.property : x.val ∈ ⋃ i, rationalSubset Aplus (T i) (d i))
    exact ⟨i, hx, mem_spaBasicOpen.mpr hi⟩
  · intro i
    obtain ⟨hden, hstable⟩ := hloc i
    exact uniform_sections_below_stably_uniform P Aplus hAplus (T i) (d i) (hT i)
      hden hstable (V ⊓ U i) (inf_mem_spaRationalOpens hV (hU i)) inf_le_right

/-- Under a finite rational cover by perfectoid completed coordinate rings,
sheafiness of the original complete Tate presentation is equivalent to stable
uniformity. This holds in mixed characteristic as well as characteristic `p`.
It does not claim perfectoidness of the original ring. -/
theorem sheafy_iff_stably_uniform_of_perfectoid_rational_cover
    (p : ℕ) [Fact p.Prime] (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : IsRingOfIntegralElements Aplus) (hP : P.ringOfDefinition ≤ Aplus)
    {n : ℕ} (T : Fin n → Finset A) (d : Fin n → A)
    (hT : ∀ i, IsOpen (Ideal.span (T i : Set A) : Set A))
    (hloc : ∀ i, ∃ h : P.HasDenominatorPower (T i) (d i) (Localization.Away (d i)),
      IsPerfectoidTateRing p (ratLoc P (T i) (d i) h))
    (hcov : spa Aplus = ⋃ i, rationalSubset Aplus (T i) (d i)) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus) ↔ IsStablyUniform A := by
  constructor
  · intro hs
    apply stably_uniform_of_sheafy_rational_cover P Aplus hAplus.isPowerBounded_of_mem
      hs T d hT _ hcov
    intro i
    obtain ⟨hden, hperf⟩ := hloc i
    have : IsPerfectoidTateRing p (ratLoc P (T i) (d i) hden) := hperf
    exact ⟨hden, Step.stable p _⟩
  · intro hs
    have : IsStablyUniform A := hs
    exact isSheaf_presentationLimitPresheaf_of_isStablyUniform P hP
      hAplus.isPowerBounded_of_mem

end Descent

end LocalPerfectoid.ScottishBook
