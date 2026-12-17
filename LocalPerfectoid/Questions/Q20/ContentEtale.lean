module

public import LocalPerfectoid.Questions.Q20.ContentFiber
public import LocalPerfectoid.Questions.Q20.ContentResidue
public import TauCeti.RingTheory.Etale.Discriminant

import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Unramified.Fiber

/-! # Finite projective lattices satisfying principal radical descent -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

open TauCeti.Perfectoid TensorProduct

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T]

private theorem etale_of_reduced {K R : Type} [Field K] [PerfectField K] [CommRing R]
    [Algebra K R] [Module.Finite K R] [IsReduced R] : Algebra.Etale K R := by
  have : IsArtinianRing R := .of_finite K R
  let _ (m : MaximalSpectrum R) : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field _
  exact (Algebra.Etale.iff_exists_algEquiv_prod K R).mpr
    ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi R).restrictScalars K,
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

/-- At a prime minimal over the discriminant, principal descent makes the
fibre reduced. Perfectness of its base field contradicts degeneracy of trace. -/
theorem Full.isUnit_discr (H : Full S T)
    (hf : ∀ (q : Ideal S) [q.IsPrime], PerfectField q.ResidueField)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι S T) :
    IsUnit (Algebra.discr S b) := by
  let d := Algebra.discr S b
  rw [← Ideal.span_singleton_eq_top]
  by_contra h
  obtain ⟨⟨q, hq⟩⟩ := Ideal.nonempty_minimalPrimes h
  have : q.IsPrime := hq.1.1
  have : Module.Finite S T := Module.Finite.of_basis b
  have : Module.Free S T := Module.Free.of_basis b
  have := hf q
  have : IsReduced (q.Fiber T) := H.reduced_fiber hq
  exact (TauCeti.Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange b q.ResidueField).mpr
    etale_of_reduced (Ideal.algebraMap_residueField_eq_zero.mpr
      (hq.1.2 (Ideal.mem_span_singleton_self d)))

/-- Over any integral perfectoid ring, principal radical descent implies
étaleness for finite free algebras. -/
theorem etale (p : ℕ) [Fact p.Prime] [IsIntegralPerfectoid p S]
    [Module.Finite S T] [Module.Free S T] (H : Full S T) : Algebra.Etale S T := by
  classical
  let b := Module.Free.chooseBasis S T
  exact TauCeti.Algebra.etale_of_isUnit_discr b (H.isUnit_discr (perfect_residue p) b)

section Projective

variable [Module.Finite S T] [Module.Projective S T]

/-- The fibre at an arbitrary prime is étale. Use a discriminant over the
local base, then contradict its vanishing by descending to a prime minimal
over its numerator. -/
theorem Full.etale_fiber (H : Full S T)
    (hf : ∀ (q : Ideal S) [q.IsPrime], PerfectField q.ResidueField)
    (q : Ideal S) [q.IsPrime] : Algebra.Etale q.ResidueField (q.Fiber T) := by
  classical
  let R := Localization.AtPrime q
  let U := R ⊗[S] T
  have : Module.Free R U := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis R U
  let δ := Algebra.discr R b
  obtain ⟨⟨d, s⟩, he⟩ := IsLocalization.surj q.primeCompl δ
  change δ * algebraMap S R s.val = algebraMap S R d at he
  let j := algebraMap R q.ResidueField
  suffices hn : j δ ≠ 0 by
    have : Algebra.Etale q.ResidueField (q.ResidueField ⊗[R] U) :=
      (TauCeti.Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange b q.ResidueField).mp hn
    exact Algebra.Etale.of_equiv
      (Algebra.TensorProduct.cancelBaseChange S R q.ResidueField q.ResidueField T)
  intro hδ
  have hd : d ∈ q := by
    apply Ideal.algebraMap_residueField_eq_zero.mp
    rw [IsScalarTower.algebraMap_apply S R, ← he, map_mul]
    exact mul_eq_zero_of_left hδ _
  obtain ⟨r, hr, hrq⟩ := Ideal.exists_minimalPrimes_le
    (show Ideal.span {d} ≤ q from Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd))
  have : r.IsPrime := hr.1.1
  have := hf r
  have hunit (a : q.primeCompl) : IsUnit (algebraMap S r.ResidueField a.val) :=
    isUnit_iff_ne_zero.mpr fun h ↦ a.property (hrq (Ideal.algebraMap_residueField_eq_zero.mp h))
  let f : R →+* r.ResidueField := IsLocalization.lift hunit
  let _ := f.toAlgebra
  have ft : IsScalarTower S R r.ResidueField := IsScalarTower.of_algebraMap_eq
    fun a ↦ (IsLocalization.lift_eq hunit a).symm
  have : IsReduced (r.Fiber T) := H.reduced_fiber hr
  have : IsReduced (r.ResidueField ⊗[R] U) := isReduced_of_injective _
    (Algebra.TensorProduct.cancelBaseChange S R r.ResidueField r.ResidueField T).injective
  have hn : f δ ≠ 0 :=
    (TauCeti.Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange b r.ResidueField).mpr
      etale_of_reduced
  have hm := congrArg f he
  rw [map_mul, show f (algebraMap S R s.val) = algebraMap S r.ResidueField s.val from
    IsLocalization.lift_eq hunit _, show f (algebraMap S R d) = algebraMap S r.ResidueField d from
    IsLocalization.lift_eq hunit _] at hm
  exact (mul_ne_zero hn (hunit s).ne_zero) (hm.trans (Ideal.algebraMap_residueField_eq_zero.mpr
    (hr.1.2 (Ideal.mem_span_singleton_self d))))

/-- Over a base with perfect residue fields, a finite projective algebra
satisfying principal radical descent is étale. -/
theorem Full.etale (H : Full S T)
    (hf : ∀ (q : Ideal S) [q.IsPrime], PerfectField q.ResidueField) : Algebra.Etale S T := by
  have : Module.FinitePresentation S T := Module.finitePresentation_of_projective S T
  have : Algebra.FormallyUnramified S T := Algebra.FormallyUnramified.of_formallyUnramified_fiber
    fun q _ ↦ by have := H.etale_fiber hf q; infer_instance
  exact Algebra.Etale.of_formallyUnramified_of_flat

theorem etale_projective (p : ℕ) [Fact p.Prime] [IsIntegralPerfectoid p S]
    (H : Full S T) : Algebra.Etale S T :=
  H.etale (perfect_residue p)

end Projective

end ScottishTwenty.Content
end
