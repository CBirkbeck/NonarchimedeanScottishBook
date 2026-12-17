module
public import LocalPerfectoid.Questions.Q20.GenericLocal
public import TauCeti.RingTheory.Etale.Discriminant
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Reduced

/-! # Nonvanishing of the discriminant on a minimal fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Set TensorProduct

variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C] [IsReduced R] [IsReduced C]

private theorem etale_of_reduced {K D : Type} [Field K] [PerfectField K] [CommRing D]
    [Algebra K D] [Module.Finite K D] [IsReduced D] : Algebra.Etale K D := by
  have : IsArtinianRing D := .of_finite K D
  let _ (m : MaximalSpectrum D) : Field (D ⧸ m.asIdeal) := Ideal.Quotient.field _
  exact (Algebra.Etale.iff_exists_algEquiv_prod K D).mpr
    ⟨_, inferInstance, _, _, _, (IsArtinianRing.equivPi D).restrictScalars K,
      fun _ ↦ ⟨inferInstance, inferInstance⟩⟩

private theorem generic_prime {d : R} (hd : d ≠ 0) : ∃ q ∈ minimalPrimes R, d ∉ q := by
  by_contra! h
  have h' : d ∈ sInf (⊥ : Ideal R).minimalPrimes := Ideal.mem_sInf.mpr h
  rw [Ideal.sInf_minimalPrimes] at h'
  exact hd (IsReduced.eq_zero _ h')

omit [IsReduced R] [IsReduced C] in
private theorem discriminant {A K : Type} [CommRing A] [Algebra R A] [Field K] [PerfectField K]
    [Algebra R K] [Algebra A K] [IsScalarTower R A K] [IsReduced (K ⊗[R] C)]
    {n : ℕ} (e : Module.Basis (Fin n) A (A ⊗[R] C)) :
    algebraMap A K (Algebra.discr A e) ≠ 0 := by
  have : Module.Finite K (K ⊗[A] (A ⊗[R] C)) := Module.Finite.of_basis (e.baseChange K)
  have : IsReduced (K ⊗[A] (A ⊗[R] C)) := isReduced_of_injective _
    (Algebra.TensorProduct.cancelBaseChange R A K K C).injective
  exact (TauCeti.Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange e K).mpr etale_of_reduced

/-- On a nonempty principal open where the finite algebra is free, the discriminant
cannot vanish identically. Test at a minimal prime and use the perfectness of the
residue field. -/
theorem discriminant_ne_zero
    (hperf : ∀ (p : Ideal R) [p.IsPrime], PerfectField p.ResidueField)
    {d : R} (hd : d ≠ 0) {n : ℕ}
    (e : Module.Basis (Fin n) (Localization.Away d) (Localization.Away d ⊗[R] C)) :
    Algebra.discr (Localization.Away d) e ≠ 0 := by
  obtain ⟨q, hq, hqd⟩ := generic_prime hd
  have : q.IsPrime := hq.1.1
  have : Ring.KrullDimLE 0 (Localization.AtPrime q) := .of_isLocalization _ hq _
  let : Field (Localization.AtPrime q) := Ring.KrullDimLE.isField_of_isReduced.toField
  let K := Localization.AtPrime q
  have := hperf q
  let v : K ≃+* q.ResidueField :=
    RingEquiv.ofBijective (algebraMap K q.ResidueField)
      ⟨(algebraMap K q.ResidueField).injective, IsLocalRing.residue_surjective⟩
  have : PerfectField K := PerfectField.of_ringEquiv v.symm
  have : IsReduced (C ⊗[R] K) :=
    isReduced_localizationPreserves (Algebra.algebraMapSubmonoid C q.primeCompl) _ inferInstance
  have : IsReduced (K ⊗[R] C) := isReduced_of_injective _
    (Algebra.TensorProduct.comm R K C).injective
  have hu : IsUnit (algebraMap R K d) := IsLocalization.map_units K (⟨d, hqd⟩ : q.primeCompl)
  let A := Localization.Away d
  let : Algebra A K := (IsLocalization.Away.lift (S := A) d hu).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq
    fun x ↦ (IsLocalization.Away.lift_eq d hu x).symm
  exact fun h ↦ discriminant (K := K) e (by rw [h, map_zero])

end ScottishTwenty.Ordinary
end
