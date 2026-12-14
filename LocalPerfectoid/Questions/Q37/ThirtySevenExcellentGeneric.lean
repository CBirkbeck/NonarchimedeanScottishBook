module
public import LocalPerfectoid.Questions.Q37.ThirtySevenExcellentAlgebra
public import TauCeti.RingTheory.RegularLocalRing.Excellent
public import TauCeti.RingTheory.RegularLocalRing.Descent
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import TauCeti.RingTheory.RegularLocalRing.Catenary

/-!
# Generic regularity without a perfection hypothesis

Choose an integral component dominating the given domain after base
change to an algebraic closure. Its regular locus is open. The component
is defined over a finite extension, so the map to the original domain is
flat over a dense open. Descent along flat local homomorphisms suffices.
-/

public section
open TensorProduct TauCeti.Excellence IsLocalRing
namespace ScottishThirtySeven

/-- The regular locus contains a nonempty principal open. -/
@[expose] def GenericRegular (A : Type) [CommRing A] : Prop :=
  ∃ x : A, x ≠ 0 ∧ ∀ q : PrimeSpectrum A, x ∉ q.asIdeal → q ∈ regularLocus A

theorem genericRegular_descent {A C : Type} [CommRing A] [CommRing C] [IsDomain A]
    [IsDomain C] [Algebra A C] [Algebra.IsIntegral A C]
    (hinj : (⊥ : Ideal C).under A = ⊥)
    (hflat : ∃ a : A, a ≠ 0 ∧ ∀ (q : Ideal C) [q.IsPrime], algebraMap A C a ∉ q →
      Module.Flat A (Localization.AtPrime q))
    (h : GenericRegular C) : GenericRegular A := by
  obtain ⟨c, hc, hreg⟩ := h
  obtain ⟨a, ha, hf⟩ := hflat
  have hn := Ideal.IsIntegral.under_ne_bot A
    (I := Ideal.span {c}) (Ideal.span_singleton_eq_bot.not.mpr hc)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨a * b, mul_ne_zero ha hb0, fun p hmem => ?_⟩
  obtain ⟨q, -, hp, hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal
    (⊥ : Ideal C) (hinj.trans_le bot_le)
  have ha' : algebraMap A C a ∉ q := by
    rw [← Ideal.mem_under, hq]
    exact fun h => hmem (p.asIdeal.mul_mem_right _ h)
  have hb' : algebraMap A C b ∉ q := by
    rw [← Ideal.mem_under, hq]
    exact fun h => hmem (p.asIdeal.mul_mem_left _ h)
  have hc' : c ∉ q := fun h => hb' ((Ideal.span_singleton_le_iff_mem _).mpr h hb)
  have : IsRegularLocalRing (Localization.AtPrime q) :=
    mem_regularLocus.mp (hreg ⟨q, hp⟩ hc')
  have : q.LiesOver p.asIdeal := ⟨hq.symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p.asIdeal q
  have : Module.Flat (Localization.AtPrime p.asIdeal) (Localization.AtPrime q) :=
    (Module.flat_iff_of_isLocalization _ p.asIdeal.primeCompl _).mpr (hf q ha')
  exact mem_regularLocus.mpr
    (TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := Localization.AtPrime q))

theorem genericRegular_of_open (A : Type) [CommRing A] [IsDomain A]
    (ho : IsOpen (regularLocus A)) : GenericRegular A := by
  let p : PrimeSpectrum A := ⟨⊥, inferInstance⟩
  have h0 : p ∈ regularLocus A := by
    let : Field (Localization.AtPrime (⊥ : Ideal A)) :=
      IsField.toField <| by
        simp [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact mem_regularLocus.mpr (inferInstance : IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal A)))
  obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (ho.mem_nhds h0)
  exact ⟨a, fun h => ha (Ideal.mem_bot.mpr h), fun q hq =>
    hsub ((PrimeSpectrum.mem_basicOpen a q).mpr hq)⟩

theorem genericRegular_over_field (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] : GenericRegular A := by
  let K := AlgebraicClosure k
  let T := A ⊗[k] K
  let : Algebra K T := Algebra.TensorProduct.rightAlgebra
  have : Algebra.FiniteType K T :=
    Algebra.FiniteType.of_surjective (Algebra.TensorProduct.commRight k K A).toAlgHom
      (Algebra.TensorProduct.commRight k K A).surjective
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing K T
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨P, -, hp, hp0⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal A)
    (⊥ : Ideal T) (Ideal.under_bot A T).le
  obtain ⟨U, uRing, uAlg, uFin, f, hf, hmap⟩ :=
    finite_descend (K := K) (k := k) (A := A) P P.fg_of_isNoetherianRing
  let := f.toAlgebra
  have : IsScalarTower A U T := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : Module.Flat U T := hf
  obtain ⟨V, vRing, vDomain, vAlg, vFin, cAlg, cTower, hAV, hVC, hflat⟩ :=
    tower_aux (U := U) P hp hp0 hmap
  have : Algebra.IsIntegral V (T ⧸ P) := Algebra.IsIntegral.tower_top A
  have : Algebra.IsIntegral A V := Algebra.IsIntegral.of_finite A V
  refine genericRegular_descent hAV flat_generic ?_
  refine genericRegular_descent hVC ⟨1, one_ne_zero, fun q _ _ => ?_⟩ ?_
  · exact (inferInstance : Module.Flat V (Localization.AtPrime q))
  · exact genericRegular_of_open _ (IsJ2.isOpen_regularLocus_of_finiteType (R := K))

end ScottishThirtySeven
