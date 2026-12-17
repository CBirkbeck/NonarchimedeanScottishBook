module

public import LocalPerfectoid.Questions.Q20.FibreExtension
public import LocalPerfectoid.Questions.Q20.Geometric
public import TauCeti.RingTheory.NormTrace.BaseChange

import TauCeti.RingTheory.Artinian.Charpoly
import TauCeti.RingTheory.Artinian.Finite
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! # Trace interpolation through a subintegral extension -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

open Function

variable {A D S : Type} [CommRing A] [CommRing D] [CommRing S]
  [Algebra A D] [Module.Finite A D] [Module.Free A D] [Algebra A S] [Algebra D S]
  [IsScalarTower A D S]

/-- Restricting a sum of characters along a subintegral map loses no
information, including when the characteristic divides a multiplicity. -/
theorem sum_lift {D S K I J : Type} [CommRing D] [CommRing S] [Field K]
    [Fintype I] [Fintype J] {r : D →+* S} (hS : Subintegral r)
    (f : I → S →+* K) (g : J → S →+* K)
    (h : ∀ x, ∑ i, f i (r x) = ∑ j, g j (r x)) (x : S) :
    ∑ i, f i x = ∑ j, g j x := by
  classical
  let t : (S →+* K) → (D →* K) := fun a ↦ (a.comp r).toMonoidHom
  have ht : Injective t := by
    intro a b he
    exact hS.unique a b (fun d ↦ DFunLike.congr_fun he d)
  let v : (S →+* K) → D → K := fun a d ↦ a (r d)
  have hv : LinearIndependent K v := (linearIndependent_monoidHom D K).comp t ht
  have hw : ∑ i, Finsupp.single (f i) (1 : K) = ∑ j, Finsupp.single (g j) (1 : K) := by
    apply (linearIndependent_iff_injective_finsuppLinearCombination.mp hv)
    simp only [map_sum, Finsupp.linearCombination_single, one_smul]
    funext d
    simp only [Finset.sum_apply]
    exact h d
  have hx := congrArg (Finsupp.linearCombination K (fun a : S →+* K ↦ a x)) hw
  simpa only [map_sum, Finsupp.linearCombination_single, one_smul] using hx

open TensorProduct

/-- Repeat each geometric point according to the dimension of the local
Artin ring, not just once for each distinct point. -/
theorem enumerate_trace (K T : Type) [Field K] [IsAlgClosed K] [CommRing T]
    [Algebra K T] [Module.Finite K T] :
    ∃ u : Fin (Module.finrank K T) → T →ₐ[K] K,
      ∀ x, Algebra.trace K T x = ∑ i, u i x := by
  classical
  have : IsArtinianRing T := .of_finite K T
  let := Fintype.ofFinite (PrimeSpectrum T)
  let E (q : PrimeSpectrum T) := Localization.AtPrime q.asIdeal
  have (q : PrimeSpectrum T) : Module.Finite K (E q) :=
    .of_isArtinianRing_of_isLocalization q.asIdeal.primeCompl _
  let e := (PrimeSpectrum.toPiLocalizationEquiv T).restrictScalars K
  let n (q : PrimeSpectrum T) := Module.finrank K (E q)
  let I := Σ q : PrimeSpectrum T, Fin (n q)
  have hcard : Fintype.card I = Module.finrank K T := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [I, n, E, Fintype.card_sigma]
  let b := Fintype.equivFinOfCardEq hcard
  let a (q : PrimeSpectrum T) : K ≃ₐ[K] (T ⧸ q.asIdeal) :=
    AlgEquiv.ofBijective (Algebra.ofId K _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let c (q : PrimeSpectrum T) : T →ₐ[K] K :=
    (a q).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K q.asIdeal)
  refine ⟨fun i ↦ c (b.symm i).1, fun x ↦ ?_⟩
  have hc (q : PrimeSpectrum T) : x - algebraMap K T (c q x) ∈ q.asIdeal := by
    apply Ideal.Quotient.eq.mp
    change Ideal.Quotient.mkₐ K q.asIdeal x =
      Ideal.Quotient.mkₐ K q.asIdeal (algebraMap K T (c q x))
    rw [AlgHom.commutes]
    exact ((a q).apply_symm_apply (Ideal.Quotient.mkₐ K q.asIdeal x)).symm
  rw [IsArtinianRing.trace_eq_sum_of_sub_mem x _ hc,
    ← Equiv.sum_comp b (fun i ↦ c (b.symm i).1 x)]
  simp [I, Fintype.sum_sigma, n, E]

theorem enumerate_over (hS : Subintegral (algebraMap D S))
    {K : Type} [Field K] [IsAlgClosed K] (f : A →+* K) :
    ∃ u : Fin (Module.finrank A D) → S →+* K,
      (∀ i, (u i).comp (algebraMap A S) = f) ∧
      (∀ x, f (Algebra.trace A D x) = ∑ i, u i (algebraMap D S x)) := by
  have : Nontrivial A := f.domain_nontrivial
  let _ := f.toAlgebra
  obtain ⟨v, hv⟩ : ∃ v : Fin (Module.finrank A D) → K ⊗[A] D →ₐ[K] K,
      ∀ x, Algebra.trace K (K ⊗[A] D) x = ∑ i, v i x := by
    have he : Module.finrank K (K ⊗[A] D) = Module.finrank A D := Module.finrank_baseChange
    rw [← he]
    exact enumerate_trace K (K ⊗[A] D)
  let r (i : Fin (Module.finrank A D)) := (v i).toRingHom.comp
    (Algebra.TensorProduct.includeRight : D →ₐ[A] K ⊗[A] D).toRingHom
  choose u hu using fun i ↦ (hS.lift (fun x y h ↦ SwanAscent.field_root x y h) (r i)).exists
  refine ⟨u, fun i ↦ RingHom.ext fun a ↦ ?_, fun x ↦ ?_⟩
  · rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A D S]
    rw [show u i (algebraMap D S (algebraMap A D a)) = r i (algebraMap A D a) from
      DFunLike.congr_fun (hu i) _]
    change v i (Algebra.TensorProduct.includeRight (algebraMap A D a)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A K, AlgHom.commutes]
    rfl
  · change algebraMap A K _ = _
    rw [← TauCeti.Algebra.trace_baseChange_tmul, hv]
    exact Finset.sum_congr rfl fun i _ ↦ (DFunLike.congr_fun (hu i) x).symm

omit [Module.Finite A D] [Module.Free A D] [IsScalarTower A D S] in
/-- Trace descent from a single simultaneous collection of characters over
an injective integral extension. Each specialization preserves multiplicity
sums, even when the geometric points have coalesced. -/
theorem trace_descend (hS : Subintegral (algebraMap D S))
    (ha : SwanSeminormal A) (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField)
    {C : Type} [CommRing C] [Algebra A C] [Algebra.IsIntegral A C] [IsReduced C]
    (hi : Injective (algebraMap A C))
    (u : Fin (Module.finrank A D) → S →ₐ[A] C)
    (hu : ∀ x, algebraMap A C (Algebra.trace A D x) = ∑ i, u i (algebraMap D S x)) :
    ∃ L : S →ₗ[A] A, (∀ x, L (algebraMap D S x) = Algebra.trace A D x) ∧
      (∀ (O : Type) [CommRing O] [Algebra O A] [Algebra O S] [IsScalarTower O A S]
        (x : S), IsIntegral O x → IsIntegral O (L x)) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (f : A →+* K),
        ∃ v : Fin (Module.finrank A D) → S →+* K, (∀ i, (v i).comp (algebraMap A S) = f) ∧
          ∀ x, f (L x) = ∑ i, v i x := by
  have ht (x : S) : ∃ a, algebraMap A C a = ∑ i, u i x := by
    apply Descent.geometric hi ha hf
    intro K _ _ f g h
    rw [map_sum, map_sum]
    apply sum_lift hS (fun i ↦ f.comp (u i).toRingHom) (fun i ↦ g.comp (u i).toRingHom)
    intro y
    simpa only [RingHom.comp_apply, hu, map_sum, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      using DFunLike.congr_fun h (Algebra.trace A D y)
  choose t ht using ht
  let L : S →ₗ[A] A :=
    { toFun := t
      map_add' := fun x y ↦ hi (by simp only [ht, map_add, Finset.sum_add_distrib])
      map_smul' := fun a x ↦ hi (by
        change algebraMap A C (t (a • x)) = algebraMap A C (a * t x)
        simp only [ht, map_mul, AlgHom.commutes, Algebra.smul_def, Finset.mul_sum]) }
  refine ⟨L, fun x ↦ hi ((ht _).trans (hu x).symm), ?_, ?_⟩
  · intro O _ _ _ _ x hx
    let _ := ((algebraMap A C).comp (algebraMap O A)).toAlgebra
    have : IsScalarTower O A C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    apply IsIntegral.tower_bot hi
    change IsIntegral O (algebraMap A C (t x))
    rw [ht]
    exact IsIntegral.sum _ fun i _ ↦ hx.map (u i)
  · intro K _ _ f
    obtain ⟨v, hv⟩ := (algebraMap A C).exists_ringHom_comp_eq_of_isIntegral f
      (fun x ↦ Algebra.IsIntegral.isIntegral x) (by
        intro a ha
        have he := hi ((RingHom.mem_ker.mp ha).trans (map_zero _).symm)
        rw [he]
        exact Ideal.zero_mem _)
    refine ⟨fun i ↦ v.comp (u i).toRingHom, fun i ↦ RingHom.ext fun a ↦ ?_, fun x ↦ ?_⟩
    · change v (u i (algebraMap A S a)) = f a
      rw [AlgHom.commutes]
      exact DFunLike.congr_fun hv a
    · rw [← hv, RingHom.comp_apply, show algebraMap A C (L x) = _ from ht x, map_sum]
      rfl

/-- The ordinary trace extends through every subintegral enlargement of
a finite free algebra over a Swan base with perfect residue fields.
It preserves integrality over any base subring and is the sum of a single
list of characters at each geometric point. -/
theorem trace_lift (hS : Subintegral (algebraMap D S))
    (ha : SwanSeminormal A) (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField) :
    ∃ L : S →ₗ[A] A, (∀ x, L (algebraMap D S x) = Algebra.trace A D x) ∧
      (∀ (O : Type) [CommRing O] [Algebra O A] [Algebra O S] [IsScalarTower O A S]
        (x : S), IsIntegral O x → IsIntegral O (L x)) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (f : A →+* K),
        ∃ v : Fin (Module.finrank A D) → S →+* K, (∀ i, (v i).comp (algebraMap A S) = f) ∧
          ∀ x, f (L x) = ∑ i, v i x := by
  have := reduced_of_swan ha
  let K (q : PrimeSpectrum A) := AlgebraicClosure q.asIdeal.ResidueField
  let P := ∀ q, K q
  let C := integralClosure A P
  have hi : Injective (algebraMap A C) := by
    intro x y h
    apply SwanAscent.faithful
    funext Q
    let q : PrimeSpectrum A := ⟨Q.val, Q.property⟩
    have : q.asIdeal.IsPrime := q.isPrime
    exact (algebraMap q.asIdeal.ResidueField (K q)).injective
      (congrArg (fun z : C ↦ z.val q) h)
  have : IsReduced C := isReduced_of_injective C.val Subtype.val_injective
  have : Algebra.IsIntegral D S := ⟨hS.integral⟩
  have : Algebra.IsIntegral A S := Algebra.IsIntegral.trans D
  choose v hv hv' using fun q ↦ enumerate_over hS (algebraMap A (K q))
  let u (i : Fin (Module.finrank A D)) : S →ₐ[A] P :=
    { RingHom.pi (fun q ↦ v q i) with
      commutes' := fun a ↦ funext fun q ↦ DFunLike.congr_fun (hv q i) a }
  let w (i : Fin (Module.finrank A D)) : S →ₐ[A] C :=
    (u i).codRestrict C fun x ↦ (Algebra.IsIntegral.isIntegral (R := A) x).map (u i)
  apply trace_descend hS ha hf hi w
  intro x
  apply Subtype.ext
  change algebraMap A P _ = C.val (∑ i, w i (algebraMap D S x))
  rw [map_sum]
  funext q
  rw [Finset.sum_apply]
  exact hv' q x

end ScottishTwenty.Ordinary
end
