module
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import TauCeti.RingTheory.TensorProduct.Quotient
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt

/-!
# Relative Frobenius under étale base change

The relative Frobenius is flat because it is a morphism between étale
algebras. It is surjective on spectra since a composite with the reduction
map is Frobenius. Faithful flatness gives the injectivity needed here.
-/

@[expose] public section

open TauCeti TauCeti.Perfectoid Ideal TensorProduct

namespace ScottishForty

variable (p : ℕ) [hp : Fact p.Prime]

theorem integral_relative {R : Type} [CommRing R] [IsIntegralPerfectoid p R]
    (v : R) (hv : Associated (v ^ p) (p : R)) (x : R) (hx : v ^ p ∣ x ^ p) : v ∣ x := by
  have : IsAdicComplete (span {v} ^ p) R := by
    rw [Ideal.span_singleton_pow]
    exact IsAdicComplete.span_singleton_of_dvd hv.symm.dvd
  have : IsAdicComplete (span {v}) R := IsAdicComplete.of_pow hp.out.ne_zero
  exact (frobeniusModPow_injective_iff hv.dvd).mp
    (IsIntegralPerfectoid.frobeniusModPow_injective hv.dvd) x hx

private theorem etale_inj {C D E : Type} [CommRing C] [CommRing D] [CommRing E]
    [Algebra C D] [Algebra C E] [Algebra.Etale C D] [Algebra.Etale C E]
    (F : D →ₐ[C] E) (s : E →+* D) (hs : ∀ d : D, s (F d) = d ^ p) :
    Function.Injective F := by
  let := F.toRingHom.toAlgebra
  have : IsScalarTower C D E := IsScalarTower.of_algebraMap_eq fun c ↦ (F.commutes c).symm
  have := Algebra.Etale.of_restrictScalars C D E
  have := Algebra.Smooth.flat D E
  have : Module.FaithfullyFlat D E := by
    apply Module.FaithfullyFlat.of_comap_surjective
    intro q
    refine ⟨PrimeSpectrum.comap s q, PrimeSpectrum.ext ?_⟩
    ext d
    change s (F d) ∈ q.asIdeal ↔ _
    rw [hs, q.isPrime.pow_mem_iff_mem _ hp.out.pos]
  exact FaithfulSMul.algebraMap_injective D E

private theorem square {A C T E : Type} [CommRing A] [CommRing C] [CommRing T] [CommRing E]
    (f : A →+* C) (hf : Function.Injective f) (hpC : (p : C) = 0)
    (i : A →+* T) (j : C →+* E) (hi : i.Etale) (hj : j.Etale)
    (g : T →+* E) (s : E →+* T) (hc : ∀ a, g (i a) = j (f a))
    (hs : ∀ t, s (g t) = t ^ p)
    (hu : ∀ c, ∃ a, f a = c ^ p ∧ s (j c) = i a) : Function.Injective g := by
  let := f.toAlgebra
  let := i.toAlgebra
  let := j.toAlgebra
  let := (j.comp f).toAlgebra
  have : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.Etale A T := hi
  have : Algebra.Etale C E := hj
  have := Algebra.Smooth.flat A T
  let D := C ⊗[A] T
  let Z := (Algebra.TensorProduct.includeRight : T →ₐ[A] D)
  have hZ : Function.Injective Z := Algebra.TensorProduct.includeRight_injective hf
  let G : T →ₐ[A] E := { __ := g, commutes' := hc }
  let F : D →ₐ[C] E := Algebra.TensorProduct.lift (Algebra.ofId C E) G (fun _ _ ↦ mul_comm _ _)
  have hF (c : C) (t : T) : F (c ⊗ₜ[A] t) = j c * g t :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hFg (t : T) : F (Z t) = g t := by
    change F (1 ⊗ₜ[A] t) = _
    rw [hF, map_one, one_mul]
  suffices h : Function.Injective F by
    intro t t' he
    apply hZ
    apply h
    rwa [hFg, hFg]
  apply etale_inj p F (Z.toRingHom.comp s)
  rcases subsingleton_or_nontrivial D with hD | hD
  · exact fun _ ↦ Subsingleton.elim _ _
  have h0 : (p : D) = 0 := by rw [← map_natCast (algebraMap C D), hpC, map_zero]
  have : CharP D p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h0
  intro d
  induction d using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_pow_char]
  | tmul c t =>
    obtain ⟨a, ha, he⟩ := hu c
    change Z (s (F (c ⊗ₜ[A] t))) = _
    rw [hF, map_mul, hs, he, map_mul, map_pow]
    have hZa : Z (i a) = (c ^ p) ⊗ₜ[A] (1 : T) := by
      rw [← ha]
      exact Z.commutes a
    rw [hZa, ← show (algebraMap C D c) ^ p = (c ^ p) ⊗ₜ[A] (1 : T) by
      rw [← map_pow]; rfl, ← mul_pow]
    congr 1
    change (c ⊗ₜ[A] (1 : T)) * ((1 : C) ⊗ₜ[A] t) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem etale_quotient {R B : Type} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra.Etale R B] (v : R) (w : B) (h : algebraMap R B v = w) :
    ∃ i : (R ⧸ span {v}) →+* (B ⧸ span {w}), i.Etale ∧
      ∀ a : R, i (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap R B a) := by
  have he : span {w} = (span {v}).map (algebraMap R B) := by
    rw [Ideal.map_span, Set.image_singleton, h]
  rw [he]
  have := TauCeti.quotient_map_isPushout B (span {v})
  refine ⟨algebraMap _ _, RingHom.Etale.isStableUnderBaseChange R B _ _
    (RingHom.etale_algebraMap.mpr inferInstance), ?_⟩
  intro a
  exact (IsScalarTower.algebraMap_apply R (R ⧸ span {v})
    (B ⧸ (span {v}).map (algebraMap R B)) a).symm.trans
    (IsScalarTower.algebraMap_apply R B _ a)

/-- Injectivity of the power map between the two reductions ascends
under an arbitrary étale morphism. -/
theorem etale_relative {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.Etale R B] (v : R) (hv : Associated (v ^ p) (p : R))
    (hR : ∀ x : R, v ^ p ∣ x ^ p → v ∣ x) (x : B)
    (hx : algebraMap R B v ^ p ∣ x ^ p) : algebraMap R B v ∣ x := by
  let w := algebraMap R B v
  have hw : w ^ p ∣ (p : B) := by
    simpa only [w, map_pow, map_natCast] using map_dvd (algebraMap R B) hv.dvd
  obtain ⟨i, hi, hi'⟩ := etale_quotient v w rfl
  obtain ⟨j, hj, hj'⟩ := etale_quotient (v ^ p) (w ^ p) (map_pow (algebraMap R B) v p)
  have hq : span {w ^ p} ≤ span {w} :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self w hp.out.ne_zero)
  have hpC : (p : R ⧸ span {v ^ p}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (span {v ^ p})), Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton]
    exact hv.dvd
  refine (frobeniusModPow_injective_iff hw).mp ?_ x hx
  refine square p (frobeniusModPow p hv.dvd) ((frobeniusModPow_injective_iff hv.dvd).mpr hR)
    hpC i j hi hj _ (Ideal.Quotient.factor hq) ?_ ?_ ?_
  · intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hi', frobeniusModPow_mk, frobeniusModPow_mk, hj', map_pow (algebraMap R B)]
  · intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [frobeniusModPow_mk, Ideal.Quotient.factor_mk, map_pow]
  · intro c
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk _ c, by rw [frobeniusModPow_mk, map_pow],
      by rw [hj', Ideal.Quotient.factor_mk, hi']⟩

end ScottishForty
