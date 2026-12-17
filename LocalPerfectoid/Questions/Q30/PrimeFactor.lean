module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Contraction of a generic prime to scalar polynomials

Over a prime missing the nonzero scalars the image of the variable
lies in a field containing the scalar fraction field. Its minimal
polynomial simultaneously detects membership for every polynomial.
-/

@[expose] public section
namespace ScottishThirty.QuadraticFactor
open Polynomial

theorem prime_factor {A S : Type*} [CommRing A] [CommRing S] [IsDomain S]
    (j : S[X] →+* A) (I : Ideal A) [I.IsPrime] (hI : ∀ c : S, j (C c) ∈ I → c = 0)
    {P : S[X]} (hm : P.Monic) (hp : j P ∈ I) :
    ∃ q : (FractionRing S)[X], q.Monic ∧ Prime q ∧
      q ∣ P.map (algebraMap S (FractionRing S)) ∧
      ∀ f : S[X], j f ∈ I ↔ q ∣ f.map (algebraMap S (FractionRing S)) := by
  let K := FractionRing (A ⧸ I)
  let e : S[X] →+* K := (algebraMap (A ⧸ I) K).comp ((Ideal.Quotient.mk I).comp j)
  have he (f : S[X]) : e f = 0 ↔ j f ∈ I := by
    change algebraMap (A ⧸ I) K (Ideal.Quotient.mk I (j f)) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
  have hi : Function.Injective (e.comp C) := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hI
    apply (he _).mp
    change e (C a) = e (C b) at hab
    rw [map_sub,map_sub,hab,sub_self]
  let ι : FractionRing S →+* K := IsFractionRing.lift hi
  let : Algebra (FractionRing S) K := ι.toAlgebra
  let x := e X
  let σ := algebraMap S (FractionRing S)
  have hmap : (aeval (R := FractionRing S) x).toRingHom.comp (mapRingHom σ) = e := by
    apply Polynomial.ringHom_ext
    · intro a
      change aeval x ((C a).map σ) = e (C a)
      rw [map_C,aeval_C]
      exact IsFractionRing.lift_algebraMap hi a
    change aeval x (X.map σ) = e X
    rw [map_X,aeval_X]
  have hx (f : S[X]) : aeval x (f.map σ) = 0 ↔ j f ∈ I := by
    rw [show aeval x (f.map σ) = e f from DFunLike.congr_fun hmap f, he]
  have h : IsIntegral (FractionRing S) x := ⟨P.map σ,hm.map σ,(hx P).mpr hp⟩
  refine ⟨minpoly (FractionRing S) x,minpoly.monic h,minpoly.prime h,
    minpoly.dvd_iff.mpr ((hx P).mpr hp),fun f ↦ ?_⟩
  exact (hx f).symm.trans minpoly.dvd_iff.symm

end ScottishThirty.QuadraticFactor
