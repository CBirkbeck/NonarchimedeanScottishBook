module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Integral traces over a reduced base

Use a product of algebraic closures of the residue fields at all primes.
The characteristic roots are integral in that product since a single
monic equation for the original element works simultaneously at every
prime. This avoids any normality hypothesis on the base ring.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace ScottishEighteen

variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C]

abbrev Fiber (q : PrimeSpectrum A) := AlgebraicClosure q.asIdeal.ResidueField
abbrev Points (A : Type) [CommRing A] := (q : PrimeSpectrum A) → Fiber q

theorem points_injective (A : Type) [CommRing A] [IsReduced A] :
    Function.Injective (algebraMap A (Points A)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hn : x ∈ nilradical A := by
    rw [nilradical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    intro I hi
    have : I.IsPrime := hi
    let q : PrimeSpectrum A := ⟨I,this⟩
    have h : algebraMap A (Fiber q) x = 0 := congrFun hx q
    rw [IsScalarTower.algebraMap_apply A I.ResidueField (Fiber q)] at h
    rw [← I.ker_algebraMap_residueField,RingHom.mem_ker]
    exact (algebraMap I.ResidueField (Fiber q)).injective (h.trans (map_zero _).symm)
  rw [nilradical_eq_zero] at hn
  exact hn

theorem sum_pow_dvd (p : ℕ) [hp : Fact p.Prime] {ι : Type} [Fintype ι] (f : ι → A) :
    (p : A) ∣ (∑ i, f i) ^ p - ∑ i, (f i) ^ p := by
  let I := Ideal.span {(p : A)}
  change (p : A) ∣ _
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
  change Ideal.Quotient.mk I _ = _
  rcases subsingleton_or_nontrivial (A ⧸ I) with h | h
  · exact Subsingleton.elim _ _
  · have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub,map_pow,map_sum,map_sum, sum_pow_char,sub_eq_zero]
    exact Finset.sum_congr rfl fun _ _ => (map_pow _ _ _).symm

theorem global_roots (R : Subring A) (x : C) (g : R[X]) (hm : g.Monic)
    (hex : ∀ q : PrimeSpectrum A, ∃ t : Fin (Module.finrank A C) → Fiber q,
      (∀ i, aeval (t i) g = 0) ∧ ∀ k : ℕ,
      algebraMap A (Fiber q) (Algebra.trace A C (x ^ k)) = ∑ i, (t i) ^ k) :
    ∃ t : Fin (Module.finrank A C) → integralClosure R (Points A),
       ∀ k : ℕ, algebraMap A (Points A) (Algebra.trace A C (x ^ k)) =
        ∑ i, ((t i : Points A) ^ k) := by
  choose t ht hk using hex
  let s (i : Fin (Module.finrank A C)) : Points A := fun q => t q i
  have hs (i : Fin (Module.finrank A C)) : IsIntegral R (s i) := by
    refine ⟨g, hm, ?_⟩
    rw [← aeval_def]
    funext q
    have h := (aeval_algHom_apply (Pi.evalAlgHom R (Fiber (A := A)) q) (s i) g).symm
    exact h.trans (ht q i)
  refine ⟨fun i => ⟨s i,hs i⟩,fun k => ?_⟩
  funext q
  rw [Finset.sum_apply]
  exact hk q k

theorem difference_dvd (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (R : Subring A)
    {x y : A} (t : ι → integralClosure R (Points A))
    (hx : algebraMap A (Points A) x = ∑ i, (t i : Points A))
    (hy : algebraMap A (Points A) y = ∑ i, ((t i : Points A) ^ p)) :
    ∃ e : Points A, IsIntegral R e ∧
      algebraMap A (Points A) (x ^ p - y) = (p : Points A) * e := by
  obtain ⟨e,he⟩ := sum_pow_dvd p t
  refine ⟨e, e.property, ?_⟩
  rw [map_sub,map_pow,hx,hy]
  let f := (integralClosure R (Points A)).val
  have h := congrArg f he
  rw [map_sub,map_pow,map_sum,map_sum,map_mul,map_natCast] at h
  simp only [map_pow] at h
  exact h

theorem descend_dvd (p : ℕ) (hpA : IsUnit (p : A) ∨ (p : A) = 0)
    [IsReduced A] (R : Subring A) (hR : ∀ x : A, IsIntegral R x → x ∈ R)
    (a : A) (e : Points A) (he : IsIntegral R e)
    (h : algebraMap A (Points A) a = (p : Points A) * e) :
    ∃ b ∈ R, a = (p : A) * b := by
  let f := algebraMap A (Points A)
  rw [← map_natCast f] at h
  rcases hpA with hp | hp
  · obtain ⟨b,hb⟩ := (hp.dvd : (p : A) ∣ a)
    have hfe : f b = e := by
      apply (hp.map f).mul_left_cancel
      rw [← map_mul,← hb]
      exact h
    refine ⟨b,hR _ (IsIntegral.tower_bot (points_injective A) ?_),hb⟩
    exact hfe.symm ▸ he
  · refine ⟨0,R.zero_mem,points_injective A ?_⟩
    rw [h,hp,map_zero,zero_mul,zero_mul,map_zero]

end ScottishEighteen
