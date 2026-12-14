module

public import LocalPerfectoid.Shared.PerfectPoly

/-!
# Relative Frobenius for a monoid algebra

Modulo a divisor of p, the p-th power raises each coefficient to the
p-th power and multiplies the exponent by p. Thus bijectivity of relative
Frobenius passes to the monoid algebra when multiplication by p on the
exponents is bijective.
-/

@[expose] public section
namespace LocalPerfectoid.PerfectPoly
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid AddMonoidAlgebra

variable {A M : Type*} [CommRing A] [AddCommMonoid M]
  {p : ℕ} [hp : Fact p.Prime] {π : A}

theorem poly_induct (P : A[M] → Prop) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (m : M) (x : A), P (single m x)) (f : A[M]) : P f := by
  rw [← sum_coeff_single f, Finsupp.sum]
  exact Finset.sum_induction _ _ ha hz (fun m _ => hs m _)

theorem scalar_dvd (x : A) (f : A[M]) :
    singleZeroRingHom x ∣ f ↔ ∀ m, x ∣ f.coeff m := by
  constructor
  · rintro ⟨y,rfl⟩ m
    exact ⟨y.coeff m,coeff_s A M x _ m⟩
  intro h
  obtain ⟨l,hl⟩ := lift_coeff A M f (fun z => x*z)
    (fun m => by obtain ⟨y,hy⟩ := h m; exact ⟨y,hy.symm⟩) (mul_zero _)
  exact ⟨l,AddMonoidAlgebra.ext (Finsupp.ext fun m =>
    ((coeff_s A M x l m).trans (hl m)).symm)⟩

theorem coeff_frob (hi : Function.Injective (fun m : M => p • m))
    (hp0 : (p : A) = 0) (x : A[M]) (m : M) :
    (x^p).coeff (p • m) = (x.coeff m)^p := by
  classical
  rcases subsingleton_or_nontrivial A with h | h
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
  have : CharP A[M] p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (singleZeroRingHom (R := A) (M := M)), hp0, map_zero])
  induction x using poly_induct with
  | hz => simp [zero_pow hp.out.ne_zero]
  | ha x y hx hy => simp only [add_pow_char,coeff_add,Finsupp.add_apply,hx,hy]
  | hs a b =>
    rw [single_pow,coeff_single,coeff_single,Finsupp.single_apply,Finsupp.single_apply]
    by_cases he : a = m
    · simp [he]
    · have hn : p • a ≠ p • m := fun h => he (hi h)
      simp [hn,he,zero_pow hp.out.ne_zero]

theorem poly_inj (hi : Function.Injective (fun m : M => p • m)) (hd : π^p ∣ (p:A))
    (hinj : ∀ y : A, π^p ∣ y^p → π ∣ y) (f : A[M])
    (h : (singleZeroRingHom π)^p ∣ f^p) : singleZeroRingHom π ∣ f := by
  rw [← map_pow,scalar_dvd] at h
  rw [scalar_dvd]
  intro m
  let q := Ideal.Quotient.mk (Ideal.span {π^p})
  have hq : (p : A ⧸ Ideal.span {π^p}) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  have hz : q ((f ^ p).coeff (p • m)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h _))
  rw [← coeff_mapRingHom, map_pow,coeff_frob hi hq,coeff_mapRingHom,← map_pow] at hz
  exact hinj _ (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))

theorem poly_surj (hs : Function.Surjective (fun m : M => p • m)) (hd : π^p ∣ (p:A))
    (hsurj : ∀ x : A, ∃ y, π^p ∣ x - y^p) (f : A[M]) :
    ∃ y : A[M], (singleZeroRingHom π)^p ∣ f - y^p := by
  let t : A[M] := singleZeroRingHom π
  have ht : t ^ p ∣ (p : A[M]) := by
    simpa only [t,map_pow,map_natCast] using map_dvd (singleZeroRingHom (M := M)) hd
  let q := Ideal.Quotient.mk (Ideal.span {t^p})
  have hq : (p : A[M] ⧸ Ideal.span {t^p}) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ht)
  have hpow (a b : A[M] ⧸ Ideal.span {t^p}) : (a+b)^p = a^p+b^p := by
    rcases subsingleton_or_nontrivial (A[M] ⧸ Ideal.span {t^p}) with h | h
    · exact Subsingleton.elim _ _
    have := (CharP.charP_iff_prime_eq_zero hp.out).mpr hq
    exact add_pow_char _ _ _
  induction f using poly_induct with
  | hz => exact ⟨0,by simp [zero_pow hp.out.ne_zero]⟩
  | ha x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ?_)⟩
    have hx' : q x = q (a^p) := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha)
    have hy' : q y = q (b^p) := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hb)
    change q (x+y) = q ((a+b)^p)
    rw [map_add,hx',hy',map_pow,map_pow,map_pow,map_add,hpow]
  | hs m x =>
    obtain ⟨b,hb⟩ := hsurj x
    obtain ⟨n,hn⟩ := hs m
    obtain ⟨c,hc⟩ := hb
    refine ⟨single n b,single m c,?_⟩
    rw [single_pow,show p • n = m from hn,← map_pow]
    change single m x - single m (b ^ p) = single 0 (π ^ p) * single m c
    rw [single_mul_single,zero_add,← hc, single_sub]

end
end LocalPerfectoid.PerfectPoly
