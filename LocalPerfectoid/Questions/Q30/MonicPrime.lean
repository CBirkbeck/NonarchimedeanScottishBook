module

public import LocalPerfectoid.Questions.Q30.ScalarFactor
public import LocalPerfectoid.Questions.Q30.PrimeScalar
public import LocalPerfectoid.Questions.Q30.PrimeFactor
public import LocalPerfectoid.Questions.Q30.FactorZero

/-!
# Passing to a scalar monic quotient

In a domain between a scalar disc and an ordinary disc, use scalar
remainders of squares to detect primes. The zero section has its own
finite generation test. All other factors use exact division by
multipliers nonvanishing on the zero section.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.QuadraticFactor
open Disc Deformation Patching
open Polynomial hiding C
variable {A : Type*} [CommRing A] [IsDomain A]
  {S R : Type} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S]
  [CompleteSpace S] [IsDomain S] [NormedCommRing R] [IsUltrametricDist R]
  [NormOneClass R] [CompleteSpace R] [IsDomain R]
  (σ : S →+* R) (hi : Function.Injective σ) (hb : ∀ x, ‖σ x‖ ≤ ‖x‖) (hc : Continuous σ)
  (e : A →+* Series R) (he : Function.Injective e) (j : Series S →+* A)
  (hj : ∀ f, e (j f) = Restricted.map 1 σ hc f)
  (sqMap : A →+* Series S) (hsq : ∀ x, j (sqMap x) = x^2)
  (hs : ∀ c : S, c ≠ 0 → IsNoetherianRing (A ⧸ Ideal.span {j (poly (Polynomial.C c))}))
  (hcan : ∀ u x : A, entry 0 (e u) ≠ 0 → e u ∣ e x → u ∣ x)
  (hz : ∀ I : Ideal A, (∀ x, x ∈ I ↔ entry 0 (e x) = 0) → I.FG)
  {P : S[X]} (hP : IntegralMonic P)

include hj in
omit [IsDomain A] [CompleteSpace S] [IsDomain S] [NormOneClass S]
    [CompleteSpace R] [IsDomain R] [NormOneClass R] in
theorem scalar_poly (b : S[X]) : e (j (poly b)) = poly (b.map σ) := by
  rw [hj]
  apply Disc.ext
  intro n
  change σ (entry n (poly b)) = _
  rw [entry_poly,entry_poly,coeff_map]

include hsq in
omit [IsDomain S] [IsDomain A] in
theorem square_difference (I : Ideal A) (hp : j (poly P) ∈ I) (x : A) :
    x^2 - j (poly (hP.rem (sqMap x))) ∈ I := by
  have he := congrArg j (hP.division (sqMap x))
  rw [_root_.map_add,_root_.map_mul j,hsq] at he
  rw [← he,add_sub_cancel_right]
  exact I.mul_mem_right _ hp

include hi hj hsq in
omit [IsDomain A] [CompleteSpace S] [IsDomain S] [NormOneClass S]
    [CompleteSpace R] [NormOneClass R] in
theorem square_zero_iff (x : A) : entry 0 (sqMap x) = 0 ↔ entry 0 (e x) = 0 := by
  have he : σ (entry 0 (sqMap x)) = entry 0 (e x) ^ 2 := by
    change entry 0 (Restricted.map 1 σ hc (sqMap x)) = _
    rw [← hj,hsq,_root_.map_pow,sq,entry_zero_mul,sq]
  rw [← map_eq_zero_iff σ hi,he,sq_eq_zero_iff]

include hi hb he hj hsq hs hcan in
theorem fg_away {I : Ideal A} (hn : IsNoetherianRing (A ⧸ I))
    {q : (FractionRing S)[X]} (hm : q.Monic) (hp : Prime q)
    (hdiv : q ∣ P.map (algebraMap S (FractionRing S))) (hq : q.coeff 0 ≠ 0)
    (hI : ∀ x, x ∈ I ↔ q ∣ (hP.rem (sqMap x)).map (algebraMap S (FractionRing S))) :
    I.FG := by
  apply fg_generic σ hi hb hc e sqMap _ hP hm hp hdiv hq _ _ hcan hn hI
  · intro x
    rw [← hj,hsq,_root_.map_pow]
  · exact fun b ↦ ⟨_,scalar_poly σ hc e j hj b⟩
  · intro c d hc₀ hd
    have heq := scalar_poly σ hc e j hj (Polynomial.C c)
    rw [map_C] at heq
    rw [he (hd.trans heq.symm)]
    exact hs c hc₀

include hi hb he hj hsq hs hcan hz hP in
theorem fg_above_monic (I : Ideal A) [hI : I.IsPrime] (hp : j (poly P) ∈ I) :
    I.FG := by
  let k : S[X] →+* A := j.comp poly
  by_cases h : ∀ c : S, k (Polynomial.C c) ∈ I → c = 0
  · obtain ⟨q,hm,hq,hd,hf⟩ := prime_factor k I h hP.monic hp
    have hr := square_difference j sqMap hsq hP I hp
    have hh (x : A) : x ∈ I ↔ q ∣ (hP.rem (sqMap x)).map (algebraMap S (FractionRing S)) := by
      rw [← hI.pow_mem_iff_mem 2 (by decide),← hf]
      have he : Ideal.Quotient.mk I (x^2) = Ideal.Quotient.mk I (k (hP.rem (sqMap x))) :=
        Ideal.Quotient.eq.mpr (hr x)
      rw [← Ideal.Quotient.eq_zero_iff_mem,he,Ideal.Quotient.eq_zero_iff_mem]
    by_cases hq₀ : q.coeff 0 = 0
    · apply hz
      intro x
      rw [hh,zero_factor_iff _ (IsFractionRing.injective S _) hP hq hd hq₀,
        square_zero_iff σ hi hc e j hj sqMap hsq]
    have hn := noetherian_prime k I hs hP.monic hp (fun x ↦ ⟨_,hr x⟩)
    exact fg_away σ hi hb hc e he j hj sqMap hsq hs hcan hP hn hm hq hd hq₀ hh
  push Not at h
  obtain ⟨c,hc',hc₀⟩ := h
  exact fg_of_scalar hc' (hs c hc₀)

include hi hb he hj hsq hs hcan hz hP in
/-- Scalar monic quotients are noetherian once nonzero scalar quotients
are noetherian, the kernel at zero is finite and exact division descends
away from that kernel. The base and the ordinary disc need not be noetherian. -/
theorem noetherian_monic : IsNoetherianRing (A ⧸ Ideal.span {j (poly P)}) := by
  apply IsNoetherianRing.of_prime
  intro I hI
  let p := Ideal.Quotient.mk (Ideal.span {j (poly P)})
  have hp : j (poly P) ∈ I.comap p := by
    change p _ ∈ I
    rw [show p (j (poly P)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))]
    exact I.zero_mem
  have h := (fg_above_monic σ hi hb hc e he j hj sqMap hsq hs hcan hz hP (I.comap p) hp).map p
  rwa [Ideal.map_comap_of_surjective p Ideal.Quotient.mk_surjective] at h

end ScottishThirty.QuadraticFactor
end
