module

public import LocalPerfectoid.Questions.Q30.FactorDivision
public import LocalPerfectoid.Questions.Q30.FactorSquare
public import LocalPerfectoid.Questions.Q30.Truncated

/-!
# Finite generation at a factor of a distinguished polynomial

The division argument takes place in the ordinary disc. Its single
multiplier has nonzero constant coefficient, so exact division by that
multiplier descends. To go from a square to the original prime we use
multiplication in the scalar polynomial ring modulo the cube of the
prime. This works regardless of the factorization over the larger field.
-/

@[expose] public section
namespace ScottishThirty.QuadraticFactor
open Disc Deformation
open Polynomial hiding C
variable {A : Type*} [CommRing A] [IsDomain A]
  {R : Type} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [CompleteSpace R] [IsDomain R]
  {S : Type*} [CommRing S] [IsDomain S] {L K : Type*} [Field L] [Field K]
  [Algebra S L] [IsFractionRing S L]
  (σ : S →+* R) (ι : R →+* K) (τ : L →+* K)
  (hi : Function.Injective ι) (hcomm : ι.comp σ = τ.comp (algebraMap S L))
  (e : A →+* Series R) {P : R[X]} (hP : IntegralMonic P) {q : L[X]}
  (hm : q.Monic) (hdiv : q.map τ ∣ P.map ι) (hq : q.coeff 0 ≠ 0)
  (hpol : ∀ b : S[X], poly (b.map σ) ∈ e.range)
  (hs : ∀ (c : S) (d : A), c ≠ 0 → e d = poly (Polynomial.C (σ c)) →
    IsNoetherianRing (A ⧸ Ideal.span {d}))
  (hc : ∀ u x : A, entry 0 (e u) ≠ 0 → e u ∣ e x → u ∣ x)

include hi hcomm hm hdiv hq hpol hs hc in
omit [IsDomain R] in
theorem fg_factor {J : Ideal A}
    (hJ : ∀ x, x ∈ J ↔ q.map τ ∣ (hP.rem (e x)).map ι) : J.FG := by
  obtain ⟨c,a,hc₀,ha,hp,hf⟩ := factor_denominator_baseChange σ ι τ hcomm hi P hm hdiv
  have hσ : Function.Injective σ := by
    apply Function.Injective.of_comp (f := ι)
    rw [show ι ∘ σ = τ ∘ algebraMap S L from congrArg DFunLike.coe hcomm]
    exact τ.injective.comp (IsFractionRing.injective S L)
  have hw₀ : entry 0 (poly (a.map σ)) ≠ 0 := by
    rw [entry_poly,coeff_map,map_ne_zero_iff _ hσ]
    apply mt (congrArg (algebraMap S L))
    rw [← coeff_map,ha,coeff_C_mul,map_zero (algebraMap S L)]
    exact mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr
      (pow_ne_zero _ hc₀)) hq
  obtain ⟨u,hu⟩ := hpol a
  have huJ : u ∈ J := by
    rw [hJ,hu,← factorHom_eq_zero _ _ hdiv,factorHom_poly,
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,map_map,hcomm,← map_map,
      ha,Polynomial.map_mul]
    exact dvd_mul_left _ _
  obtain ⟨d,hd⟩ := hpol (Polynomial.C (c^4))
  rw [map_C] at hd
  have hd₀ : d ≠ 0 := by
    intro he
    rw [he,map_zero] at hd
    have hv := congrArg (entry 0) hd.symm
    rw [entry_poly,coeff_C_zero,map_zero] at hv
    exact (map_ne_zero_iff _ hσ).mpr (pow_ne_zero _ hc₀) hv
  apply fg_of_denominator (fun _ _ he ↦ mul_left_cancel₀ hd₀ he)
    (hs _ _ (pow_ne_zero _ hc₀) hd) huJ
  intro x hx
  apply hc u (d*x) (hu.symm ▸ hw₀)
  rw [hu,_root_.map_mul e,hd]
  have h := hf (hP.rem (e x)) (natDegree_le_of_degree_le (hP.degree_rem _).le)
    (pow_dvd_pow_of_dvd ((hJ x).mp hx) 2)
  rw [show σ (c ^ 4) = (σ c) ^ 4 from _root_.map_pow σ c 4] at hp h ⊢
  exact factor_division poly hp h (hP.division (e x)).symm

end ScottishThirty.QuadraticFactor
