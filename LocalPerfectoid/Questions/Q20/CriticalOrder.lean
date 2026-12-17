module
public import LocalPerfectoid.Questions.Q20.CriticalScalar
public import LocalPerfectoid.Questions.Q20.Applications

/-! # Correcting a tame branch with principal-radical approximation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function

variable {S ι R : Type} [CommRing S] [Fintype ι] [CommRing R] [Algebra S R]

variable {p : ℕ} [hp : Fact p.Prime]

lemma order {P Q F : S[X]} (hm : F.Monic) (hs : F.Separable)
    (hd : P.natDegree < F.natDegree) (I : Ideal S) {π : S} (hπ : π ∣ (p : S))
    (h : vanishes I ((P ^ p - C π * Q) %ₘ F)) (i : ℕ) (hi : i ≠ 0) :
    (P.coeff i) ^ p ∈ I ⊔ Ideal.span {π} := by
  let J := I ⊔ Ideal.span {π}
  let f := Ideal.Quotient.mk J
  have hv : π ∈ J := (show Ideal.span {π} ≤ J from le_sup_right) (Ideal.mem_span_singleton_self _)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _ = 0
  rw [map_pow, ← coeff_map]
  cases subsingleton_or_nontrivial (S ⧸ J) with
  | inl h => exact h.elim _ _
  | inr h' =>
    have : CharP (S ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mem_of_dvd hπ hv))
    let T := (P ^ p - C π * Q) %ₘ F
    have he : T.map f = C (f (T.coeff 0)) := by
      ext j
      by_cases hj : j = 0
      · simp [hj]
      rw [coeff_map, coeff_C_of_ne_zero hj]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show I ≤ J from le_sup_left) (h j hj))
    have hd' : (P.map f).natDegree < (F.map f).natDegree := by
      rw [hm.natDegree_map]
      exact natDegree_map_le.trans_lt hd
    apply coefficient_power (hm.map f) hs.map hd' (c := f (T.coeff 0)) _ hi
    refine ⟨((P ^ p - C π * Q) /ₘ F).map f, ?_⟩
    have hh := congrArg (Polynomial.map f) (modByMonic_add_div (P ^ p - C π * Q) F)
    change (T + _).map f = _ at hh
    rw [Polynomial.map_add, he, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, map_C, show f π = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv,
      map_zero C, zero_mul, sub_zero] at hh
    rw [← hh, add_sub_cancel_left]

end ScottishTwenty.Critical
end
