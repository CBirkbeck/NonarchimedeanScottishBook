module

public import LocalPerfectoid.Questions.Q18.TraceMap

/-! # The trace-to-root implication with nilpotents -/

@[expose] public section

namespace ScottishEighteen
open Polynomial
noncomputable section

variable {A D : Type} [CommRing A] [CommRing D]

/-- Integral dependence over a subring is detected modulo any nil ideal.
No uniform bound on the nilpotence indices is needed. -/
theorem integral_of_nil_map (R : Subring A) (f : A →+* D)
    (hf : ∀ x, f x = 0 → IsNilpotent x) {x : A}
    (h : IsIntegral (R.map f) (f x)) : IsIntegral R x := by
  let g : R →+* R.map f :=
    (f.comp R.subtype).codRestrict _ fun y ↦ ⟨y, y.property, rfl⟩
  obtain ⟨P, hP, hx⟩ := h
  have hl : P ∈ lifts g := by
    refine P.lifts_iff_coeff_lifts.mpr fun n ↦ ?_
    obtain ⟨r, hr, he⟩ := Subring.mem_map.mp (P.coeff n).property
    exact ⟨⟨r, hr⟩, Subtype.ext he⟩
  obtain ⟨Q, hQ, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hP
  have hn : IsNilpotent (Q.eval₂ (algebraMap R A) x) := by
    apply hf
    rw [hom_eval₂]
    rw [← hQ, eval₂_map] at hx
    exact hx
  obtain ⟨n, hn⟩ := hn
  exact ⟨Q ^ n, hm.pow n, by rw [eval₂_pow, hn]⟩

/-- A trace witness gives an approximate Frobenius root also over an
arbitrary nonreduced ambient ring. The unit hypothesis on π allows the
nilpotent error to be absorbed in the integral subring. -/
theorem trace_to_root_general (p : ℕ) [Fact p.Prime] (R : Subring A)
    (hR : ∀ x : A, IsIntegral R x → x ∈ R)
    {π a e : A} (hπ : π ∈ R) (hu : IsUnit π) (he : e ∈ R)
    (hpπ : (p : A) = π ^ (2 * p + 2) * e) (ha : a ∈ R) (ht : HasTrace p R π a) :
    ∃ b ∈ R, ∃ c ∈ R, a - b ^ p = π ^ p * c := by
  let f := Ideal.Quotient.mk (nilradical A)
  have hf (x : A) (hx : f x = 0) : IsNilpotent x :=
    mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have : IsReduced (A ⧸ nilradical A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have hr (x : A) (hx : x ∈ R) : f x ∈ R.map f := ⟨x, hx, rfl⟩
  have hc (y : A ⧸ nilradical A) (hy : IsIntegral (R.map f) y) : y ∈ R.map f := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hr _ (hR x (integral_of_nil_map R f hf hy))
  have hp' : (p : A ⧸ nilradical A) = f π ^ (2 * p + 2) * f e := by
    rw [← map_natCast f, hpπ, map_mul, map_pow]
  obtain ⟨b, hb, c, hc', heq⟩ := trace_to_root_mod p (R.map f) hc
    (hr _ hπ) (hu.map f) (hr _ he) hp' (hr _ ha) (HasTrace.map p f hr ht)
  obtain ⟨b, hb', rfl⟩ := Subring.mem_map.mp hb
  obtain ⟨u, hu'⟩ := ((hu.pow p).dvd : π ^ p ∣ a - b ^ p)
  have heu : f u = c := by
    apply ((hu.map f).pow p).mul_left_cancel
    rw [← map_pow, ← map_mul, ← hu', map_sub, map_pow, heq, map_pow]
  refine ⟨b, hb', u, hR _ (integral_of_nil_map R f hf ?_), hu'⟩
  rw [heu]
  exact isIntegral_algebraMap (R := R.map f) (x := ⟨c, hc'⟩)

end
end ScottishEighteen
