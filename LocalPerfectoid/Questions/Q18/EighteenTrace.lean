module

public import LocalPerfectoid.Questions.Q18.EighteenIntegral
public import LocalPerfectoid.Questions.Q18.EighteenRoots

/-!
# Trace and Frobenius for finite free algebras

The base is reduced, with no irreducibility hypothesis. The finite free
algebra need not be étale. We treat the cases of a base over Q_p and in
characteristic p simultaneously.
-/

public section
namespace ScottishEighteen
open Polynomial

variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C]
    [Module.Free A C] [Module.Finite A C]

theorem integral_roots (R : Subring A) (x : C) (hx : IsIntegral R x) :
    ∃ t : Fin (Module.finrank A C) → integralClosure R (Points A),
       ∀ k : ℕ, algebraMap A (Points A) (Algebra.trace A C (x ^ k)) =
        ∑ i, ((t i : Points A) ^ k) := by
  obtain ⟨g,hm,hg⟩ := hx
  refine global_roots R x g hm fun q => ?_
  exact enumerate_trace R (A := A) (K := Fiber q) x g hg

variable [IsReduced A]

theorem trace_integral (R : Subring A) (hR : ∀ x : A, IsIntegral R x → x ∈ R)
    (x : C) (hx : IsIntegral R x) : Algebra.trace A C x ∈ R := by
  obtain ⟨t,ht⟩ := integral_roots R x hx
  apply hR
  apply IsIntegral.tower_bot (points_injective A)
  have h := ht 1
  simp only [pow_one] at h
  rw [h]
  exact IsIntegral.sum _ fun i _ => (t i).property

theorem trace_frob (p : ℕ) [Fact p.Prime] (hpA : IsUnit (p : A) ∨ (p : A) = 0)
    (R : Subring A) (hR : ∀ x : A, IsIntegral R x → x ∈ R)
    (x : C) (hx : IsIntegral R x) :
    ∃ e ∈ R, (Algebra.trace A C x)^p - Algebra.trace A C (x^p) = (p:A)*e := by
  obtain ⟨t,ht⟩ := integral_roots R x hx
  have h := ht 1
  simp only [pow_one] at h
  obtain ⟨e,he,he'⟩ := difference_dvd p R t h (ht p)
  exact descend_dvd p hpA R hR _ e he he'

end ScottishEighteen
