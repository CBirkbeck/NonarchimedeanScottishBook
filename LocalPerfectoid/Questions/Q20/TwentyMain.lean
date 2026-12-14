module

public import LocalPerfectoid.Questions.Q20.TwentyQuestion
public import LocalPerfectoid.Questions.Q20.TwentyAlgebra

/-!
# Problem 20 in positive characteristic

Any integral seminormal algebra over a characteristic-p perfectoid Tate
ring has perfectoid uniform completion. No finiteness of the extension
or of the original algebra is needed.
-/

public section
open TauCeti.Huber TauCeti.Perfectoid ScottishTwenty

namespace ScottishTwenty

theorem reduced_of_swan {B : Type} [CommRing B] (hs : SwanSeminormal B) : IsReduced B := by
  refine (isReduced_iff_pow_one_lt 2 (by decide)).mpr fun x hx => ?_
  obtain ⟨z,hz,hz'⟩ := hs 0 x (by rw [hx,zero_pow (by decide : 3 ≠ 0)])
  rw [← hz', pow_succ, hz, zero_mul]

theorem perfectoid_of_integral_swan (p : ℕ) [hp : Fact p.Prime]
    (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CharP A p] [IsPerfectoidTateRing p A]
    (B : Type) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] (hs : SwanSeminormal B)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  have : PerfectRing (plus A B) p := by
    rcases subsingleton_or_nontrivial B with h|h
    · exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
    · have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
        (by rw [← map_natCast (algebraMap A B),CharP.cast_eq_zero,map_zero])
      have := reduced_of_swan hs
      have : PerfectRing A p := IsPerfectoidTateRing.perfectRing
      have := perfectRing_of_integral_seminormal A B p hs
      exact perfect_integralClosure (powerBoundedSubring A) B p
  exact perfectoidCompletion_of_perfect B w p hw

end ScottishTwenty

theorem LocalPerfectoid.ScottishBook.problem20_charP (p : ℕ) [Fact p.Prime] :
    ScottishBookQuestions.Question20CharP p := by
  intro A _ _ _ _ _ _ _ _ _ C _ _ _ B _ _ _ _ _ hs w hw
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.trans C
  exact perfectoid_of_integral_swan p A B hs w hw
