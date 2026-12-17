module
public import LocalPerfectoid.Questions.Q33.Weighted
public import LocalPerfectoid.Questions.Q33.Complete

/-! # Problem 33. Sheafiness on the entire adic spectrum of the Witt ring -/

@[expose] public section
namespace LocalPerfectoid.ScottishBook
open ScottishThirtyThree TauCeti.Huber TauCeti.Perfectoid

/-- The result only requires perfection and completeness for one principal ideal. -/
theorem problem33_general (p : ℕ) [hp : Fact p.Prime]
    (S : Type) [CommRing S] [CharP S p] [PerfectRing S p]
    (x : S) [IsAdicComplete (Ideal.span {x}) S] :
    letI : WithIdeal (WittVector p S) :=
      ⟨Ideal.span {(p : WittVector p S), WittVector.teichmuller p x}⟩
    letI := isHuberRing_adicTopology
      (Ideal.span {(p : WittVector p S), WittVector.teichmuller p x})
      (Submodule.fg_span (by simp))
    IsSheafyRing (WittVector p S) := by
  have := CharP.nontrivial_of_char_ne_one (R := S) hp.out.ne_one
  exact Witt.sheafy p x (sheafy_normed p x)

/-- Kedlaya's question, allowing any topologically nilpotent element of
the plus ring. The sheaf condition includes the nonanalytic locus. -/
theorem problem33 (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R]
    [T2Space R] [CharP R p] [IsPerfectoidTateRing p R] (P : Pair R)
    (a : P.plus) (ha : IsTopologicallyNilpotent (a : R)) :
    letI : WithIdeal (WittVector p P.plus) :=
      ⟨Ideal.span {(p : WittVector p P.plus), WittVector.teichmuller p a}⟩
    letI := isHuberRing_adicTopology
      (Ideal.span {(p : WittVector p P.plus), WittVector.teichmuller p a})
      (Submodule.fg_span (by simp))
    IsSheafyRing (WittVector p P.plus) := by
  obtain ⟨b, hb, hperf, hcomp⟩ := plus_data p P ha
  have : b = a := Subtype.ext hb
  subst b
  exact problem33_general p P.plus a

end LocalPerfectoid.ScottishBook
