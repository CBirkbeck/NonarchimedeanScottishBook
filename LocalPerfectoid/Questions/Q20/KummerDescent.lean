module

public import LocalPerfectoid.Questions.Q20.CyclicRadical
public import LocalPerfectoid.Questions.Q20.PrimeSplit

/-! # Swan descent for cyclic radical presentations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Descent AdjoinRoot

variable {A B : Type} [CommRing A] [Nontrivial A] [CommRing B] [Algebra A B]
    {p : ℕ} [Fact p.Prime] {ζ : A} (hζ : ζ ^ p = 1) (hunit : IsUnit (ζ - 1))

include hζ hunit in
theorem radical_split {b : B} {a : A} (hb : b ^ p = algebraMap A B a) :
    Split (A := A) p b := by
  obtain ⟨hint, hi, g, _, _, hg, hf, hx⟩ := Kummer.cyclic hζ hunit a
  exact ⟨_, _, _, hint, g, p, _, X ^ p - C a, hi, hg, hf, by
    rw [map_sub, map_pow, aeval_X, aeval_C, hb, sub_self], hx⟩

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Algebra.IsIntegral A B] (hu : IsUnit (p : A)) (hs : SwanSeminormal B)

include hu hs hζ hunit in
theorem radical_monogenic (b : B) (h : Surjective (aeval (R := A) b))
    {a : A} (hb : b ^ p = algebraMap A B a)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨hint, hi, g, _, _, hg, hf, hx⟩ := Kummer.cyclic hζ hunit a
  exact monogenic hu hs hi g hg hf b h (X ^ p - C a) (by
    rw [map_sub, map_pow, aeval_X, aeval_C, hb, sub_self]) _ hx w hw

end ScottishTwenty.Envelope
end
