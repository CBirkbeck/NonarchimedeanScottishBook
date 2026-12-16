module
public import LocalPerfectoid.Questions.Q20.FiniteQuestion
public import LocalPerfectoid.Questions.Q20.TameCyclic
public import LocalPerfectoid.Questions.Q20.Applications
public import LocalPerfectoid.Questions.Q20.TwentyMain

/-! # The characteristic p endpoint of the trace induction -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

include hp in
theorem prime_zero {n : ℕ} (hn : 0 < n) (he : (p:A) * n = 0) : (p:A) = 0 := by
  have : IsReduced A := reduced_of_swan (Laurent.perfectoid_swan (p := p))
  have : IsIntegralPerfectoid p (powerBoundedSubring A) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isIntegralPerfectoid
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨k,rfl⟩ := h
      have hk := Nat.pos_of_mul_pos_left hn
      have hlt := Nat.mul_lt_mul_of_pos_right hp.out.one_lt hk
      rw [one_mul] at hlt
      apply ih k hlt hk
      apply IsNilpotent.eq_zero
      rw [Nat.cast_mul] at he
      exact ⟨2,by rw [pow_two,←mul_assoc,mul_comm ((p:A) * k) (p:A),he,zero_mul]⟩
    · have hu : IsUnit (n:A) := by
        rw [←map_natCast (algebraMap (powerBoundedSubring A) A)]
        exact (Tame.unit_order hn (hp.out.coprime_iff_not_dvd.mpr h).symm).map _
      exact hu.mul_left_inj.mp (he.trans (zero_mul _).symm)

theorem in_char_p (h : (p:A) = 0) (B : Type) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) : Statement p w hw B := by
  unfold Statement
  intro D alg tower integr
  cases subsingleton_or_nontrivial A with
  | inl hA =>
    have h0 : (0:D) = 1 := by
      simpa using congrArg (algebraMap A D) (Subsingleton.elim 0 1)
    have := subsingleton_of_zero_eq_one h0
    obtain ⟨v,hv,hd,_⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := A) (p := p)
    apply completion_of_surjective D w hw v hv hd
    intro x
    exact ⟨0,0,Subtype.ext (Subsingleton.elim _ _)⟩
  | inr _ =>
    have : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h
    exact perfectoid_of_integral_swan p A D (swan B) w hw

end ScottishTwenty.Shell
end
