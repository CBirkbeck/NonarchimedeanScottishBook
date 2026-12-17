module
public import LocalPerfectoid.Questions.Q20.CycloPerfect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Ramification index of the cyclotomic parameter in the integral lattice -/

@[expose] public section
namespace ScottishTwenty.Cyclo
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {p : ℕ} [hp : Fact p.Prime] {S : Type} [CommRing S]

lemma associated [IsIntegralPerfectoid p S] (ζ : S) (hz : ζ ^ p = 1)
    (hr : IsLeftRegular (ζ - 1)) : Associated ((ζ - 1) ^ (p - 1)) (p : S) := by
  let t := ζ - 1
  obtain ⟨c, hc⟩ := Kummer.binomial hp.out 1 t
  rw [show 1 + t = ζ by unfold t; ring, hz, one_pow, one_pow] at hc
  have h : (p : S) * (-(1 + t * c)) = t ^ (p - 1) := by
    apply hr
    change t * ((p : S) * (-(1 + t * c))) = t * t ^ (p - 1)
    rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
    linear_combination hc
  have he : t ∈ (⊥ : Ideal S).jacobson := by
    apply Ideal.isRadical_jacobson _
    refine ⟨p - 1, ?_⟩
    rw [Ideal.jacobson_bot]
    exact IsAdicComplete.le_jacobson (Ideal.span {(p : S)})
      (Ideal.mem_span_singleton.mpr ⟨_, h.symm⟩)
  have hu : IsUnit (1 + t * c) := by
    rw [add_comm]
    rw [Ideal.jacobson_bot] at he
    exact Ring.mem_jacobson_iff.mp he c
  exact Associated.symm ⟨hu.neg.unit, h⟩

variable (p) {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A]
local notation "E" => Ext p A
local notation "L" => plus A (E)

theorem parameter_exists [Nontrivial A] (hu : IsUnit (p : A)) :
    ∃ ζ : L, ζ ^ p = 1 ∧ Associated ((ζ - 1) ^ (p - 1)) (p : L) := by
  have := integral p hu
  have hz : root p A ∈ L := IsIntegral.of_pow hp.out.pos (by
    rw [pow]; exact isIntegral_one)
  let ζ : L := ⟨_, hz⟩
  have he : ζ ^ p = 1 := Subtype.ext (pow p A)
  refine ⟨ζ, he, associated ζ he ?_⟩
  have h : IsUnit (root p A - 1) := isUnit_of_dvd_unit (dvd p A) (by
    rw [← map_natCast (algebraMap A (E))]; exact hu.map _)
  intro a b hab
  exact Subtype.ext (h.mul_right_inj.mp (congrArg Subtype.val hab))

end ScottishTwenty.Cyclo
end
