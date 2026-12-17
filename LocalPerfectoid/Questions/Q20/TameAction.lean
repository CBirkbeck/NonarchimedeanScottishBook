module
public import LocalPerfectoid.Questions.Q20.TameCyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Uniform completion for tame cyclic actions and quadratic equations -/

@[expose] public section
namespace ScottishTwenty.Tame
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {p m : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B
local notation "j" => algebraMap (S) (T)

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
def action (g : B →ₐ[A] B) : T →ₐ[S] T :=
  ((g.restrictScalars (S)).comp (T).val).codRestrict (T) (fun b ↦
    IsIntegral.map (g.restrictScalars (S)) (show IsIntegral (S) b.val from b.property))

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
lemma action_pow (g : B →ₐ[A] B) (b : T) (n : ℕ) :
    ((action g (A := A))^[n] b).val = g^[n] b.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

variable (hu : IsUnit (p : A)) (hs : SwanSeminormal B)
    (hi : Function.Injective (algebraMap A B)) (g : B →ₐ[A] B)
    (hf : ∀ b : B, g b = b → ∃ a, b = algebraMap A B a)
    [Algebra.IsIntegral A B]

include hu hs hi hf in
/-- The action on B can have fixed points on the spectrum. No Galois
or étale hypothesis is imposed on the extension. -/
theorem perfectoid_cyclic (hm : 0 < m) (hc : m.Coprime p) (hg : ∀ z, g^[m] z = z)
    (ζ : S) (hz : ζ ^ m = 1) (hpz : ∀ i, 0 < i → i < m → IsUnit (ζ ^ i - 1))
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have hu' : IsUnit (m : S) := unit_order hm hc
  have h : ∀ x : T, (action g)^[m] x = x :=
    fun x ↦ Subtype.ext ((action_pow g x m).trans (hg _))
  apply perfectoid_sum hu hs hm hc _ w hw
  apply decompose (action g) h hm hu' ζ hz hpz
  intro x hx
  obtain ⟨a, ha⟩ := hf x.val (congrArg Subtype.val hx)
  have ha' : IsIntegral (S) a := IsIntegral.tower_bot hi (by rw [← ha]; exact x.property)
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
  exact ⟨c, Subtype.ext (ha.trans (congrArg (algebraMap A B) hc.symm))⟩

include hu hs hi hf in
/-- In particular an involution suffices in odd residue characteristic. -/
theorem perfectoid_involution (hc : Nat.Coprime 2 p) (hg : ∀ z, g (g z) = z)
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  apply perfectoid_cyclic hu hs hi g hf (by decide : 0 < 2) hc
    (fun z ↦ hg z) (-1) (by simp) _ w hw
  intro i h₀ h₂
  have h : IsUnit ((2 : ℕ) : S) := unit_order (by decide) hc
  rw [show i = 1 by omega, pow_one, show (-1 : S) - 1 = -((2 : ℕ) : S) by push_cast; ring]
  exact h.neg

include hu hs in
/-- Quadratic equations can vary with the integral element and need not split. -/
theorem perfectoid_quadratic (hc : Nat.Coprime 2 p)
    (h : ∀ b : T, ∃ a c : S, b ^ 2 = j a * b + j c)
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  apply perfectoid_sum hu hs (by decide : 0 < 2) hc _ w hw
  intro b
  obtain ⟨a, c, he⟩ := h b
  have h₂ : IsUnit ((2 : ℕ) : S) := unit_order (by decide) hc
  obtain ⟨v, hv⟩ := h₂.dvd (a := a)
  rw [hv, map_mul, map_natCast, Nat.cast_ofNat] at he
  refine ⟨2, ![j v, b - j v], by simp [Fin.sum_univ_two], ?_⟩
  intro i
  fin_cases i
  · exact ⟨v ^ 2, (map_pow _ _ _).symm⟩
  · refine ⟨c + v ^ 2, ?_⟩
    change (b - j v) ^ 2 = j _
    rw [map_add, map_pow]
    linear_combination he

end ScottishTwenty.Tame
end
