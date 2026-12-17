module
public import LocalPerfectoid.Questions.Q20.WildQuadratic
import Mathlib.Tactic.Ring

/-! # Uniform completion for arbitrary quadratic collisions, including at two -/

@[expose] public section
namespace ScottishTwenty.Wild
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B]
local notation "S" => powerBoundedSubring A
local notation "T" => plus A B
local notation "j" => algebraMap (S) (T)

section
variable [IsPerfectoidTateRing 2 A]

theorem frobenius_two (hu : IsUnit (2 : A)) (hs : SwanSeminormal B)
    (h : ∀ b : T, ∃ a c : S, b ^ 2 = j a * b + j c) :
    ∀ b : T, ∃ y : T, (2 : T) ∣ b - y ^ 2 := by
  obtain ⟨D⟩ := data_of_integral 2 (S)
  have hB : IsUnit (2 : B) := by
    have hh := hu.map (algebraMap A B)
    rwa [map_ofNat] at hh
  have hh : ∀ b : T, Good 2 (j (D.t 7)) b := by
    intro b
    obtain ⟨a, c, hc⟩ := h b
    exact quadratic D j hu hB (Tame.swan_plus hs) hc
  apply Split.change_precision (p := 2) (u := j (D.t 8)) (by simp) _ (2 ^ 7)
  · rw [← map_pow, D.roots 7, ← map_pow]
    have hh' := map_dvd j (D.dvd_t 7)
    rwa [map_natCast, Nat.cast_ofNat] at hh'
  · rw [← map_pow, D.roots 7]
    exact hh

end

variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    [Algebra.IsIntegral A B] (hu : IsUnit (p : A)) (hs : SwanSeminormal B)

include hu hs in
/-- Each integral element can have a different quadratic equation. There
is no condition on its discriminant or its splitting field. -/
theorem perfectoid_quadratic
    (h : ∀ b : T, ∃ a c : S, b ^ 2 = j a * b + j c)
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  rcases hp.out.eq_two_or_odd with he | ho
  · subst p
    obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := 2) (R := A)
    apply completion_of_surjective B w hw v hv hd
    intro x
    obtain ⟨y, hy⟩ := frobenius_two (by simpa using hu) hs h x
    refine ⟨y, dvd_trans ?_ hy⟩
    have hm := map_dvd j hd
    rw [map_pow, map_natCast, Nat.cast_ofNat] at hm
    exact hm
  exact Tame.perfectoid_quadratic hu hs (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)) h w hw

include hu hs in
theorem perfectoid_involution (hi : Function.Injective (algebraMap A B))
    (g : B →ₐ[A] B) (hg : ∀ z, g (g z) = z)
    (hf : ∀ z, g z = z → ∃ a, z = algebraMap A B a)
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  let G := Tame.action g
  have hf' (z : T) (hz : G z = z) : ∃ a : S, z = j a := by
    obtain ⟨a, ha⟩ := hf z.val (congrArg Subtype.val hz)
    have ha' : IsIntegral (S) a := IsIntegral.tower_bot hi (by rw [← ha]; exact z.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨c, Subtype.ext (ha.trans (congrArg (algebraMap A B) hc.symm))⟩
  apply perfectoid_quadratic hu hs _ w hw
  intro b
  have hb : G (G b) = b := Subtype.ext (hg _)
  obtain ⟨a, ha⟩ := hf' (b + G b) (by rw [map_add, hb, add_comm])
  obtain ⟨c, hc⟩ := hf' (-(b * G b)) (by rw [map_neg, map_mul, hb, mul_comm])
  exact ⟨a, c, by rw [← ha, ← hc]; ring⟩

end ScottishTwenty.Wild
end
