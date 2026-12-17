module
public import LocalPerfectoid.Questions.Q20.TraceTensor

/-! # The fixed ring after arbitrary scalar extension inverting the group order -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Function MulSemiringAction

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]

open TensorProduct
variable [SMulCommClass G A B] (S : Type) [CommRing S] [Algebra A S]
local notation "T" => S ⊗[A] B

variable [Algebra.IsInvariant A B G] (hi : Injective (algebraMap A B))

include hi in
lemma tensor_faithful (hu : IsUnit (Fintype.card G : S)) :
    Injective (algebraMap S (T)) := by
  obtain ⟨t, ht⟩ := trace G hi
  have ht1 : t 1 = Fintype.card G := by
    apply hi
    simp only [ht, MulSemiringAction.smul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, map_natCast]
  let l := (AlgebraTensorModule.rid A S S).toLinearMap.comp (t.baseChange S)
  have hl (s : S) : l (algebraMap S (T) s) = Fintype.card G * s := by
    change t 1 • s = _
    rw [ht1, Algebra.smul_def, map_natCast]
  intro s t h
  apply hu.mul_right_inj.mp
  rw [← hl, ← hl, h]

include hi in
theorem open_fixed (hu : IsUnit (Fintype.card G : S)) :
    ∃ (_ : MulSemiringAction G (T)) (_ : SMulCommClass G S (T)) (_ : Algebra.IsInvariant S (T) G),
      Injective (algebraMap S (T)) ∧
      ∀ (g : G) (s : S) (b : B), g • (s ⊗ₜ[A] b) = s ⊗ₜ[A] (g • b) := by
  obtain ⟨t, ht⟩ := trace G hi
  obtain ⟨act, hc, l, hl, he, _⟩ := trace_base G ht S
  refine ⟨act, hc, ?_, tensor_faithful G S hi hu, he⟩
  constructor
  intro x hx
  let s := l x
  have hs := hl x
  obtain ⟨a, ha⟩ := hu.dvd (a := s)
  refine ⟨a, (hu.map (algebraMap S (T))).mul_right_inj.mp ?_⟩
  rw [← map_mul, ← ha, hs, map_natCast]
  simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ScottishTwenty.Shell
end
