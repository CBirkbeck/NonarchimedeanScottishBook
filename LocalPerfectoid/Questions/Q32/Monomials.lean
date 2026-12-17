module

public import LocalPerfectoid.Questions.Q32.Leading

/-! # Weighted monomial expansions and their projections -/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Weighted
variable {I A B : Type*} [AddCommMonoid I] [NormedCommRing A] [NormedCommRing B]

/-- A weighted series presentation with the projection to each monomial.
The coefficient norm is independent of the weight. -/
structure Expansion (f : A →+* B) (T : I → B) where
  zero : T 0 = 1
  add : ∀ i j, T (i + j) = T i * T j
  norm : ∀ a i, ‖f a * T i‖ = ‖a‖ * ‖T i‖
  proj : I → B →+ B
  bound : ∀ i x, ‖proj i x‖ ≤ ‖x‖
  same : ∀ i a, proj i (f a * T i) = f a * T i
  other : ∀ i j a, i ≠ j → proj j (f a * T i) = 0
  expansion : ∀ x : B, ∃ a : I → A, HasSum (fun i ↦ f (a i) * T i) x

namespace Expansion
variable {f : A →+* B} {T : I → B} (E : Expansion f T)

include E in
theorem nsmul (n : ℕ) (i : I) : T (n • i) = T i ^ n := by
  induction n with
  | zero => rw [zero_smul, E.zero, pow_zero]
  | succ n ih => rw [succ_nsmul, E.add, ih, pow_succ]

def grading (hA : IsPowMul (‖·‖ : A → ℝ))
    (hw : ∀ i (n : ℕ), 0 < n → ‖T i ^ n‖ = ‖T i‖ ^ n) : Grading I B where
  part i := {x | ∃ a, x = f a * T i}
  one := ⟨1, by rw [map_one, E.zero, mul_one]⟩
  mul := by
    rintro i j _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by rw [map_mul, E.add, mul_mul_mul_comm]⟩
  proj := E.proj
  bound := E.bound
  same := by rintro i _ ⟨a, rfl⟩; exact E.same i a
  other := by rintro i j _ ⟨a, rfl⟩ h; exact E.other i j a h
  power := by
    rintro i _ ⟨a, rfl⟩ n hn
    rw [mul_pow, ← map_pow, ← E.nsmul, E.norm, E.norm, E.nsmul, hw i n hn,
      show ‖a ^ n‖ = ‖a‖ ^ n from hA a hn, mul_pow]

variable (hA : IsPowMul (‖·‖ : A → ℝ)) (hw : ∀ i (n : ℕ), 0 < n → ‖T i ^ n‖ = ‖T i‖ ^ n)
variable [NormOneClass B] [IsUltrametricDist B] [LinearOrder I] [IsOrderedCancelAddMonoid I]

include E hA hw in
theorem norm_and_expansion :
    IsPowMul (‖·‖ : B → ℝ) ∧
    ∀ x : B, ∃ a : I → A, HasSum (fun i ↦ f (a i) * T i) x ∧
      ∀ i, ‖a i‖ * ‖T i‖ ≤ ‖x‖ := by
  let G := E.grading hA hw
  constructor
  · apply G.isPowMul
    intro x
    obtain ⟨a, ha⟩ := E.expansion x
    exact ⟨_, fun i ↦ ⟨a i, rfl⟩, ha⟩
  intro x
  obtain ⟨a, ha⟩ := E.expansion x
  refine ⟨a, ha, fun i ↦ ?_⟩
  rw [← E.norm]
  exact G.term_le (fun j ↦ ⟨a j, rfl⟩) ha i

end Expansion
end ScottishThirtyTwo.Weighted
end
