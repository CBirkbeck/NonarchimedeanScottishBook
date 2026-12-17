module

public import LocalPerfectoid.Questions.Q25.ApproxContract
public import TauCeti.RingTheory.Affinoid.Japanese

/-! # Uniform cancellation in a reduced affinoid algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsReduced A]
    (hA : IsAffinoidAlgebra K A) (p : ℕ) [hp : Fact p.Prime] [CharP A p]

include hA in
/-- Choose the depth before choosing any clearing denominator.
This is where singularities of the affinoid are taken into account. -/
theorem height :
    ∃ e : ℕ, ∀ h ∈ nonZeroDivisors A, ∀ x y : A,
      h ^ (p ^ e) * x = y ^ (p ^ e) → ∃ z, x = z ^ p := by
  let B := Localization (nonZeroDivisors A)
  let ι := algebraMap A B
  have hi : Injective ι := IsLocalization.injective B le_rfl
  have : CharP B p := charP_of_injective_ringHom hi p
  have := hA.isNoetherianRing
  have := hA.finite_integralClosure_of_isLocalization (nonZeroDivisors A) B
  obtain ⟨e, he⟩ := Components.uniform_height (D := A) (S := B) p
  refine ⟨e + 1, fun h hh x y hxy ↦ ?_⟩
  have hu : IsUnit (ι h) := IsLocalization.map_units B (⟨h, hh⟩ : nonZeroDivisors A)
  let z := (↑hu.unit⁻¹ : B) * ι y
  have hz : ι h * z = ι y := by
    unfold z
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have hx : ι x = z ^ (p ^ (e + 1)) := by
    apply (hu.pow (p ^ (e + 1))).mul_left_cancel
    rw [← mul_pow, hz, ← map_pow, ← map_pow, ← map_mul, hxy]
  obtain ⟨b, hb⟩ := he z (e + 1) ⟨x, hx⟩
  exact ⟨b, hi (by rw [hx, map_pow, hb, ← pow_mul, pow_succ])⟩

end ScottishTwentyFive.Eventual.EqualChar
end
