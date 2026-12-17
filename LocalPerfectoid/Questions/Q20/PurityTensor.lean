module
public import LocalPerfectoid.Questions.Q20.RegularPure
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # Descent of a congruence on the algebraic tensor product -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TensorProduct Function
open scoped nonZeroDivisors

variable {R T C : Type} [CommRing R] [CommRing T] [CommRing C] [Algebra R T] [Algebra R C]
  {π t : R} {V : Type} [AddCommGroup V] [Module R V]

local notation "L" => T ⊗[R] C

/-- If the localized tensor difference of the two representatives is
divisible by t on the original lattice, then their congruence descends
after clearing denominators in the second representative. -/
theorem descend_tensor (hf : FlatAt π C) (hr : algebraMap R L π ∈ L⁰)
    (ht : t ∣ π) (X : Type) [CommRing X] [Algebra L X]
    [IsLocalization.Away (algebraMap R L π) X] (f : V →ₗ[R] T) (y : T) (z : X)
    (hc : ∃ b : L, algebraMap L X (y ⊗ₜ[R] (1 : C)) - z = algebraMap L X (algebraMap R L t * b))
    (he : ∃ (m : ℕ) (e : V ⊗[R] C),
      algebraMap L X (algebraMap R L π) ^ m * z = algebraMap L X (f.rTensor C e)) :
    ∃ (m : ℕ) (v : V) (w : T), π ^ m • y = f v + (π ^ m * t) • w := by
  obtain ⟨b, hb⟩ := hc
  obtain ⟨m, e, he⟩ := he
  let d := π ^ m * t
  have h : (π ^ m • y) ⊗ₜ[R] (1 : C) = f.rTensor C e + d • b := by
    apply IsLocalization.injective X (Submonoid.powers_le.mpr hr)
    rw [← smul_tmul', Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul, map_pow,
      map_pow, ← he, show d = π ^ m * t from rfl, map_mul, map_pow, map_mul, map_pow, mul_assoc]
    rw [← mul_add, ← map_mul, ← hb, add_sub_cancel]
  let N := LinearMap.range f ⊔ multiples d T
  have hd (a : T ⧸ N) : d • a = 0 := by
    obtain ⟨a, rfl⟩ := N.mkQ_surjective a
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (le_sup_right (a := LinearMap.range f)) (multiples_mem.mpr ⟨a, rfl⟩)
  have hn : π ^ (m + 1) = d * (Classical.choose ht) := by
    rw [pow_succ, show d = π ^ m * t from rfl, mul_assoc, ← Classical.choose_spec ht]
  have hi := hf.pure (M := T ⧸ N) ⟨m + 1, fun x ↦ by rw [hn, mul_smul, hd]⟩
  have hq : N.mkQ (π ^ m • y) = 0 := by
    apply hi
    have h₁ : N.mkQ.comp f = 0 := by
      ext a
      rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact (le_sup_left (b := multiples d T)) (LinearMap.mem_range_self f a)
    have h₂ : d • (N.mkQ.rTensor C b) = 0 := by
      clear hb h
      induction b with
      | tmul n c => rw [LinearMap.rTensor_tmul, smul_tmul', hd, zero_tmul]
      | add x y hx hy => rw [map_add, smul_add, hx, hy, add_zero]
    change N.mkQ (π ^ m • y) ⊗ₜ[R] (1 : C) = (0 : T ⧸ N) ⊗ₜ[R] (1 : C)
    rw [zero_tmul, ← LinearMap.rTensor_tmul, h, map_add, map_smul, h₂, add_zero,
      ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, h₁, LinearMap.rTensor_zero, LinearMap.zero_apply]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨x, ⟨v, rfl⟩, w, hw, he⟩ := Submodule.mem_sup.mp hq
  obtain ⟨w, rfl⟩ := multiples_mem.mp hw
  exact ⟨m, v, w, he.symm⟩

end ScottishTwenty.Purity
end
