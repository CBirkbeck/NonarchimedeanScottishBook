module
public import LocalPerfectoid.Questions.Q15.Reduce
public import TauCeti.RingTheory.AdicCompletion.Pi

/-! # A common sublattice in all finite-level images

For coherence a single row suffices. Divide out its common power of π.
If a=f(b) has nonzero reduction, the correction x ↦ a x − f(x) b maps
the whole source into the exact kernel. On reductions of approximate
solutions the correction is just scalar multiplication by the image of a.
-/

@[expose] public section
noncomputable section
namespace ScottishFifteen

variable {A V : Type} [CommRing A] [CommRing V] {n : ℕ} (π : A)
    (hr : π ∈ nonZeroDivisors A)

include hr in
theorem primitive [IsHausdorff (Ideal.span {π}) A]
    (f : (Fin n → A) →ₗ[A] A) (hf : f ≠ 0) :
    ∃ g : (Fin n → A) →ₗ[A] A, f.ker = g.ker ∧ ∃ b, ¬π ∣ g b := by
  classical
  have hex : ∃ k : ℕ, ∃ b, ¬π ^ (k + 1) ∣ f b := by
    by_contra! h
    apply hf
    refine LinearMap.ext fun x ↦ IsHausdorff.haus (I := Ideal.span {π}) inferInstance (f x) ?_
    intro i
    rw [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top]
    exact Ideal.mem_span_singleton.mpr ((pow_dvd_pow π (Nat.le_succ i)).trans (h i x))
  let k := Nat.find hex
  have hd (x) : π ^ k ∣ f x := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero]; exact one_dvd _
    · by_contra hn
      apply Nat.find_min hex (show k - 1 < k by omega)
      exact ⟨x, by rwa [Nat.sub_add_cancel h]⟩
  choose u hu using hd
  let g : (Fin n → A) →ₗ[A] A := {
    toFun := u
    map_add' := fun x y ↦ by
      apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem hr k)).mp
      rw [mul_add, ← hu, ← hu, ← hu, map_add]
    map_smul' := fun a x ↦ by
      apply (mul_cancel_left_mem_nonZeroDivisors (pow_mem hr k)).mp
      change π ^ k * u (a • x) = π ^ k * (a * u x)
      rw [mul_left_comm, ← hu, ← hu, map_smul, smul_eq_mul] }
  obtain ⟨b, hb⟩ := Nat.find_spec hex
  refine ⟨g, ?_, b, ?_⟩
  · ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hu]
    exact (show π ^ k * u x = 0 ↔ u x = 0 by
      simpa only [mul_zero] using (mul_cancel_left_mem_nonZeroDivisors
        (x := u x) (y := 0) (pow_mem hr k)))
  rintro ⟨c, he⟩
  apply hb
  exact ⟨c, by change f b = π ^ (k + 1) * c; rw [hu, pow_succ, mul_assoc]; exact congrArg _ he⟩

variable (φ : A →+* V) [RingHomSurjective φ] (f : (Fin n → A) →ₗ[A] A)

theorem common_lattice (s : ℕ) (b : Fin n → A)
    (hφ : ∀ x : A, φ x = 0 ↔ π ∣ x) (x : Fin n → V) (hx : x ∈ layers φ π f 0) :
    φ (f b) • x ∈ layers φ π f s := by
  obtain ⟨y, hy, rfl⟩ := (mem_layers φ π f 0 x).mp hx
  have h : φ (f y) = 0 := (hφ _).mpr (by simpa using hy)
  refine (mem_layers φ π f s _).mpr ⟨f b • y - f y • b, ?_, ?_⟩
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    exact dvd_zero _
  rw [map_sub, map_smulₛₗ, map_smulₛₗ, h, zero_smul, sub_zero]

end ScottishFifteen
end
