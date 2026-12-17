module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Algebra.Ring.Ideal

/-! # Transporting density of squares by trace interpolation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

variable {D P B : Type} [CommRing D] [TopologicalSpace D] [CommRing P]
    [TopologicalSpace P] [CommRing B] (q : D →+* B) (g : P →+* B)

/-- The completed trace operator has a common multiplier z. It acts by
multiplication by z on D, and is multiplicative up to the same factor. -/
def Interpolated : Prop :=
  ∃ (z : D) (i : D →+* P) (T : P →+ D),
    Continuous T ∧ q z = 1 ∧ (∀ a, q (T a) = g a) ∧
    (∀ d, T (i d) = d * z) ∧ (∀ x y, T x * T y = z * T (x * y))

/-- The multiplier becomes 1 in the target. This is enough to carry
square density from the perfectoid source to the finite free cover. -/
theorem Interpolated.dense [IsTopologicalRing D] (h : Interpolated q g)
    (hd : ∀ x ∈ RingHom.ker g, x ∈ closure (↑(RingHom.ker g ^ 2) : Set P)) :
    ∀ d ∈ RingHom.ker q, d ∈ closure (↑(RingHom.ker q ^ 2) : Set D) := by
  obtain ⟨z, i, T, hT, hz, hg, hi, hm⟩ := h
  let I := RingHom.ker q
  let J := RingHom.ker g
  have hs : (fun x ↦ z * T x) '' (↑(J ^ 2) : Set P) ⊆ (↑(I ^ 2) : Set D) := by
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ J ^ 2 at hx
    change z * T x ∈ I ^ 2
    rw [pow_two] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      rw [← hm]
      exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr ((hg u).trans hu))
        (RingHom.mem_ker.mpr ((hg v).trans hv))
    · intro u v hu hv
      rw [map_add, mul_add]
      exact add_mem hu hv
  intro d hd'
  have hj : i d ∈ J := RingHom.mem_ker.mpr (by
    rw [← hg, hi, map_mul, RingHom.mem_ker.mp hd', zero_mul])
  have h₁ : z * T (i d) ∈ closure (↑(I ^ 2) : Set D) :=
    closure_mono hs (image_closure_subset_closure_image (continuous_const.mul hT)
      ⟨i d, hd _ hj, rfl⟩)
  have h₂ : d * (1 - z * z) ∈ I ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hd' (RingHom.mem_ker.mpr (by simp only
      [map_sub, map_one, map_mul, hz, one_mul, sub_self]))
  have he : d = z * T (i d) + d * (1 - z * z) := by
    rw [hi, mul_comm z (d * z), mul_assoc, mul_sub, mul_one, add_sub_cancel]
  rw [he, ← Ideal.coe_closure]
  rw [← Ideal.coe_closure] at h₁
  exact add_mem h₁ (show d * (1 - z * z) ∈ (I ^ 2).closure by
    rw [← SetLike.mem_coe, Ideal.coe_closure]
    exact subset_closure h₂)

end ScottishTwenty.Ordinary
end
