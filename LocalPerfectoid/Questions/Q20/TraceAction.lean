module
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-! # The group trace and its compatibility with quotients -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Function MulSemiringAction

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]

theorem trace [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hi : Injective (algebraMap A B)) :
    ∃ t : B →ₗ[A] A, ∀ x, algebraMap A B (t x) = ∑ g : G, g • x := by
  have hf (x : B) (h : G) : h • (∑ g : G, g • x) = ∑ g : G, g • x := by
    simp only [Finset.smul_sum, ← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g ↦ g • x)
  choose f h using fun x ↦ Algebra.IsInvariant.isInvariant (A := A) _ (hf x)
  refine ⟨⟨⟨f, fun x y ↦ hi ?_⟩, fun a x ↦ hi ?_⟩, h⟩
  · change algebraMap A B (f (x + y)) = algebraMap A B (f x + f y)
    simp only [map_add, h, smul_add, Finset.sum_add_distrib]
  · change algebraMap A B (f (a • x)) = algebraMap A B (a * f x)
    rw [map_mul, h, h, ← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ smul_comm g a x

variable {R D : Type} [CommRing R] [CommRing D] [Algebra R D]
    (φ : A →+* R) (j : B →+* D)
    (hc : ∀ a : A, j (algebraMap A B a) = algebraMap R D (φ a))

include hc in
theorem trace_map [MulSemiringAction G D] (he : ∀ g : G, ∀ x, j (g • x) = g • j x)
    (hi : Injective (algebraMap R D)) {t : B →ₗ[A] A} {t' : D →ₗ[R] R}
    (ht : ∀ x, algebraMap A B (t x) = ∑ g : G, g • x)
    (ht' : ∀ x, algebraMap R D (t' x) = ∑ g : G, g • x) (x : B) : φ (t x) = t' (j x) := by
  apply hi
  simp only [← hc, ht, ht', map_sum, he]

include hc in
theorem span_map (hj : Surjective j) {ι : Type} {b : ι → B}
    (hb : Submodule.span A (Set.range b) = ⊤) :
    Submodule.span R (Set.range (j ∘ b)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨y, rfl⟩ := hj x
  have hy : y ∈ Submodule.span A (Set.range b) := by rw [hb]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, map_mul, hc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hx

omit [Fintype G] [MulSemiringAction G B] in
lemma action (f : G → B →+* B) (h1 : ∀ x, f 1 x = x)
    (hm : ∀ g h x, f (g * h) x = f g (f h x)) :
    ∃ _ : MulSemiringAction G B, ∀ g : G, ∀ x : B, g • x = f g x :=
  ⟨{ smul := fun g x ↦ f g x
     one_smul := h1
     mul_smul := hm
     smul_zero := fun g ↦ map_zero (f g)
     smul_add := fun g ↦ map_add (f g)
     smul_one := fun g ↦ map_one (f g)
     smul_mul := fun g ↦ map_mul (f g) }, fun _ _ ↦ rfl⟩

end ScottishTwenty.Shell
end
