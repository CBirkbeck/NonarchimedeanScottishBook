module

public import LocalPerfectoid.Questions.Q32.Desc32Base
import Mathlib.Algebra.Module.SnakeLemma

/-!
# Algebraic induction for Problem 32

A double application of the snake lemma avoids a mapping cone on a free
resolution. Suppose a quotient of T has a presentation by two modules
induced from S. If the first arrow is injective after base change to D and
D is S-flat, then the defining ideal of the quotient tensors injectively
into D over T.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Desc32
open TensorProduct Topology

variable {S T : Type} [CommRing S] [CommRing T]

section Square
variable {U V W A B C : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module T U] [Module T V] [Module T W] [Module T A] [Module T B] [Module T C]

/-- The injectivity part of the snake lemma for a tensor diagram. -/
theorem tensor_square (f : U →ₗ[T] V) (g : V →ₗ[T] W) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (i : A →ₗ[T] B) (j : B →ₗ[T] C)
    (hij : Function.Exact i j) (hj : Function.Surjective j)
    (hi : Function.Injective (i.rTensor W)) (hf : Function.Injective (f.lTensor B)) :
    Function.Injective (f.lTensor C) := by
  have := SnakeLemma.exact_δ'_left (i.rTensor U) (i.rTensor V) (i.rTensor W)
    (f.lTensor A) (g.lTensor A) (lTensor_exact A hfg hg) (f.lTensor B) (g.lTensor B)
    (lTensor_exact B hfg hg) (by simp) (by simp) (K₃ := Unit) 0 (by simpa using hi)
    (j.rTensor U) (rTensor_exact _ hij hj) (j.rTensor V) (rTensor_exact _ hij hj)
    (LinearMap.lTensor_surjective A hg) hf (f.lTensor C) (by simp)
    (LinearMap.rTensor_surjective _ hj)
  rw [Subsingleton.elim (SnakeLemma.δ' ..) 0] at this
  simpa using this

end Square

section Induction

variable [Algebra S T]

theorem injective_induced {N Q : Type} [AddCommGroup N] [AddCommGroup Q]
    [Module T N] [Module T Q] [Module S N] [Module S Q]
    [IsScalarTower S T N] [IsScalarTower S T Q]
    (M : Type) [AddCommGroup M] [Module S M] (k : N →ₗ[T] Q)
    (hk : Function.Injective ((k.restrictScalars S).rTensor M)) :
    Function.Injective (k.lTensor (T ⊗[S] M)) := by
  apply (k.lTensor_inj_iff_rTensor_inj _).mpr
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange S T T N M
  let d := TensorProduct.AlgebraTensorModule.cancelBaseChange S T T Q M
  have h (z : N ⊗[T] (T ⊗[S] M)) :
      d (k.rTensor (T ⊗[S] M) z) = (k.restrictScalars S).rTensor M (e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul y w =>
      induction w using TensorProduct.inductionOn with
      | tmul a b => simp [e,d]
      | add _ _ hx hy => rw [tmul_add,map_add,map_add,hx,hy,map_add,map_add]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  intro x y hxy
  apply e.injective
  apply hk
  rw [← h, ← h,hxy]

private theorem tor_aux {D : Type} [AddCommGroup D] [Module T D] [Module S D]
    [IsScalarTower S T D] [Module.Flat S D]
    {Q : Type} [AddCommGroup Q] [Module T Q] [Module S Q] [IsScalarTower S T Q]
    [Module.Flat T Q] (π : Q →ₗ[T] D) (hπ : Function.Surjective π)
    (J : Ideal T) {M : Type} [AddCommGroup M] [Module S M]
    (f : T ⊗[S] M →ₗ[T] T ⊗[S] M) (g : T ⊗[S] M →ₗ[T] T ⧸ J)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    (hf : Function.Injective (f.rTensor D)) :
    Function.Injective (J.subtype.rTensor D) := by
  let N := LinearMap.ker π
  have hN : Function.Exact N.subtype π := LinearMap.exact_subtype_ker_map π
  have h₀ : Function.Injective (N.subtype.lTensor (T ⊗[S] M)) := by
    refine injective_induced (S := S) M N.subtype ?_
    apply (LinearMap.lTensor_inj_iff_rTensor_inj M _).mp
    exact LinearMap.lTensor_injective_of_exact_of_flat (π.restrictScalars S) hπ
      (N.subtype.restrictScalars S) N.subtype_injective hN M
  have h₁ := tensor_square (T := T) (U := N) (V := Q) (W := D) N.subtype π hN hπ f g hex hg hf h₀
  apply (J.subtype.lTensor_inj_iff_rTensor_inj D).mp
  exact tensor_square (T := T) (A := N) (B := Q) (C := D) J.subtype J.mkQ
    (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective
    N.subtype π hN hπ ((N.subtype.lTensor_inj_iff_rTensor_inj _).mp h₁)
    (Module.Flat.lTensor_preserves_injective_linearMap _ J.subtype_injective)

theorem tor_induction {D : Type} [AddCommGroup D] [Module T D] [Module S D]
    [IsScalarTower S T D] [Module.Flat S D]
    (J : Ideal T) {M : Type} [AddCommGroup M] [Module S M]
    (f : T ⊗[S] M →ₗ[T] T ⊗[S] M) (g : T ⊗[S] M →ₗ[T] T ⧸ J)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    (hf : Function.Injective (f.rTensor D)) :
    Function.Injective (J.subtype.rTensor D) := by
  let Q := D →₀ T
  let π : Q →ₗ[T] D := Finsupp.linearCombination T fun d => d
  have hπ : Function.Surjective π := Finsupp.linearCombination_surjective _ Function.surjective_id
  exact tor_aux (S := S) π hπ J f g hex hg hf

theorem closed_induction {D : Type} [CommRing D] [Algebra T D] [Algebra S D]
    [IsScalarTower S T D] [Module.Flat S D] [TopologicalSpace D]
    (J : Ideal T) {M : Type} [AddCommGroup M] [Module S M]
    (f : T ⊗[S] M →ₗ[T] T ⊗[S] M) (g : T ⊗[S] M →ₗ[T] T ⧸ J)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    [TopologicalSpace ((T ⊗[S] M) ⊗[T] D)]
    (hcont : ∀ e : T ⊗[S] M, Continuous fun z : D => e ⊗ₜ[T] z)
    (hf : IsClosedEmbedding (f.rTensor D)) :
    IsClosed (J.map (algebraMap T D) : Set D) ∧ Function.Injective (J.subtype.rTensor D) := by
  refine ⟨?_, tor_induction J f g hex hg hf.injective⟩
  obtain ⟨e,he⟩ := hg 1
  convert hf.isClosed_range.preimage (hcont e) using 1
  ext z
  change z ∈ J.map (algebraMap T D) ↔ e ⊗ₜ[T] z ∈ Set.range (f.rTensor D)
  rw [← rTensor_exact D hex hg, LinearMap.rTensor_tmul,he,tmul_zero_iff]

end Induction

end LocalPerfectoid.ScottishBook.Desc32
