module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-! # Finite free covers and finite generation of the relation ideal -/

@[expose] public section

namespace ScottishTwenty.Ordinary

/-- Every finite algebra is an algebra quotient of a finite free algebra.
Mathlib constructs the cover by adjoining a root of one monic equation
for each generator. -/
theorem free_cover (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (_ : Module.Finite A D)
      (_ : Module.Free A D) (f : D →ₐ[A] B), Function.Surjective f := by
  obtain ⟨D, _, _, _, _, _, f, hf⟩ := Module.Finite.exists_free_surjective A B
  exact ⟨D, _, _, inferInstance, inferInstance, f, hf⟩

/-- Finite presentation of the target as a module gives a finitely
generated kernel ideal for any surjection from a finite algebra. -/
theorem cover_kernel_fg {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    [Algebra A B] [Algebra A D] [Module.Finite A D] [Module.FinitePresentation A B]
    (f : D →ₐ[A] B) (hf : Function.Surjective f) : (RingHom.ker f.toRingHom).FG := by
  apply Submodule.FG.of_restrictScalars A
  exact Module.FinitePresentation.fg_ker f.toLinearMap hf

/-- A finite module presentation gives a finite free algebra cover with a
finitely generated kernel ideal. -/
theorem free_cover_fg (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FinitePresentation A B] :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (_ : Module.Finite A D)
      (_ : Module.Free A D) (f : D →ₐ[A] B),
      Function.Surjective f ∧ (RingHom.ker f.toRingHom).FG := by
  obtain ⟨D, _, _, _, _, f, hf⟩ := free_cover A B
  exact ⟨D, _, _, inferInstance, inferInstance, f, hf, cover_kernel_fg f hf⟩

end ScottishTwenty.Ordinary
