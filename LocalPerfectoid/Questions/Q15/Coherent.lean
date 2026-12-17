module
public import LocalPerfectoid.Questions.Q15.Kernel

/-! # Coherence along a regular element via bounded chains -/

@[expose] public section
namespace ScottishFifteen

open TauCeti

/-- Coherence with no completeness hypothesis on the residue ring.
Completeness in the source is for the principal adic topology. -/
theorem coherent {A V : Type} [CommRing A] [CommRing V] [IsCoherentRing V]
    (π : A) (hr : π ∈ nonZeroDivisors A) [IsAdicComplete (Ideal.span {π}) A]
    (φ : A →+* V) (hs : Function.Surjective φ) (hφ : ∀ x, φ x = 0 ↔ π ∣ x)
    (hb : BoundedChains V) : IsCoherentRing A := by
  have : RingHomSurjective φ := ⟨hs⟩
  refine Module.isCoherent_iff_forall_fg_ker.mpr ⟨inferInstance, fun n f ↦ ?_⟩
  by_cases hf : f = 0
  · rw [hf, LinearMap.ker_zero]
    exact Module.Finite.fg_top
  obtain ⟨g, hg, b, hb'⟩ := primitive π hr f hf
  have hd : φ (g b) ≠ 0 := fun h ↦ hb' ((hφ _).mp h)
  obtain ⟨hfin, hcos⟩ := hb (layers φ π g) (layers_anti φ π g) (layers_fg φ π g hr hφ)
    _ hd (fun i ↦ common_lattice π φ g i b hφ)
  rw [hg]
  apply ker_fg π g φ hr hφ
  rw [exact_image π g φ hr hφ (closed_row π g φ hr hφ hcos)]
  exact hfin

end ScottishFifteen
