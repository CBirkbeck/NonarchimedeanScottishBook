module

public import LocalPerfectoid.Shared.Finiteness
public import TauCeti.RingTheory.Perfectoid.PerfectRing
import TauCeti.RingTheory.Huber.Perfect
import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Bounded families and inverse Frobenius

On a complete perfect Tate ring of characteristic `p`, the inverse of Frobenius is
a continuous ring homomorphism. It therefore carries any bounded family to a bounded
family, without choosing a norm or requiring the index type to be finite.
-/

@[expose] public section

open TauCeti.Huber

namespace LocalPerfectoid.ScottishBook

/-- A bounded family of elements of a complete perfect Tate ring admits a bounded
family of `p`-th roots. -/
theorem boundedRoots (p : ℕ) [Fact p.Prime] {A I : Type*} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsUniform A] [CharP A p] [PerfectRing A p]
    (a : I → A) (ha : IsBounded (Set.range a)) :
    ∃ b : I → A, IsBounded (Set.range b) ∧ ∀ i, b i ^ p = a i := by
  have hc : Continuous (frobeniusEquiv A p).symm :=
    (frobeniusEquiv A p).toEquiv.continuous_symm_iff.mpr (isOpenMap_frobenius p)
  refine ⟨(frobeniusEquiv A p).symm ∘ a, ?_,
    fun i => (frobeniusEquiv A p).apply_symm_apply (a i)⟩
  rw [Set.range_comp]
  exact ha.image_of_isTateRing (f := (frobeniusEquiv A p).symm.toRingHom) hc.continuousAt

end LocalPerfectoid.ScottishBook
