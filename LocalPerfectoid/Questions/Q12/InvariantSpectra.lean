module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Invariant.Quotient

/-!
# Scottish Book 12. Finite group quotients of Cont and Spa

For Cont use the smallest ring of integral elements upstairs. Its intersection
with the fixed ring suffices downstairs because each continuous valuation
extends to a continuous valuation upstairs. In particular we do not need
an identification of these two minimal rings. The Spa quotient theorem
is due to Hansen, as formalised in Tau Ceti.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology

noncomputable section
set_option maxHeartbeats 1200000

variable (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  (G : Type*) [Group G] [Finite G] [MulSemiringAction G A] [ContinuousConstSMul G A]

def minimalPair : Pair A :=
  ⟨plusClosure ∅, isRingOfIntegralElements_plusClosure (Set.empty_subset _)⟩

theorem spa_minimalPair : spa (minimalPair A).plus = cont A := by
  ext x
  change x ∈ spa (plusClosure (∅ : Set A)) ↔ _
  simp only [mem_spa_plusClosure_iff, Set.notMem_empty, IsEmpty.forall_iff, implies_true,
    and_true, mem_cont_iff]

instance minimalPair_invariant : IsInvariantSubring G (minimalPair A).plus where
  smul_mem g {x} hx := by
    have h := map_plusClosure_le (f := MulSemiringAction.toRingHom G A g)
      (continuous_const_smul g) (∅ : Set A)
    rw [Set.image_empty] at h
    exact h (Subring.mem_map.mpr ⟨x, hx, rfl⟩)

theorem spa_invariant_minimalPair :
    spa (invariantPair G (minimalPair A)).plus = cont (FixedPoints.subring A G) := by
  refine Set.Subset.antisymm (spa_subset_cont _) fun x hx => ?_
  have hi : IsInducing (algebraMap (FixedPoints.subring A G) A) := by
    rw [Algebra.algebraMap_ofSubring]
    exact IsInducing.subtypeVal
  obtain ⟨y, hy, rfl⟩ := surjOn_comap_algebraMap_cont_of_isInvariant G hi hx
  rw [← spa_minimalPair] at hy
  have h := ((invariantPair.inclusion G (minimalPair A)).spaComap ⟨y,hy⟩).property
  rw [Pair.Hom.spaComap_val, invariantPair.toRingHom_inclusion] at h
  exact h

/-- Problem 12, adic spectrum. The formula specifies the natural map on every orbit. -/
theorem problem12_spa (P : Pair A) [IsInvariantSubring G P.plus] :
    ∃ e : MulAction.orbitRel.Quotient G (spa P.plus) ≃ₜ spa (invariantPair G P).plus,
      ∀ x : spa P.plus, (e (Quotient.mk _ x)).val =
        comap (algebraMap (FixedPoints.subring A G) A) x.val := by
  refine ⟨invariantSpectrumHomeomorph G P, fun x => ?_⟩
  rw [invariantSpectrumHomeomorph_mk, Pair.Hom.spaComap_val, invariantPair.toRingHom_inclusion]

/-- Problem 12, continuous spectrum. The action is specified on the underlying
valuation classes and restriction gives the homeomorphism for the quotient topology. -/
theorem problem12_cont :
    ∃ (_act : MulAction G ↥(cont A)), (∀ (g : G) (x : cont A), (g • x).val = g • x.val) ∧
      ContinuousConstSMul G ↥(cont A) ∧
      ∃ e : MulAction.orbitRel.Quotient G (cont A) ≃ₜ cont (FixedPoints.subring A G),
        ∀ x : cont A, (e (Quotient.mk _ x)).val =
          comap (algebraMap (FixedPoints.subring A G) A) x.val := by
  rw [← spa_minimalPair A, ← spa_invariant_minimalPair A G]
  exact ⟨inferInstance, fun g x => val_smul g x, inferInstance, problem12_spa A G _⟩

end
end LocalPerfectoid.ScottishBook
