module

public import TauCeti.RingTheory.Huber.OpenIdeal
public import TauCeti.RingTheory.Huber.Uniform

/-!
# A common bounded subring for rational fractions

The target Tate ring need not be uniform. The image of the power-bounded
subring of the uniform source is bounded. Adjoining finitely many additional
power-bounded elements preserves this bound up to a fixed factor.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

open TauCeti.Huber

variable {R E : Type*}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] [IsUniform R]
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsTateRing E]
    (f : R →+* E) (hf : Continuous f)

include hf in
theorem exists_lattice_finite {T : Set E} (ht : T.Finite) (hb : ∀ t ∈ T, IsPowerBounded t) :
    ∃ B : Subring E, IsBounded (B : Set E) ∧
      (∀ r : R, IsPowerBounded r → f r ∈ B) ∧ T ⊆ B := by
  let A := (powerBoundedSubring R).map f
  have ha : IsBounded (A : Set E) :=
    (IsUniform.isBounded_powerBoundedSubring (A := R)).image_of_isTateRing hf.continuousAt
  refine ⟨A ⊔ Subring.closure T, isBounded_sup _ _ ha (isBounded_subringClosure ht hb),
    fun r hr ↦ ?_, fun _ ht' ↦ ?_⟩
  · exact (show A ≤ A ⊔ Subring.closure T from le_sup_left)
      (Subring.mem_map.mpr ⟨r, mem_powerBoundedSubring.mpr hr, rfl⟩)
  · exact (show Subring.closure T ≤ A ⊔ Subring.closure T from le_sup_right)
      (Subring.subset_closure ht')

include hf in
theorem exists_lattice {x y : E} (hx : IsPowerBounded x) (hy : IsPowerBounded y) :
    ∃ B : Subring E, IsBounded (B : Set E) ∧
      (∀ r : R, IsPowerBounded r → f r ∈ B) ∧ x ∈ B ∧ y ∈ B := by
  have hb : ∀ t ∈ ({x, y} : Set E), IsPowerBounded t := by
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht'
    · exact hx
    · exact (Set.mem_singleton_iff.mp ht').symm ▸ hy
  obtain ⟨B, hB, hR, hT⟩ := exists_lattice_finite f hf (Set.toFinite _) hb
  exact ⟨B, hB, hR, hT (by simp), hT (by simp)⟩

end LocalPerfectoid.Sparse
