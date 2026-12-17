module
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
import TauCeti.AlgebraicGeometry.AdicSpace.Cont.DominatingUnit
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-! # Cutting off a denominator upstairs

For a continuous map from a Huber ring to a Tate ring, the inverse image of
a rational subset may have no uniform lower bound on the denominator. We
add a power of a pseudo-uniformizer among its numerators. The resulting
rational opens increase to the entire inverse image, at all valuation ranks.
-/

@[expose] public section
namespace ScottishThirtyThree

open TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open scoped Classical

variable {A C : Type*} [CommRing A] [CommRing C]

/-- Adjoin the cutoff to the images of the original numerators. -/
noncomputable def cutNum (φ : A →+* C) (t : C) (N : ℕ) (T : Finset A) : Finset C :=
  insert (t ^ N) (T.image φ)

variable [TopologicalSpace C]

theorem cut_open (φ : A →+* C) {t : C} (ht : IsPseudoUniformizer t) (N : ℕ)
    (T : Finset A) : IsOpen (Ideal.span (cutNum φ t N T : Set C) : Set C) := by
  have hmem : t ^ N ∈ Ideal.span (cutNum φ t N T : Set C) :=
    Ideal.subset_span (Finset.mem_insert_self _ _)
  rw [Ideal.eq_top_of_isUnit_mem _ hmem (ht.isUnit.pow N)]
  exact isOpen_univ

variable [TopologicalSpace A] {Ap : Subring A} {Cp : Subring C}
    {φ : A →+* C} (hc : Continuous φ) (hp : ∀ a ∈ Ap, φ a ∈ Cp)
    {t : C} (ht : IsPseudoUniformizer t)

theorem mem_cut (T : Finset A) (s : A) (t : C) (n : ℕ) (y : spa Cp) :
    y ∈ spaBasicOpen Cp (cutNum φ t n T) (φ s) ↔
      spaComap φ hc Ap Cp hp y ∈ spaBasicOpen Ap T s ∧
        y.val.valuation (t ^ n) ≤ y.val.valuation (φ s) := by
  have hi := Set.ext_iff.mp (spaComap_preimage_rationalSubset φ hc Ap Cp hp T s) y
  simp only [Set.mem_preimage] at hi
  rw [mem_spaBasicOpen, mem_spaBasicOpen, hi, mem_rationalSubset_iff, mem_rationalSubset_iff,
    valuation_le_iff, cutNum, Finset.forall_mem_insert]
  tauto

include ht in
omit [TopologicalSpace A] in
theorem cut_mono (Cp : Subring C) (φ : A →+* C) (T : Finset A) (s : A) :
    Monotone fun n ↦ spaBasicOpen Cp (cutNum φ t n T) (φ s) := by
  intro m n hmn y hy
  simp only [mem_spaBasicOpen, mem_rationalSubset_iff, cutNum, Finset.forall_mem_insert] at hy ⊢
  refine ⟨hy.1, ⟨?_, hy.2.1.2⟩, hy.2.2⟩
  have hcont := (isContinuous_def _).mp ((mem_spa_iff _ _).mp y.property).1
  refine (valuation_le_iff _ _ _).mp (le_trans ?_ ((valuation_le_iff _ _ _).mpr hy.2.1.1))
  rw [map_pow, map_pow]
  exact pow_le_pow_of_le_one zero_le
    (hcont.lt_one_of_isTopologicallyNilpotent ht.isTopologicallyNilpotent).le hmn

include ht in
/-- The preimage is exhausted by cuts, even over nonanalytic points of the base. -/
theorem exists_mem_cut (T : Finset A) (s : A) (y : spa Cp) :
    (∃ n : ℕ, y ∈ spaBasicOpen Cp (cutNum φ t n T) (φ s)) ↔
      spaComap φ hc Ap Cp hp y ∈ spaBasicOpen Ap T s := by
  constructor
  · rintro ⟨n, hn⟩
    exact ((mem_cut hc hp T s t n y).mp hn).1
  intro hy
  have hi := Set.ext_iff.mp (spaComap_preimage_rationalSubset φ hc Ap Cp hp T s) y
  simp only [Set.mem_preimage] at hi
  have hs := ((mem_rationalSubset_iff _ _ _ _).mp (hi.mp (mem_spaBasicOpen.mp hy))).2.2
  obtain ⟨n, hn⟩ := ((mem_spa_iff _ _).mp y.property).1.exists_pow_vlt_of_isTopologicallyNilpotent
    ht.isTopologicallyNilpotent (by simpa using hs : φ s ∉ y.val.supp)
  exact ⟨n, (mem_cut hc hp T s t n y).mpr ⟨hy, ((valuation_lt_iff _ _ _).mpr hn).le⟩⟩

end ScottishThirtyThree
