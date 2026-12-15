module

public import LocalPerfectoid.Questions.Q30.Cotangent
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.KrullDimension.Zero

/-! # Countably generated maximal ideals and dimension zero -/

@[expose] public section
namespace ScottishThirty
open IsLocalRing Cardinal

variable {S : Type} [CommRing S] [IsLocalRing S]

/-- Countably many generators of the maximal ideal give a countable
spanning family in the cotangent space over the residue field. -/
theorem cotangentRank_le_aleph0 {ι : Type} [Countable ι] (v : ι → S)
    (hv : ∀ i, v i ∈ maximalIdeal S)
    (hg : ∀ x ∈ maximalIdeal S, x ∈ Ideal.span (Set.range v)) :
    Module.rank (ResidueField S) (CotangentSpace S) ≤ ℵ₀ := by
  let w : ι → maximalIdeal S := fun i ↦ ⟨v i, hv i⟩
  have hw : Submodule.span S (Set.range w) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal S).subtype_injective
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp]
    change Ideal.span (Set.range v) = maximalIdeal S
    refine le_antisymm (Ideal.span_le.mpr ?_) (fun x hx ↦ hg x hx)
    rintro _ ⟨i, rfl⟩
    exact hv i
  have ht : Submodule.span (ResidueField S)
      ((maximalIdeal S).toCotangent '' Set.range w) = ⊤ := by
    rw [← Submodule.restrictScalars_eq_top_iff S,
      Submodule.restrictScalars_span S (ResidueField S) Ideal.Quotient.mk_surjective,
      ← Submodule.map_span, hw, Submodule.map_top, Ideal.toCotangent_range]
  rw [← rank_top, ← ht]
  exact (rank_span_le _).trans (mk_image_le.trans (mk_range_le.trans mk_le_aleph0))

/-- If one exponent kills every element of the maximal ideal, every
prime equals that maximal ideal. -/
theorem ringKrullDim_eq_zero_of_maximal_pow (p : ℕ)
    (h : ∀ x ∈ maximalIdeal S, x ^ p = 0) : ringKrullDim S = 0 := by
  apply ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
  refine Ring.KrullDimLE.mk₀ fun I hi ↦ ?_
  have he : I = maximalIdeal S := by
    refine le_antisymm (le_maximalIdeal hi.ne_top) fun x hx ↦ hi.mem_of_pow_mem p ?_
    rw [h x hx]
    exact I.zero_mem
  rw [he]
  exact maximalIdeal.isMaximal S

end ScottishThirty
