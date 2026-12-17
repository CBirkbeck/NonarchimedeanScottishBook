module
public import LocalPerfectoid.Questions.Q25.ClosureNorm

/-! # Density of the finite scalar extensions -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TensorProduct Scalar
open scoped IntermediateField

variable {K C A B : Type} [NontriviallyNormedField K] [NontriviallyNormedField C]
    [NormedAlgebra K C] [CommRing A] [Algebra K A] [CommRing B] [Algebra C B]
    [Algebra K B] [IsScalarTower K C B] (q : A →ₐ[K] B)

theorem stage_mono {L M : IntermediateField K C} (h : L ≤ M) :
    (stage q L).range ≤ (stage q M).range := by
  rintro _ ⟨u, rfl⟩
  refine ⟨Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id K A) u, ?_⟩
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  induction u using TensorProduct.inductionOn with
  | tmul l a => rw [Algebra.TensorProduct.map_tmul, stage_tmul, stage_tmul]; rfl
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]

/-- The union of the finite scalar extensions in the geometric affinoid. -/
def finitePart : Subalgebra K B where
  carrier := { b | ∃ L : IntermediateField K C, FiniteDimensional K L ∧ b ∈ (stage q L).range }
  algebraMap_mem' r := ⟨⊥, inferInstance, Subalgebra.algebraMap_mem _ _⟩
  add_mem' := by
    rintro _ _ ⟨L, hL, ha⟩ ⟨M, hM, hb⟩
    exact ⟨L ⊔ M, inferInstance, Subalgebra.add_mem _
      (stage_mono q le_sup_left ha) (stage_mono q le_sup_right hb)⟩
  mul_mem' := by
    rintro _ _ ⟨L, hL, ha⟩ ⟨M, hM, hb⟩
    exact ⟨L ⊔ M, inferInstance, Subalgebra.mul_mem _
      (stage_mono q le_sup_left ha) (stage_mono q le_sup_right hb)⟩

theorem mem_finitePart (x : B) : x ∈ finitePart (C := C) q ↔
    ∃ L : IntermediateField K C, FiniteDimensional K L ∧ ∃ y : L ⊗[K] A, stage q L y = x := Iff.rfl

theorem map_mem_finitePart (x : A) : q x ∈ finitePart (C := C) q :=
  (mem_finitePart (C := C) q _).mpr ⟨⊥, inferInstance, embed _ x, stage_embed q _ _⟩

theorem coeff_mem_finitePart {x : C} (hx : IsIntegral K x) :
    algebraMap C B x ∈ finitePart (C := C) q := by
  let L := K⟮x⟯
  let y : L := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  refine (mem_finitePart (C := C) q _).mpr ⟨L, IntermediateField.adjoin.finiteDimensional hx,
    y ⊗ₜ[K] (1 : A), ?_⟩
  rw [stage_tmul, map_one, mul_one]

variable [TopologicalSpace B] [IsTopologicalRing B] [ContinuousSMul C B]

theorem dense_finitePart (hC : Dense {x : C | IsIntegral K x})
    (h : ∀ S : Subring B, IsClosed (S : Set B) → (∀ x, q x ∈ S) →
      (∀ c : C, algebraMap C B c ∈ S) → S = ⊤) :
    Dense (finitePart (C := C) q : Set B) := by
  let S := (finitePart (C := C) q).toSubring.topologicalClosure
  have hs : IsClosed (S : Set B) := isClosed_closure
  have he : S = ⊤ := by
    refine h S hs (fun x ↦ subset_closure (map_mem_finitePart (C := C) q x)) ?_
    have hsub : {x : C | IsIntegral K x} ⊆ (algebraMap C B) ⁻¹' (S : Set B) :=
      fun _ hx ↦ subset_closure (coeff_mem_finitePart (C := C) q hx)
    exact fun c ↦ closure_minimal hsub (hs.preimage (continuous_algebraMap C B)) (hC c)
  intro x
  change x ∈ S
  rw [he]
  trivial

end ScottishTwentyFive.Eventual.Geometric
end
