module

public import LocalPerfectoid.Questions.Q32.IndAlg32Coordinates

/-!
# Injectivity after base change and closedness of the extended ideal

The generator of the relation module divides a scalar endomorphism.
Closedness and injectivity of the scalar suffice because the two factors
commute. Applying right exactness then gives closedness of the ideal.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.IndAlg32

open TensorProduct Topology

section Scalar

variable {D E : Type} [CommRing D] [TopologicalSpace D]
    [AddCommGroup E] [Module D E] [TopologicalSpace E]

theorem strict_scalar {L : Ideal D} {ι : Type} (z : D)
    (h : IsClosedEmbedding fun x : D ⧸ L => Ideal.Quotient.mk L z * x)
    (j : E →ₗ[D] (ι → (D ⧸ L))) (hj : IsClosedEmbedding j) :
    IsClosedEmbedding (fun x : E => z • x) := by
  have hπ : IsClosedEmbedding (fun x : ι → D ⧸ L => z • x) :=
    IsClosedEmbedding.piMap (f := fun _ : ι => fun y : D ⧸ L => Ideal.Quotient.mk L z * y)
      (fun _ => h)
  apply hj.of_comp_iff.mp
  have e : j ∘ (fun x : E => z • x) = (fun x : ι → D ⧸ L => z • x) ∘ j := funext (map_smul j z)
  rw [e]
  exact hπ.comp hj

omit [TopologicalSpace D] in
theorem closed_factor (F G : E →ₗ[D] E) (z : D)
    (h₁ : ∀ x, G (F x) = z • x) (h₂ : ∀ x, F (G x) = z • x)
    (hG : Continuous G) (hz : IsClosedEmbedding (fun x : E => z • x)) :
    Function.Injective F ∧ IsClosed (Set.range F) := by
  constructor
  · intro x y he
    apply hz.injective
    exact (h₁ x).symm.trans ((congrArg G he).trans (h₁ y))
  · have he : Set.range F = G ⁻¹' (Set.range (fun x : E => z • x)) := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x,(h₁ x).symm⟩
      · rintro ⟨x,hx⟩
        refine ⟨x,hz.injective ?_⟩
        exact (map_smul F z x).symm.trans ((congrArg F hx).trans (h₂ y))
    rw [he]
    exact hz.isClosed_range.preimage hG

end Scalar

variable {S T D : Type} [CommRing S] [CommRing T] [CommRing D] [Algebra T D]

theorem scaled_baseChange {P : Type} [AddCommGroup P] [Module T P]
    (F G : P →ₗ[T] P) (f : T) (h : ∀ x, G (F x) = f • x) (x : D ⊗[T] P) :
    G.baseChange D (F.baseChange D x) = algebraMap T D f • x := by
  induction x using TensorProduct.inductionOn with
  | tmul d y =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h, ← smul_tmul,
      smul_tmul', algebraMap_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

set_option maxHeartbeats 800000 in
theorem ideal_step [Algebra S T] [Algebra S D] [IsScalarTower S T D] [Module.Flat S D]
    [TopologicalSpace D] [IsTopologicalRing D] (J : Ideal T) {M : Type} [AddCommGroup M]
    [Module S M] (F G : T ⊗[S] M →ₗ[T] T ⊗[S] M) (g : T ⊗[S] M →ₗ[T] T ⧸ J)
    (hex : Function.Exact F g) (hg : Function.Surjective g) (f : T)
    (h₁ : ∀ x, G (F x) = f • x) (h₂ : ∀ x, F (G x) = f • x)
    [TopologicalSpace (D ⊗[T] (T ⊗[S] M))] [IsModuleTopology D (D ⊗[T] (T ⊗[S] M))]
    (hz : IsClosedEmbedding (fun x : D ⊗[T] (T ⊗[S] M) => algebraMap T D f • x)) :
    IsClosed (J.map (algebraMap T D) : Set D) ∧ Function.Injective (J.subtype.rTensor D) := by
  have := IsModuleTopology.isTopologicalAddGroup D (D ⊗[T] (T ⊗[S] M))
  obtain ⟨hi,hcl⟩ := closed_factor (F.baseChange D) (G.baseChange D) _
    (scaled_baseChange F G f h₁) (scaled_baseChange G F f h₂)
    (IsModuleTopology.continuous_of_linearMap _) hz
  have hi' : Function.Injective (F.rTensor D) := (F.lTensor_inj_iff_rTensor_inj D).mp hi
  refine ⟨?_, Desc32.tor_induction J F g hex hg hi'⟩
  obtain ⟨e,he⟩ := hg 1
  have hcont : Continuous (fun x : D => x ⊗ₜ[T] e) :=
    IsModuleTopology.continuous_of_linearMap
      ((TensorProduct.AlgebraTensorModule.mk T D D (T ⊗[S] M)).flip e)
  convert hcl.preimage hcont using 1
  ext x
  change x ∈ J.map (algebraMap T D) ↔ x ⊗ₜ[T] e ∈ Set.range (F.lTensor D)
  rw [← lTensor_exact D hex hg, LinearMap.lTensor_tmul, he,
    ← Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
    map_eq_zero_iff _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot D J).injective,
    Ideal.Quotient.eq_zero_iff_mem]

end LocalPerfectoid.ScottishBook.IndAlg32
