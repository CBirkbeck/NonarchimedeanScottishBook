module

public import LocalPerfectoid.Questions.Q32.Taylor32Tame
public import TauCeti.RingTheory.Huber.TensorProduct.Completion

/-!
# Small endomorphisms on a completed tensor product

A tame family on the second factor extends to a tame family on a uniform
completed tensor product. The uniform estimate follows on products of the
rings of definition, then on their sums and finally on their closure.
-/

@[expose] public section

noncomputable section

namespace LocalPerfectoid.ScottishBook.Taylor32

open TauCeti.Huber TauCeti.Huber.CompletedTensor Topology Filter UniformSpace
open scoped TensorProduct

variable (K A : Type) {T : Type} [CommRing K] [CommRing A] [CommRing T]
  [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T]
  [IsTopologicalRing K] [IsTopologicalRing A] [IsTopologicalRing T]
  [Algebra K A] [Algebra K T] [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K T)]

private theorem tensor_nhds (P : TensorDatum K A T) :
    closure (toCompletion K A T '' (P.ringOfDefinition : Set (A ⊗[K] T))) ∈
      𝓝 (0 : CompletedTensor K A T) := by
  let _ := tensorTopology K A T
  let _ := isTopologicalRing_tensorTopology K A T
  let _ := IsTopologicalAddGroup.rightUniformSpace (A ⊗[K] T)
  have h : IsDenseInducing (toCompletion K A T) := by
    refine ⟨(isHomeomorph_equivCompletion K A T).isInducing.of_comp_iff.mp ?_,
      denseRange_toCompletion _ _ _⟩
    have e : ⇑(equivCompletion K A T) ∘ toCompletion K A T =
        (fun x : A ⊗[K] T => (x : Completion (A ⊗[K] T))) :=
      funext (equivCompletion_toCompletion K A T)
    rw [e]
    exact Completion.isDenseInducing_coe.toIsInducing
  have hp : (P.ringOfDefinition : Set (A ⊗[K] T)) ∈ 𝓝 (0 : A ⊗[K] T) := by
    apply (hasBasis_tensorTopology K A T P).mem_iff.mpr
    exact ⟨0, trivial, by rw [P.idealImage_zero]; exact Set.Subset.rfl⟩
  simpa only [map_zero] using h.closure_image_mem_nhds hp

variable [IsTateRing T] [IsTateRing A]
  {I : Type} {l : Filter I} {φ : I → T →+* T} {π : T}

omit [IsTateRing A] in
private theorem extend_family (h : Tame l φ π)
    (hk : ∀ᶠ i in l, ∀ k : K, φ i (algebraMap K T k) = algebraMap K T k) :
    ∃ ψ : I → CompletedTensor K A T →+* CompletedTensor K A T,
      ∀ᶠ i in l, Continuous (ψ i) ∧
        (∀ a, ψ i (inl K A T a) = inl K A T a) ∧
        ∀ z, ψ i (inr K A T z) = inr K A T (φ i z) := by
  classical
  let F (i : I) := Continuous (φ i) ∧ ∀ k : K, φ i (algebraMap K T k) = algebraMap K T k
  have hs (i : I) : ∃ ψ : CompletedTensor K A T →+* CompletedTensor K A T,
      F i → Continuous ψ ∧ (∀ a, ψ (inl K A T a) = inl K A T a) ∧
        ∀ z, ψ (inr K A T z) = inr K A T (φ i z) := by
    by_cases hi : F i
    · have e : (inl K A T).comp (algebraMap K A) =
          ((inr K A T).comp (φ i)).comp (algebraMap K T) := by
        rw [inl_comp_algebraMap]
        ext k
        simp only [RingHom.comp_apply, hi.2]
      refine ⟨CompletedTensor.lift _ _ e (continuous_inl K A T)
        ((continuous_inr K A T).comp hi.1), fun _ =>
        ⟨continuous_lift _ _ _ _ _, lift_inl _ _ _ _ _, lift_inr _ _ _ _ _⟩⟩
    · exact ⟨RingHom.id _, fun hF => False.elim (hi hF)⟩
  choose ψ hψ using hs
  refine ⟨ψ, ?_⟩
  filter_upwards [h.2.1, hk] with i hi he
  exact hψ i ⟨hi.1, he⟩

/-- Extension to the completed tensor product fixes the left factor and acts as
the original endomorphisms on the right for all sufficiently small parameters. -/
theorem Tame.tensor [IsUniform (CompletedTensor K A T)] (h : Tame l φ π)
    (hk : ∀ᶠ i in l, ∀ k : K, φ i (algebraMap K T k) = algebraMap K T k) :
    ∃ ψ : I → CompletedTensor K A T →+* CompletedTensor K A T,
      Tame l ψ (inr K A T π) ∧
      ∀ᶠ i in l, ∀ z, ψ i (inr K A T z) = inr K A T (φ i z) := by
  obtain ⟨ψ, hψ⟩ := extend_family K A h hk
  refine ⟨ψ, ?_, hψ.mono fun _ hi => hi.2.2⟩
  obtain ⟨P⟩ := TensorDatum.nonempty K A T
  refine tame_of_smallOn (IsPseudoUniformizer.map (continuous_inr K A T) h.1)
    ?_ (tensor_nhds K A P) ?_
  · filter_upwards [hψ, h.2.1] with i hi he
    exact ⟨hi.1, by rw [hi.2.2, he.2]⟩
  intro w
  filter_upwards [hψ, h.image (continuous_inr K A T) w] with i hi he
  apply closure_minimal _ (closed_congruent hi.1 w)
  apply Set.image_subset_iff.mpr
  change P.ringOfDefinition ≤ (congruent (ψ i) w).comap (toCompletion K A T)
  refine P.ringOfDefinition_le_iff.mpr fun a ha t ht => ?_
  change toCompletion K A T (a ⊗ₜ[K] t) ∈ congruent (ψ i) w
  rw [toCompletion_tmul]
  apply mul_mem
  · have hp := pb_map (continuous_inl K A T) (P.left.isBounded_ringOfDefinition.isPowerBounded_of_mem ha)
    exact ⟨hp, pb_map hi.1 hp, by rw [hi.2.1, sub_self, mul_zero]; exact isPowerBounded_zero⟩
  · have hp := P.right.isBounded_ringOfDefinition.isPowerBounded_of_mem ht
    have hp' := pb_map (continuous_inr K A T) hp
    exact ⟨hp', pb_map hi.1 hp', by rw [hi.2.2]; exact he t hp⟩

end LocalPerfectoid.ScottishBook.Taylor32
