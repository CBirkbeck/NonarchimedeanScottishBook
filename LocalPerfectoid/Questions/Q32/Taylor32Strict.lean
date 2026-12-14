module
public import LocalPerfectoid.Questions.Q32.Taylor32Chart
public import LocalPerfectoid.Questions.Q32.Gen32Tensor
public import LocalPerfectoid.Questions.Q32.Desc32Criterion

/-!
# A principal ideal criterion from a deformation of the coefficient ring

If arbitrarily small deformations of f generate 1 in the coefficient ring,
multiplication by f is a closed embedding on all successive rational charts
of a stably uniform completed tensor product.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Taylor32
open Desc32 TauCeti.Huber TauCeti.Huber.CompletedTensor Filter Topology

set_option maxHeartbeats 1200000
variable {I : Type} {l : Filter I} {T : Type} [CommRing T] {σ : I → T →+* T}

theorem Tame.principal {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D] [IsStablyUniform D]
    {φ : I → D →+* D} {t₀ : T →+* D} {r : T} (h : Tame l φ (t₀ r))
    (hc : ∀ᶠ i in l, ∀ z : T, φ i (t₀ z) = t₀ (σ i z))
    (f : T) (hf : ∀ S ∈ l, Ideal.span ((fun i => σ i f) '' S) = ⊤) :
    PrincipalCondition f t₀ := by
  intro A _ _ _ _ t ht
  have _ := ht.addGroup
  have _ := ht.complete
  have _ := ht.hausdorff
  have _ := ht.stable
  have _ := IsStablyUniform.isUniform (A := A)
  obtain ⟨ψ,hψ,he⟩ := h.tower hc ht
  let π := hψ.1.isUnit.unit
  have hp : IsTopologicallyNilpotent (π : A) := hψ.1.isTopologicallyNilpotent
  apply strict_of_span hp
  let S := {i | Small π (ψ i) ∧ ψ i (t f) = t (σ i f)}
  have hS : S ∈ l := by
    filter_upwards [he,hψ.2.1,hψ.2.2 ((↑π⁻¹ : A)^2)] with i hi hi' H
    exact ⟨⟨hi'.1,fun z hz => (H (mem_powerBoundedSubring.mpr hz)).2.2⟩,hi f⟩
  have htop : Ideal.span (t '' ((fun i => σ i f) '' S)) = ⊤ := by
    rw [← Ideal.map_span,hf S hS,Ideal.map_top]
  apply top_unique
  rw [← htop]
  apply Ideal.span_mono
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact ⟨ψ i,hi.1,hi.2.symm⟩

theorem Tame.tensor_principal (K A : Type) [CommRing K] [CommRing A]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T]
    [IsTopologicalRing K] [IsTopologicalRing A] [IsTopologicalRing T]
    [Algebra K A] [Algebra K T] [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K T)]
    [IsTateRing T] [IsTateRing A] [IsStablyUniform (CompletedTensor K A T)]
    {π : T} (h : Tame l σ π)
    (hk : ∀ᶠ i in l, ∀ k : K, σ i (algebraMap K T k) = algebraMap K T k)
    (f : T) (hf : ∀ S ∈ l, Ideal.span ((fun i => σ i f) '' S) = ⊤) :
    PrincipalCondition f (inr K A T) := by
  have _ := IsStablyUniform.isUniform (A := CompletedTensor K A T)
  obtain ⟨φ,hφ,hc⟩ := h.tensor K A hk
  exact @Tame.principal I l T _ σ (CompletedTensor K A T) _ _ _ _ _ _ _ _ φ (inr K A T) π
    hφ hc f hf

end LocalPerfectoid.ScottishBook.Taylor32
