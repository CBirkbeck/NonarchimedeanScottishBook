module
public import LocalPerfectoid.Questions.Q32.Desc32Base

/-!
# The ideal criterion for quotient descent

For a fixed coefficient ideal we need injectivity only after tensoring
its inclusion. For a principal ideal this follows from regularity of
the generator, with no flatness hypotheses.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Desc32
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum LocalPerfectoid.Sparse
open TensorProduct Topology
variable {T : Type} [CommRing T] {C₀ : Type} [CommRing C₀] [UniformSpace C₀]
    [IsTopologicalRing C₀] [IsTateRing C₀]

def IdealCondition (J : Ideal T) (t₀ : T →+* C₀) : Prop :=
  ∀ {C : Type} [CommRing C] [UniformSpace C] [IsTopologicalRing C] [IsTateRing C]
    {t : T →+* C}, Tower t₀ t →
      IsClosed (J.map t : Set C) ∧ (letI := t.toAlgebra; Function.Injective (J.subtype.rTensor C))

def PrincipalCondition (a : T) (t₀ : T →+* C₀) : Prop :=
  ∀ {C : Type} [CommRing C] [UniformSpace C] [IsTopologicalRing C] [IsTateRing C]
    {t : T →+* C}, Tower t₀ t → IsClosedEmbedding fun x : C => t a * x

theorem Good.ideal {J : Ideal T} {t₀ : T →+* C₀} (h : Good J t₀) : IdealCondition J t₀ := by
  intro C _ _ _ _ t ht
  let _ := t.toAlgebra
  have : Module.Flat T C := (h ht).2
  exact ⟨(h ht).1, Module.Flat.rTensor_preserves_injective_linearMap _ J.subtype_injective⟩

theorem principal_tor {C : Type} [CommRing C] [Algebra T C]
    (a : T) (h : Function.Injective fun x : C => algebraMap T C a * x) :
    Function.Injective ((Ideal.span {a}).subtype.rTensor C) := by
  let J := Ideal.span ({a} : Set T)
  let b : J := ⟨a,Ideal.mem_span_singleton_self a⟩
  have hu (z : J ⊗[T] C) : ∃ x : C, b ⊗ₜ[T] x = z := by
    induction z using TensorProduct.inductionOn with
    | tmul y x =>
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp y.property
      have he : c • b = y := Subtype.ext hc
      exact ⟨c • x, by rw [← smul_tmul, he]⟩
    | add _ _ hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨x+y,tmul_add ..⟩
  intro u v huv
  obtain ⟨x,rfl⟩ := hu u
  obtain ⟨y,rfl⟩ := hu v
  have he := congrArg (TensorProduct.lid T C) huv
  change a • x = a • y at he
  rw [Algebra.smul_def, Algebra.smul_def] at he
  rw [h he]

theorem PrincipalCondition.ideal {a : T} {t₀ : T →+* C₀} (h : PrincipalCondition a t₀) :
    IdealCondition (Ideal.span {a}) t₀ := by
  intro C _ _ _ _ t ht
  let _ := t.toAlgebra
  have hh := h ht
  refine ⟨?_,principal_tor a hh.injective⟩
  rw [Ideal.map_span, Set.image_singleton]
  convert hh.isClosed_range using 1
  ext x
  exact Ideal.mem_span_singleton.trans (exists_congr fun y => eq_comm)

end LocalPerfectoid.ScottishBook.Desc32
