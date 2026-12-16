module
public import LocalPerfectoid.Questions.Q20.EtaleLattice
public import LocalPerfectoid.Questions.Q20.TraceAfter
public import Mathlib.Algebra.Polynomial.Splits

/-! # One finite list of integral polynomials for arbitrary scalar extensions -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Polynomial Topology TensorProduct

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000


variable {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [Algebra A B]

local notation "O" => powerBoundedSubring A

lemma integral_multiple [Algebra.IsIntegral A B] (b : B) :
    ∃ u : Aˣ, IsIntegral (O) ((u:A) • b) := by
  obtain ⟨w,hw⟩ := exists_parameter A
  have : IsLocalization.Away w A :=
    (O).isLocalizationAway_of_isOpen (isOpen_powerBoundedSubring A)
      w hw.isTopologicallyNilpotent hw.isUnit
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := (Algebra.IsIntegral.isIntegral (R := A) b
    ).exists_multiple_integral_of_isLocalization (Submonoid.powers w) b
  refine ⟨hw.isUnit.unit^n,?_⟩
  rw [Submonoid.smul_def,Algebra.smul_def,map_pow] at hn
  rw [Units.val_pow_eq_pow_val,Algebra.smul_def,map_pow]
  exact hn

lemma integral_generators [Module.Finite A B] :
    ∃ (n : ℕ) (b : Fin n → B) (f : Fin n → (O)[X]),
      Submodule.span A (Set.range b) = ⊤ ∧ ∀ i, (f i).Monic ∧
        aeval (b i) ((f i).map (O).subtype) = 0 := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := A) (M := B)
  choose u hu using fun i ↦ integral_multiple (A := A) (v i)
  let b := fun i ↦ (u i:A) • v i
  have H (i) : ∃ f : (O)[X], f.Monic ∧ aeval (b i) (f.map (O).subtype) = 0 := by
    obtain ⟨f,hf,he⟩ := hu i
    refine ⟨f,hf,?_⟩
    rw [aeval_def,eval₂_map]
    exact he
  choose f hf using H
  refine ⟨n,b,f,top_unique ?_,hf⟩
  rw [←hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h := (Submodule.span A (Set.range b)).smul_mem (↑(u i)⁻¹:A)
    (Submodule.subset_span (Set.mem_range_self i))
  rwa [show b i = (u i:A) • v i from rfl,smul_smul,Units.inv_mul,one_smul] at h

theorem split_list (A B : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [Algebra A B] [Module.Finite A B] :
    ∃ F : Finset (Polynomial (powerBoundedSubring A)), (∀ f ∈ F, f.Monic) ∧
      ∀ (S : Type) [CommRing S] [Algebra A S],
      (∀ f ∈ F, (f.map ((algebraMap A S).comp (powerBoundedSubring A).subtype)).Splits) →
      ∃ Y : Set (S ⊗[A] B), Submodule.span S Y = ⊤ ∧
        ∀ y ∈ Y, ∃ f : S[X], f.Monic ∧ f.Splits ∧ aeval y f = 0 := by
  classical
  obtain ⟨n,b,f,hb,hf⟩ := integral_generators (A := A) (B := B)
  refine ⟨Finset.univ.image f,?_,?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact (hf i).1
  intro S _ _ hs
  refine ⟨_,Shell.tensor_span b hb S,?_⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨_,(hf i).1.map _,hs (f i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)),?_⟩
  let j := (Algebra.TensorProduct.includeRight : B →ₐ[A] S ⊗[A] B)
  rw [← Polynomial.map_map]
  change aeval (j (b i)) _ = 0
  rw [aeval_map_algebraMap,aeval_algHom_apply,(hf i).2,map_zero]

end ScottishTwenty.Purity
end
