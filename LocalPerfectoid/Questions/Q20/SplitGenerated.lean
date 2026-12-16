module
public import LocalPerfectoid.Questions.Q20.SwanCriterion
public import LocalPerfectoid.Questions.Q20.ManySplittings
public import Mathlib.Algebra.Polynomial.Splits

/-! # Finite étale algebras spanned by roots of split polynomials -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Polynomial Topology TensorProduct

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

lemma enumerate {A : Type} [CommRing A] {f : A[X]} (hf : f.Monic) (hs : f.Splits) :
    ∃ (n : ℕ) (x : Fin n → A), f = ∏ i, (X - C (x i)) := by
  obtain ⟨s,hs⟩ := splits_iff_exists_multiset.mp hs
  rw [hf.leadingCoeff,map_one,one_mul] at hs
  rw [hs]
  clear hs
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,Fin.elim0,by simp⟩
  | @cons a s ih =>
    obtain ⟨n,x,hx⟩ := ih
    exact ⟨n+1,Fin.cons a x,by simp [Fin.prod_univ_succ,hx]⟩

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [IsModuleTopology A B]

/-- The finite module topology is perfectoid as soon as module generators
satisfy monic equations split over the base. No separation of roots is required. -/
theorem split_generated (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    (Y : Set B) (hY : Submodule.span A Y = ⊤)
    (h : ∀ y ∈ Y, ∃ f : A[X], f.Monic ∧ f.Splits ∧ aeval y f = 0) :
    IsPerfectoidTateRing p B := by
  have hs := ((Content.etale_iff_projective_swan (A := A) (B := B) p).mp inferInstance).2
  obtain ⟨w,hw⟩ := exists_parameter A
  apply (Content.etale_iff w hw).mp
  apply Image.generated w hw Y
  · intro y hy
    obtain ⟨f,hf,hs',he⟩ := h y hy
    obtain ⟨n,x,hx⟩ := enumerate hf hs'
    let : MulSemiringAction Unit A := {
      smul _ x := x
      one_smul _ := rfl
      mul_smul _ _ _ := rfl
      smul_zero _ := rfl
      smul_add _ _ _ := rfl
      smul_one _ := rfl
      smul_mul _ _ _ := rfl }
    have : SMulCommClass Unit A A := ⟨fun _ _ _ ↦ rfl⟩
    have : Algebra.IsInvariant A A Unit := ⟨fun a _ ↦ ⟨a,rfl⟩⟩
    have : ContinuousConstSMul Unit A := ⟨fun _ ↦ continuous_id⟩
    exact Image.from_equation w hw hs hf y he Unit (P := A) IsEmbedding.id x
      (by simpa only [show algebraMap A A = RingHom.id _ from rfl,Polynomial.map_id] using hx)
  intro q hq x
  have hspan : Submodule.span A Y ≤ (Algebra.adjoin A Y).toSubmodule :=
    Submodule.span_le.mpr (fun _ hy ↦ Algebra.subset_adjoin hy)
  have hx : x ∈ Algebra.adjoin A Y := hspan (hY.symm ▸ Submodule.mem_top)
  refine ⟨1,⟨x,hx⟩,hq.one_notMem,?_⟩
  rw [map_one,one_mul]
  exact sub_self x ▸ zero_mem _

end ScottishTwenty.Purity
end
