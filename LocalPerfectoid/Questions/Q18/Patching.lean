module

public import LocalPerfectoid.Questions.Q18.Correct

/-! # Module patching over a strict cut -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti TauCeti.Huber Topology ScottishNine.Laurent TensorProduct

section Tensor

variable {B D : Type} [CommRing B] [CommRing D] [Algebra B D]
    {M W : Type} [AddCommGroup M] [AddCommGroup W] [Module B M] [Module D W]

def leg (e : D ⊗[B] M ≃ₗ[D] W) : M →ₛₗ[algebraMap B D] W where
  toFun x := e (1 ⊗ₜ[B] x)
  map_add' x y := by rw [tmul_add, map_add]
  map_smul' b x := by
    rw [tmul_smul, ← algebraMap_smul D b (1 ⊗ₜ[B] x), map_smul]

theorem leg_span (e : D ⊗[B] M ≃ₗ[D] W) :
    Submodule.span D (Set.range (leg e)) = ⊤ := by
  refine eq_top_iff.mpr fun w hw ↦ ?_
  clear hw
  obtain ⟨x, rfl⟩ := e.surjective w
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    have hm : e (1 ⊗ₜ[B] m) ∈ Submodule.span D (Set.range (leg e)) :=
      Submodule.subset_span ⟨m, rfl⟩
    simpa only [← map_smul, smul_tmul', smul_eq_mul, mul_one] using
      (Submodule.span D (Set.range (leg e))).smul_mem a hm
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end Tensor

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D]

section Exact

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]

theorem exact_square (H : StrictCut (algebraMap A B) (algebraMap A C)
    (algebraMap B D) (algebraMap C D)) : ExactSquare A B C D where
  injective _ _ h := H.sep _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact := by
    rintro ⟨b, c⟩
    constructor
    · intro h
      obtain ⟨x, h₁, h₂⟩ := H.glue b c (sub_eq_zero.mp h)
      exact ⟨x, Prod.ext h₁ h₂⟩
    · rintro ⟨x, h⟩
      rw [← h]
      exact sub_eq_zero.mpr (H.comm x)
  surjective x := by
    obtain ⟨b, c, h⟩ := H.diff x
    exact ⟨(b, c), h⟩

end Exact

variable [Algebra A D] [IsScalarTower A B D] [IsScalarTower A C D]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [IsUniform B] [CompleteSpace B] [T2Space B]
    [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [IsUniform C] [CompleteSpace C]
    [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [IsUniform D] [T2Space D]

/-- Analytic patching on a strict binary cover with dense right restriction.
The first comparison is surjective as soon as the left module is finite. -/
theorem surjective_left (H : StrictCut (algebraMap A B) (algebraMap A C)
    (algebraMap B D) (algebraMap C D)) (hd : DenseRange (algebraMap C D))
    (P : PatchingData A B C D) [Module.Finite B P.left] :
    Function.Surjective P.compareLeft := by
  let e := LinearEquiv.refl D (D ⊗[C] P.right)
  refine LinearMap.range_eq_top.mp (generates H hd (leg P.transition) (leg e)
    (leg_span _) (leg_span _) _ ?_)
  intro x y h
  let s : P.sections := ⟨(x, y), (P.mem_sections_iff _).mpr h⟩
  exact ⟨1 ⊗ₜ[A] s, (P.compareLeft_tmul 1 s).trans (one_smul B x)⟩

theorem universal (H : StrictCut (algebraMap A B) (algebraMap A C)
    (algebraMap B D) (algebraMap C D)) (hd : DenseRange (algebraMap C D)) :
    UniversalPatching A B C D :=
  universalPatching_iff.mpr fun P _ _ _ _ ↦ surjective_left H hd P

end ScottishEighteen.Patch
end
