module
public import LocalPerfectoid.Questions.Q20.FiniteQuestion
public import LocalPerfectoid.Questions.Q20.ActionAny
public import LocalPerfectoid.Questions.Q20.Applications
public import LocalPerfectoid.Questions.Q20.TwentyMain

/-! # Testing Swan completion on finite reduced orbit algebras -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (G : Type) [Group G] [Fintype G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hi : Injective (algebraMap A B))

include hi in
theorem finite_orbit (x : B) :
    ∃ (C : Subalgebra A B) (_ : Module.Finite A C)
      (_ : MulSemiringAction G C) (_ : SMulCommClass G A C) (_ : Algebra.IsInvariant A C G),
      Injective (algebraMap A C) ∧ x ∈ C := by
  let U := Set.range fun s : G ↦ s • x
  let C := Algebra.adjoin A U
  have hf : Module.Finite A C := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range _) (fun z _ ↦ Algebra.IsIntegral.isIntegral z)
  have hm (s : G) (z : B) (hz : z ∈ C) : s • z ∈ C := by
    induction hz using Algebra.adjoin_induction with
    | mem z h =>
      obtain ⟨t,rfl⟩ := h
      exact Algebra.subset_adjoin ⟨s*t,mul_smul _ _ _⟩
    | algebraMap a => rw [smul_algebraMap];exact C.algebraMap_mem a
    | add z y _ _ ih jh => rw [smul_add];exact C.add_mem ih jh
    | mul z y _ _ ih jh => rw [smul_mul'];exact C.mul_mem ih jh
  let act : MulSemiringAction G C := {
    smul s z := ⟨s • z.val,hm s _ z.property⟩
    one_smul z := Subtype.ext (one_smul G z.val)
    mul_smul s t z := Subtype.ext (mul_smul s t z.val)
    smul_zero s := Subtype.ext (smul_zero s)
    smul_add s z y := Subtype.ext (smul_add s z.val y.val)
    smul_one s := Subtype.ext (smul_one s)
    smul_mul s z y := Subtype.ext (smul_mul' s z.val y.val) }
  have hc : SMulCommClass G A C := ⟨fun s a z ↦ Subtype.ext (smul_comm s a z.val)⟩
  have hi' : Algebra.IsInvariant A C G := by
    constructor
    intro z hz
    obtain ⟨a,ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) z.val
      (fun g ↦ congrArg Subtype.val (hz g))
    exact ⟨a,Subtype.ext ha⟩
  exact ⟨C,hf,act,hc,hi',fun _ _ h ↦ hi (congrArg Subtype.val h),
    Algebra.subset_adjoin ⟨1,one_smul _ _⟩⟩

end ScottishTwenty.Shell
end
