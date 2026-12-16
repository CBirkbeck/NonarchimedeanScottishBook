module
public import LocalPerfectoid.Questions.Q20.ClosedTarget
public import LocalPerfectoid.Questions.Q20.BoundaryMap

/-! # Compatibility of the perfectoid boundary with restriction and actions -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


variable {p : ℕ} [hp : Fact p.Prime]
    {A B P E F : Type} [CommRing A] [UniformSpace A]
    [CommRing B] [Algebra A B] [CommRing P] [UniformSpace P]
    [CommRing E] [UniformSpace E] [CommRing F] [UniformSpace F] [IsUniformAddGroup F]
    [IsTopologicalRing F] [IsTateRing F] [CompleteSpace F] [T2Space F] [IsPerfectoidTateRing p F]
    {d : A} {b : B →+* P}
    {f : B →+* E} (hf : Continuous (f.comp (algebraMap A B))) (hd : f (algebraMap A B d) = 0)
    {θ : P →+* E} (hθ : Continuous θ) (he : ∀ y, θ (b y) = f y)

include hf hd hθ he

/-- Agreement on the algebra suffices for agreement after restricting
the boundary to the quotient of the overlap product. -/
theorem BoundaryExtends.agree (hb : BoundaryExtends p d b) (L R : E →+* F) (hl : Continuous L) (hr : Continuous R)
    (heq : ∀ y, L (f y) = R (f y)) : L.comp θ = R.comp θ := by
  apply (hb F (L.comp f) (hl.comp hf) (by rw [RingHom.comp_apply,hd,map_zero])).unique
  · exact ⟨hl.comp hθ,fun y ↦ congrArg L (he y)⟩
  · exact ⟨hr.comp hθ,fun y ↦ (congrArg R (he y)).trans (heq y).symm⟩

theorem BoundaryExtends.commutes (hb : BoundaryExtends p d b)
    [IsUniformAddGroup E] [IsTopologicalRing E] [IsTateRing E]
    [CompleteSpace E] [T2Space E] [IsPerfectoidTateRing p E]
    (u : P →+* P) (v : E →+* E) (hu : Continuous u) (hv : Continuous v)
    (heq : ∀ y, θ (u (b y)) = v (f y)) : θ.comp u = v.comp θ := by
  apply (hb E (v.comp f) (hv.comp hf) (by rw [RingHom.comp_apply,hd,map_zero])).unique
  · exact ⟨hθ.comp hu,heq⟩
  · exact ⟨hv.comp hθ,fun y ↦ congrArg v (he y)⟩

end ScottishTwenty.Shell
end
