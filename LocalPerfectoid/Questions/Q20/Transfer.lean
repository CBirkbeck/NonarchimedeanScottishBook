module
public import LocalPerfectoid.Questions.Q20.FiniteQuestion
public import LocalPerfectoid.Questions.Q20.IntegralTower

/-! # Transfer of perfectoid completion through surjections and fixed subalgebras -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanObject
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

variable {B D : Type} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))

theorem of_surjection (f : D →ₐ[A] B) (hf : Surjective f)
    (h : PerfectoidCompletion D w p hw) : PerfectoidCompletion B w p hw := by
  apply Image.generated w hw Set.univ
  · intro b _
    obtain ⟨d,hd⟩ := hf b
    exact ⟨D,_,_,_,f,h,d,hd⟩
  · intro q hq b
    let c : Algebra.adjoin A (Set.univ : Set B) := ⟨b,Algebra.subset_adjoin trivial⟩
    refine ⟨1,c,hq.one_notMem,?_⟩
    rw [map_one,one_mul,show algebraMap _ B c = b from rfl,sub_self]
    exact Ideal.zero_mem _

theorem of_fixed (G : Type) [Group G] [MulSemiringAction G D] [SMulCommClass G A D]
    (i : B →ₐ[A] D) (hi : Injective i)
    (hf : ∀ x : D, (∀ g : G, g • x = x) ↔ x ∈ i.range)
    (h : PerfectoidCompletion (FixedPoints.subalgebra A D G) w p hw) :
    PerfectoidCompletion B w p hw := by
  let C := FixedPoints.subalgebra A D G
  let j : B →ₐ[A] C := i.codRestrict C fun x ↦ (hf (i x)).mpr ⟨x,rfl⟩
  have hb : Bijective j := by
    refine ⟨fun _ _ h ↦ hi (congrArg Subtype.val h),fun x ↦ ?_⟩
    obtain ⟨y,hy⟩ := (hf x.val).mp x.property
    exact ⟨y,Subtype.ext hy⟩
  let e := AlgEquiv.ofBijective j hb
  exact of_surjection p w hw e.symm.toAlgHom e.symm.surjective h

end ScottishTwenty.SwanObject
end
