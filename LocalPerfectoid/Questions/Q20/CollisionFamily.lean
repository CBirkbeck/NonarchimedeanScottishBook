module
public import LocalPerfectoid.Questions.Q20.CollisionAction

/-! # Presentations from finite equivariant root families -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {A B P R ι G : Type} [CommRing A] [CommRing B]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] [Algebra A B]
    [CommRing P] [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P]
    [IsTateRing P] [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]
    [Fintype ι] [Group G] [Fintype G] [MulAction G ι] [MulSemiringAction G P]
    [CommRing R] [Algebra B R] [Algebra.IsIntegral B R] [IsReduced R]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem presentation_of_family (v : PseudoUniformizerRoots p A) (b : plus A B)
    (hs : SwanSeminormal B) (hf : ∀ (q : Ideal B) [q.IsPrime], PerfectField q.ResidueField)
    (s : powerBoundedSubring A →+* powerBoundedSubring P) (hint : s.IsIntegral)
    (hv : IsPseudoUniformizer (s (v.rootPB 0) : P))
    (hfix : ∀ a, ∀ g : G, g • (s a : P) = (s a : P))
    (hP : ∀ (g : G) (a : P), a ∈ powerBoundedSubring P → g • a ∈ powerBoundedSubring P)
    (x : ι → P) (hx : ∀ (g : G) i, g • x i = x (g • i))
    (hbd : ∀ i, x i ∈ powerBoundedSubring P)
    (hinj : Function.Injective (algebraMap B R)) (e : (ι → P) →+* R)
    (he : ∀ a : P, (∀ g : G, g • a = a) → e (fun _ ↦ a) ∈ (algebraMap B R).range)
    (hes : ∀ a, e (fun _ ↦ (s a : P)) = algebraMap B R (algebraMap (powerBoundedSubring A) B a))
    (hb : e x = algebraMap B R b.val) : HasPresentation p v b := by
  let := collisionAction x hx hP
  let c : collision x := ⟨x,fun i j ↦ Ideal.le_radical (Ideal.mem_span_singleton_self _)⟩
  let y : plus P (collision x) := ⟨c,(Split.mem_plus _ _).mpr hbd⟩
  have hy : y ∈ FixedPoints.subring (plus P (collision x)) G := by
    intro g
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    exact (rotate_apply x hx hP g y i).trans ((hx _ _).trans (congrArg x (smul_inv_smul g i)))
  refine presentation_of_cover (G := G) v b hs hf (collision x) (perfectoid_approximation p P)
    (collision_square x) s hint hv ?_ ⟨y,hy⟩ ?_ ?_ hinj e he hes hb
  · intro a g
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    exact (rotate_apply x hx hP g (parameter (collision x) (s a)) i).trans (hfix a g)
  · intro z g i
    have h : rotate x hx hP g z.val = z.val := z.property g
    have h' := rotate_apply x hx hP g z.val (g • i)
    rwa [h,inv_smul_smul,eq_comm] at h'
  · exact fun z ↦ z.val.val.property

end ScottishTwenty.Descent
end
