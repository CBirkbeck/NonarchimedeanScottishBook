module
public import LocalPerfectoid.Questions.Q20.SwanBoundary
public import LocalPerfectoid.Questions.Q20.BoundaryFactor
public import LocalPerfectoid.Questions.Q20.BoundaryAction
public import LocalPerfectoid.Questions.Q20.GramTest

/-! # The universal perfectoid boundary of a closed stratum -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


variable {p : ℕ} [hp : Fact p.Prime]
    {A B D P : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [CommRing B] [Algebra A B] [CommRing D] [CommRing P] [UniformSpace P]

/-- Maps from B killing d with continuous restriction to A extend uniquely. -/
def BoundaryExtends (p : ℕ) [Fact p.Prime] (d : A) (b : B →+* P) : Prop :=
  ∀ (E : Type) [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
      [IsTateRing E] [CompleteSpace E] [T2Space E] [IsPerfectoidTateRing p E] (f : B →+* E),
    Continuous (f.comp (algebraMap A B)) → f (algebraMap A B d) = 0 →
    ∃! k : P →+* E, Continuous k ∧ ∀ y, k (b y) = f y

variable (d : A)
local notation "I" => Ideal.closure (Ideal.radical (Ideal.span {(d:A)}))
local notation "R" => A ⧸ (I)

def ClosedTarget (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    (B : Type) [CommRing B] [Algebra A B] [MulSemiringAction G B] : Prop :=
  ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
    (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
    (_ : IsPerfectoidTateRing p P) (_ : Algebra (R) P) (_ : MulSemiringAction G P)
    (_ : ContinuousConstSMul G P) (_ : SMulCommClass G (R) P) (_ : Algebra.IsInvariant (R) P G),
    IsEmbedding (algebraMap (R) P) ∧ ∃ b : B →+* P, (∀ g : G, ∀ y, b (g • y) = g • b y) ∧
      (∀ a, b (algebraMap A B a) = algebraMap (R) P (Ideal.Quotient.mk (I) a)) ∧
      BoundaryExtends p d b

theorem induced_extension [Algebra (R) D] (j : B →+* D) (hj : Surjective j)
    (hc : ∀ a : A, j (algebraMap A B a) = algebraMap (R) D (Ideal.Quotient.mk (I) a))
    (hk : RingHom.ker j = ((I).map (algebraMap A B)).radical)
    (u : D →+* P) (hu : let _ : UniformSpace (R) := IsTopologicalAddGroup.rightUniformSpace _; Extends p (R) u) : BoundaryExtends p d (u.comp j) := by
  intro E _ _ _ _ _ _ _ _ f hf hd
  have : IsReduced E := reduced_of_swan (Laurent.perfectoid_swan (p := p))
  obtain ⟨k,⟨he,hcont⟩,_⟩ := boundary d j hj hc hk f hf hd
  obtain ⟨l,⟨hl,hl'⟩,huniq⟩ := hu E k hcont
  refine ⟨l,⟨hl,fun b ↦ (hl' (j b)).trans (he b)⟩,?_⟩
  rintro m ⟨hm,hm'⟩
  apply huniq
  refine ⟨hm,fun y ↦ ?_⟩
  obtain ⟨b,rfl⟩ := hj y
  exact (hm' b).trans (he b).symm

variable [IsUniformAddGroup A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [Module.Finite A B]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hi : Injective (algebraMap A B))

include hi in
theorem closed_target [Algebra (R) D] [Module.Finite (R) D]
    (j : B →+* D) (hj : Surjective j)
    (hc : ∀ a : A, j (algebraMap A B a) = algebraMap (R) D (Ideal.Quotient.mk (I) a))
    (hk : RingHom.ker j = ((I).map (algebraMap A B)).radical)
    (h : let _ : UniformSpace (R) := IsTopologicalAddGroup.rightUniformSpace _; Good p (R) D) :
    ClosedTarget d p G B := by
  have : IsClosed ((I) : Set A) := isClosed_closure
  let : UniformSpace (R) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (R) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (R) := QuotientAddGroup.completeSpace_right A (I).toAddSubgroup
  have : IsPerfectoidTateRing p (R) := perfectoid_radical_quotient p (Ideal.span {d})
  obtain ⟨act,sm,inv,_,hi',heq⟩ :=
    closed_action G (I) j hj hc hk hi (Laurent.perfectoid_swan (p := p)) (Descent.perfect_residue p)
  obtain ⟨w,hw⟩ := exists_parameter (R)
  obtain ⟨P,r,u,ua,t,tr,c,s,pf,a,m,mc,sm',inv',he,b,hb,hu⟩ :=
    (statement_iff_universal p G hi' w hw).mp (h w hw)
  refine ⟨P,r,u,ua,t,tr,c,s,pf,a,m,mc,sm',inv',he,b.toRingHom.comp j,?_,?_,
    induced_extension d j hj hc hk b.toRingHom hu⟩
  · intro g y
    exact (congrArg b (heq g y)).trans (hb g _)
  · intro x
    exact (congrArg b (hc x)).trans (b.commutes _)

end ScottishTwenty.Shell
end
