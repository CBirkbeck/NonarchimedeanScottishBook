module
public import LocalPerfectoid.Questions.Q20.ContinuousSwan
public import LocalPerfectoid.Questions.Q20.TargetReduction

/-! # Perfectoid targets with the universal property of the boundary -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


open Solvable Ordered Descent

/-- Continuous extension out of the boundary ring. The input map need only
be continuous on the base. In particular no topology on B is needed. -/
def Extends (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [UniformSpace A]
    {B P : Type} [CommRing B] [Algebra A B] [CommRing P] [UniformSpace P] (b : B →+* P) : Prop :=
  ∀ (E : Type) [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
      [IsTateRing E] [CompleteSpace E] [T2Space E] [IsPerfectoidTateRing p E]
      (f : B →+* E), Continuous (f.comp (algebraMap A B)) →
    ∃! k : P →+* E, Continuous k ∧ ∀ y, k (b y) = f y

/-- A perfectoid algebra with the original fixed ring that also realizes
the universal continuous extensions of maps to perfectoid rings. -/
def UniversalTarget (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    (A B : Type) [CommRing A] [UniformSpace A] [CommRing B] [Algebra A B]
    [MulSemiringAction G B] : Prop :=
  ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
    (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
    (_ : IsPerfectoidTateRing p P) (_ : Algebra A P) (_ : MulSemiringAction G P)
    (_ : ContinuousConstSMul G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G),
    IsEmbedding (algebraMap A P) ∧ ∃ b : B →ₐ[A] P, (∀ g : G, ∀ y, b (g • y) = g • b y) ∧
      Extends p A b.toRingHom

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    {B D : Type} [CommRing B] [Algebra A B] [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hi : Injective (algebraMap A B))
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))

include hi in
theorem universal_of_completion (j : B →ₐ[A] D) (hj : Subintegral j.toRingHom)
    (hs : SwanSeminormal D) (h : PerfectoidCompletion D w p hw) :
    UniversalTarget p G A B := by
  obtain ⟨hi',act,hc,hInv,heq⟩ := lift_action (Laurent.perfectoid_swan (p := p))
    (perfect_residue p) hs (j := j) hj hi (fun s : G ↦ MulSemiringAction.toAlgHom A B s)
    (fun x ↦ one_smul G x) (fun s t x ↦ mul_smul s t x)
    (fun _ _ f g h ↦ Vertical.conjugate G f g h)
  let := localize D w hw
  let : UniformSpace D := awayUniformSpace (parameter D w) D
  let : IsUniformAddGroup D := isUniformAddGroup_awayUniformSpace (π := parameter D w)
  let : IsTopologicalRing D := isTopologicalRing_awayTopology (π := parameter D w)
  have hb := hasBasis_nhds_zero_awayTopology (π := parameter D w) (A := D)
  let : IsTateRing D := isTateRing_of_hasBasis hb
  have ht : IsPerfectoidTateRing p (Completion D) := h.2
  obtain ⟨a,act',hc',hcomm,hInv',he,hej,heq'⟩ := completed_any (G := G) (p := p) hw hb hi'
  let i : D →ₐ[A] Completion D :=
    { Completion.coeRingHom with commutes' := fun a ↦ (hej a).symm }
  refine ⟨Completion D,_,_,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ht,a,act',hc',hcomm,hInv',he,i.comp j,?_,?_⟩
  · intro g y
    exact (congrArg i (heq g y).symm).trans (heq' g (j y)).symm
  · intro E _ _ _ _ _ _ _ _ f hf
    have : IsUniform E := IsPerfectoidTateRing.isUniform p
    exact extend_swan hw hb j hj (Laurent.perfectoid_swan (p := p)) f hf

include hi in
/-- Existence of any target with the right fixed ring is equivalent to
existence of the canonical one with the extension property. -/
theorem statement_iff_universal [Algebra.IsIntegral A B] :
    Statement p w hw B ↔ UniversalTarget p G A B := by
  constructor
  · intro h
    let D := ring B
    let : Algebra A D := ((algebraMap B D).comp (algebraMap A B)).toAlgebra
    have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsIntegral A D := Algebra.IsIntegral.trans B
    exact universal_of_completion p G hi w hw (IsScalarTower.toAlgHom A B D)
      (subintegral B) (swan B) h
  · rintro ⟨P,r,u,ua,t,tr,c,s,h,a,m,mc,sm,inv,he,b,_⟩
    exact (statement_iff_target p G hi w hw).mpr ⟨P,r,u,ua,t,tr,c,s,h,a,m,mc,sm,inv,he,⟨b⟩⟩

end ScottishTwenty.Shell
end
