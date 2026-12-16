module
public import LocalPerfectoid.Questions.Q20.LiftTarget
public import LocalPerfectoid.Questions.Q20.ShellNorm
public import LocalPerfectoid.Questions.Q20.ScaleContract

/-! # Simultaneous normalization of the base and cut -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Solvable SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


variable {A B : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [CommRing B] [Algebra A B] {p : ℕ} [hp : Fact p.Prime]

theorem ClosedTarget.mul {G : Type} [Group G] [MulSemiringAction G B]
    {d : A} (h : ClosedTarget d p G B) {u : A} (hu : IsUnit u) :
    ClosedTarget (u*d) p G B := by
  have he : Ideal.span {u*d} = Ideal.span {d} :=
    Ideal.span_singleton_mul_left_unit hu _
  let Q (J : Ideal A) : Prop :=
    ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
      (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
      (_ : IsPerfectoidTateRing p P) (_ : Algebra (A ⧸ J) P) (_ : MulSemiringAction G P)
      (_ : ContinuousConstSMul G P) (_ : SMulCommClass G (A ⧸ J) P) (_ : Algebra.IsInvariant (A ⧸ J) P G),
      IsEmbedding (algebraMap (A ⧸ J) P) ∧ ∃ b : B →+* P, (∀ g : G, ∀ y, b (g • y) = g • b y) ∧
        (∀ a, b (algebraMap A B a) = algebraMap (A ⧸ J) P (Ideal.Quotient.mk J a)) ∧
        BoundaryExtends p (u*d) b
  change Q (Ideal.span {u*d}).radical.closure
  rw [he]
  unfold Q
  obtain ⟨P,r,un,ua,t,tr,c,s,pf,a,m,mc,sm,inv,hemb,b,hg,hc,hb⟩ := h
  refine ⟨P,r,un,ua,t,tr,c,s,pf,a,m,mc,sm,inv,hemb,b,hg,hc,?_⟩
  intro E _ _ _ _ _ _ _ _ f hf hd
  rw [map_mul,map_mul] at hd
  exact hb E f hf ((hu.map (f.comp (algebraMap A B))).mul_right_inj.mp
    (hd.trans (mul_zero _).symm))

variable [IsUniformAddGroup A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A]

include hp in
theorem small_parameter :
    ∃ w : powerBoundedSubring A, IsPseudoUniformizer (w:A) ∧
      w^(8*p) ∣ (p:powerBoundedSubring A) := by
  obtain ⟨v⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  refine ⟨v.rootPB 3,by rw [v.coe_rootPB]; exact v.isPseudoUniformizer_root 3,?_⟩
  have h : 8 ≤ p^3 := Nat.pow_le_pow_left hp.out.two_le 3
  apply dvd_trans (pow_dvd_pow (v.rootPB 3) (Nat.mul_le_mul_right p h))
  rw [pow_mul,v.rootPB_pow]
  let w : powerBoundedSubring A := ⟨_, mem_powerBoundedSubring.mpr <|
    .of_isTopologicallyNilpotent v.isPseudoUniformizer.isTopologicallyNilpotent⟩
  have hw : v.rootPB 0 = w := Subtype.ext ((v.coe_rootPB 0).trans (v.coeffMonoidHom_roots 0).symm)
  rw [hw]
  exact v.pow_dvd

end ScottishTwenty.Shell
end
