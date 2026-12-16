module
public import LocalPerfectoid.Questions.Q20.Specialized
public import LocalPerfectoid.Questions.Q20.Critical
public import LocalPerfectoid.Questions.Q20.Deform

/-! # Reducing general Swan completion to generically étale prime-degree equations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical

open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial SwanObject

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

/-- The threshold can be taken as large as desired. The scalar cutting out
the exceptional locus need only be regular, and can depend on the polynomial. -/
def PrimeTest (p : ℕ) [Fact p.Prime] (m : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [IsPerfectoidTateRing p R] (P : R[X]) (hP : P.Monic),
    P.natDegree.Prime → max m p < P.natDegree → RegularBranch P →
      ∀ (v : powerBoundedSubring R) (hv : IsPseudoUniformizer (v:R)),
        let : Module.Finite R (AdjoinRoot P) := hP.finite_adjoinRoot
        Statement p v hv (AdjoinRoot P)

variable {m : ℕ}

theorem from_test [Nontrivial A] (h : PrimeTest p m) (hs : SwanSeminormal B) (x : B)
    {F : A[X]} (hF : F.Monic) (he : aeval x F = 0) : Image.Specialized A p x := by
  obtain ⟨P,hP,hd,hprime,hlarge⟩ := padded hF (max m p)
  obtain ⟨H,hH,hcrit⟩ := values hP
    (large_unit p hprime ((le_max_right _ _).trans_lt hlarge))
  obtain ⟨R,_,_,_,_,_,_,_,_,i,e,t,_,hc,hi,ht,hreg⟩ := Image.deform p H hH
  obtain ⟨hQ,hdeg,hsp⟩ := specialize hP hprime.pos hi t ht
  obtain ⟨v,hv⟩ := exists_parameter R
  have hgood := h R _ hQ (hdeg.symm ▸ hprime) (hdeg.symm ▸ hlarge)
    (branch hcrit i t hreg) v hv
  apply Image.Specialized.root e hc v hv _ hQ hgood hs
  rw [hsp]
  obtain ⟨L,rfl⟩ := hd
  rw [map_mul,he,zero_mul]

theorem enough [Algebra.IsIntegral A B] (h : PrimeTest p m) (hs : SwanSeminormal B)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  cases subsingleton_or_nontrivial A with
  | inl hA =>
    have : Subsingleton B := (algebraMap A B).codomain_trivial
    apply Ordered.reduction_of_equations hs
    intro b
    refine ⟨1,monic_one,Subsingleton.elim _ _,?_⟩
    rw [natDegree_one]
    have := Equiv.Perm.isSolvable (α := Fin 0) (by simp)
    intro D _ _ _ _ _ _ hi hd
    exact Solvable.perfectoid_any (Equiv.Perm (Fin 0)) hi hd w hw
  | inr hA =>
    apply Image.generated_specialized w hw Set.univ
    · intro b _
      obtain ⟨F,hF,hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
      exact from_test h hs b hF hb
    intro q hq b
    let c : Algebra.adjoin A (Set.univ : Set B) := ⟨b,Algebra.subset_adjoin trivial⟩
    refine ⟨1,c,hq.one_notMem,?_⟩
    rw [map_one,one_mul,show algebraMap _ B c = b from rfl,sub_self]
    exact Ideal.zero_mem _

/-- The reduction varies the perfectoid base and works in all characteristics. -/
theorem finite_iff_prime_test (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
      [IsPerfectoidTateRing p A] (w : powerBoundedSubring A)
      (hw : IsPseudoUniformizer (w:A)), FiniteCase p w hw) ↔ PrimeTest p m := by
  constructor
  · intro h R _ _ _ _ _ _ _ _ P hP _ _ _ v hv
    exact finite_iff_monic.mp (h R v hv) P hP
  intro h A _ _ _ _ _ _ _ _ w hw D _ _ _
  unfold Statement
  intro S alg tower intS
  exact enough h (swan D) w hw

end ScottishTwenty.Critical
end
