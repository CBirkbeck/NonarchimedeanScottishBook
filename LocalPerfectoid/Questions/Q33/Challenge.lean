module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing
public import TauCeti.RingTheory.Huber.Adic
public import TauCeti.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.Huber.Pair.Complete
public import TauCeti.RingTheory.Perfectoid.PerfectRing

/-! # Problem 33. Sheafiness of Witt vectors -/

@[expose] public section
namespace ScottishBook.Question33
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

def Statement : Prop :=
  ∀ (A C : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T0Space C] [IsHuberRing C]
    (Ap : Subring A) (Cp : Subring C)
    (P : PairOfDefinition A) (Q : PairOfDefinition C)
    (e : A →+* C) (r : C →+ A) (t : C) (B : ℕ),
    IsRingOfIntegralElements Ap → IsSheafyForEveryPresentation Cp →
    Continuous e → (∀ a ∈ Ap, e a ∈ Cp) →
    IsPseudoUniformizer t → t ∈ Q.idealImage 1 →
    r 1 = 1 → (∀ a b, r (e a * b) = a * r b) → P.ringOfDefinition = ⊤ →
    (∀ n b, b ∈ Q.idealImage (n+B) → r b ∈ P.idealImage n) →
    IsSheafyForEveryPresentation Ap

def Completeness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R]
    [T2Space R] [CharP R p] [IsPerfectoidTateRing p R]
    (P : Pair R) (a : P.plus), IsTopologicallyNilpotent (a : R) →
    letI : WithIdeal (WittVector p P.plus) :=
      ⟨Ideal.span {(p : WittVector p P.plus), WittVector.teichmuller p a}⟩
    CompleteSpace (WittVector p P.plus) ∧ T2Space (WittVector p P.plus)

/-- Sheafiness of the full Huber ring, for every topologically nilpotent element. -/
def Sheafiness : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R]
    [T2Space R] [CharP R p] [IsPerfectoidTateRing p R]
    (P : Pair R) (x : R), IsTopologicallyNilpotent x →
    ∃ a : P.plus, (a : R) = x ∧
      letI : WithIdeal (WittVector p P.plus) :=
        ⟨Ideal.span {(p : WittVector p P.plus), WittVector.teichmuller p a}⟩
      letI := isHuberRing_adicTopology
        (Ideal.span {(p : WittVector p P.plus), WittVector.teichmuller p a})
        (Submodule.fg_span (by simp))
      IsSheafyRing (WittVector p P.plus)

def General : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] [PerfectRing S p]
    (x : S) [IsAdicComplete (Ideal.span {x}) S],
    letI : WithIdeal (WittVector p S) :=
      ⟨Ideal.span {(p : WittVector p S), WittVector.teichmuller p x}⟩
    letI := isHuberRing_adicTopology
      (Ideal.span {(p : WittVector p S), WittVector.teichmuller p x})
      (Submodule.fg_span (by simp))
    IsSheafyRing (WittVector p S)

end ScottishBook.Question33
