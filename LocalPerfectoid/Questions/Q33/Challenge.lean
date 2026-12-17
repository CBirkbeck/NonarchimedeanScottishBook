module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafForEveryPresentation
public import TauCeti.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.Huber.Pair.Complete
public import TauCeti.RingTheory.Perfectoid.PerfectRing

/-! # Problem 33. Filtered descent of sheafiness and completeness of the Witt ring -/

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

end ScottishBook.Question33
