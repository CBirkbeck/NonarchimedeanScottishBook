module
public import LocalPerfectoid.Questions.Q21.DualClopen
public import LocalPerfectoid.Questions.Q09.LaurentCover

/-! # Multiplication at the branch divisor under Laurent restrictions -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber ScottishNine.Laurent Topology

variable {A D : Type} [CommRing A] [CommRing D]

/-- Multiplication by the branch parameter induces the topology, and
base elements remain dense on the divisor. -/
def Strict (z : A) [TopologicalSpace D] (σ : A →+* D) : Prop :=
  IsInducing (fun a : D ↦ σ z * a) ∧
    DenseRange ((Ideal.Quotient.mk (Ideal.span ({σ z} : Set D))).comp σ)

attribute [local instance] Classical.decEq

/-- All complete strict charts admit the dichotomy on their divisor. -/
def Splits [TopologicalSpace A] (z : A) : Prop :=
  ∀ (D : Type) [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [CompleteSpace D] [T0Space D] [IsTateRing D] (σ : A →+* D), Strict z σ → Continuous σ →
    ∀ x : D ⧸ Ideal.span ({σ z} : Set D), Clopen.Split x ∧ Clopen.Dual x

/-- Strictness passes to either of the two completed Laurent charts. -/
def Propagates [TopologicalSpace A] (z : A) : Prop :=
  ∀ (D : Type) [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [CompleteSpace D] [T0Space D] [IsTateRing D] [IsStablyUniform D] (σ : A →+* D),
    Strict z σ → Continuous σ → (∀ x : D ⧸ Ideal.span ({σ z} : Set D), Clopen.Split x ∧
    Clopen.Dual x) →
    ∀ (P : PairOfDefinition D) (T : Finset D) (s : D)
      (h : P.HasDenominatorPower T s (Localization.Away s)),
      ((s = 1 ∧ ∃ f, T = {f, 1}) ∨ (∃ f, s = f ∧ T = {1})) →
      letI := P.locUniformSpace T s (Localization.Away s) h
      haveI := P.isUniformAddGroup_locUniformSpace T s (Localization.Away s) h
      haveI := P.isTopologicalRing_locUniformSpace T s (Localization.Away s) h
      Strict z ((P.toCompletionLoc T s (Localization.Away s) h).comp σ)

end ScottishTwentyOne.TameRoot
end
