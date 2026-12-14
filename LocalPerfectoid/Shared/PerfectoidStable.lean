module
public import LocalPerfectoid.Shared.ChangeChart
public import LocalPerfectoid.Shared.SharpApproximation

/-! # Rational localisations of arbitrary perfectoid Tate rings -/
public section
namespace LocalPerfectoid.ScottishBook.Step
open TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.Sparse

theorem rational (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] (c : RationalChart A)
    (P : PairOfDefinition A) : c.Perfectoid P p := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  have h := (π.isPseudoUniformizer_root_zero.map (c.continuous_ι P)).isTopologicallyNilpotent
    |>.mul_const (↑(c.isUnit_ι P).unit⁻¹)
  rw [zero_mul] at h
  obtain ⟨k,hk⟩ := (h.eventually_mem
    ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  choose f hf he using fun a : A ↦ approximate p a π k
  apply changeChart c P π k (by rw [map_pow]; exact mem_powerBoundedSubring.mp hk) f hf
  intro B _ _ _ _ _ _ _ ρ hρ a b ha hb
  have H := he a ρ hρ b ha hb
  rw [map_sub] at H
  exact H

theorem stable (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] : IsStablyUniform A := by
  constructor
  intro P T s hT
  let c : RationalChart A := ⟨s,T,IsTateRing.eq_top_of_isOpen hT⟩
  have : IsPerfectoidTateRing p (c.model P) := rational p c P
  exact IsPerfectoidTateRing.isUniform p (R := c.model P)

end LocalPerfectoid.ScottishBook.Step
