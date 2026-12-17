module
public import LocalPerfectoid.Questions.Q20.GroupCover
public import LocalPerfectoid.Questions.Q20.Symmetric

/-! # Reduction to Swan-seminormal extensions with symmetric group action -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordered
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Descent

section
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

/-- At a fixed base and parameter, test only injective extensions with
a specified group action whose fixed ring is precisely the base. -/
def groupCase (p : ℕ) [Fact p.Prime] (w : powerBoundedSubring A)
    (hw : IsPseudoUniformizer (w : A)) (G : Type) [Group G] : Prop :=
  ∀ (D : Type) [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]
    [MulSemiringAction G D] [SMulCommClass G A D] [Algebra.IsInvariant A D G],
    Injective (algebraMap A D) → SwanSeminormal D → PerfectoidCompletion D w p hw
end

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w : A)}

/-- One can prescribe a different monic equation for each integral
element. Only symmetric groups of the indicated degrees are needed. -/
theorem reduction_of_equations (hs : SwanSeminormal B)
    (h : ∀ b : plus A B, ∃ F : A[X], F.Monic ∧ aeval b.val F = 0 ∧
      groupCase p w hw (Equiv.Perm (Fin F.natDegree))) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p A))
  apply perfectoid_of_scaled v _ w hw
  intro b
  obtain ⟨F, hF, hb, hG⟩ := h b
  obtain ⟨D, _, _, _, _, _, _, x, hi, hD, hx, _⟩ :=
    symmetric (Laurent.perfectoid_swan (p := p)) (perfect_residue p) hF
  let G := Equiv.Perm (Fin F.natDegree)
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, he, ⟨ρ⟩⟩ := cover G hi (hG D hi hD)
  have hρ := map_factor ρ.toRingHom hx
  rw [Polynomial.map_map, show ρ.toRingHom.comp (algebraMap A D) = algebraMap A P from
    RingHom.ext ρ.commutes] at hρ
  exact scaled_of_splitting G he v b hs _ F hb hρ

theorem reduction (h : ∀ n : ℕ, groupCase p w hw (Equiv.Perm (Fin n))) (hs : SwanSeminormal B) :
    PerfectoidCompletion B w p hw := by
  apply reduction_of_equations hs
  intro b
  obtain ⟨F, hF, hb⟩ := Algebra.IsIntegral.isIntegral (R := A) b.val
  exact ⟨F, hF, hb, h _⟩

/-- The reduction involves no assumption on the residue characteristic,
the order of the group, separability of the equation, or injectivity
of the original extension. -/
theorem symmetric_iff :
    (∀ (D : Type) [CommRing D] [Algebra A D] [Algebra.IsIntegral A D],
      SwanSeminormal D → PerfectoidCompletion D w p hw) ↔
    (∀ n : ℕ, groupCase p w hw (Equiv.Perm (Fin n))) := by
  constructor
  · intro H n D _ _ _ _ _ _ _
    exact H D
  · intro h D _ _ _
    exact reduction h

theorem finite_group_iff :
    (∀ (D : Type) [CommRing D] [Algebra A D] [Algebra.IsIntegral A D],
      SwanSeminormal D → PerfectoidCompletion D w p hw) ↔
    (∀ (G : Type) [Group G] [Fintype G], groupCase p w hw G) := by
  constructor
  · intro H G _ _ D _ _ _ _ _ _ _
    exact H D
  · intro h
    exact symmetric_iff.mpr (fun _ ↦ h _)

end ScottishTwenty.Ordered
end
