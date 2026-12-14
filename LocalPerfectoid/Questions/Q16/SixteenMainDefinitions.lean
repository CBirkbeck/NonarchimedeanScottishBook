module

public import LocalPerfectoid.Questions.Q16.SixteenArrow
public import LocalPerfectoid.Questions.Q16.SixteenGluing

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section

open Set Topology OnePoint
namespace ScottishSixteen
universe u v
noncomputable section
attribute [local instance] t2_A t2_P
variable {V : Type u} [TopologicalSpace V] [CompactSpace V]
  {L : Type v} [TopologicalSpace L] [LocallyCompactSpace L] (f : V → A)

/-- Pairs of lifts of the same point. -/
abbrev Diagonal := {p : V × V // f p.1 = f p.2}

/-- Pairs of lifts of a point of row n and its translate. We retain the
coordinate in P to make its projection explicit. -/
abbrev RowPairs (n : ℕ) :=
  {p : (V × V) × P // f p.1.1 = row n p.2 ∧ f p.1.2 = row n (flipP p.2)}

variable {Y : Type*} (q : X → Y)

/-- The set of arrows over an invariant map q after pulling back along
a cover of the first chart. We deliberately allow any locally compact
topology on this set. -/
def Kernel := {p : V × V // q (chart false (f p.1)) = q (chart false (f p.2))}

def kernelDiagonal (x : Diagonal f) : Kernel f q :=
  ⟨x.val,congrArg (fun a ↦ q (chart false a)) x.property⟩

def kernelRow (h : ∀ z, q (act z) = q z) (n : ℕ) (x : RowPairs f n) : Kernel f q :=
  ⟨x.val.1, by
    rw [x.property.1, x.property.2]
    exact invariant_agrees_on_rows q h n x.val.2⟩

end
end ScottishSixteen
end
