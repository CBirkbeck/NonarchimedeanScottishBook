module
public import LocalPerfectoid.Questions.Q20.KillMinor

/-! # Reduction of Problem 20 to one open and closed comparison -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


variable (p : ℕ) [hp : Fact p.Prime]

theorem all_ranks (h : Step p) (G : Type) [Group G] [Fintype G]
    (ι : Type) [Fintype ι] (r : ℕ) : RankCase p G ι r := by
  induction r with
  | zero => exact rank_zero p G ι
  | succ r ih => exact next_rank p G ι ih (remove_minor p G ι h)

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A]

theorem finite_of_step (h : Step p)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) : FiniteCase p w hw := by
  apply (finite_iff_reduced p w hw).mpr
  intro G B _ _ _ _ _ _ _ _ _ hi
  obtain ⟨n,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.fg_top (R := A) (M := B))
  obtain ⟨t,ht⟩ := trace G hi
  exact of_rank_cases p G (Fin n) (all_ranks p h _ _ _) A B hi t ht b hb w hw

/-- The uniform completion problem is equivalent to lifting across one
principal closed set, with a finite group action and an étale complement. -/
theorem finite_iff_step :
    (∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
      [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
      [IsPerfectoidTateRing p R] (w : powerBoundedSubring R)
      (hw : IsPseudoUniformizer (w:R)), FiniteCase p w hw) ↔ Step p := by
  constructor
  · intro h R B G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi d hd he I _ _ _ D _ _ _ j hj hc hk hD w hw
    exact h R w hw B
  · intro h R _ _ _ _ _ _ _ _ w hw
    exact finite_of_step p h w hw

end ScottishTwenty.Shell
end
