module
public import LocalPerfectoid.Questions.Q32.Taylor32Strict
public import LocalPerfectoid.Questions.Q32.Gen32Disc
public import LocalPerfectoid.Questions.Q32.AnalyticTranslationMixed

/-!
# Strict multiplication on every chart of a relative polydisc

For a nonzero restricted series over the field, multiplication by that series is
a closed embedding on every iterated rational localization after completed
base change to a perfectoid algebra.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Taylor32
open Desc32 TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor Filter Topology

set_option maxHeartbeats 1800000
local notation:max "Disc" n:max K:max =>
  _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => 1)

variable (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    [NormedAlgebra K A] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]

include p in
theorem principal_disc (n : ℕ) (a : Disc n K) (ha : a ≠ 0) :
    letI := tensorDiscAdic K A
    letI := gaussDiscAdic K n
    PrincipalCondition a (inr K A (Disc n K)) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  have _ := (problem32_gauss_all (A := A) K p n).1
  obtain ⟨I,l,σ,π,h,hk,hs⟩ := tame_disc K n
  exact @Tame.tensor_principal I l (Disc n K) _ σ K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ π
    h hk a (fun S hS => hs S hS a ha)

end LocalPerfectoid.ScottishBook.Taylor32
