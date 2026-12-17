module

public import LocalPerfectoid.Questions.Q39.RingTest
public import LocalPerfectoid.Questions.Q39.ProjectionTest
public import LocalPerfectoid.Questions.Q39.ModelEquations
public import LocalPerfectoid.Questions.Q39.FinitePairing
public import LocalPerfectoid.Questions.Q39.RadiusStrong

/-! # Simultaneous integral equations for affinoids of any polyradius -/

@[expose] public section
noncomputable section
namespace ScottishBook.Question39
open TauCeti TauCeti.Huber ScottishThirtyTwo.Laurent ScottishThirtyNine.Charts
open ScottishThirtyNine.Charts.Affinoid
open scoped ScottishThirtyNine.Charts.Integral

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    {n : ℕ} (r : Fin n → ℝ) [hr : ∀ i, Fact (0 < r i)]
    (q : Disc K r →ₐ[K] B) (hc : Continuous q) (hs : Function.Surjective q)
    [IsHuberRing B] (X : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ X.plus)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

include hc hs hP in
theorem radius_sheaf : (Integral.sections P X.plus).IsSheaf := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := radius_strong r q hc hs
  exact Integral.sheaf P hP X.isRingOfIntegralElements.isPowerBounded_of_mem

include hc hs in
/-- One auxiliary list per source list works simultaneously for every
cycle in degrees 1 through j. Both denominators are one. The equations
can be written in any open bounded subring of the original algebra. -/
theorem radius_equations {R : Subring B} (ho : IsOpen (R : Set B))
    (hb : Huber.IsBounded (R : Set B)) (j : ℕ) :
    KilledThrough X P hP j ↔ Change.UnitEquations R j := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  obtain ⟨I,S,C,hS,hC,hcoh,ho',hb'⟩ := radius_model r q hc hs
  let D := S.comap (c I)
  let := (modelMap I S).toAlgebra
  obtain ⟨w,hw,L,hL,ha⟩ := finite_pairing K I S C hS hC
  have hu : IsUnit ((L 1 : D) : B) := by rw [hL];exact hw
  obtain ⟨π,hπ⟩ := Change.exists_pseudo ho'
  refine (unit_test X P hP (radius_sheaf r q hc hs X P hP)
    (fun _ hx ↦ hb'.isPowerBounded_of_mem hx) ho' j).trans ?_
  exact (Projection.iff_equations ho' hπ L hu ha j).trans
    (Change.change_unitEquations ho' hb' ho hb j)

end ScottishBook.Question39
end
