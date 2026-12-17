module

public import LocalPerfectoid.Questions.Q33.Pair
public import LocalPerfectoid.Questions.Q33.Projection
public import LocalPerfectoid.Questions.Q33.Descent
public import TauCeti.RingTheory.Huber.Adic
public import LocalPerfectoid.Shared.PerfectoidStable
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform

/-! # From a normed algebra with approximate roots to adic sheafiness -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Laurent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {A D : Type} [NormedCommRing A] [CompleteSpace A] [IsHuberRing A]
    [NormedCommRing D] [IsUltrametricDist D] [NormOneClass D]

set_option maxHeartbeats 1600000

theorem sheafy (p : ℕ) [Fact p.Prime] (h : ∀ a : D, ‖a^p‖ = ‖a‖^p)
    (hp : ‖(p:D)‖ ≤ Real.exp (-1))
    (hr : ∀ a : D, ∃ b : D, ‖a - b^p‖ ≤ Real.exp (-1) * ‖a‖)
    (I : Ideal A) (hi : IsAdic I) (fg : I.FG)
    (hs : ∀ n : ℕ, ∀ a : A, ‖a‖ ≤ Real.exp (-((n+1:ℕ) : ℝ)) → a ∈ I^n)
    (f : A →+* D) (l : D →+ A)
    (hf : ∀ a, ‖f a‖ = ‖a‖) (hb : ∀ a : A, ‖a‖ ≤ 1)
    (lf : ∀ a, l (f a) = a) (ll : ∀ a b, l (f a * b) = a * l b)
    (hl : ∀ b, ‖l b‖ ≤ ‖b‖) :
    IsSheafyRing A := by
  have := perfectoid p h hp hr
  have := LocalPerfectoid.ScottishBook.Step.stable p (B D)
  have hc : IsSheafyForEveryPresentation (powerBoundedSubring (B D)) :=
    isSheafyRing_of_isStablyUniform.isSheafyForEveryPresentation
      (isRingOfIntegralElements_powerBoundedSubring _)
  have cf : Continuous f :=
    Isometry.continuous (Isometry.of_dist_eq fun a b ↦ by
      rw [dist_eq_norm,dist_eq_norm,← map_sub,hf])
  let e := c.comp f
  have ce : Continuous e := cont_c.comp cf
  obtain ⟨r,h1,hlin,hbnd⟩ := projection f l lf ll hl
  obtain ⟨Q,hQ,hqn⟩ := pair_exists p h hp
  apply isSheafyRing_iff_forall_isSheafyForEveryPresentation.mpr
  intro Ap ha
  refine sheafy_of_filtered_retraction (B := 1) ha hc ce ?_ (pseudo_t D) hQ h1 hlin
    (PairOfDefinition.adic_ringOfDefinition I hi fg) ?_
  · intro a _
    apply mem_powerBoundedSubring.mpr
    apply (pb_iff p h hp _).mpr
    change ‖c (f a)‖ ≤ 1
    rw [norm_c,hf]
    exact hb a
  · intro n b hu
    rw [PairOfDefinition.adic_idealImage]
    apply hs
    apply (hbnd b).trans
    simpa only [← Real.exp_natCast_mul, mul_neg, mul_one] using hqn _ b hu

end ScottishThirtyThree.Laurent
end
