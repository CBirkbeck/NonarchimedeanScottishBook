module

public import LocalPerfectoid.Shared.Solution

/-!
# Vanishing on a small rational domain

Suppose that for every n the element z can be factored as x^n times
an element of the closed unit ball. Then z vanishes after completed
rational localisation to the domain |x| ≤ |u| for u a topologically
nilpotent unit.
-/

public section

namespace LocalPerfectoid

open TauCeti.Huber Filter Topology
open scoped Pointwise

/-- The image of an element infinitely divisible by x with bounded
quotients vanishes under any continuous ring map making x topologically
nilpotent in a Hausdorff topological ring. -/
theorem kill_of_small_image {A : Type*} [NormedCommRing A] [IsTateRing A]
    {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    (f : A →+* B) (hf : Continuous f) (x z : A)
    (hx : IsTopologicallyNilpotent (f x))
    (hz : ∀ n : ℕ, ∃ y : A, ‖y‖ ≤ 1 ∧ z = x ^ n * y) : f z = 0 := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hb := (isBounded_closedBall_zero (R := A) 1).image_of_isPseudoUniformizer
    hπ hf.continuousAt
  apply (tendsto_const_nhds_iff (l := atTop (α := ℕ))).mp
  refine tendsto_def.mpr fun U hU ↦ ?_
  obtain ⟨V, hV, hVU⟩ := isBounded_iff.mp hb U hU
  filter_upwards [hx.eventually_mem hV] with n hn
  obtain ⟨y, hy, he⟩ := hz n
  change f z ∈ U
  rw [he, map_mul, map_pow]
  exact hVU (Set.mul_mem_mul hn (Set.mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hy)))

private theorem kill_of_bounded_fraction {A : Type*} [NormedCommRing A] [IsTateRing A]
    {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    (f : A →+* B) (hf : Continuous f) (x z : A) (u : A)
    (hu : IsTopologicallyNilpotent u) (hu' : IsUnit (f u))
    (hb : IsPowerBounded (f x * ↑hu'.unit⁻¹))
    (hz : ∀ n : ℕ, ∃ y : A, ‖y‖ ≤ 1 ∧ z = x ^ n * y) : f z = 0 := by
  have hx := hb.isTopologicallyNilpotent_mul (hu.map hf)
  rw [mul_assoc, hu'.val_inv_mul, mul_one] at hx
  exact kill_of_small_image f hf x z hx hz

/-- On the rational domain |x| ≤ |u| with u a topologically nilpotent
unit, x is topologically nilpotent. Apply this to the factorisations of z. -/
theorem kill_on_small {A : Type*} [NormedCommRing A] [IsTateRing A] [DecidableEq A]
    (u : Aˣ) (hu : IsTopologicallyNilpotent (u : A)) (x z : A)
    (hz : ∀ n : ℕ, ∃ y : A, ‖y‖ ≤ 1 ∧ z = x ^ n * y)
    (P : PairOfDefinition A)
    (h : P.HasDenominatorPower ({(u : A), x} : Finset A) (u : A)
      (Localization.Away (u : A))) :
    algebraMap A (ratLoc P ({(u : A), x} : Finset A) (u : A) h) z = 0 := by
  let c : Sparse.RationalChart A :=
    ⟨u, {(u : A), x}, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) u.isUnit⟩
  rw [algebraMap_ratLoc]
  exact kill_of_bounded_fraction (c.ι P) (c.continuous_ι P) x z c.den hu
    (c.isUnit_ι P) (c.isPowerBounded_fraction P x (by simp [c])) hz

end LocalPerfectoid
