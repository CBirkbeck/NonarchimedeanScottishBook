module

public import LocalPerfectoid.Questions.Q40.NodeCartier
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Projectivity over the base of the relative Frobenius cokernel at a node

Even when the smoothing parameter is a zero divisor, both the coordinate
ring and the cokernel of relative Frobenius are projective base modules.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Node

variable {R : Type} [CommRing R] (t : R)

theorem projective : Module.Projective R (Ring t) := by
  have : Module.Projective R (LaurentPolynomial R) :=
    Module.Projective.of_basis (AddMonoidAlgebra.basis ℤ R)
  refine Module.Projective.of_split
    ((left t).toLinearMap.prod (right t).toLinearMap)
    ((keep t (x t) 0).coprod (keep t (y t) 1)) ?_
  apply LinearMap.ext
  intro z
  exact recover_eq t z

theorem cokernel_projective (p : ℕ) (hp : 0 < p) :
    Module.Projective R (Ring t ⧸ (powerMap t p).range.toSubmodule) := by
  let S := (powerMap t p).range.toSubmodule
  let d := LinearMap.id - (powerMap t p).toLinearMap.comp (retract t p)
  have h : S ≤ LinearMap.ker d := by
    intro z hz
    obtain ⟨u, hu⟩ := (AlgHom.mem_range _).mp (show z ∈ (powerMap t p).range from hz)
    subst z
    change powerMap t p u - powerMap t p (retract t p (powerMap t p u)) = 0
    rw [retract_powerMap t p hp, sub_self]
  have := projective t
  refine Module.Projective.of_split (S.liftQ d h) S.mkQ ?_
  apply LinearMap.ext
  intro z
  obtain ⟨a, rfl⟩ := S.mkQ_surjective z
  change S.mkQ (a - powerMap t p (retract t p a)) = S.mkQ a
  have he : S.mkQ (powerMap t p (retract t p a)) = 0 :=
    Submodule.Quotient.mk_eq_zero S |>.mpr ((powerMap t p).mem_range_self _)
  rw [map_sub, he, sub_zero]

/-- Over a characteristic-p base this is the cokernel of the inclusion
of the subalgebra of relative powers as a module over the base. -/
theorem adjoin_flat (p : ℕ) [hp : Fact p.Prime] (hc : (p : R) = 0) :
    Module.Flat R (Ring t ⧸
      (Algebra.adjoin R (Set.range fun z : Ring t ↦ z ^ p)).toSubmodule) := by
  rw [← powerMap_range t p hc]
  have := cokernel_projective t p hp.out.pos
  infer_instance

end ScottishForty.Node
end
