module
public import LocalPerfectoid.Questions.Q05.FiveNegativeConstants
public import TauCeti.RingTheory.Perfectoid.PerfectRing
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.Pair
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A perfectoid ring of bounded sequences for Problem 5

The ring of integers is a full product of closed unit balls. The ambient
Tate ring consists of uniformly bounded sequences with the supremum norm.
-/

@[expose] public section
namespace ScottishFive
open TauCeti.Huber TauCeti.Perfectoid
open scoped BoundedContinuousFunction
open BoundedContinuousFunction
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

namespace Sequences

private theorem ultra : IsUltrametricDist (ℕ →ᵇ K) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g =>
    BoundedContinuousFunction.norm_le_of_nonempty.mpr fun n => by
      rw [_root_.add_apply]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (f.norm_coe_le_norm n) (g.norm_coe_le_norm n))

local instance : IsUltrametricDist (ℕ →ᵇ K) := ultra

local instance : IsTateRing (ℕ →ᵇ K) := IsTateRing.of_normedAlgebra K _

private theorem coord_le (f : ℕ →ᵇ K) (hf : IsPowerBounded f) (n : ℕ) :
    ‖f n‖ ≤ 1 := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := ℕ →ᵇ K)
  obtain ⟨C, hC⟩ := hπ.isBounded_iff_forall_norm_le.mp (isPowerBounded_iff.mp hf)
  by_contra! h
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt C h
  have hle : ‖(f ^ d) n‖ ≤ C :=
    ((f ^ d).norm_coe_le_norm n).trans (hC _ ⟨d, rfl⟩)
  rw [_root_.pow_apply, norm_pow] at hle
  exact hd.not_ge hle

private def plusEquiv :
    powerBoundedSubring (ℕ →ᵇ K) ≃+* (ℕ → coeffPlus K) where
  toFun f n := ⟨f.val n, coord_le f.val (mem_powerBoundedSubring.mp f.property) n⟩
  invFun f :=
    let g := ofNormedAddCommGroup (fun n => (f n : K))
      continuous_of_discreteTopology 1 (fun n => (f n).property)
    ⟨g, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one
      (BoundedContinuousFunction.norm_le_of_nonempty.mpr (fun n => (f n).property)))⟩
  left_inv _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)
  right_inv _ := funext fun _ => Subtype.ext rfl
  map_mul' _ _ := funext fun _ => Subtype.ext rfl
  map_add' _ _ := funext fun _ => Subtype.ext rfl

private theorem uniform : IsUniform (ℕ →ᵇ K) :=
  ⟨(isBounded_closedBall_zero (R := ℕ →ᵇ K) 1).subset fun f hf =>
    mem_closedBall_zero_iff.mpr (BoundedContinuousFunction.norm_le_of_nonempty.mpr
      (coord_le f hf))⟩

variable (p : ℕ) [Fact p.Prime] [CharP K p]

omit [IsUltrametricDist K] [Fact p.Prime] in
private theorem char : CharP (ℕ →ᵇ K) p := by
  let : Nontrivial (ℕ →ᵇ K) :=
    nontrivial_of_ne (1 : ℕ →ᵇ K) 0 fun h =>
      one_ne_zero (α := K) (congrArg (fun f : ℕ →ᵇ K => f 0) h)
  let i := algebraMap K (ℕ →ᵇ K)
  exact (i.charP_iff i.injective p).mp inferInstance

variable [CompleteSpace K] [IsAlgClosed K]

private theorem perfectoid : IsPerfectoidTateRing p (ℕ →ᵇ K) := by
  let : IsUniform (ℕ →ᵇ K) := uniform
  let : CharP (ℕ →ᵇ K) p := char p
  let : CharP (powerBoundedSubring (ℕ →ᵇ K)) p :=
    ((powerBoundedSubring (ℕ →ᵇ K)).subtype.charP_iff Subtype.val_injective p).mpr inferInstance
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := ℕ →ᵇ K)
  have hπ' := IsPowerBounded.of_isTopologicallyNilpotent hπ.isTopologicallyNilpotent
  refine IsPerfectoidTateRing.of_forall_exists_pow_eq
    ⟨π, mem_powerBoundedSubring.mpr hπ'⟩ hπ (by rw [CharP.cast_eq_zero _ p]; exact dvd_zero _) ?_
  intro f
  choose g hg using fun n => IsAlgClosed.exists_pow_nat_eq (f.val n) (Fact.out : p.Prime).pos
  have hb (n : ℕ) : ‖g n‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero, ← norm_pow, hg]
    exact coord_le _ (mem_powerBoundedSubring.mp f.property) n
  refine ⟨ofNormedAddCommGroup g continuous_of_discreteTopology 1 hb, ?_⟩
  apply BoundedContinuousFunction.ext
  intro n
  rw [_root_.pow_apply]
  exact hg n

end Sequences

open scoped ScottishBookTame.Model in
/-- The product of the rings of integers in the completed algebraic closure
is the integral subring of a characteristic-p perfectoid Tate pair. -/
theorem exists_product_pair (p : ℕ) [Fact p.Prime] :
    ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (_ : CharP R p) (_ : IsPerfectoidTateRing p R) (S : Pair R),
      Nonempty (S.plus ≃+* (ℕ → coeffPlus (ScottishBookTame.Model.K p))) := by
  let L := ScottishBookTame.Model.K p
  let : IsUltrametricDist (ℕ →ᵇ L) := Sequences.ultra
  let : IsTateRing (ℕ →ᵇ L) := IsTateRing.of_normedAlgebra L _
  refine ⟨ℕ →ᵇ L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Sequences.char p, Sequences.perfectoid p,
    Pair.powerBounded _, ?_⟩
  rw [Pair.powerBounded_plus]
  exact ⟨Sequences.plusEquiv (K := L)⟩

end
end ScottishFive
