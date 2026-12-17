module
public import LocalPerfectoid.Questions.Q21.TwentyOneRamified
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.Huber.ModuleTopology.Uniform

/-! # Uniformity of a tame root extension at the branch point

For a power basis given by t^d = z with d invertible, the trace of
t^(d-i) x is d z times the i-th coordinate of x. Boundedness of traces
over a uniform Tate base controls the coordinates if multiplication by
z induces the topology. This works over rings with zero divisors.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open Polynomial TauCeti TauCeti.Huber Topology Pointwise Filter

variable {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    {d : ℕ} (b : Module.Basis (Fin d) B A) {t : A} {z : B}
    (hb : ∀ i, b i = t ^ i.val) (ht : t ^ d = algebraMap B A z)

include hb ht in
theorem trace_low {k : ℕ} (hk : 0 < k) (hk' : k < d) : Algebra.trace B A (t ^ k) = 0 := by
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  apply Finset.sum_eq_zero
  intro i _
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  change b.repr (t ^ k * b i) i = 0
  rw [hb i, ← pow_add]
  by_cases h : k + i.val < d
  · let j : Fin d := ⟨k + i.val, h⟩
    have hne : j ≠ i := Fin.ne_of_val_ne (by dsimp [j]; omega)
    rw [← show b j = _ from hb j, b.repr_self_apply, ite_eq_right hne]
  · let j : Fin d := ⟨k + i.val - d, by omega⟩
    have hne : j ≠ i := Fin.ne_of_val_ne (by dsimp [j]; omega)
    rw [show k + i.val = d + j.val by dsimp [j]; omega, pow_add, ht,
      ← Algebra.smul_def, ← hb j, map_smul, Finsupp.smul_apply, b.repr_self_apply,
      ite_eq_right hne, smul_zero]

include hb ht in
theorem trace_pair (i j : Fin d) :
    Algebra.trace B A (t ^ (d - i.val) * b j) =
      if i = j then (d : B) * z else 0 := by
  rw [hb j, ← pow_add]
  split
  · next h =>
      rw [h, Nat.sub_add_cancel j.isLt.le, ht, Algebra.trace_algebraMap_of_basis b,
        Fintype.card_fin, nsmul_eq_mul]
  · next h =>
      have hne : i.val ≠ j.val := fun he ↦ h (Fin.ext he)
      by_cases hlt : d - i.val + j.val < d
      · exact trace_low b hb ht (by omega) hlt
      · rw [show d - i.val + j.val = d + (j.val - i.val) by omega, pow_add, ht,
          ← Algebra.smul_def, map_smul, trace_low b hb ht (by omega) (by omega), smul_zero]

include hb ht in
theorem trace_coord (x : A) (i : Fin d) :
    Algebra.trace B A (t ^ (d - i.val) * x) = (d : B) * (z * b.repr x i) := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, trace_pair b hb ht]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, smul_eq_mul]; ring
  · intro j _ h
    rw [ite_eq_right (Ne.symm h), smul_zero]
  · simp

/-- A topologically exact multiplication map reflects boundedness. -/
theorem bounded_preimage [TopologicalSpace B] (hz : IsInducing (fun a : B ↦ z * a))
    {S : Set B} (hS : IsBounded S) : IsBounded ((fun a : B ↦ z * a) ⁻¹' S) := by
  apply Huber.isBounded_iff.mpr
  intro U hU
  rw [hz.nhds_eq_comap, mul_zero, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨V, hV, hVW⟩ := Huber.isBounded_iff.mp hS W hW
  refine ⟨V, hV, ?_⟩
  rintro _ ⟨v, hv, a, ha, rfl⟩
  apply hWU
  change z * (v * a) ∈ W
  rw [mul_left_comm]
  exact hVW (Set.mul_mem_mul hv ha)

section Uniform

variable [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] [IsUniform B]
    [TopologicalSpace A] [IsModuleTopology B A]

include hb ht in
/-- The trace pairing need only be perfect up to a topologically
exact scalar. The parameter itself need not be power-bounded. -/
theorem uniform_basis (hd : IsUnit (d : B)) (hz : IsInducing (fun a : B ↦ z * a)) :
    IsUniform A := by
  have : Module.Free B A := Module.Free.of_basis b
  have : Module.Finite B A := Module.Finite.of_basis b
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing B A
  have : IsTateRing A := IsTateRing.of_isModuleTopology (A := B)
  have : ContinuousSMul B A := IsModuleTopology.toContinuousSMul B A
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  have hcoord (i : Fin d) :
      IsBounded (b.coord i '' {x : A | IsPowerBounded x}) := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, π ^ n • t ^ (d - i.val) ∈ powerBoundedSubring A := by
      have h := ((hπ.isTopologicallyNilpotent.map (continuous_algebraMap B A)).mul_const
        (t ^ (d - i.val)))
      rw [zero_mul] at h
      simpa [Algebra.smul_def] using
        (h.eventually_mem ((isOpen_powerBoundedSubring A).mem_nhds (zero_mem _))).exists
    have hu := (hπ.isUnit.pow n).mul hd
    have hs := (isBounded_singleton (↑hu.unit⁻¹ : B)).mul
      (isBounded_image_projectiveTrace_setOf_isPowerBounded (A := B) (B := A))
    refine (bounded_preimage hz hs).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, rfl, _, ⟨(π ^ n • t ^ (d - i.val)) * x,
      (mem_powerBoundedSubring.mp hn).mul hx, rfl⟩, ?_⟩
    rw [Algebra.projectiveTrace_eq_trace, smul_mul_assoc, map_smul, trace_coord b hb ht,
      smul_eq_mul]
    change (↑hu.unit⁻¹ : B) * (π ^ n * (↑d * (z * b.repr x i))) = z * b.repr x i
    rw [← mul_assoc (π ^ n), ← mul_assoc, hu.val_inv_mul, one_mul]
  have hs : IsBounded (⋃ i : Fin d,
      algebraMap B A '' (b.coord i '' {x : A | IsPowerBounded x}) * {b i}) :=
    isBounded_iUnion fun i ↦ ((hcoord i).image_of_isTateRing
      (continuous_algebraMap B A).continuousAt).mul (isBounded_singleton _)
  refine isUniform_iff.mpr <| hs.addSubgroupClosure.subset fun x hx ↦ ?_
  rw [← b.sum_repr x]
  refine sum_mem fun i _ ↦ AddSubgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, ?_⟩)
  rw [Algebra.smul_def]
  exact Set.mul_mem_mul ⟨_, ⟨x, hx, rfl⟩, rfl⟩ rfl

/-- Uniformity of the actual finite free ramified extension. -/
theorem uniform (p : ℕ) (hd : IsUnit ((p + 1 : ℕ) : B))
    (hz : IsInducing (fun a : B ↦ z * a)) : IsUniform (Ramified p z) := by
  rcases subsingleton_or_nontrivial B with h | h
  · have : Subsingleton (Ramified p z) := subsingleton_of_zero_eq_one (by
      simpa using congrArg (algebraMap B (Ramified p z)) (Subsingleton.elim 0 1))
    exact isUniform_iff.mpr ((isBounded_singleton _).subset fun x _ ↦
      Set.mem_singleton_iff.mpr (Subsingleton.elim x 0))
  exact uniform_basis (AdjoinRoot.basisXPowSubC (p + 1) z)
    (AdjoinRoot.basisXPowSubC_apply (p + 1) z) (relation p z) hd hz

end Uniform

section Tensor
open TensorProduct

variable (D : Type*) [CommRing D] [Algebra B D]
    [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
    [CompleteSpace D] [T2Space D] [IsUniform D]
    [TopologicalSpace (D ⊗[B] A)] [IsModuleTopology D (D ⊗[B] A)]

include hb ht in
theorem uniform_tensor (hd : IsUnit (d : B))
    (hz : IsInducing (fun a : D ↦ algebraMap B D z * a)) : IsUniform (D ⊗[B] A) := by
  let u : A →ₐ[B] D ⊗[B] A := Algebra.TensorProduct.includeRight
  apply uniform_basis (b.baseChange D) (t := u t) _ _ _ hz
  · intro i
    rw [Module.Basis.baseChange_apply, hb, ← map_pow]
    rfl
  · rw [← map_pow, ht, u.commutes, IsScalarTower.algebraMap_apply B D (D ⊗[B] A)]
  · simpa only [map_natCast] using hd.map (algebraMap B D)

end Tensor

end ScottishTwentyOne.TameRoot
end
