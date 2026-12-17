module
public import LocalPerfectoid.Questions.Q21.TwentyOneRamified

/-!
# Integral basis for the ramified tower in characteristic p

The p² power map preserves each of the p+1 summands of the power basis.
Since z has norm one, this raises each coefficient norm to the p² power.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne
open TauCeti TauCeti.Huber Polynomial Topology Pointwise

variable {B : Type*} [NormedCommRing B] [NormOneClass B] [NormMulClass B]
    (p : ℕ) [hp : Fact p.Prime] [CharP B p] (z : B)

abbrev pb := AdjoinRoot.powerBasis' (monic_X_pow_sub_C z (Nat.succ_ne_zero p))

omit [NormOneClass B] [NormMulClass B] [CharP B p] in
theorem basis_pow_sq (i : Fin (pb p z).dim) :
    (pb p z).basis i ^ (p ^ 2) = (z ^ ((p - 1) * i.val)) • (pb p z).basis i := by
  have h : p ^ 2 = (p + 1) * (p - 1) + 1 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    rw [hn, Nat.succ_sub_one]
    simp only [Nat.succ_eq_add_one]
    ring
  rw [PowerBasis.basis_eq_pow, Algebra.smul_def, map_pow]
  change (parameter p z ^ i.val) ^ (p ^ 2) = algebraMap B (Ramified p z) z ^ _ *
    parameter p z ^ i.val
  rw [← relation, ← pow_mul, ← pow_mul, ← pow_add, h]
  congr 1
  ring

omit [NormOneClass B] [NormMulClass B] in
theorem coord_pow_sq (x : Ramified p z) (i : Fin (pb p z).dim) :
    (pb p z).basis.repr (x ^ (p ^ 2)) i =
      ((pb p z).basis.repr x i) ^ (p ^ 2) * z ^ ((p - 1) * i.val) := by
  rcases subsingleton_or_nontrivial (Ramified p z) with h | h
  · have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, zero_pow (pow_ne_zero 2 hp.out.ne_zero), map_zero, Finsupp.zero_apply,
      zero_pow (pow_ne_zero 2 hp.out.ne_zero), zero_mul]
  have : CharP (Ramified p z) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap B (Ramified p z)), CharP.cast_eq_zero B p, map_zero])
  let b := (pb p z).basis
  have he : x ^ (p ^ 2) = ∑ j, (b.repr x j ^ (p ^ 2) * z ^ ((p - 1) * j.val)) • b j := by
    conv_lhs => rw [← b.sum_repr x, sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def,
      basis_pow_sq, smul_smul]
  rw [he]
  exact congrFun (b.repr_sum_self (fun j ↦ b.repr x j ^ (p ^ 2) * z ^ ((p - 1) * j.val))) i

variable [IsTateRing B] (hz : ‖z‖ = 1)

include hz in
omit [IsTateRing B] in
theorem norm_coord_pow (x : Ramified p z) (i : Fin (pb p z).dim) (n : ℕ) :
    ‖(pb p z).basis.repr (x ^ ((p ^ 2) ^ n)) i‖ =
      ‖(pb p z).basis.repr x i‖ ^ ((p ^ 2) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (p ^ 2) n, pow_mul x, coord_pow_sq, norm_mul, norm_pow, norm_pow, hz, one_pow,
      mul_one, ih, ← pow_mul]

include hz in
theorem integral_coord {x : Ramified p z} (hx : IsPowerBounded x)
    (i : Fin (pb p z).dim) : ‖(pb p z).basis.repr x i‖ ≤ 1 := by
  let f := (pb p z).basis.coord i
  have hc : Continuous f := IsModuleTopology.continuous_of_linearMap _
  have hU : {a | ‖f a‖ < 1} ∈ 𝓝 (0 : Ramified p z) :=
    (isOpen_lt hc.norm continuous_const).mem_nhds (by simp)
  obtain ⟨s, hs⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  obtain ⟨m, hm⟩ := (isPowerBounded_iff.mp hx).exists_pow_mul_subset
    (hs.map (continuous_ramified p z)).isTopologicallyNilpotent hU
  have : Nontrivial B := ⟨z, 0, norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)⟩
  have hpos : 0 < ‖s ^ m‖ := norm_pos_iff.mpr (hs.isUnit.pow m).ne_zero
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖s ^ m‖) h
  have hpn : 1 < p ^ 2 := one_lt_pow₀ hp.out.one_lt (by decide)
  have hn' := hn.trans_le (pow_le_pow_right₀ h.le (Nat.lt_pow_self hpn (n := n)).le)
  have hh := hm (Set.mul_mem_mul (Set.mem_singleton ((algebraMap B (Ramified p z) s) ^ m))
    (Set.mem_range_self (f := fun j : ℕ ↦ x ^ j) ((p ^ 2) ^ n)))
  change ‖f (algebraMap B (Ramified p z) s ^ m * x ^ ((p ^ 2) ^ n))‖ < 1 at hh
  rw [← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul, norm_mul] at hh
  change ‖s ^ m‖ * ‖(pb p z).basis.repr (x ^ ((p ^ 2) ^ n)) i‖ < 1 at hh
  rw [norm_coord_pow p z hz] at hh
  exact (not_lt.mpr hh.le) ((div_lt_iff₀' hpos).mp hn')

include hz in
theorem ramified_uniform : IsUniform (Ramified p z) := by
  let S := Metric.closedBall (0 : B) 1
  let b := (pb p z).basis
  have hS : IsBounded (⋃ i, algebraMap B (Ramified p z) '' S * {b i}) :=
    isBounded_iUnion fun i ↦ ((isBounded_closedBall_zero 1).image_of_isTateRing
      (continuous_ramified p z).continuousAt).mul (isBounded_singleton _)
  refine isUniform_iff.mpr <| hS.addSubgroupClosure.subset fun x hx ↦ ?_
  rw [← b.sum_repr x]
  refine sum_mem fun i _ ↦ AddSubgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, ?_⟩)
  rw [Algebra.smul_def]
  exact Set.mul_mem_mul
    ⟨_, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact integral_coord p z hz hx i),
    rfl⟩ rfl

end ScottishTwentyOne
