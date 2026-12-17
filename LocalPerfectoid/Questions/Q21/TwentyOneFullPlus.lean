module
public import LocalPerfectoid.Questions.Q21.TwentyOneFiniteType
public import LocalPerfectoid.Questions.Q21.TwentyOneUniform

/-!
# The finite étale tower with the full rings of integral elements

On the smaller disc the old variable is power-bounded. The new variable
has p-th power equal to the old one plus a topologically nilpotent error.
Every plus ring containing the old unit ball therefore contains the new
variable. The power-basis coefficient bound handles the ramified pullback.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)] (i : ℕ)

variable (T : Pair (D p c (i + 1)))
  (hT : ∀ a : D p c i, IsPowerBounded a → incl p c i (i + 1) (Nat.le_succ i) a ∈
    (T.plus : Subring (D p c (i + 1))))

include hT in
theorem previous_mem (a : (L p c i)) (ha : ‖a‖ ≤ 1) :
    algebraMap (L p c (i + 1)) (D p c (i + 1)) (Subring.inclusion (L_mono p c (Nat.le_succ i)) a) ∈
    (T.plus : Subring (D p c (i + 1))) := by
  rw [← change_of p (first p c i) (first p c (i + 1))
    (Subring.inclusion (L_mono p c (Nat.le_succ i))) rfl]
  exact hT _ ((IsPowerBounded.of_norm_le_one ha).map_of_isTateRing
    (continuous_ramified p _).continuousAt)

include hT in
theorem next_var_mem : algebraMap (L p c (i + 1)) (D p c (i + 1)) (stageL p c (i + 1) X) ∈
    (T.plus : Subring (D p c (i + 1))) := by
  let x := stageL p c (i + 1) X
  let y := stageL p c (i + 1) (C c)
  let b := stageL p c i X
  have he : x ^ p = Subring.inclusion (L_mono p c (Nat.le_succ i)) b + y * x := by
    apply sub_eq_iff_eq_add.mp
    apply Subtype.ext
    change Z p c (i + 1) ^ p - stage p c (i + 1) (C c) * Z p c (i + 1) = Z p c i
    rw [stage_C, transition_Z]
  have hn : ‖y‖ < 1 := by
    change ‖stage p c (i + 1) (C c)‖ < 1
    rw [norm_stage, gauss_C]
    exact hc.out
  have hx : IsPowerBounded x := IsPowerBounded.of_norm_le_one (norm_Z p c (i + 1)).le
  have hy : IsTopologicallyNilpotent y := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn
  apply T.isRingOfIntegralElements.mem_of_pow_mem hp.out.pos
  rw [← map_pow, he, map_add, mul_comm y]
  exact (T.plus : Subring (D p c (i + 1))).add_mem (previous_mem p c i T hT b (norm_Z p c i).le)
    (T.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
      ((hx.isTopologicallyNilpotent_mul hy).map (continuous_ramified p _)))

include hT in
theorem unit_ball_mem (a : (L p c (i + 1))) (ha : ‖a‖ ≤ 1) : algebraMap (L p c (i + 1))
    (D p c (i + 1)) a ∈ (T.plus : Subring (D p c (i + 1))) := by
  obtain ⟨g, hg⟩ := (dense_stageL p c (i + 1)).exists_dist_lt a zero_lt_one
  rw [dist_eq_norm] at hg
  have hb : gauss g ≤ 1 := by
    rw [← norm_stage p c (i + 1)]
    have h := IsUltrametricDist.norm_add_le_max a (-(a - stageL p c (i + 1) g))
    rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at h
    exact h.trans (max_le ha hg.le)
  have hd : IsTopologicallyNilpotent (a - stageL p c (i + 1) g) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hg
  have hm := T.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
    (hd.map (continuous_ramified p (first p c (i + 1))))
  rw [map_sub] at hm
  suffices hh : algebraMap (L p c (i + 1)) (D p c (i + 1)) (stageL p c (i + 1) g) ∈ T.plus by
    simpa only [sub_add_cancel] using T.plus.add_mem hm hh
  rw [g.as_sum_support_C_mul_X_pow, map_sum, map_sum]
  apply T.plus.sum_mem
  intro n _
  rw [map_mul, map_pow, map_mul, map_pow]
  refine T.plus.mul_mem ?_ (T.plus.pow_mem (next_var_mem p c i T hT) n)
  have he : stageL p c (i + 1) (C (g.coeff n)) =
      Subring.inclusion (L_mono p c (Nat.le_succ i)) (stageL p c i (C (g.coeff n))) := by
    apply Subtype.ext
    change stage p c (i + 1) (C _) = stage p c i (C _)
    rw [stage_C, stage_C]
  rw [he]
  apply previous_mem p c i T hT
  change ‖stage p c i (C _)‖ ≤ 1
  rw [norm_stage, gauss_C]
  exact (coeff_le_gauss _ n).trans hb

variable [CharP K p]

include hT in
theorem plus_full : T = Pair.powerBounded (D p c (i + 1)) := by
  apply Pair.ext
  rw [Pair.powerBounded_plus]
  apply le_antisymm T.isRingOfIntegralElements.le_powerBoundedSubring
  intro x hx
  let z := first p c (i + 1)
  have hz : ‖z‖ = 1 := norm_Z p c 0
  have : CharP (L p c (i + 1)) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap K (L p c (i + 1))), CharP.cast_eq_zero K p, map_zero])
  let b := (pb p z).basis
  have ht : parameter p z ∈ (T.plus : Subring (D p c (i + 1))) := by
    apply T.isRingOfIntegralElements.mem_of_pow_mem (Nat.succ_pos p)
    rw [relation]
    exact unit_ball_mem p c i T hT _ hz.le
  rw [← b.sum_repr x]
  apply T.plus.sum_mem
  intro j _
  rw [Algebra.smul_def, PowerBasis.basis_eq_pow]
  exact T.plus.mul_mem (unit_ball_mem p c i T hT _
    (integral_coord p z hz (mem_powerBoundedSubring.mp hx) j)) (T.plus.pow_mem ht _)

theorem full_pairs (s : K) (hs : IsUnit s) (he : c = s ^ p) :
    ∃ f : (Pair.powerBounded (D p c i)).Hom (Pair.powerBounded (D p c (i + 1))),
      f.toRingHom = incl p c i (i + 1) (Nat.le_succ i) ∧ f.IsFiniteEtale := by
  obtain ⟨U, f, hf, het⟩ := next_pair p c i s hs he (Pair.powerBounded (D p c i))
  have hu : U = Pair.powerBounded (D p c (i + 1)) := by
    apply plus_full p c i U
    intro a ha
    rw [← hf]
    exact f.map_mem_plus a (by rw [Pair.powerBounded_plus]; exact mem_powerBoundedSubring.mpr ha)
  subst U
  exact ⟨f, hf, het⟩

end ScottishTwentyOne.Gauss
