module
public import LocalPerfectoid.Questions.Q21.TwentyOneLevels

/-! # The transition basis of the Gauss tower

Reduction of the substitution is X ↦ X^p. The p distinct residue classes
of exponents give the coefficient bounds before perturbation. The error
from the lower-degree term is strictly smaller, uniformly in the degree.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open Polynomial UniformSpace

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

omit [IsUltrametricDist K] in
theorem coeff_separate (g : Fin p → K[X]) (i : Fin p) (n : ℕ) :
    (∑ j, (g j).comp (X ^ p) * X ^ j.val).coeff (p * n + i.val) = (g i).coeff n := by
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow, ← expand_eq_comp_X_pow, coeff_expand_mul' hp.out.pos]
  · intro j _ hji
    rw [coeff_mul_X_pow', ← expand_eq_comp_X_pow, coeff_expand hp.out.pos]
    split
    · rename_i hj
      apply ite_eq_right
      rintro ⟨d, hd⟩
      have e : p * n + i.val = p * d + j.val := by omega
      have := congrArg (· % p) e
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt,
        Nat.mod_eq_of_lt j.isLt] at this
      exact hji (Fin.ext this.symm)
    · rfl
  · simp

theorem gauss_separate (g : Fin p → K[X]) (i : Fin p) :
    gauss (g i) ≤ gauss (∑ j, (g j).comp (transition p c) * X ^ j.val) := by
  let F := fun a : K[X] ↦ ∑ j, (g j).comp a * X ^ j.val
  have hu (j : Fin p) : gauss (g j) ≤ gauss (F (X ^ p)) := by
    obtain ⟨n, hn⟩ := exists_eq_gaussNorm (NormedField.toAbsoluteValue K) 1 (g j)
    have he : gauss (g j) = ‖(g j).coeff n‖ := by simpa only [one_pow, mul_one] using! hn
    rw [he, ← coeff_separate p g j n]
    exact coeff_le_gauss _ _
  apply (hu i).trans
  by_cases he : F (X ^ p) = 0
  · rw [he, map_zero]
    exact gauss.nonneg _
  have ht : gauss (transition p c) ≤ 1 := by
    rw [transition, sub_eq_add_neg]
    exact (gauss_ultra _ _).trans (max_le (by simp) (by simpa using hc.out.le))
  have hd : gauss (F (X ^ p) - F (transition p c)) < gauss (F (X ^ p)) := by
    unfold F
    rw [← Finset.sum_sub_distrib]
    obtain ⟨j, -, hj⟩ := gauss_ultra.finset_image_add
      (fun j : Fin p ↦ (g j).comp (X ^ p) * X ^ j.val -
        (g j).comp (transition p c) * X ^ j.val)
      Finset.univ (fun a ↦ by rw [map_zero]; exact gauss.nonneg a)
    apply hj.trans_lt
    rw [← sub_mul, map_mul, map_pow, gauss_X, one_pow, mul_one]
    refine (gauss_diff_comp (by simp) ht (g j)).trans_lt ?_
    have hd' : gauss ((X : K[X]) ^ p - transition p c) = ‖c‖ := by
      rw [transition, sub_sub_cancel]
      simp
    rw [hd']
    exact (mul_le_mul_of_nonneg_right (hu j) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right (gauss.pos he) hc.out)
  have h := gauss_ultra (F (X ^ p) - F (transition p c)) (F (transition p c))
  rw [sub_add_cancel] at h
  exact (le_max_iff.mp h).resolve_left hd.not_ge

/-- Coefficients lie in the closed preceding stage. -/
def transitionSum (i : ℕ) (a : Fin p → L p c i) : B p c :=
  ∑ j, (a j : B p c) * Z p c (i + 1) ^ j.val

theorem transitionSum_norm (i : ℕ) (a : Fin p → L p c i) :
    ‖transitionSum p c i a‖ = ‖a‖ := by
  apply le_antisymm
  · have : Nonempty (Fin p) := ⟨⟨0, hp.out.pos⟩⟩
    obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le Finset.univ
      (fun j : Fin p ↦ (a j : B p c) * Z p c (i + 1) ^ j.val)
    apply hj.trans
    rw [norm_mul, norm_pow, norm_Z, one_pow, mul_one]
    exact norm_le_pi_norm a j
  · have hd : DenseRange (Pi.map (fun _ : Fin p ↦ stageL p c i)) :=
      DenseRange.piMap (fun _ ↦ dense_stageL p c i)
    apply hd.induction_on a (p := fun x ↦ ‖x‖ ≤ ‖transitionSum p c i x‖)
    · apply isClosed_le continuous_norm
      unfold transitionSum
      fun_prop
    intro g
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    change ‖stage p c i (g j)‖ ≤ ‖∑ k : Fin p, stage p c i (g k) * Z p c (i + 1) ^ k.val‖
    rw [norm_stage]
    have h := gauss_separate p c g j
    rw [← norm_stage p c (i + 1) (∑ k, (g k).comp (transition p c) * X ^ k.val), map_sum] at h
    simpa only [map_mul (stage p c (i + 1)), map_pow (stage p c (i + 1)), stage_adjacent,
      stage_X] using h

theorem transition_isometry (i : ℕ) : Isometry (transitionSum p c i) := by
  apply Isometry.of_dist_eq
  intro x y
  have he : transitionSum p c i x - transitionSum p c i y = transitionSum p c i (x - y) := by
    simp only [transitionSum, ← Finset.sum_sub_distrib, Pi.sub_apply, AddSubgroupClass.coe_sub,
      sub_mul]
  rw [dist_eq_norm, dist_eq_norm, he, transitionSum_norm]

section Extension
variable (i : ℕ)
local notation "R" => (L p c i)
local notation "S" => (L p c (i + 1))
local instance nextAlgebra : Algebra R S :=
  (Subring.inclusion (L_mono p c (Nat.le_succ i))).toAlgebra

/-- Any monic relation of degree p on the next coordinate presents the next
closed stage, because the coefficient map has closed image. -/
theorem transition_bijective (f : Polynomial R) (hm : f.Monic) (hd : f.natDegree = p)
    (e : AdjoinRoot f →ₐ[R] S) (he : e (AdjoinRoot.root f) = stageL p c (i + 1) X) :
    Function.Bijective e := by
  let w := AdjoinRoot.powerBasis' hm
  have hw : w.dim = p := hd
  let b := w.basis.reindex (finCongr hw)
  have hb (j : Fin p) : e (b j) = stageL p c (i + 1) X ^ j.val := by
    unfold b
    rw [Module.Basis.reindex_apply, w.basis_eq_pow, map_pow]
    change e (AdjoinRoot.root f) ^ j.val = _
    rw [he]
  have heq (a : Fin p → R) :
      (L p c (i + 1)).subtype (e (b.equivFun.symm a)) = transitionSum p c i a := by
    rw [Module.Basis.equivFun_symm_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hb, Algebra.smul_def, map_mul, map_pow]
    rfl
  constructor
  · intro x y hxy
    apply b.equivFun.injective
    apply (transition_isometry p c i).injective
    rw [← heq, ← heq, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hxy]
  intro x
  have hcl : IsClosed (e.range : Set S) := by
    have hrepr : (e.range : Set S) = (L p c (i + 1)).subtype ⁻¹' Set.range
      (transitionSum p c i) := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨b.equivFun z, by rw [← heq, LinearEquiv.symm_apply_apply]; rfl⟩
      · rintro ⟨a, ha⟩
        exact ⟨b.equivFun.symm a, Subtype.ext ((heq a).trans ha)⟩
    rw [hrepr]
    exact (transition_isometry p c i).isClosedEmbedding.isClosed_range.preimage
      continuous_subtypeVal
  change x ∈ e.range
  apply (dense_stageL p c (i + 1)).induction_on x (p := fun y ↦ y ∈ e.range) hcl
  intro g
  induction g using Polynomial.induction_on' with
  | add g h hg hh => rw [map_add]; exact e.range.add_mem hg hh
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    refine e.range.mul_mem ?_ (e.range.pow_mem ⟨_, he⟩ _)
    have ha : stageL p c (i + 1) (C a) = algebraMap R S (stageL p c i (C a)) := by
      apply Subtype.ext
      change stage p c (i + 1) (C a) = stage p c i (C a)
      rw [stage_C, stage_C]
    rw [ha]
    exact e.range.algebraMap_mem _

theorem level_etale (s : K) (hs : IsUnit s) (he : c = s ^ p) [CharP K p] :
    letI := (Subring.inclusion (L_mono p c (Nat.le_succ i))).toAlgebra
    Module.Finite R S ∧ Module.Free R S ∧ Algebra.Etale R S := by
  let a := algebraMap K R s
  let t := stageL p c i X
  let f := stepPoly p 0 a t
  have hdeg : (C (ScottishTwentyOne.coeff p 0 a) * X + C t).degree < ↑p := by
    refine (degree_add_le ..).trans_lt ((max_le (degree_C_mul_X_le _)
      (degree_C_le.trans zero_le_one)).trans_lt ?_)
    exact_mod_cast hp.out.one_lt
  have hm : f.Monic := monic_X_pow_sub hdeg
  have hd : f.natDegree = p := by
    apply natDegree_eq_of_degree_eq_some
    unfold f
    rw [stepPoly, degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rwa [degree_X_pow]
  let x := stageL p c (i + 1) X
  have hh : eval₂ (Algebra.ofId R S).toRingHom x f = 0 := by
    have ha : ScottishTwentyOne.coeff p 0 a = algebraMap K R c := by
      simp [ScottishTwentyOne.coeff, a, he]
    unfold f
    rw [stepPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C,
      ha,
      sub_eq_zero, ← sub_eq_iff_eq_add']
    apply Subtype.ext
    exact transition_Z p c i
  let e := AdjoinRoot.liftAlgHom f (Algebra.ofId R S) x hh
  let E := AlgEquiv.ofBijective e (transition_bijective p c i f hm hd e
    (AdjoinRoot.liftAlgHom_root _ _ _ _))
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap K R), CharP.cast_eq_zero, map_zero])
  obtain ⟨hfin, hfree, _, het⟩ := level_finite_etale (p := p) 0 (hs.map (algebraMap K R)) t
  exact ⟨Module.Finite.equiv E.toLinearEquiv, Module.Free.of_equiv E.toLinearEquiv,
    Algebra.Etale.of_equiv E⟩

end Extension
end ScottishTwentyOne.Gauss
