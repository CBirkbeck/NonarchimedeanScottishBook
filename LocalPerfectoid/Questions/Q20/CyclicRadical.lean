module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-! # Cyclic splitting by a radical over an arbitrary commutative ring

The change of variable X ↦ ζ X detects every coefficient in degrees strictly
between zero and p. It works over the splitting algebra even when the
radical is a zero divisor. -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer

open Polynomial AdjoinRoot Function

variable {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime]
    {ζ : A} (hζ : ζ ^ p = 1) (hu : IsUnit (ζ - 1))

include hζ hu in
theorem pow_sub_one (k : ℕ) (hk : 0 < k) (hkp : k < p) : IsUnit (ζ ^ k - 1) := by
  apply isUnit_of_dvd_unit _ hu
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  let q := Ideal.Quotient.mk (Ideal.span {ζ ^ k - 1})
  have h₁ : q ζ ^ p = 1 := by rw [← map_pow, hζ, map_one]
  have h₂ : q ζ ^ k = 1 := by
    apply sub_eq_zero.mp
    rw [← map_pow, ← map_one q, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he : orderOf (q ζ) = 1 :=
    Nat.eq_one_of_dvd_one (by
      have hc : Nat.Coprime p k := hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)
      exact hc.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h₁)
        (orderOf_dvd_of_pow_eq_one h₂))
  change q (ζ - 1) = 0
  rw [map_sub, map_one, orderOf_eq_one_iff.mp he, sub_self]

include hζ hu in
theorem vanish {P : A[X]} (he : P.comp (C ζ * X) = P) (k : ℕ) (hk : 0 < k)
    (hkp : k < p) : P.coeff k = 0 := by
  have h := congrArg (fun Q : A[X] ↦ Q.coeff k) he
  rw [comp_C_mul_X_coeff] at h
  apply (pow_sub_one hζ hu k hk hkp).mul_right_cancel
  rw [mul_sub, mul_one, h, sub_self, zero_mul]

include hζ hu in
theorem factor [Nontrivial A] (t : A) :
    (X ^ p - C (t ^ p)) = ∏ i : Fin p, (X - C (ζ ^ i.val * t)) := by
  let f (i : ℕ) := X - C (ζ ^ i * t)
  let P := ∏ i ∈ Finset.range p, f i
  have hm (i) (_ : i ∈ Finset.range p) : (f i).Monic := monic_X_sub_C _
  have hd : P.natDegree = p := by
    unfold P
    rw [natDegree_prod_of_monic _ _ hm]
    simp only [f, natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have ht : P.coeff p = 1 := hd ▸ (monic_prod_of_monic _ _ hm).coeff_natDegree
  have shift : ∏ i ∈ Finset.range p, f (i + 1) = P := by
    apply (show IsRegular (f 0) from (hm 0 (Finset.mem_range.mpr hp.out.pos)).isRegular).right
    dsimp only
    rw [← Finset.prod_range_succ' f, Finset.prod_range_succ]
    simp only [P, f, pow_zero, hζ]
  have hP : P.comp (C ζ * X) = P := by
    calc
      _ = ∏ i ∈ Finset.range p, (f (i + 1)).comp (C ζ * X) := by rw [← Polynomial.prod_comp, shift]
      _ = ∏ i ∈ Finset.range p, C ζ * f i := by
        apply Finset.prod_congr rfl
        intro i _
        unfold f
        rw [sub_comp, X_comp, C_comp, pow_succ]
        simp only [map_mul]
        ring
      _ = P := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_pow,
        hζ, map_one, one_mul]
  have eq : P = X ^ p + C (P.coeff 0) := by
    ext k
    rw [coeff_add, coeff_X_pow, coeff_C]
    by_cases hk : k = 0
    · subst k
      simp [Ne.symm hp.out.ne_zero]
    by_cases he : k = p
    · subst k
      simp [ht, hk]
    have hf : P.coeff k = 0 := by
      rcases lt_or_gt_of_ne he with h | h
      · exact vanish hζ hu hP k (Nat.pos_of_ne_zero hk) h
      · exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)
    simp [hf, hk, he]
  have he : P.eval t = 0 := by
    unfold P
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hp.out.pos) (by simp [f])
  rw [eq, eval_add, eval_pow, eval_X, eval_C] at he
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ X - C (ζ ^ i * t)) p]
  change X ^ p - C (t ^ p) = P
  rw [eq, eq_neg_of_add_eq_zero_right he, map_neg, sub_eq_add_neg]

include hζ hu in
theorem fixed [Nontrivial A] (a : A) :
    let F := X ^ p - C a
    ∀ g : AdjoinRoot F →ₐ[A] AdjoinRoot F, g (root F) = algebraMap A _ ζ * root F →
      ∀ z, g z = z → ∃ b, z = algebraMap A _ b := by
  intro F g hg z hz
  have hm : F.Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hd : F.degree = ↑p := degree_X_pow_sub_C hp.out.pos a
  let Q := AdjoinRoot.modByMonicHom hm z
  have hQ : mk F Q = z := mk_leftInverse hm z
  have hdeg : Q.degree < F.degree := by
    obtain ⟨P, rfl⟩ := mk_surjective z
    exact degree_modByMonic_lt P hm
  have he : mk F (Q.comp (C ζ * X)) = mk F Q := by
    rw [← AdjoinRoot.aeval_eq, aeval_comp, map_mul, aeval_C, aeval_X, ← hg, aeval_algHom_apply,
      AdjoinRoot.aeval_eq, hQ, hz]
  have hc : (Q.comp (C ζ * X)).degree < F.degree := by
    rw [hd, degree_lt_iff_coeff_zero]
    rw [hd, degree_lt_iff_coeff_zero] at hdeg
    intro i hi
    rw [comp_C_mul_X_coeff, hdeg _ hi, zero_mul]
  have h := congrArg (AdjoinRoot.modByMonicHom hm) he
  rw [modByMonicHom_mk, modByMonicHom_mk, (modByMonic_eq_self_iff hm).mpr hc,
    (modByMonic_eq_self_iff hm).mpr hdeg] at h
  have he' : Q = C (Q.coeff 0) := by
    ext k
    rw [coeff_C]
    split
    · next hk => rw [hk]
    · next hk =>
        by_cases hkp : k < p
        · exact vanish hζ hu h _ (Nat.pos_of_ne_zero hk) hkp
        rw [hd, degree_lt_iff_coeff_zero] at hdeg
        exact hdeg k (le_of_not_gt hkp)
  exact ⟨Q.coeff 0, hQ.symm.trans ((congrArg (mk F) he').trans (mk_C _))⟩

include hζ hu in
/-- All the splitting data for the cyclic-envelope descent theorem. -/
theorem cyclic [Nontrivial A] (a : A) :
    let F := X ^ p - C a
    let B := AdjoinRoot F
    Algebra.IsIntegral A B ∧ Injective (algebraMap A B) ∧
    ∃ g : B →ₐ[A] B, g (root F) = algebraMap A B ζ * root F ∧ Bijective g ∧
      (∀ z, g^[p] z = z) ∧
      (∀ z, g z = z → ∃ b, z = algebraMap A B b) ∧
      F.map (algebraMap A B) =
        ∏ i : Fin p, (X - C (algebraMap A B ζ ^ i.val * root F)) := by
  intro F B
  let t := root F
  let ρ := algebraMap A B
  have hm : F.Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hd : 0 < F.degree := by
    rw [degree_X_pow_sub_C hp.out.pos]
    exact_mod_cast hp.out.pos
  have hi : Injective ρ := AdjoinRoot.of.injective_of_monic_of_degree_pos hm hd
  have : Nontrivial B := hi.nontrivial
  have : Module.Finite A B := hm.finite_adjoinRoot
  have ht : t ^ p = ρ a := by
    have h : mk F (X ^ p - C a) = 0 := mk_self
    rw [map_sub, map_pow, mk_X, mk_C] at h
    exact sub_eq_zero.mp h
  have hρ : ρ ζ ^ p = 1 := by rw [← map_pow, hζ, map_one]
  have hs : aeval (ρ ζ * t) F = 0 := by
    unfold F
    rw [map_sub, map_pow, aeval_X, aeval_C, mul_pow, hρ, one_mul, ht, sub_self]
  let g := liftAlgHom F (Algebra.ofId A B) (ρ ζ * t) hs
  have hg : g t = ρ ζ * t := liftAlgHom_root _ _ _ _
  have hpow (n : ℕ) : g^[n] t = ρ ζ ^ n * t := by
    induction n with
    | zero => rw [iterate_zero_apply, pow_zero, one_mul]
    | succ n ih =>
      rw [iterate_succ_apply', ih, map_mul, map_pow, show g (ρ ζ) = ρ ζ from g.commutes ζ,
        hg, pow_succ, mul_assoc]
  have hgp : g ^ p = 1 := by
    apply AdjoinRoot.algHom_ext
    change (g ^ p) t = t
    rw [AlgHom.coe_pow, hpow, hρ, one_mul]
  have hj (z : B) : g^[p] z = z := by rw [← AlgHom.coe_pow, hgp]; rfl
  have hb : Bijective g := by
    have he : p = (p - 1).succ := (Nat.succ_pred_eq_of_pos hp.out.pos).symm
    constructor
    · intro x y h
      have h' := hj x
      have h'' := hj y
      rw [he, iterate_succ_apply, h] at h'
      rw [he, iterate_succ_apply] at h''
      exact h'.symm.trans h''
    · intro y
      refine ⟨g^[p - 1] y, ?_⟩
      have h := hj y
      rwa [he, iterate_succ_apply'] at h
  refine ⟨Algebra.IsIntegral.of_finite _ _, hi, g, hg, hb, hj, fixed hζ hu a _ hg, ?_⟩
  have hu' : IsUnit (ρ ζ - 1) := by rw [← map_one ρ, ← map_sub]; exact hu.map ρ
  have h := factor hρ hu' t
  rw [ht] at h
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  exact h

end ScottishTwenty.Kummer
end
