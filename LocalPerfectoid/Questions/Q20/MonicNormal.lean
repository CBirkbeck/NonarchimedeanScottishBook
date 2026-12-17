module
public import LocalPerfectoid.Questions.Q20.MonicDiamond

/-! # Linear reduction up to a prescribed degree -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Monic
open MvPolynomial

variable {A ι : Type} [CommRing A]
local notation "V" => MvPolynomial ι A

private lemma agree {g h : V →ₗ[A] V} {k : ℕ}
    (hm : ∀ m, wt m < k → h (M m) = g (M m))
    (p : V) (hp : p.totalDegree < k) : h p = g p := by
  rw [expand p, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m h ↦ ?_
  rw [map_smul, map_smul, hm m ((le_totalDegree h).trans_lt hp)]

theorem normalize {d : ℕ} (Q : ι → V) (hq : ∀ i, (Q i).totalDegree < d)
    (n : ℕ) :
    ∃ g : V →ₗ[A] V,
      (∀ m : ι →₀ ℕ, (∀ i, m i < d) → g (M m) = M m) ∧
      ∀ (i : ι) (p : V), p.totalDegree < n → g (p * X i ^ d) = g (p * Q i) := by
  classical
  induction n with
  | zero => exact ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨g, hfix, hg⟩ := ih
    choose z hz hsmall hred using choose_value Q hq g hg hfix
    let h : V →ₗ[A] V := (basisMonomials ι A).constr A z
    have he (m) : h (M m) = z m := (basisMonomials ι A).constr_basis A z m
    have ha := agree (h := h) (g := g) (k := n + d)
      (fun m hm ↦ (he m).trans (hsmall m hm))
    have step (i : ι) (m : ι →₀ ℕ) (hm : wt m ≤ n) :
        h (M m * X i ^ d) = h (M m * Q i) := by
      rw [← M_add, he, hred _ m i rfl hm, ha _ ((M_mul_lt _ (hq i) m).trans_le
        (Nat.add_le_add_right hm _))]
    refine ⟨h, fun m hm ↦ (he m).trans (hz m hm), fun i p hp ↦ ?_⟩
    rw [expand p, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hmp ↦ ?_
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
      step i m ((le_totalDegree hmp).trans (Nat.le_of_lt_succ hp))]

theorem separate [Finite ι] (F : ι → V) {d : ℕ}
    (hF : ∀ i, (F i - X i ^ d).totalDegree < d)
    (p : V) (hp : p ∈ Ideal.span (Set.range F)) :
    ∃ g : V →ₗ[A] V, (∀ m : ι →₀ ℕ, (∀ i, m i < d) → g (M m) = M m) ∧ g p = 0 := by
  classical
  let := Fintype.ofFinite ι
  let Q : ι → V := fun i ↦ X i ^ d - F i
  have hq (i : ι) : (Q i).totalDegree < d := by
    rw [show Q i = -(F i - X i ^ d) by rw [neg_sub], totalDegree_neg]
    exact hF i
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun (V)).mp hp
  obtain ⟨g, hfix, hg⟩ := normalize Q hq ((Finset.univ.sup fun i ↦ (v i).totalDegree) + 1)
  refine ⟨g, hfix, ?_⟩
  rw [← hv, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change g (v i * F i) = 0
  have hi := hg i (v i) (Nat.lt_succ_of_le (Finset.le_sup
    (f := fun j ↦ (v j).totalDegree) (Finset.mem_univ i)))
  rw [show F i = X i ^ d - Q i from (sub_sub_cancel _ _).symm, mul_sub, map_sub, hi, sub_self]

end ScottishTwenty.Ordinary.Monic
end
