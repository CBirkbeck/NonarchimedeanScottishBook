module

public import LocalPerfectoid.Questions.Q33.RootDiagonal
public import LocalPerfectoid.Questions.Q33.Mixed

/-! # Exact p-th power norm on finite radical expressions -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree.Roots
open IsUltrametricDist

variable (p : ℕ) [hp : Fact p.Prime] (A : Type) [NormedCommRing A]

theorem gauss_p : gauss p A p = ‖(p : A)‖ := by
  simpa only [map_natCast] using gauss_algebraMap p A p

omit hp in
theorem frobenius_norm {L : Type} [NormedCommRing L] [IsUltrametricDist L] [Fact p.Prime]
    (h : ‖(p : L)‖ < 1) {ι : Type} (s : Finset ι) (a : ι → L)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ ‖∑ k ∈ s, a k‖)
    (hd : ‖∑ k ∈ s, a k‖ ^ p ≤ ‖∑ k ∈ s, a k ^ p‖) :
    ‖(∑ k ∈ s, a k) ^ p‖ = ‖∑ k ∈ s, a k‖ ^ p := by
  have hp' := (Fact.out : p.Prime).pos
  apply le_antisymm (norm_pow_le' _ hp')
  by_cases hz : ∑ k ∈ s, a k = 0
  · rw [hz, norm_zero, zero_pow hp'.ne']
    exact norm_nonneg _
  have ht := (mixed_sum p s a (norm_nonneg _) ha).trans_lt
    (mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.mpr hz) p) h)
  rw [sub_eq_add_neg] at ht
  have he := norm_eq_of_add_norm_lt_max
    (ht.trans_le (hd.trans (by rw [norm_neg]; exact le_max_right _ _)))
  rw [norm_neg] at he
  exact hd.trans_eq he.symm

variable [IsUltrametricDist A]

theorem gauss_pow (h : 0 < ‖(p : A)‖) (h' : ‖(p : A)‖ < 1)
    (sep : ∀ a : Fin p → A, ∀ i : Fin p,
      ‖(p : A)‖ ^ i.val * ‖a i‖ ^ p ≤ ‖∑ j, (p : A) ^ j.val * (a j) ^ p‖)
    (x : D0 p A) :
    gauss p A (x ^ p) = gauss p A x ^ p := by
  let := normed p A h
  have := ultra p A h
  obtain ⟨n, a, rfl⟩ := expand_succ p A x
  exact frobenius_norm p ((gauss_p p A).trans_lt h') Finset.univ
    (term p A (n + 1) a) (fun i _ ↦ summand_le p A _ a i) (diagonal p A h sep n a)

end ScottishThirtyThree.Roots
end
