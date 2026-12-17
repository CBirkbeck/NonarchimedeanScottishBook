module

public import LocalPerfectoid.Questions.Q02.Earlier

/-!
# The latest changed index in an annulus monomial

An unassigned index contributes no correction factor. Among the assigned
ones, erase the largest and measure its weight in units of the root
occurring in the original monomial.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    {e : GaussMap K M F} {p : ℕ} [Fact p.Prime]

attribute [local instance] alg

variable [IsAlgClosed K]

theorem ChangeSystem.no_change (S : ChangeSystem e p) (x : circle p)
    (h : ∀ i, code p i ∉ x.val.2.2.support) : S.m x = z e p x := by
  have hf : S.factor x = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    have hu : ¬ ∃ i, code p i = k := by
      rintro ⟨i, rfl⟩
      exact h i hk
    obtain ⟨n, m, hm⟩ := x.property.2.2.2 k
    rw [(S.atIndex k).spec hm, S.at_other k hu, one_zpow]
  rw [m, hf, Units.val_one, mul_one]

variable [CompleteSpace K] [IsUltrametricDist F]

namespace Model
attribute [local instance] Boundary.alg
variable (A : Model e p)

theorem scale_bound (x : circle p) : ‖A.scale x‖ ≤ 1 := by
  have h : ‖A.bd.g (A.c x)‖ ≤ ‖A.c x‖ := by
    rw [A.bd.norm_eq]
    exact le_max_left _ _
  rwa [A.c_norm, A.g_c, norm_smul, A.S.norm_m A.hs, mul_one] at h

theorem last_base (x : circle p) (h : ∀ i, code p i ∉ x.val.2.2.support) :
    LastVariable A.S.T (detect e p) ‖A.bd.g (A.c (target p))‖ (A.bd.g (A.c x)) := by
  apply LastVariable.base
  by_cases he : x = target p
  · exact Or.inr (he ▸ le_rfl)
  left
  change read e (circle p) (target p).val (A.bd.g (A.c x)) = 0
  rw [A.g_c, A.S.no_change x h, map_smul, z, read_monomial,
    ite_eq_right (fun hi ↦ he (Subtype.ext hi)), smul_zero]

theorem last_changed (x i : circle p) (hi : code p i ∈ x.val.2.2.support)
    (hl : ∀ k, code p k ∈ x.val.2.2.support → code p k ≤ code p i) :
    LastVariable A.S.T (detect e p) ‖A.bd.g (A.c (target p))‖ (A.bd.g (A.c x)) := by
  let j := code p i
  let y := erase x j
  have hy : A.S.m y ∈ neutral e p j := by
    apply A.S.neutral_m A.hs y (Finsupp.erase_same)
    intro k hk
    have he := Finset.mem_erase.mp ((erase_support x j) ▸ hk :
      code p k ∈ x.val.2.2.support.erase j)
    exact lt_of_le_of_ne (hl k he.2) he.1
  obtain ⟨n, m, hd⟩ := split_index x hi
  refine LastVariable.torus i n m (grading e p j n) (A.scale x • A.S.m y) _ ?_ ?_ ?_ ?_ ?_ ?_
  · change _ ∈ piece e p j ((↑(0 : ℤ) : ℚ) * _)
    rw [Int.cast_zero, zero_mul]
    exact (piece e p j 0).smul_mem _ hy
  · rw [norm_smul, A.S.norm_m A.hs, mul_one]
    exact A.scale_bound x
  · rw [(A.S.data i).1]
    exact piece_z (pos p j n) (by simp [pos_val])
  · rw [(A.S.data i).1]
    exact piece_z (neg p j n) (by simp [neg_val])
  · change _ ∈ piece e p j ((↑(0 : ℤ) : ℚ) * _)
    rw [Int.cast_zero, zero_mul]
    exact A.S.neutral_b i le_rfl n
  · rw [A.g_c]
    rcases hd with hd | hd
    · left
      rw [congrArg A.S.m hd, A.S.m_add, A.S.m_pow, A.S.m_pos, A.S.assigned, smul_mul_assoc]
    · right
      rw [congrArg A.S.m hd, A.S.m_add, A.S.m_pow, A.S.m_neg, A.S.assigned, smul_mul_assoc]

theorem last (x : circle p) :
    LastVariable A.S.T (detect e p) ‖A.bd.g (A.c (target p))‖ (A.bd.g (A.c x)) := by
  classical
  let s := x.val.2.2.support.filter (fun j ↦ ∃ i, code p i = j)
  by_cases h : s.Nonempty
  · obtain ⟨hj, ⟨i, hi⟩⟩ := Finset.mem_filter.mp (s.max'_mem h)
    refine A.last_changed x i (hi.symm ▸ hj) ?_
    intro k hk
    rw [hi]
    exact Finset.le_max' s _ (Finset.mem_filter.mpr ⟨hk, k, rfl⟩)
  · exact A.last_base x (fun i hi ↦ h ⟨_, Finset.mem_filter.mpr ⟨hi, i, rfl⟩⟩)

end Model

end ScottishBook.Question02.Toric
end
end
