module

public import LocalPerfectoid.Questions.Q02.ChangedFamily

/-!
# Finite Gauss estimates after changing the torus variables

Each column differs by strictly less than one from the original column.
Taking a maximum on the support of one polynomial is enough.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry IsUltrametricDist

theorem strict_sum {ι R : Type*} [NormedAddCommGroup R] [IsUltrametricDist R]
    {s : Finset ι} {f : ι → R} {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) :
    ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- The coefficient bound on finite sums survives a pointwise perturbation. -/
theorem perturb {ι K R : Type*} [NontriviallyNormedField K] [NormedCommRing R]
    [IsUltrametricDist R] [NormedSpace K R] {x y : ι → R}
    (he : ∀ i, ‖y i - x i‖ < 1)
    (s : Finset ι) (a : ι → K)
    (hx : ∀ i ∈ s, ‖a i‖ ≤ ‖∑ j ∈ s, a j • x j‖) :
    ∀ i ∈ s, ‖a i‖ ≤ ‖∑ j ∈ s, a j • y j‖ := by
  intro i hi
  by_cases h : a i = 0
  · rw [h, norm_zero]; exact norm_nonneg _
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j ↦ ‖a j‖) ⟨i, hi⟩
  have hp : 0 < ‖a k‖ := (norm_pos_iff.mpr h).trans_le (hmax i hi)
  have hh : ‖(∑ j ∈ s, a j • y j) - (∑ j ∈ s, a j • x j)‖ < ‖a k‖ := by
    rw [← Finset.sum_sub_distrib]
    apply strict_sum hp
    intro j hj
    rw [← smul_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_right (hmax j hj) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right hp (he j))
  have heq : ‖∑ j ∈ s, a j • y j‖ = ‖∑ j ∈ s, a j • x j‖ :=
    equal_norm (hh.trans_le (hx k hk))
  exact (hx i hi).trans_eq heq.symm

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    [CompleteSpace K] {e : GaussMap K M F} {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem old_coeff (e : GaussMap K M F) (s : Finset (circle p)) (a : circle p → K) :
    letI := alg e (circle p)
    ∀ i ∈ s, ‖a i‖ ≤ ‖∑ j ∈ s, a j • z e p j‖ := by
  classical
  let := alg e (circle p)
  intro i hi
  have he : read e (circle p) i.val (∑ j ∈ s, a j • z e p j) = a i := by
    rw [map_sum]
    simp only [map_smul, z, read_monomial, Subtype.val_inj, smul_eq_mul, mul_ite, mul_zero,
      mul_one, Finset.sum_ite_eq', ite_eq_left hi]
  exact (congrArg norm he.symm).trans_le (read_le _ _ _ _)

namespace ChangeSystem
variable [IsAlgClosed K] [IsUltrametricDist F] (S : ChangeSystem e p)

theorem coeff (hs : ‖(p : K)‖ < 1) (s : Finset (circle p)) (a : circle p → K) :
    letI := alg e (circle p)
    ∀ i ∈ s, ‖a i‖ ≤ ‖∑ j ∈ s, a j • S.m j‖ :=
  letI := alg e (circle p)
  perturb (S.near hs) s a (old_coeff e s a)

end ChangeSystem
end ScottishBook.Question02.Toric
end
end
