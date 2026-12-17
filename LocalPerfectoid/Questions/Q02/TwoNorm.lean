module

public import LocalPerfectoid.Questions.Q02.Orthogonal

/-!
# The closed two-endpoint algebra of a weighted monoid

The ambient ring is the product of two copies of the same boundary ring.
The i-th generator has coordinates m i and weight i • m i. The topology
is the maximum of the two endpoint norms, including on the completion.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open Carry IsUltrametricDist

structure Boundary (K R I : Type) [NontriviallyNormedField K] [NormedCommRing R]
    [NormedAlgebra K R] [AddCommMonoid I] where
  m : I → R
  weight : I → K
  zero : m 0 = 1
  add : ∀ i j, m (i + j) = m i * m j
  wzero : weight 0 = 1
  wadd : ∀ i j, weight (i + j) = weight i * weight j
  norm : ∀ i, ‖m i‖ = 1
  bound : ∀ (s : Finset I) (a : I → K), ∀ i ∈ s, ‖a i‖ ≤ ‖∑ j ∈ s, a j • m j‖

namespace Boundary
variable {K R I : Type} [NontriviallyNormedField K] [NormedCommRing R]
    [NormedAlgebra K R] [AddCommMonoid I] (E : Boundary K R I)

def v (i : I) : R × R := (E.m i, E.weight i • E.m i)

theorem v_zero : E.v 0 = 1 := by simp [v, E.zero, E.wzero]

theorem v_add (i j : I) : E.v (i + j) = E.v i * E.v j := by
  refine Prod.ext (E.add i j) ?_
  change E.weight (i + j) • E.m (i + j) = (E.weight i • E.m i) * (E.weight j • E.m j)
  rw [E.wadd, E.add, mul_smul, smul_mul_assoc, mul_smul_comm]

abbrev eval := Finsupp.linearCombination K E.v

theorem mul_range (a b : I →₀ K) : E.eval a * E.eval b ∈ LinearMap.range E.eval := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' h h' =>
    rw [map_add, add_mul]
    exact Submodule.add_mem _ h h'
  | single i x =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' h h' =>
      rw [map_add, mul_add]
      exact Submodule.add_mem _ h h'
    | single j y =>
      refine ⟨Finsupp.single (i + j) (x * y), ?_⟩
      simp only [eval, Finsupp.linearCombination_single, E.v_add, mul_smul, smul_mul_assoc,
        mul_smul_comm]
      exact smul_comm x y _

def polynomials : Subring (R × R) where
  carrier := (LinearMap.range E.eval : Set (R × R))
  zero_mem' := (LinearMap.range E.eval).zero_mem
  add_mem' := (LinearMap.range E.eval).add_mem
  neg_mem' := (LinearMap.range E.eval).neg_mem
  one_mem' := ⟨Finsupp.single 0 1, by
    rw [eval, Finsupp.linearCombination_single, one_smul, E.v_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact E.mul_range a b

def ring : Subring (R × R) := E.polynomials.topologicalClosure

theorem complete [CompleteSpace R] : CompleteSpace E.ring :=
  E.polynomials.isClosed_topologicalClosure.completeSpace_coe

theorem scalar_mem (a : K) : algebraMap K (R × R) a ∈ E.ring := by
  apply E.polynomials.le_topologicalClosure
  refine ⟨Finsupp.single 0 a, ?_⟩
  rw [eval, Finsupp.linearCombination_single, E.v_zero, Algebra.smul_def, mul_one]

abbrev alg : NormedAlgebra K E.ring :=
  letI := ((algebraMap K (R × R)).codRestrict E.ring E.scalar_mem).toAlgebra
  { norm_smul_le := fun a x ↦ by
      change ‖algebraMap K (R × R) a * x.val‖ ≤ ‖a‖ * ‖x.val‖
      rw [← Algebra.smul_def, norm_smul] }

def g : letI := E.alg; E.ring →ₐ[K] R :=
  letI := E.alg
  { (RingHom.fst R R).comp E.ring.subtype with commutes' := fun _ ↦ rfl }

def outer (x : E.ring) : ℝ := ‖x.val.2‖

theorem norm_eq (x : E.ring) : ‖x‖ = max ‖E.g x‖ (E.outer x) := rfl

theorem outer_mul [NormMulClass R] (x y : E.ring) : E.outer (x * y) = E.outer x * E.outer y :=
  norm_mul x.val.2 y.val.2

def gen (i : I) : E.ring :=
  ⟨E.v i, E.polynomials.le_topologicalClosure
    ⟨Finsupp.single i 1, by rw [eval, Finsupp.linearCombination_single, one_smul]⟩⟩

@[simp] theorem g_gen (i : I) : E.g (E.gen i) = E.m i := rfl

theorem gen_zero : E.gen 0 = 1 := Subtype.ext E.v_zero

theorem gen_add (i j : I) : E.gen (i + j) = E.gen i * E.gen j := Subtype.ext (E.v_add i j)

theorem gen_pow (i : I) (n : ℕ) : E.gen (n • i) = E.gen i ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, E.gen_zero]
  | succ n ih => rw [succ_nsmul, E.gen_add, ih, pow_succ]

theorem outer_gen (i : I) : E.outer (E.gen i) = ‖E.weight i‖ := by
  change ‖E.weight i • E.m i‖ = _
  rw [norm_smul, E.norm, mul_one]

theorem eval_fst (a : I →₀ K) :
    (E.eval a).1 = ∑ i ∈ a.support, a i • E.m i := by
  rw [eval, Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum]
  rfl

theorem eval_snd (a : I →₀ K) :
    (E.eval a).2 = ∑ i ∈ a.support, (a i * E.weight i) • E.m i := by
  rw [eval, Finsupp.linearCombination_apply, Finsupp.sum, Prod.snd_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ (mul_smul _ _ _).symm)

theorem fst_bound (a : I →₀ K) (i : I) : ‖a i‖ ≤ ‖(E.eval a).1‖ := by
  by_cases h : a i = 0
  · rw [h, norm_zero]; exact norm_nonneg _
  rw [E.eval_fst]
  exact E.bound _ a _ (Finsupp.mem_support_iff.mpr h)

theorem snd_bound (a : I →₀ K) (i : I) : ‖a i * E.weight i‖ ≤ ‖(E.eval a).2‖ := by
  by_cases h : a i = 0
  · rw [h, zero_mul, norm_zero]; exact norm_nonneg _
  rw [E.eval_snd]
  exact E.bound _ (fun j ↦ a j * E.weight j) _ (Finsupp.mem_support_iff.mpr h)

end Boundary
end ScottishBook.Question02.Toric
end
end
