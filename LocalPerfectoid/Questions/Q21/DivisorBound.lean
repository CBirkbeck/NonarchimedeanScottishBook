module
public import LocalPerfectoid.Questions.Q21.RootStrict
import Mathlib.Tactic.Ring

/-! # Division on the branch divisor

For a Laurent cut, polynomial division by the graph equation is
bounded on its image modulo the branch parameter. The bound depends
on the two power-bounded elements of a single clopen decomposition.
It is independent of degree and requires no uniformity of the quotient.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber Polynomial Topology Filter Pointwise

variable {R : Type} [CommRing R]

def graph (s f : R) : R[X] := C s * X - C f

theorem coeff_zero (s f : R) (q : R[X]) :
    (graph s f * q).coeff 0 = -(f * q.coeff 0) := by
  rw [graph, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul_zero, mul_zero,
    zero_sub]

theorem coeff_succ (s f : R) (q : R[X]) (i : ℕ) :
    (graph s f * q).coeff (i + 1) = s * q.coeff i - f * q.coeff (i + 1) := by
  rw [graph, sub_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul]

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem adjust (a b : R) (hb : IsPowerBounded b) (U : OpenAddSubgroup R) :
    ∃ V ∈ 𝓝 (0 : R), ∀ x ∈ V, ∀ n : ℕ, b ^ n * (a * x) ∈ U := by
  obtain ⟨W, hW, hw⟩ := Huber.isBounded_iff.mp (isPowerBounded_iff.mp hb) _
    (U.isOpen.mem_nhds U.zero_mem)
  have hc : Continuous (fun x : R ↦ a * x) := continuous_const.mul continuous_id
  refine ⟨_, hc.continuousAt.preimage_mem_nhds (x := 0) (by simpa using hW), ?_⟩
  intro x hx n
  rw [mul_comm]
  exact hw (Set.mul_mem_mul (show a * x ∈ W from hx) (Set.mem_range_self n))

theorem division (s f u v : R) (h : u * s + v * f = 1)
    (hu : IsPowerBounded (u * f)) (hv : IsPowerBounded (v * s))
    (hu' : u * f * (u * s) = u * f) (hv' : v * s * (v * f) = v * s)
    (U : OpenAddSubgroup R) :
    ∃ V ∈ 𝓝 (0 : R), ∀ q : R[X], (∀ i, (graph s f * q).coeff i ∈ V) → ∀ i, q.coeff i ∈ U := by
  obtain ⟨V, hV, h₁⟩ := adjust u _ hu U
  obtain ⟨W, hW, h₂⟩ := adjust v _ hv U
  refine ⟨V ∩ W, inter_mem hV hW, fun q hq ↦ ?_⟩
  have left (i : ℕ) : ∀ n : ℕ, (u * f) ^ n * (u * s * q.coeff i) ∈ U := by
    by_cases hi : q.natDegree < i
    · simp [coeff_eq_zero_of_natDegree_lt hi]
    refine Nat.decreasingInduction (n := q.natDegree + 1) ?_ ?_ (by omega : i ≤ _)
    · intro k _ ih n
      have eq : (u * f) ^ n * (u * s * q.coeff k) =
          (u * f) ^ n * (u * (graph s f * q).coeff (k + 1)) +
          (u * f) ^ (n + 1) * (u * s * q.coeff (k + 1)) := by
        rw [coeff_succ, pow_succ, mul_assoc ((u * f) ^ n) (u * f), ← mul_assoc (u * f) (u * s), hu']
        ring
      rw [eq]
      exact U.add_mem (h₁ _ (hq _).1 _) (ih _)
    · intro n
      simp [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self q.natDegree)]
  have right (i : ℕ) : ∀ n : ℕ, (v * s) ^ n * (v * f * q.coeff i) ∈ U := by
    induction i with
    | zero =>
      intro n
      have hr := U.neg_mem (h₂ _ (hq 0).2 n)
      rw [coeff_zero, mul_neg, mul_neg, neg_neg, ← mul_assoc v] at hr
      exact hr
    | succ i ih =>
      intro n
      have eq : (v * s) ^ n * (v * f * q.coeff (i + 1)) =
          (v * s) ^ (n + 1) * (v * f * q.coeff i) - (v * s) ^ n *
          (v * (graph s f * q).coeff (i + 1)) := by
        rw [coeff_succ, pow_succ, mul_assoc ((v * s) ^ n) (v * s), ← mul_assoc (v * s) (v * f), hv']
        ring
      rw [eq]
      exact U.sub_mem (ih _) (h₂ _ (hq _).2 _)
  intro i
  have hh := U.add_mem (left i 0) (right i 0)
  rwa [pow_zero, pow_zero, one_mul, one_mul, ← add_mul, h, one_mul] at hh

theorem division_of_split (s f : R) (hs : s = 1 ∨ f = 1)
    (h : ∀ x : R, Clopen.Split x) (U : OpenAddSubgroup R) :
    ∃ V ∈ 𝓝 (0 : R), ∀ q : R[X], (∀ i, (graph s f * q).coeff i ∈ V) → ∀ i, q.coeff i ∈ U := by
  rcases hs with rfl | rfl
  · obtain ⟨e, y, he, _, hp, hy, hz, hn⟩ := h f
    refine division 1 f e y ?_ hp ?_ ?_ ?_ U
    · rw [mul_one, hy, add_sub_cancel]
    · rw [mul_one]
      exact IsPowerBounded.of_isTopologicallyNilpotent hn
    · rw [mul_one, mul_right_comm, he.eq]
    · rw [mul_one, hy, mul_sub, mul_one, mul_comm y e, hz, sub_zero]
  obtain ⟨e, y, he, _, hp, hy, hz, hn⟩ := h s
  refine division s 1 y e ?_ ?_ hp ?_ ?_ U
  · rw [mul_one, hy, sub_add_cancel]
  · rw [mul_one]
    exact IsPowerBounded.of_isTopologicallyNilpotent hn
  · rw [mul_one, hy, mul_sub, mul_one, mul_comm y e, hz, sub_zero]
  · rw [mul_one, mul_right_comm, he.eq]

end ScottishTwentyOne.TameRoot
end
