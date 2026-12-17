module
public import LocalPerfectoid.Questions.Q20.TwentyPolynomial
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Arbitrary integral Swan extensions of an absolutely integrally closed base

No splitting or embedding hypothesis on B is made. We work with the
absolute integral closedness of the underlying ring A, allowing zero
divisors. The proof first brings the splitting down to the ring of
power-bounded elements. The split case also applies when only the p-th
power map on A is surjective.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Split
open TauCeti TauCeti.Huber TauCeti.Perfectoid Collision Polynomial

variable {A B : Type} [CommRing A] [CommRing B] {p : ℕ} [hp : Fact p.Prime]

/-- No control on the choices of roots as a function of the input is needed. -/
theorem approximation_of_pow_surjective
    (h : Function.Surjective (fun a : A ↦ a ^ p)) :
    AlgebraicApproximation p A := by
  refine ⟨1, fun x z ↦ ?_⟩
  obtain ⟨y, hy⟩ := h (x ^ p + p * z)
  change y ^ p = _ at hy
  refine ⟨y, ⟨p, dvd_of_eq hy.symm⟩, ?_⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (y - x) x
  rw [sub_add_cancel, hy] at hr
  rw [pow_one]
  refine ⟨z - (y - x) * x * r, ?_⟩
  calc
    _ = ((y - x) ^ p + x ^ p + (p : A) * (y - x) * x * r) - x ^ p - (p : A) * (y - x) * x * r := by
      ring
    _ = _ := by rw [← hr]; ring

theorem aic_of_integrallyClosedIn [Algebra A B] [IsIntegrallyClosedIn A B]
    [IsAbsolutelyIntegrallyClosed B] : IsAbsolutelyIntegrallyClosed A := by
  constructor
  intro f hf hd
  have hi := (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn A B)).1
  rcases subsingleton_or_nontrivial B with h | h
  · exact ⟨0, hi (Subsingleton.elim _ _)⟩
  obtain ⟨y, hy⟩ := IsAbsolutelyIntegrallyClosed.exists_root _ (hf.map (algebraMap A B))
    (by rwa [hf.natDegree_map])
  have hint : IsIntegral A y := ⟨f, hf, by rw [← eval_map]; exact hy⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hint
  refine ⟨a, hi ?_⟩
  rw [map_zero, ← eval_map_apply]
  exact hy

omit [CommRing A] in
private theorem enumerate (s : Multiset A) (f : A → B) :
    ∃ (n : ℕ) (x : Fin n → A), ∏ i, f (x i) = (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, Fin.elim0, by simp⟩
  | @cons a s ih =>
    obtain ⟨n, x, hx⟩ := ih
    exact ⟨n + 1, Fin.cons a x, by simp [Fin.prod_univ_succ, hx]⟩

theorem split_integral [Algebra A B] [IsAbsolutelyIntegrallyClosed A] (b : B)
    (hb : IsIntegral A b) :
    ∃ (n : ℕ) (x : Fin n → A), (∏ i, (b - algebraMap A B (x i))) = 0 := by
  obtain ⟨f, hf, hb⟩ := hb
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp (IsAbsolutelyIntegrallyClosed.splits hf)
  rw [hf.leadingCoeff, map_one, one_mul] at hm
  rw [hm, eval₂_multiset_prod] at hb
  simp only [Multiset.map_map, Function.comp_def, eval₂_sub, eval₂_X, eval₂_C] at hb
  obtain ⟨n, x, hx⟩ := enumerate m (fun a ↦ b - algebraMap A B a)
  exact ⟨n, x, hx.trans hb⟩

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Algebra A B] [Algebra.IsIntegral A B]

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Fact p.Prime] in
theorem bounded_pow_surjective (h : Function.Surjective (fun a : A ↦ a ^ p)) (hp : p ≠ 0) :
    Function.Surjective (fun a : powerBoundedSubring A ↦ a ^ p) := by
  intro x
  obtain ⟨y, hy⟩ := h x.val
  change y ^ p = _ at hy
  have hb : y ^ p ∈ powerBoundedSubring A := hy.symm ▸ x.property
  exact ⟨⟨y, mem_powerBoundedSubring.mpr ((isPowerBounded_pow_iff hp).mp
    (mem_powerBoundedSubring.mp hb))⟩, Subtype.ext hy⟩

theorem perfectoid_of_split_pow_surjective
    (h : Function.Surjective (fun a : A ↦ a ^ p))
    (hs : SwanSeminormal B)
    (split : ∀ b : plus A B, ∃ (n : ℕ) (x : Fin n → powerBoundedSubring A),
      (∏ i, (b.val - algebraMap A B (x i : A))) = 0)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw :=
  perfectoid_of_split_equations (approximation_of_pow_surjective
    (bounded_pow_surjective h hp.out.ne_zero)) hs split w hw

/-- Problem 20 for absolutely integrally closed perfectoid Tate bases. Applies
to all integral Swan-seminormal B, with no splitting condition on B. -/
theorem perfectoid_of_aic [IsAbsolutelyIntegrallyClosed A] (hs : SwanSeminormal B)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  apply perfectoid_of_split_pow_surjective
    (fun a ↦ IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a hp.out.pos) hs _ w hw
  have : IsAbsolutelyIntegrallyClosed (powerBoundedSubring A) :=
    aic_of_integrallyClosedIn (B := A)
  intro b
  exact split_integral b.val (show IsIntegral (powerBoundedSubring A) b.val from b.property)

end ScottishTwenty.Split
