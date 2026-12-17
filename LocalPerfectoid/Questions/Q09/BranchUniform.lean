module

public import LocalPerfectoid.Questions.Q09.RootBound
public import TauCeti.RingTheory.Huber.StableUniform
public import TauCeti.RingTheory.Huber.Completion.Uniform
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! # Uniformity of a completed branch of an integral equation -/

@[expose] public section

noncomputable section
namespace ScottishNine.Branch
open TauCeti TauCeti.Huber TauCeti.Localization Topology Pointwise UniformSpace Filter Polynomial

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

variable (P : PairOfDefinition A) (T : Set A) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away (1 : A) S]

/-- Over a unit denominator the ring of definition only uses integral
coefficients and powers of the new numerator. -/
theorem polynomial_of_mem_locSubring {b x : A} (hT : T ⊆ {b, 1})
    (hx : algebraMap A S x ∈ P.locSubring T 1 S) :
    ∃ H : A[X], (∀ i, H.coeff i ∈ powerBoundedSubring A) ∧ H.eval b = x := by
  let B := Algebra.adjoin (powerBoundedSubring A) ({b} : Set A)
  have h1 : IsUnit ((RingHom.id A) 1) := isUnit_one
  let f : S →+* A := IsLocalization.Away.lift (1 : A) h1
  have hf (a : A) : f (algebraMap A S a) = a := IsLocalization.Away.lift_eq 1 h1 a
  have hle : P.locSubring T 1 S ≤ B.toSubring.comap f := by
    refine (P.locSubring_le_iff T 1 S).mpr ⟨?_, ?_⟩
    · intro a ha
      change f (algebraMap A S a) ∈ B
      rw [hf]
      exact B.algebraMap_mem ⟨a, P.le_powerBoundedSubring ha⟩
    · intro t ht
      change f (divBy t 1) ∈ B
      rw [← one_mul t, divBy_mul_cancel_left, hf]
      rcases hT ht with rfl | ht'
      · exact Algebra.self_mem_adjoin_singleton _ _
      · rw [Set.mem_singleton_iff.mp ht']
        exact B.one_mem
  have hx' : f (algebraMap A S x) ∈ B := hle hx
  rw [hf] at hx'
  obtain ⟨H, hH⟩ := Algebra.adjoin_mem_exists_aeval (powerBoundedSubring A) b hx'
  refine ⟨H.map (algebraMap (powerBoundedSubring A) A), fun i ↦ ?_, ?_⟩
  · rw [coeff_map]
    exact (H.coeff i).property
  · rwa [eval_map, ← aeval_def]

/-- A power-bounded element in the completed rational localization has
a positive power in the algebraic chart after multiplying by any
topologically nilpotent element. This works before Hausdorff separation. -/
theorem exists_power_of_isPowerBounded {b x π : A} (hT : T ⊆ {b, 1})
    (hπ : IsTopologicallyNilpotent π) :
    let hden := P.hasDenominatorPower_denom_one T S
    letI := P.locUniformSpace T 1 S hden
    letI := P.isUniformAddGroup_locUniformSpace T 1 S hden
    letI := P.isTopologicalRing_locUniformSpace T 1 S hden
    IsPowerBounded (P.toCompletionLoc T 1 S hden x) →
      ∃ m : ℕ, 0 < m ∧ ∃ H : A[X], (∀ i, H.coeff i ∈ powerBoundedSubring A) ∧
        H.eval b = (π * x) ^ m := by
  intro hden
  let _ := P.locUniformSpace T 1 S hden
  have _ := P.isUniformAddGroup_locUniformSpace T 1 S hden
  have _ := P.isTopologicalRing_locUniformSpace T 1 S hden
  intro hx
  rw [P.toCompletionLoc_apply, isPowerBounded_completion_coe_iff] at hx
  have hc : Continuous (algebraMap A S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.continuous_algebraMap_locTopology T 1 S hden
  have ho : IsOpen (P.locSubring T 1 S : Set S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.isOpen_locSubring _ _ _ hden
  have ht : IsTopologicallyNilpotent (algebraMap A S (π * x)) := by
    rw [mul_comm, map_mul]
    exact hx.isTopologicallyNilpotent_mul (hπ.map hc)
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (ho.eventually_mem (Subring.zero_mem _)))).exists
  refine ⟨m, hm, polynomial_of_mem_locSubring P T S hT ?_⟩
  rw [map_pow]
  exact hm'

/-- A uniform denominator for integral polynomial representatives
of the power-bounded elements from the base suffices. Here the
denominator can be any unit, and the presentation is arbitrary. -/
theorem uniform_of_polynomial_bound [IsUniform A] {b u : A} (hb : b ∈ T) (hu : IsUnit u) :
    let hden := P.hasDenominatorPower_denom_one T S
    letI := P.locUniformSpace T 1 S hden
    letI := P.isUniformAddGroup_locUniformSpace T 1 S hden
    letI := P.isTopologicalRing_locUniformSpace T 1 S hden
    (∀ x : A, IsPowerBounded (P.toCompletionLoc T 1 S hden x) →
      ∃ h : A[X], (∀ i, h.coeff i ∈ powerBoundedSubring A) ∧ h.eval b = u * x) →
    IsUniform (Completion S) := by
  intro hden
  let _ := P.locUniformSpace T 1 S hden
  have _ := P.isUniformAddGroup_locUniformSpace T 1 S hden
  have _ := P.isTopologicalRing_locUniformSpace T 1 S hden
  have _ := P.isHuberRing_locUniformSpace T 1 S hden
  intro h
  apply isUniform_completion_iff.mpr
  apply isUniform_iff.mpr
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨n, hn⟩ := (IsUniform.isBounded_powerBoundedSubring (A := A)).exists_pow_mul_subset
    hπ.isTopologicallyNilpotent (P.isOpen_ringOfDefinition.mem_nhds (Subring.zero_mem _))
  have hunit := ((hπ.isUnit.pow n).mul hu).map (algebraMap A S)
  have hR : Huber.IsBounded (P.locSubring T 1 S : Set S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.isBounded_locSubring _ _ _ hden
  have hb' : algebraMap A S b ∈ P.locSubring T 1 S := by
    rw [← divBy_mul_cancel_left b (1 : A), one_mul]
    exact P.divBy_mem_locSubring T 1 S hb
  refine ((isBounded_singleton (↑hunit.unit⁻¹ : S)).mul hR).subset ?_
  intro z hz
  obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj (1 : A) z
  rw [map_one, one_pow, mul_one] at hx
  subst z
  obtain ⟨q, hq, he⟩ := h x (by
    rw [P.toCompletionLoc_apply, isPowerBounded_completion_coe_iff]
    exact hz)
  have hl : algebraMap A S (π ^ n * u) * algebraMap A S x ∈ P.locSubring T 1 S := by
    rw [← map_mul, mul_assoc, ← he, eval_eq_sum_range, Finset.mul_sum, map_sum]
    refine Subring.sum_mem _ fun i _ ↦ ?_
    rw [← mul_assoc, map_mul, map_pow]
    exact Subring.mul_mem _ (P.algebraMap_mem_locSubring T 1 S
      (hn (Set.mul_mem_mul (Set.mem_singleton _) (hq i)))) (Subring.pow_mem _ hb' i)
  exact ⟨_, Set.mem_singleton _, _, hl, by simp only [← mul_assoc, hunit.val_inv_mul, one_mul]⟩

/-- An algebraic test for uniformity of the completed branch.
One unit must clear all elements with a positive power in `A°[b]`. -/
theorem uniform_of_power_bound [IsUniform A] {b u : A}
    (hb : b ∈ T) (hT : T ⊆ {b, 1}) (hu : IsUnit u)
    (h : ∀ y : A, (∃ m : ℕ, 0 < m ∧ ∃ H : A[X], (∀ i, H.coeff i ∈ powerBoundedSubring A) ∧
        H.eval b = y ^ m) →
      ∃ q : A[X], (∀ i, q.coeff i ∈ powerBoundedSubring A) ∧ q.eval b = u * y) :
    let hden := P.hasDenominatorPower_denom_one T S
    letI := P.locUniformSpace T 1 S hden
    letI := P.isUniformAddGroup_locUniformSpace T 1 S hden
    letI := P.isTopologicalRing_locUniformSpace T 1 S hden
    IsUniform (Completion S) := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  apply uniform_of_polynomial_bound P T S hb (hu.mul hπ.isUnit)
  intro x hx
  rw [mul_assoc]
  exact h _ (exists_power_of_isPowerBounded P T S hT hπ.isTopologicallyNilpotent hx)

/-- Cutting out a single integral branch preserves uniformity. The only
ramification condition is simplicity at the chosen root. The polynomial
may have a nonunit leading coefficient and multiple roots elsewhere. -/
theorem uniform_of_simple_root [IsUniform A] {k : ℕ}
    (F : A[X]) (h₀ : ∀ i, IsPowerBounded (F.coeff i)) (hk : F.coeff k = 1)
    (b : A) (hb : F.eval b = 0) (hu : IsUnit (F.derivative.eval b))
    (hmem : b ∈ T) (hT : T ⊆ {b, 1}) :
    let hden := P.hasDenominatorPower_denom_one T S
    letI := P.locUniformSpace T 1 S hden
    letI := P.isUniformAddGroup_locUniformSpace T 1 S hden
    letI := P.isTopologicalRing_locUniformSpace T 1 S hden
    IsUniform (Completion S) := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨n, hn⟩ := simple_root_bound hπ F h₀ hk b hb hu
  refine uniform_of_power_bound P T S hmem hT (hπ.isUnit.pow n) ?_
  rintro y ⟨m, hm, H, hH, he⟩
  obtain ⟨g, hg, heq⟩ := hn y m hm H (fun i ↦ mem_powerBoundedSubring.mp (hH i)) he
  exact ⟨g, fun i ↦ mem_powerBoundedSubring.mpr (hg i), heq⟩

/-- Bundled version for Tau Ceti's completed rational sections. -/
theorem uniform_simple_root_chart [IsUniform A] [DecidableEq A] {k : ℕ}
    (F : A[X]) (h₀ : ∀ i, IsPowerBounded (F.coeff i)) (hk : F.coeff k = 1)
    (b : A) (hb : F.eval b = 0) (hu : IsUnit (F.derivative.eval b)) :
    IsUniform (P.completionLocObj {b, 1} 1 (Localization.Away (1 : A))
      (P.hasDenominatorPower_denom_one _ _)) := by
  rw [P.completionLocObj_obj]
  exact uniform_of_simple_root P (↑({b, 1} : Finset A)) (Localization.Away (1 : A))
    F h₀ hk b hb hu (by simp) (by simp)

end ScottishNine.Branch
end
