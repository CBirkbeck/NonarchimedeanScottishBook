module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Tactic.Ring

@[expose] public section

namespace ScottishFive

open scoped nonZeroDivisors

/-!
# The algebraic bound for Problem 5

A Tate chart with integral model W satisfies the required bound if, whenever
x/p^k has bounded powers, one common p^M clears its denominator. We prove
the bound for a ring formed by adding infinitely many copies of D, glued
along pairwise comaximal ideals modulo p. We need only the bounds for the
base and for D, with D Noetherian and p-torsion-free.
-/

/-- Bounded powers in an integral model, expressed without fractions. -/
def BoundedPowers {W : Type*} [CommRing W] (p k : ℕ) (x : W) : Prop :=
  ∃ d : ℕ, ∀ m : ℕ, (p : W) ^ (k*m) ∣ (p : W) ^ d * x ^ m

/-- One fixed loss of precision suffices to bound every power-bounded element. -/
def Controlled (p : ℕ) (W : Type*) [CommRing W] : Prop :=
  ∃ M : ℕ, ∀ (k : ℕ) (x : W), BoundedPowers p k x → (p : W)^k ∣ (p : W)^M * x

section

variable {R S : Type*} [CommRing R] [CommRing S]

theorem BoundedPowers.map {p k : ℕ} {x : R} (h : BoundedPowers p k x)
    (f : R →+* S) : BoundedPowers p k (f x) := by
  obtain ⟨d, h⟩ := h
  refine ⟨d, fun m ↦ ?_⟩
  simpa only [map_mul, map_pow, map_natCast] using map_dvd f (h m)

theorem finite_exceptions [IsNoetherianRing R] (a : ℕ → R)
    (ha : Pairwise fun i j ↦ IsCoprime (a i) (a j)) :
    {i | a i ∉ nonZeroDivisors R}.Finite := by
  have hf : (⋃ I ∈ associatedPrimes R R, {i | a i ∈ I}).Finite := by
    refine (associatedPrimes.finite R R).biUnion fun I hI ↦ Set.Subsingleton.finite ?_
    intro i hi j hj
    by_contra h
    obtain ⟨x, y, he⟩ := ha h
    have hone : (1 : R) ∈ I := he ▸ I.add_mem (I.mul_mem_left x hi) (I.mul_mem_left y hj)
    exact hI.isPrime.ne_top (I.eq_top_of_isUnit_mem hone isUnit_one)
  refine hf.subset fun i hi ↦ ?_
  have h : a i ∈ (nonZeroDivisors R : Set R)ᶜ := hi
  rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at h
  obtain ⟨I, hI, hi⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_iUnion₂.mpr ⟨I, hI, hi⟩

private theorem principal_bound [IsNoetherianRing R] (p g : R) :
    ∃ M : ℕ, ∀ (k : ℕ) (x : R), g ∣ p^k * x → g ∣ p^M * x := by
  let F (n : ℕ) := (Ideal.span {g}).colon {p^n}
  have mem (n : ℕ) (x : R) : x ∈ F n ↔ g ∣ p^n * x := by
    rw [show F n = (Ideal.span {g}).colon {p^n} from rfl,
      Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, Ideal.mem_span_singleton]
  have hm : Monotone F := monotone_nat_of_le_succ fun n x hx ↦ by
    rw [mem, pow_succ', mul_assoc]
    exact dvd_mul_of_dvd_right ((mem _ _).mp hx) _
  obtain ⟨M, hM⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) ⟨F, hm⟩
  refine ⟨M, fun k x hx ↦ (mem _ _).mp ?_⟩
  rw [show F M = F (max M k) from hM _ (le_max_left _ _)]
  exact hm (le_max_right _ _) ((mem _ _).mpr hx)

private theorem principal_cancel (p g : R) (hp : p ∈ nonZeroDivisors R)
    (hg : Ideal.Quotient.mk (Ideal.span {p}) g ∈ nonZeroDivisors _)
    (k : ℕ) (x : R) (hx : g ∣ p^k * x) : g ∣ x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hx
    obtain ⟨y, hy⟩ := hx
    have hpy : p ∣ y := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      apply (mem_nonZeroDivisors_iff.mp hg).1
      rw [← map_mul, ← hy, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    obtain ⟨v, rfl⟩ := hpy
    rw [mul_left_comm g p v] at hy
    apply ih
    refine ⟨v, sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hp).1 _ ?_)⟩
    rw [mul_sub, hy, sub_self]

/-- Uniform saturation for infinitely many pairwise comaximal congruences. -/
theorem congruence_bound [IsNoetherianRing R] (p : R) (hp : p ∈ nonZeroDivisors R)
    (g : ℕ → R) (hg : Pairwise fun i j ↦ IsCoprime
      (Ideal.Quotient.mk (Ideal.span {p}) (g i)) (Ideal.Quotient.mk (Ideal.span {p}) (g j))) :
    ∃ M : ℕ, ∀ (i k : ℕ) (x : R), g i ∣ p^k * x → g i ∣ p^M * x := by
  choose m hm using fun i ↦ principal_bound p (g i)
  let q := Ideal.Quotient.mk (Ideal.span {p})
  have hf := finite_exceptions (fun i ↦ q (g i)) hg
  obtain ⟨M, hM⟩ := (hf.image m).bddAbove
  refine ⟨M, fun i k x hx ↦ ?_⟩
  by_cases hi : q (g i) ∈ nonZeroDivisors _
  · exact dvd_mul_of_dvd_right (principal_cancel p _ hp hi _ _ hx) _
  have hi' : m i ≤ M := hM (Set.mem_image_of_mem _ hi)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hi'
  rw [hl, pow_add, mul_comm (p ^ m i), mul_assoc]
  exact dvd_mul_of_dvd_right (hm i k x hx) _

end

section Branches

variable {C D : Type*} [CommRing C] [CommRing D]

/-- A finite modification of a common value along a sequence of congruences.
In applications C is the chart on a finite initial algebra and D is the
chart on its main branch, with σ the restriction map. -/
def branches (σ : C →+* D) (g : ℕ → D) : Subring (C × (ℕ → D)) where
  carrier := {x | (∀ i, g i ∣ x.2 i - σ x.1) ∧ {i | x.2 i ≠ σ x.1}.Finite}
  one_mem' := by simp
  zero_mem' := by simp
  neg_mem' := by
    rintro x ⟨hx, hs⟩
    constructor
    · intro i
      change g i ∣ -(x.2 i) - σ (-x.1)
      rw [map_neg, ← neg_sub_neg, neg_neg, neg_neg]
      simpa only [neg_sub] using (dvd_neg.mpr (hx i))
    · simpa using hs
  add_mem' := by
    rintro x y ⟨hx, hs⟩ ⟨hy, ht⟩
    constructor
    · intro i
      change g i ∣ x.2 i + y.2 i - σ (x.1+y.1)
      rw [map_add, add_sub_add_comm]
      exact dvd_add (hx i) (hy i)
    · refine (hs.union ht).subset fun i hi ↦ ?_
      contrapose hi
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hi
      simp [hi.1, hi.2]
  mul_mem' := by
    rintro x y ⟨hx, hs⟩ ⟨hy, ht⟩
    constructor
    · intro i
      change g i ∣ x.2 i * y.2 i - σ (x.1*y.1)
      rw [map_mul, show x.2 i * y.2 i - σ x.1 * σ y.1 =
          (x.2 i - σ x.1) * y.2 i + σ x.1 * (y.2 i - σ y.1) from by ring]
      exact dvd_add (dvd_mul_of_dvd_left (hx i) _) (dvd_mul_of_dvd_right (hy i) _)
    · refine (hs.union ht).subset fun i hi ↦ ?_
      contrapose hi
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hi
      simp [hi.1, hi.2]

variable (σ : C →+* D) (g : ℕ → D)

def head : branches σ g →+* C := (RingHom.fst _ _).comp (branches σ g).subtype

def branch (i : ℕ) : branches σ g →+* D :=
  ((Pi.evalRingHom _ i).comp (RingHom.snd _ _)).comp (branches σ g).subtype

end Branches
end ScottishFive
