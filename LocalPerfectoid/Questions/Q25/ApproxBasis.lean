module

public import LocalPerfectoid.Questions.Q25.ApproxUniform
public import LocalPerfectoid.Questions.Q25.ApproxOrthogonal
public import LocalPerfectoid.Questions.Q25.ApproxFinite
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic

/-! # A bounded criterion via bases over the power subfields -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

theorem preserves_regular {D : Type} [CommRing D] [IsReduced D] [IsNoetherianRing D]
    (φ : D →+* D) (hi : Injective φ) {x : D} (hx : IsLeftRegular x) :
    IsLeftRegular (φ x) := by
  have hreg : x ∈ nonZeroDivisors D := mem_nonZeroDivisors_iff.mpr
    ⟨fun a h ↦ hx (by change x * a = x * 0; rw [mul_zero, h]),
     fun a h ↦ hx (by change x * a = x * 0; rw [mul_zero, mul_comm, h])⟩
  have : Finite (minimalPrimes D) := (minimalPrimes.finite_of_isNoetherianRing D).to_subtype
  obtain ⟨τ, hτ⟩ := Generic.permutation φ hi
  intro a b hab
  apply Ideal.injective_pi_quotient_mk_minimalPrimes D
  funext i
  have : i.val.IsPrime := i.property.1.1
  have hn : Ideal.Quotient.mk i.val (φ x) ≠ 0 := by
    intro h
    have hm : x ∈ (τ i).val := by
      rw [hτ]; change φ x ∈ i.val; exact Ideal.Quotient.eq_zero_iff_mem.mp h
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hm (τ i).property hreg
  change Ideal.Quotient.mk i.val a = Ideal.Quotient.mk i.val b
  apply mul_left_cancel₀ hn
  rw [← map_mul, ← map_mul]
  exact congrArg (Ideal.Quotient.mk i.val) hab

variable (A : Type) [NormedCommRing A] [IsUltrametricDist A]
local notation "R" => powerBoundedSubring A
local notation "D" => CanonicalReduction A
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

/-- Generic power coordinates with a common denominator that is regular
on the special fibre. The data concern the ring alone, independently of f. -/
def HasCoordinates (q : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : Option I → R), t none = 1 ∧
    (∀ z : Option I → D, (∑ i, (z i) ^ q * r (t i)) = 0 → ∀ i, z i = 0) ∧
      ∃ h : R, IsLeftRegular (r h) ∧
        ∀ x : A, ∃ y : Option I → A, (∑ i, (y i) ^ q * (t i : A)) = (h : A) ^ q * x

variable {A} {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedAlgebra K A] [CompleteSpace A] [IsReduced A] [Nontrivial A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [IsPerfectoidField p K]

local notation "s" => supSeminorm K
local notation "τ" => AlgHom.toRingHom (f.reductionMap hA hA)

include hf hi in
theorem uniform_of_basis (H : Condition hA f p)
    (hb : ∀ e : ℕ, HasCoordinates A (p ^ e))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ x, s x ≤ 1 → ∃ z, s ((f ^ m) x - z ^ p) ≤ δ := by
  have : CharP A p := charP_of_injective_ringHom (algebraMap K A).injective p
  have := (isPerfectoidField_iff_perfectRing (K := K) (p := p)).mp
    (inferInstance : IsPerfectoidField p K)
  obtain ⟨e, he⟩ := height hA p
  obtain ⟨I, hI, t, ht0, hind, h, hh, hs⟩ := hb e
  have hr (a : A) (ha : (h : A) * a = 0) : a = 0 := by
    apply IsNilpotent.eq_zero
    rw [← hA.supSeminorm_eq_zero_iff, ← isometric hA h hh a, ha, supSeminorm_zero]
  have hn : (h : A) ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff.mpr
    ⟨hr, fun a h' ↦ hr a (by rw [mul_comm, h'])⟩
  have hpw (v : R) : s (v : A) ≤ 1 :=
    hA.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp v.property)
  have := hA.isNoetherianRing
  have := hA.isNagata_canonicalReduction
  have hτ : Injective τ :=
    (f.injective_reductionMap_iff_injective hA hA (hA.isStrictMap_of_finite f hf)).mpr hi
  refine uniform hA f p e H (finite p e hA) h (hpw (h ^ (p ^ e))) ?_ (he h hn)
    (fun i ↦ t (some i)) (fun i ↦ hpw _) ?_ ?_ hδ
  · intro m x
    have hreg : IsLeftRegular (r (((f.powerBoundedMap hA hA) ^ m) h ^ (p ^ e))) := by
      rw [map_pow, reduction_pow]
      exact IsLeftRegular.pow _
        (preserves_regular (τ ^ m) (by rw [RingHom.coe_pow]; exact hτ.iterate _) hh)
    have h' := isometric hA _ hreg x
    rw [Subring.coe_pow, pb_pow, pow_apply] at h'
    exact h'
  · intro a y i
    have h' := orthogonal hA (pow_ne_zero e hp.out.ne_zero) t hind
      (fun o ↦ o.elim a y) (some i)
    rw [Fintype.sum_option, ht0, Subring.coe_one, mul_one] at h'
    exact h'
  · intro x
    obtain ⟨y, hy⟩ := hs x
    rw [Fintype.sum_option, ht0, Subring.coe_one, mul_one] at hy
    exact ⟨y none, fun i ↦ y (some i), hy.symm⟩

include hf hi in
theorem affinoid_iff_of_basis (hb : ∀ e : ℕ, HasCoordinates A (p ^ e)) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  refine ⟨necessary hA f p hf, fun H ↦ (Geometric.uniform_iff hA f hf p).mpr ?_⟩
  obtain ⟨m, hm⟩ := uniform_of_basis hA f hf hi p H hb (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨1 / 2, by norm_num, fun x hx ↦ ?_⟩
  exact ⟨m, by rw [pow_apply]; exact hm x hx⟩

end ScottishTwentyFive.Eventual.EqualChar
end
