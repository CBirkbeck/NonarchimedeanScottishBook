module

public import LocalPerfectoid.Questions.Q25.Projector
public import LocalPerfectoid.Questions.Q25.Displace
public import LocalPerfectoid.Questions.Q25.Criterion
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Ascent of perfectoid limits across a finite field extension

The endomorphism upstairs need only preserve the original algebra.
The action on the scalar subfield provides the displacements needed
for the integral interpolation argument.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open LocalPerfectoid.ScottishBook.InvariantRoots

variable {K A B : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B)
    (f : A →ₐ[K] A) (g : B →ₐ[K] B) (q : A →ₐ[K] B)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]
    {L : Type} [NontriviallyNormedField L] [NormedAlgebra K L]
    [FiniteDimensional K L] (M : Type) [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] [FiniteDimensional M L]
    (C : L →ₐ[K] B) [MulSemiringAction Gal(L / M) B]
    [ContinuousConstSMul Gal(L / M) B] (hC : ∀ (s : Gal(L / M)) l, s • C l = C (s l))

local notation "d" => Fintype.card Gal(L / M)
local notation "σ" => f.powerBoundedMap hA hA
local notation "τ" => g.powerBoundedMap hB hB
local notation "φ" => q.powerBoundedMap hA hB

omit [FiniteDimensional M L] in
include hB hC in
theorem scalar_separation [IsTateRing B] (v : powerBoundedSubring K)
    (hv : IsPseudoUniformizer (v : K)) (hd : v ∣ (p : powerBoundedSubring K))
    (t : powerBoundedSubring B) (ht : (t : B) = algebraMap K B (v : K))
    (s : Gal(L / M)) (hs : s ≠ 1) :
    ∃ u c : powerBoundedSubring B, (∃ a, (p : powerBoundedSubring B) ∣ c - a ^ p) ∧
      (∃ b, (p : powerBoundedSubring B) ∣ s • u - b ^ p) ∧ c * (u - s • u) = t := by
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have : CompleteSpace L := FiniteDimensional.completeSpace K L
  have := perfectoid_extension K L p
  have hL : IsAffinoidAlgebra K L := isAffinoidAlgebra_self.of_finite
  let i := (Algebra.ofId K L).powerBoundedMap isAffinoidAlgebra_self hL
  let j := C.powerBoundedMap hL hB
  have hv' : IsPseudoUniformizer (i v : L) := by
    rw [AlgHom.coe_powerBoundedMap]
    exact hv.map (continuous_algebraMap K L)
  have hd' : i v ∣ (p : powerBoundedSubring L) := by
    simpa only [map_natCast] using map_dvd i hd
  have hs' : Continuous s.toRingEquiv :=
    (s.restrictScalars K).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hs'' : Continuous s.toRingEquiv.symm :=
    (s.symm.restrictScalars K).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨x, y, c, he, hc⟩ := displacement p s.toRingEquiv hs' hs''
    (fun h ↦ hs (AlgEquiv.ext h)) _ hv' hd'
  have hsmul : s • j x = j y := by
    apply Subtype.ext
    change s • (j x : B) = (j y : B)
    rw [AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap, hC]
    exact congrArg C he
  have hroot (z : powerBoundedSubring L) :
      ∃ a, (p : powerBoundedSubring B) ∣ j z - a ^ p := by
    obtain ⟨a, ha⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) z
    exact ⟨j a, by simpa only [map_sub, map_pow, map_natCast] using map_dvd j ha⟩
  refine ⟨j x, j c, hroot c, by rw [hsmul]; exact hroot y, ?_⟩
  rw [hsmul, ← map_sub, ← map_mul, hc]
  apply Subtype.ext
  rw [ht, AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap, Algebra.ofId_apply,
    C.commutes]

include hA hB hC in
/-- The scalar field action gives ascent even if the group order
is not invertible, and without any presentation of the integral ring. -/
theorem scalar_ascent (hf : f.Finite) (hg : g.Finite)
    (hq : q.toRingHom.IsIntegral) (hi : Injective q)
    (hc : ∀ a, q (f a) = g (q a))
    (hs : ∀ y : B, (∀ s : Gal(L / M), s • y = y) → ∃ a, q a = y)
    (H : AffinoidLimit f.toRingHom p) : AffinoidLimit g.toRingHom p := by
  let := IsTateRing.of_normedAlgebra K B
  have hs' (y : powerBoundedSubring B) (hy : ∀ s : Gal(L / M), s • y = y) : ∃ a, φ a = y := by
    obtain ⟨a, ha⟩ := hs y fun s ↦ congrArg Subtype.val (hy s)
    have hm : a ∈ powerBoundedSubring A := by
      rw [mem_powerBoundedSubring, hA.isPowerBounded_iff_supSeminorm_le_one,
        ← hB.supSeminorm_map_of_isIntegral q hq hi, ha]
      exact hB.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp y.property)
    exact ⟨⟨a, hm⟩, Subtype.ext ((q.coe_powerBoundedMap hA hB _).trans ha)⟩
  have hc' (a : powerBoundedSubring A) : φ (σ a) = τ (φ a) := by
    apply Subtype.ext
    simp only [AlgHom.coe_powerBoundedMap, hc]
  obtain ⟨v, hv, _, hd⟩ := high_precision isAffinoidAlgebra_self (AlgHom.id K K) p (p * (d + 1))
  rw [pow_mul] at hd
  have hvp := (dvd_pow_self _ (Nat.succ_ne_zero d)).trans hd
  let i := (Algebra.ofId K A).powerBoundedMap isAffinoidAlgebra_self hA
  let w := i v
  have hw : (w : A) = algebraMap K A (v : K) := AlgHom.coe_powerBoundedMap _ _ _ _
  have hw' : IsPseudoUniformizer (w : A) := by rw [hw]; exact hv.map (continuous_algebraMap K A)
  have ht : (φ w : B) = algebraMap K B (v : K) := by
    rw [AlgHom.coe_powerBoundedMap, hw, q.commutes]
  have ht' : IsPseudoUniformizer (φ w : B) := by rw [ht]; exact hv.map (continuous_algebraMap K B)
  have he : g (φ w : B) = (φ w : B) := by rw [ht, g.commutes]
  have hf' : τ (φ w) = φ w := Subtype.ext ((g.coe_powerBoundedMap hB hB _).trans he)
  have hd' : (w ^ p) ^ (d + 1) ∣ (p : powerBoundedSubring A) := by
    simpa only [map_pow, map_natCast] using map_dvd i hd
  have hd'' : ((φ w) ^ p) ^ (d + 1) ∣ (p : powerBoundedSubring B) := by
    simpa only [map_pow, map_natCast] using map_dvd φ hd'
  apply (affinoid_iff_precision hB g hg p (φ w) ht' he
    ((dvd_pow_self _ (Nat.succ_ne_zero d)).trans hd'')).mpr
  have hu : IsUnit (algebraMap (powerBoundedSubring B) B ((φ w) ^ d)) := by
    rw [Algebra.algebraMap_ofSubring, map_pow]
    exact ht'.isUnit.pow d
  have hr : IsLeftRegular (((φ w) ^ p) ^ d) := by
    intro a b hab
    apply Subtype.ext
    exact ((ht'.isUnit.pow p).pow d).mul_left_cancel (congrArg Subtype.val hab)
  have hvp' : IsPseudoUniformizer ((v ^ p : powerBoundedSubring K) : K) :=
    isPseudoUniformizer_iff.mpr ⟨hv.isUnit.pow _, hv.isTopologicallyNilpotent.pow hp.out.ne_zero⟩
  apply orbit_ascent p τ Gal(L / M) (φ w) hf' hd'' hr
    (fun _ ↦ (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero hu).mp)
    (scalar_separation hB p M C hC _ hvp' hvp _ (by rw [Subring.coe_pow, Subring.coe_pow,
      ht, map_pow]))
  intro y hy
  obtain ⟨a, rfl⟩ := hs' y hy
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hd'
  have hw'' : IsPseudoUniformizer ((w ^ (d + 1) : powerBoundedSubring A) : A) :=
    isPseudoUniformizer_iff.mpr ⟨hw'.isUnit.pow _, hw'.isTopologicallyNilpotent.pow
      (Nat.succ_ne_zero d)⟩
  obtain ⟨m, b, hb⟩ := (affinoid_iff_precision hA f hf p _ hw''
    (by rw [Subring.coe_pow, hw, map_pow, f.commutes]) hd').mp H a
  refine ⟨m, φ b, ?_⟩
  have hcomm : (τ ^ m) (φ a) = φ ((σ ^ m) a) := by
    clear hb
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ' σ]
      exact (congrArg τ ih).trans (hc' _).symm
  rw [← pow_mul, Nat.mul_comm, pow_mul, hcomm]
  simpa only [map_pow, map_sub] using map_dvd φ hb

end ScottishTwentyFive.Eventual
end
