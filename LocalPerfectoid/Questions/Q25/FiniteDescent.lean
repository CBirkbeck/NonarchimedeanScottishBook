module

public import LocalPerfectoid.Questions.Q25.Orbit

/-! # Descent through finite invariant presentations of affinoids -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open LocalPerfectoid.ScottishBook.InvariantRoots

variable {K A B : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra K B)
    (f : A →ₐ[K] A) (g : B →ₐ[K] B) (q : A →ₐ[K] B)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

include hA in
/-- Choose a scalar sufficiently close to the unit sphere to cover the
entire wild part of the group order. -/
theorem high_precision (n : ℕ) :
    ∃ w : powerBoundedSubring A, IsPseudoUniformizer (w : A) ∧ f (w : A) = w ∧
      w ^ n ∣ (p : powerBoundedSubring A) := by
  obtain ⟨a, ha, hb, hc⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p)
      (IsPerfectoidField.norm_natCast_lt_one p K) n
  have hs := (isPseudoUniformizer_iff_norm_lt_one.mpr ⟨norm_pos_iff.mp ha, hb⟩).map
    (continuous_algebraMap K A)
  let w : powerBoundedSubring A := ⟨algebraMap K A a,
    mem_powerBoundedSubring.mpr (hA.isPowerBounded_iff_supSeminorm_le_one.mpr
      (by rw [supSeminorm_algebraMap]; exact hb.le))⟩
  refine ⟨w, hs, f.commutes a, ?_⟩
  have hpos : 0 < ‖a ^ n‖ := by rw [norm_pow]; exact pow_pos ha _
  apply Affinoid.divides hA _ hpos _ (by rw [Subring.coe_pow, map_pow])
  rw [Subring.coe_natCast, ← map_natCast (algebraMap K A), supSeminorm_algebraMap, norm_pow]
  exact hc.le

variable (G : Type) [Group G] [Fintype G] [MulSemiringAction G B] [ContinuousConstSMul G B]

local notation "N" => p ^ (multiplicity p (Fintype.card G) + 1)
local notation "σ" => f.powerBoundedMap hA hA
local notation "τ" => g.powerBoundedMap hB hB
local notation "φ" => q.powerBoundedMap hA hB

include hA hB in
/-- Descent for an integral embedding identifying the source with a fixed
ring. No invertibility condition on the group order is imposed. -/
theorem descent (hf : f.Finite) (hg : g.Finite)
    (hq : q.toRingHom.IsIntegral) (hi : Injective q)
    (hc : ∀ a, q (f a) = g (q a)) (hfix : ∀ a (s : G), s • q a = q a)
    (hs : ∀ y : B, (∀ s : G, s • y = y) → ∃ a, q a = y)
    (H : AffinoidLimit g.toRingHom p) : AffinoidLimit f.toRingHom p := by
  let := IsTateRing.of_normedAlgebra K B
  have hφ : Injective φ := by
    intro a b h
    apply Subtype.ext
    apply hi
    simpa only [AlgHom.coe_powerBoundedMap] using congrArg Subtype.val h
  have hfix' (a : powerBoundedSubring A) (s : G) : s • φ a = φ a := by
    apply Subtype.ext
    change s • (φ a : B) = (φ a : B)
    rw [AlgHom.coe_powerBoundedMap, hfix]
  have hs' (y : powerBoundedSubring B) (hy : ∀ s : G, s • y = y) : ∃ a, φ a = y := by
    obtain ⟨a, ha⟩ := hs y fun s ↦ congrArg Subtype.val (hy s)
    have hm : a ∈ powerBoundedSubring A := by
      rw [mem_powerBoundedSubring, hA.isPowerBounded_iff_supSeminorm_le_one,
        ← hB.supSeminorm_map_of_isIntegral q hq hi, ha]
      exact hB.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp y.property)
    exact ⟨⟨a, hm⟩, Subtype.ext ((q.coe_powerBoundedMap hA hB _).trans ha)⟩
  have hc' (a : powerBoundedSubring A) : φ (σ a) = τ (φ a) := by
    apply Subtype.ext
    simp only [AlgHom.coe_powerBoundedMap, hc]
  obtain ⟨w, hw, he, hd⟩ := high_precision hA f p (p * N)
  rw [pow_mul] at hd
  have hn : N ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hdiv := (dvd_pow_self _ hn).trans hd
  apply (affinoid_iff_precision hA f hf p w hw he hdiv).mpr
  have hw' : σ w = w := Subtype.ext ((f.coe_powerBoundedMap hA hA w).trans he)
  have ht : IsPseudoUniformizer (φ w : B) := by
    rw [AlgHom.coe_powerBoundedMap]
    have := hA.isNoetherianRing
    exact hw.map (hB.continuous_algHom q)
  have hdp : φ (w ^ p) ^ N ∣ (p : powerBoundedSubring B) := by
    simpa only [map_pow, map_natCast] using map_dvd φ hd
  have hu : IsUnit (algebraMap (powerBoundedSubring B) B (φ (w ^ p))) := by
    rw [Algebra.algebraMap_ofSubring, map_pow, map_pow]
    exact ht.isUnit.pow p
  have hr : IsLeftRegular (φ (w ^ p)) := by
    intro a b hab
    exact Subtype.ext (hu.mul_left_cancel (congrArg Subtype.val hab))
  apply orbit_descent p G σ τ φ hφ hfix' hs' hc' (w ^ p)
    (by rw [map_pow, hw']) hdp hr
    (fun _ ↦ (IsIntegrallyClosedIn.pow_dvd_pow_iff hn hu).mp)
  rw [map_pow, ← pow_mul, Nat.mul_comm, pow_mul] at hdp ⊢
  apply (affinoid_iff_precision hB g hg p ((φ w) ^ N) _ _ hdp).mp H
  · rw [Subring.coe_pow]
    exact isPseudoUniformizer_iff.mpr ⟨ht.isUnit.pow _, ht.isTopologicallyNilpotent.pow hn⟩
  · rw [Subring.coe_pow, map_pow, AlgHom.coe_powerBoundedMap, ← hc, he]

end ScottishTwentyFive.Eventual
end
