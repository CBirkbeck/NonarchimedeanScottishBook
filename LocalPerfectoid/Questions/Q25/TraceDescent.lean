module
public import LocalPerfectoid.Questions.Q25.TraceRoot
public import LocalPerfectoid.Questions.Q25.TraceField

/-! # Descent at a uniform precision through finite extensions -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual.Scalar

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct
open LocalPerfectoid.ScottishBook.InvariantRoots

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [Algebra K A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]
    (L : Type) [NontriviallyNormedField L] [NormedAlgebra K L] [FiniteDimensional K L]
    [IsGalois K L]

local notation "B" => L ⊗[K] A

attribute [local instance] action

include hA in
/-- A root at precision |v|^(2p) after a finite Galois extension gives a
root at precision |v|^p in the original affinoid. -/
theorem reflect (v : K) (hv : 0 < ‖v‖) (hv' : ‖v‖ < 1)
    (hpv : ‖(p : K)‖ ≤ ‖v‖ ^ (2 * p)) (x : A) (hx : supSeminorm K x ≤ 1)
    (y : B) (hy : supSeminorm K (embed L x - y ^ p) ≤ ‖v‖ ^ (2 * p)) :
    ∃ z : A, supSeminorm K z ≤ 1 ∧ supSeminorm K (x - z ^ p) ≤ ‖v‖ ^ p := by
  let hB : IsAffinoidAlgebra K B := hA.of_algHom_finite (embed L) (finite L)
  let := hB.residueNormedCommRing
  let := hB.residueNormedAlgebra
  let := hB.isUltrametricDist_residueNormedCommRing
  let := hB.completeSpace_residueNormedCommRing
  have := hB.isNoetherianRing
  have := (injective (K := K) (A := A) L).nontrivial
  have : @ContinuousConstSMul Gal(L / K) B _ (action (K := K) (A := A) L).toSMul :=
    ⟨fun s ↦ hB.continuous_algHom (Algebra.TensorProduct.map s.toAlgHom (AlgHom.id K A))⟩
  let := IsTateRing.of_normedAlgebra K B
  let C := (Algebra.ofId K B).powerBoundedMap isAffinoidAlgebra_self hB
  let s := C ⟨v, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hv'.le)⟩
  have he : (s : B) = algebraMap K B v := AlgHom.coe_powerBoundedMap _ _ _ _
  have hu : IsUnit (s : B) := he.symm ▸ (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hv)).map _
  have hs (g : Gal(L / K)) : g • s = s := by
    apply Subtype.ext
    change g • (s : B) = (s : B)
    rw [he, ← (embed L (A := A) (K := K)).commutes, fixed]
  have hr : IsLeftRegular s := fun _ _ h ↦
    Subtype.ext (hu.mul_left_cancel (congrArg Subtype.val h))
  have hdiv (u : powerBoundedSubring B) (h : supSeminorm K (u : B) ≤ ‖v‖ ^ (2 * p)) :
      (s ^ 2) ^ p ∣ u := by
    apply Affinoid.divides hB (v ^ (2 * p)) (by rw [norm_pow]; exact pow_pos hv _)
    · rw [Subring.coe_pow, Subring.coe_pow, he, map_pow, pow_mul]
    · rwa [norm_pow]
  have hd := hdiv p (by
    rw [Subring.coe_natCast, ← map_natCast (algebraMap K B), supSeminorm_algebraMap]
    exact hpv)
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra K
  have : CompleteSpace L := FiniteDimensional.completeSpace K L
  have hL : IsAffinoidAlgebra K L := isAffinoidAlgebra_self.of_finite
  obtain ⟨a, ha, ha'⟩ := integral_trace L p v hv'
  let j := (Algebra.TensorProduct.includeLeft : L →ₐ[K] B).powerBoundedMap hL hB
  let c := j ⟨a, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr ha)⟩
  have hc : (∑ g : Gal(L / K), g • c) = s := by
    apply Subtype.ext
    change (powerBoundedSubring B).subtype _ = (s : B)
    rw [map_sum, he]
    have ce (g : Gal(L / K)) :
        (powerBoundedSubring B).subtype (g • c) = g a ⊗ₜ[K] (1 : A) := by
      change g • (c : B) = _
      rw [AlgHom.coe_powerBoundedMap, Algebra.TensorProduct.includeLeft_apply, smul_pure]
    simp only [ce]
    rw [← sum_tmul, ← trace_eq_sum_automorphisms, ha']
    exact (Algebra.TensorProduct.includeLeft : L →ₐ[K] B).commutes _
  let X : powerBoundedSubring B := ⟨embed L x, mem_powerBoundedSubring.mpr
    (hB.isPowerBounded_iff_supSeminorm_le_one.mpr
      ((hA.supSeminorm_map_le hB (embed L) x).trans hx))⟩
  have hX (g : Gal(L / K)) : g • X = X := Subtype.ext (fixed L x g)
  have hy' : y ∈ powerBoundedSubring B := by
    have hm : embed L x - y ^ p ∈ powerBoundedSubring B := mem_powerBoundedSubring.mpr
      (hB.isPowerBounded_iff_supSeminorm_le_one.mpr (hy.trans (pow_le_one₀ hv.le hv'.le)))
    have hm' := (powerBoundedSubring B).sub_mem X.property hm
    change embed L x - (embed L x - y ^ p) ∈ powerBoundedSubring B at hm'
    rw [sub_sub_cancel] at hm'
    exact mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp hm').of_pow hp.out.ne_zero)
  let Y : powerBoundedSubring B := ⟨y, hy'⟩
  have hh : IsUnit (algebraMap (powerBoundedSubring B) B (s ^ 2)) := hu.pow 2
  obtain ⟨Z, hZ, hz⟩ := trace_root p Gal(L / K) s c hs hr hd hc
    (fun _ ↦ (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero hh).mp)
    X hX Y (hdiv _ hy)
  obtain ⟨z, hz'⟩ := invariants L (Z : B) (fun g ↦ congrArg Subtype.val (hZ g))
  have H (u : A) := hB.supSeminorm_map_of_isIntegral (embed L)
    (finite L).to_isIntegral (injective L) u
  refine ⟨z, ?_, ?_⟩
  · rw [← H, hz']
    exact hB.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp Z.property)
  · obtain ⟨U, hU⟩ := hz
    have hu' : embed L x - (Z : B) ^ p = (s : B) ^ p * (U : B) := congrArg Subtype.val hU
    rw [← H, map_sub, map_pow, hz', hu', he, ← map_pow, ← Algebra.smul_def,
      supSeminorm_smul, norm_pow]
    exact mul_le_of_le_one_right (pow_pos hv _).le
      (hB.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp U.property))

include hA in
/-- Uniform descent for any finite extension, with the spectral seminorm
taken over the original field. No norm on the extension is needed. -/
theorem reflect_finite (v : K) (hv : 0 < ‖v‖) (hv' : ‖v‖ < 1)
    (hpv : ‖(p : K)‖ ≤ ‖v‖ ^ (2 * p)) (x : A) (hx : supSeminorm K x ≤ 1)
    (M : Type) [Field M] [Algebra K M] [FiniteDimensional K M] (y : M ⊗[K] A)
    (hy : supSeminorm K (embed M x - y ^ p) ≤ ‖v‖ ^ (2 * p)) :
    ∃ z : A, supSeminorm K z ≤ 1 ∧ supSeminorm K (x - z ^ p) ≤ ‖v‖ ^ p := by
  apply via_closure K p M
  intro E _ _ _ _ _ _ _ _
  have hM := hA.of_algHom_finite (embed M) (finite M)
  have hE := hA.of_algHom_finite (embed E) (finite E)
  apply reflect hA p E v hv hv' hpv x hx (baseMap M E y)
  have h := (hM.supSeminorm_map_le hE (baseMap M E) (embed M x - y ^ p)).trans hy
  rw [map_sub, map_pow, embed, Algebra.TensorProduct.includeRight_apply,
    baseMap_tmul, map_one] at h
  exact h

end ScottishTwentyFive.Eventual.Scalar
end
