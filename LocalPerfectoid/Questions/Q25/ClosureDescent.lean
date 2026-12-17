module

public import LocalPerfectoid.Questions.Q25.ClosureDensity

/-! # Descent of dynamical towers from geometric scalars -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct Scalar

theorem alg_pow {K D E : Type} [Field K] [CommRing D] [CommRing E]
    [Algebra K D] [Algebra K E] (q : D →ₐ[K] E) (x : D) (n : ℕ) :
    q (x ^ n) = (q x) ^ n := map_pow q x n

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A)
    (f : A →ₐ[K] A) (hf : f.Finite) (p : ℕ) [hp : Fact p.Prime]

include hA hf in
/-- A version of the fixed-precision criterion phrased using only
the spectral seminorm. -/
theorem spectral_iff (v : K) (hv : 0 < ‖v‖) (hv' : ‖v‖ < 1)
    (hpv : ‖(p : K)‖ ≤ ‖v‖ ^ p) :
    AffinoidLimit f.toRingHom p ↔
      ∀ x : A, supSeminorm K x ≤ 1 → ∃ m : ℕ, ∃ y : A,
        supSeminorm K ((f.toRingHom ^ m) x - y ^ p) ≤ ‖v‖ ^ p := by
  let w : powerBoundedSubring A := ⟨algebraMap K A v,
    mem_powerBoundedSubring.mpr (hA.isPowerBounded_iff_supSeminorm_le_one.mpr
      (by rw [supSeminorm_algebraMap]; exact hv'.le))⟩
  have hw : IsPseudoUniformizer (w : A) :=
    (isPseudoUniformizer_iff_norm_lt_one.mpr ⟨norm_pos_iff.mp hv, hv'⟩).map
      (continuous_algebraMap K A)
  have hpos : 0 < ‖v ^ p‖ := by rw [norm_pow]; exact pow_pos hv _
  have he : (↑(w ^ p) : A) = algebraMap K A (v ^ p) := by rw [Subring.coe_pow, map_pow]
  have hd : w ^ p ∣ (p : powerBoundedSubring A) := by
    apply Affinoid.divides hA _ hpos _ he
    rw [Subring.coe_natCast, ← map_natCast (algebraMap K A), supSeminorm_algebraMap, norm_pow]
    exact hpv
  rw [affinoid_iff_precision hA f hf p w hw (f.commutes v) hd]
  constructor
  · intro H x hx
    let X : powerBoundedSubring A := ⟨x, mem_powerBoundedSubring.mpr
      (hA.isPowerBounded_iff_supSeminorm_le_one.mpr hx)⟩
    obtain ⟨m, y, u, hu⟩ := H X
    refine ⟨m, y, ?_⟩
    have hu' := congrArg Subtype.val hu
    change ((f.powerBoundedMap hA hA ^ m) X : A) - (↑(y ^ p) : A) = (↑(w ^ p) : A) * u at hu'
    rw [pb_pow, he, Subring.coe_pow] at hu'
    change supSeminorm K ((f.toRingHom ^ m) (X : A) - (y : A) ^ p) ≤ _
    rw [hu', ← Algebra.smul_def, supSeminorm_smul, norm_pow]
    exact mul_le_of_le_one_right (pow_pos hv _).le
      (hA.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp u.property))
  · intro H x
    obtain ⟨m, y, hy⟩ := H x (hA.isPowerBounded_iff_supSeminorm_le_one.mp
      (mem_powerBoundedSubring.mp x.property))
    have hm : (f.toRingHom ^ m) x ∈ powerBoundedSubring A :=
      (pb_pow hA f m x) ▸ ((f.powerBoundedMap hA hA ^ m) x).property
    have hm' : (f.toRingHom ^ m) x - y ^ p ∈ powerBoundedSubring A :=
      mem_powerBoundedSubring.mpr (hA.isPowerBounded_iff_supSeminorm_le_one.mpr
        (hy.trans (pow_le_one₀ hv.le hv'.le)))
    have hu := (powerBoundedSubring A).sub_mem hm hm'
    rw [sub_sub_cancel] at hu
    let Y : powerBoundedSubring A := ⟨y, mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp hu).of_pow hp.out.ne_zero)⟩
    refine ⟨m, Y, Affinoid.divides hA _ hpos _ he _ ?_⟩
    change supSeminorm K (((f.powerBoundedMap hA hA ^ m) x : A) - (↑(Y ^ p) : A)) ≤ _
    rw [pb_pow, Subring.coe_pow, norm_pow]
    exact hy

variable {C B : Type} [NontriviallyNormedField C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [NormedCommRing B] [NormedAlgebra C B]
    [IsUltrametricDist B] [CompleteSpace B] [Algebra K B] [IsScalarTower K C B]
    (hB : IsAffinoidAlgebra C B) (q : A →ₐ[K] B)
    (hd : Dense (finitePart (C := C) q : Set B))
    (hc : ∀ x : A →ₐ[K] C, (∀ a, ‖x a‖ ≤ supSeminorm K a) →
      ∃ y : B →ₐ[C] C, ∀ a, y (q a) = x a)
    [IsPerfectoidField p K]

omit [IsUltrametricDist A] [CompleteSpace A] in
include hA hB hd hc in
/-- A single root upstairs yields one downstairs, losing at most a
factor of two in the valuation, independently of the degree of any
finite extensions used to approximate the root. -/
theorem reflect (v : K) (hv : 0 < ‖v‖) (hv' : ‖v‖ < 1)
    (hpv : ‖(p : K)‖ ≤ ‖v‖ ^ (2 * p)) (x : A) (hx : supSeminorm K x ≤ 1)
    (z : B) (hz : supSeminorm C (q x - z ^ p) ≤ ‖v‖ ^ (2 * p)) :
    ∃ y : A, supSeminorm K y ≤ 1 ∧ supSeminorm K (x - y ^ p) ≤ ‖v‖ ^ p := by
  obtain ⟨u, hu, hu'⟩ := hd.exists_mem_open (U := {b | ‖z ^ p - b ^ p‖ < ‖v‖ ^ (2 * p)})
    (isOpen_lt (by fun_prop) continuous_const) ⟨z, by simp [pow_pos hv]⟩
  obtain ⟨L, hL, Y, rfl⟩ := (mem_finitePart (C := C) q u).mp hu
  apply reflect_finite hA p v hv hv' hpv x hx L Y
  apply (stage_le hA hB q L hc _).trans
  rw [map_sub, alg_pow (stage q L) Y p, stage_embed, ← sub_add_sub_cancel (q x) (z ^ p)]
  exact (hB.supSeminorm_add_le _ _).trans (max_le hz
    ((hB.supSeminorm_le_norm _).trans (le_of_lt hu')))

include hA hB hd hc hf in
/-- It suffices to approximate the images of original integral elements
after extending the scalars, with no uniform bound on the field degree. -/
theorem descent (v : K) (hv : 0 < ‖v‖) (hv' : ‖v‖ < 1)
    (hpv : ‖(p : K)‖ ≤ ‖v‖ ^ (2 * p))
    (H : ∀ x : A, supSeminorm K x ≤ 1 → ∃ m : ℕ, ∃ z : B,
      supSeminorm C (q ((f.toRingHom ^ m) x) - z ^ p) ≤ ‖v‖ ^ (2 * p)) :
    AffinoidLimit f.toRingHom p := by
  have hvp := hpv.trans (pow_le_pow_of_le_one hv.le hv'.le
    (show p ≤ 2 * p by omega))
  apply (spectral_iff hA f hf p v hv hv' hvp).mpr
  intro x hx
  obtain ⟨m, z, hz⟩ := H x hx
  have hxm : supSeminorm K ((f.toRingHom ^ m) x) ≤ 1 := by
    clear hz
    rw [RingHom.coe_pow]
    induction m with
    | zero => exact hx
    | succ n ih => rw [iterate_succ_apply']; exact (hA.supSeminorm_map_le hA f _).trans ih
  obtain ⟨y, _, hy⟩ := reflect hA p hB q hd hc v hv hv' hpv _ hxm z hz
  exact ⟨m, y, hy⟩

end ScottishTwentyFive.Eventual.Geometric
end
