module

public import LocalPerfectoid.Questions.Q25.ClosureApprox

/-! # Invariance under passage to geometric scalars -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct Scalar

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A)
    (hf : f.Finite) (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "pb" => f.powerBoundedMap hA hA
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

theorem test_approx : Condition hA f p ↔ Approx f p (· < 1) := by
  rw [condition_iff, surjective_power_iff]
  constructor
  · intro H x hx
    let X : powerBoundedSubring A := ⟨x, mem_powerBoundedSubring.mpr
      (hA.isPowerBounded_iff_supSeminorm_le_one.mpr hx)⟩
    obtain ⟨m, u, hu⟩ := H (r X)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hh : (pb ^ m) X - y ^ p ∈ topologicallyNilpotentIdeal A := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, reduction_pow, hu, map_pow, sub_self]
    have hb := hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp hh
    change supSeminorm K (((pb ^ m) X : A) - (↑(y ^ p) : A)) < 1 at hb
    rw [pb_pow, Subring.coe_pow] at hb
    exact ⟨m, y, hb⟩
  · intro H u
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨m, y, hy⟩ := H x (hA.isPowerBounded_iff_supSeminorm_le_one.mp
      (mem_powerBoundedSubring.mp x.property))
    have hm : (f.toRingHom ^ m) x ∈ powerBoundedSubring A :=
      (pb_pow hA f m x) ▸ ((pb ^ m) x).property
    have hm' : (f.toRingHom ^ m) x - y ^ p ∈ powerBoundedSubring A :=
      mem_powerBoundedSubring.mpr (hA.isPowerBounded_iff_supSeminorm_le_one.mpr hy.le)
    have hu := (powerBoundedSubring A).sub_mem hm hm'
    rw [sub_sub_cancel] at hu
    let Y : powerBoundedSubring A := ⟨y, mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp hu).of_pow hp.out.ne_zero)⟩
    refine ⟨m, r Y, ?_⟩
    rw [← reduction_pow, ← map_pow, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one]
    change supSeminorm K (((pb ^ m) x : A) - (↑(Y ^ p) : A)) < 1
    rw [pb_pow, Subring.coe_pow]
    exact hy

theorem finite_test (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (H : Condition hA f p) :
    Approx ((Scalar.extend L f).restrictScalars K) p (· < 1) := by
  let hD := hA.of_algHom_finite (embed L) (Scalar.finite L)
  let := hD.residueNormedCommRing
  let := hD.residueNormedAlgebra
  let := hD.isUltrametricDist_residueNormedCommRing
  let := hD.completeSpace_residueNormedCommRing
  have := (Scalar.injective (K := K) (A := A) L).nontrivial
  exact (test_approx hD _ p).mp (condition_ascent hA hD hD f
    ((Scalar.extend L f).restrictScalars K) (embed L) p
    (Scalar.finite L).to_isIntegral (Scalar.commutes L f) H)

include hA hf in
theorem finite_approx (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (v : K) (hv : 0 < ‖v‖) (hv' : ‖v‖ < 1) (hpv : ‖(p : K)‖ ≤ ‖v‖ ^ p)
    (H : AffinoidLimit f.toRingHom p) :
    Approx ((Scalar.extend L f).restrictScalars K) p (· ≤ ‖v‖ ^ p) := by
  let hD := hA.of_algHom_finite (embed L) (Scalar.finite L)
  let := hD.residueNormedCommRing
  let := hD.residueNormedAlgebra
  let := hD.isUltrametricDist_residueNormedCommRing
  let := hD.completeSpace_residueNormedCommRing
  have := (Scalar.injective (K := K) (A := A) L).nontrivial
  exact (spectral_iff hD ((Scalar.extend L f).restrictScalars K) (extend_finite L f hf)
    p v hv hv' hpv).mp ((arbitrary_extension_iff hA f hf p L).mp H)

variable {C B : Type} [NontriviallyNormedField C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [NormedCommRing B] [NormedAlgebra C B]
    [IsUltrametricDist B] [CompleteSpace B] [Algebra K B] [IsScalarTower K C B]
    (hB : IsAffinoidAlgebra C B) (g : B →ₐ[C] B) (q : A →ₐ[K] B)
    (hd : Dense (finitePart (C := C) q : Set B))
    (hc : ∀ x : A →ₐ[K] C, (∀ a, ‖x a‖ ≤ supSeminorm K a) →
      ∃ y : B →ₐ[C] C, ∀ a, y (q a) = x a)
    (he : ∀ a, q (f a) = g (q a))
    (hq : Continuous q)

include hA hB hd hc he hq in
/-- The bounded test on the original reduction holds precisely when
every individual integral element has eventual error strictly below one
over geometric scalars. No uniform bound on those errors is imposed. -/
theorem geometric_test : Condition hA f p ↔ Approx g p (· < 1) := by
  have h := contract hA hB q hq
  constructor
  · intro H
    exact transport hA hB f g q hd hc he h p _ (fun _ _ h h' ↦ lt_of_le_of_lt h h')
      ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩ (fun L _ ↦ finite_test hA f p L H)
  · intro H
    apply (test_approx hA f p).mpr
    intro x hx
    obtain ⟨m, y, hy⟩ := H (q x) ((h x).trans hx)
    rw [← eq_iter f g q he] at hy
    have hh := max_lt (IsPerfectoidField.norm_natCast_lt_one p K) hy
    obtain ⟨v, hv, hv', hpv⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
      (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p) hh (2 * p)
    have hxm : supSeminorm K ((f.toRingHom ^ m) x) ≤ 1 := by
      clear hy hh hpv
      rw [RingHom.coe_pow]
      induction m with
      | zero => exact hx
      | succ n ih => rw [iterate_succ_apply']; exact (hA.supSeminorm_map_le hA f _).trans ih
    obtain ⟨z, _, hz⟩ := reflect hA p hB q hd hc v hv hv' ((le_max_left _ _).trans hpv.le)
      _ hxm y ((le_max_right _ _).trans hpv.le)
    exact ⟨m, z, hz.trans_lt (pow_lt_one₀ hv.le hv' hp.out.ne_zero)⟩

include hA hf hB hd hc he hq in
/-- The geometric criterion for the perfectoid limit uses the same test
as above with a uniform error bound strictly below one. -/
theorem geometric_iff : AffinoidLimit f.toRingHom p ↔
    ∃ δ : ℝ, δ < 1 ∧ Approx g p (· ≤ δ) := by
  have h := contract hA hB q hq
  constructor
  · intro H
    obtain ⟨v, hv, hv', hpv⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
      (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p)
      (IsPerfectoidField.norm_natCast_lt_one p K) p
    refine ⟨‖v‖ ^ p, pow_lt_one₀ hv.le hv' hp.out.ne_zero, ?_⟩
    exact transport hA hB f g q hd hc he h p _ (fun _ _ h h' ↦ le_trans h h')
      ⟨_, pow_pos hv _, pow_le_one₀ hv.le hv'.le, le_rfl⟩
      (fun L _ ↦ finite_approx hA f hf p L v hv hv' hpv.le H)
  · rintro ⟨δ, hδ, H⟩
    have hh := max_lt (IsPerfectoidField.norm_natCast_lt_one p K) hδ
    obtain ⟨v, hv, hv', hpv⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
      (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p) hh (2 * p)
    apply descent hA f hf p hB q hd hc v hv hv' ((le_max_left _ _).trans hpv.le)
    intro x hx
    obtain ⟨m, y, hy⟩ := H (q x) ((h x).trans hx)
    exact ⟨m, y, by rw [eq_iter f g q he]; exact hy.trans ((le_max_right _ _).trans hpv.le)⟩

variable [Nontrivial B] [IsPerfectoidField p C]

include hA hf in
theorem uniform_iff : AffinoidLimit f.toRingHom p ↔
    ∃ δ : ℝ, δ < 1 ∧ Approx f p (· ≤ δ) := by
  constructor
  · intro H
    obtain ⟨v, hv, hv', hpv⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
      (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p)
      (IsPerfectoidField.norm_natCast_lt_one p K) p
    exact ⟨‖v‖ ^ p, pow_lt_one₀ hv.le hv' hp.out.ne_zero,
      (spectral_iff hA f hf p v hv hv' hpv.le).mp H⟩
  · rintro ⟨δ, hδ, H⟩
    have hh := max_lt (IsPerfectoidField.norm_natCast_lt_one p K) hδ
    obtain ⟨v, hv, hv', hpv⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
      (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p) hh p
    apply (spectral_iff hA f hf p v hv hv' ((le_max_left _ _).trans hpv.le)).mpr
    intro x hx
    obtain ⟨m, y, hy⟩ := H x hx
    exact ⟨m, y, hy.trans ((le_max_right _ _).trans hpv.le)⟩

include hA hf hB hd hc he hq in
/-- Geometric invariance with no presentation condition on either affinoid. -/
theorem limit_iff (hg : g.Finite) :
    AffinoidLimit f.toRingHom p ↔ AffinoidLimit g.toRingHom p :=
  (geometric_iff hA f hf p hB g q hd hc he hq).trans (uniform_iff hB g hg p).symm

include hA hB hd hc he hq in
theorem condition_iff :
    Condition hA f p ↔ Condition hB g p :=
  (geometric_test hA f p hB g q hd hc he hq).trans (test_approx hB g p).symm

include hA hf hB hd hc he hq in
/-- A distinguished presentation is only needed over the geometric field.
No finiteness condition on the lifted map is needed here. -/
theorem via_geometric {I : Type} [Fintype I] (π : ↥(Disc.Tate I C) →ₐ[C] B)
    (hπ : Surjective (π.powerBoundedMap (isAffinoidAlgebra_tate (K := C) (σ := I)) hB)) :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  refine ⟨necessary hA f p hf, fun H ↦ ?_⟩
  obtain ⟨w, hw, _, _, n, hn⟩ := simultaneous hB g p π hπ
    ((condition_iff hA f p hB g q hd hc he hq).mp H)
  apply (geometric_iff hA f hf p hB g q hd hc he hq).mpr
  refine ⟨supSeminorm C ((w : B) ^ p),
    hB.isTopologicallyNilpotent_iff_supSeminorm_lt_one.mp
      (hw.isTopologicallyNilpotent.pow hp.out.ne_zero), ?_⟩
  intro x hx
  let X : powerBoundedSubring B := ⟨x, mem_powerBoundedSubring.mpr
    (hB.isPowerBounded_iff_supSeminorm_le_one.mpr hx)⟩
  obtain ⟨y, u, hu⟩ := hn X
  refine ⟨n, y, ?_⟩
  have heq := congrArg Subtype.val hu
  change ((g.powerBoundedMap hB hB ^ n) X : B) - (↑(y ^ p) : B) = (↑(w ^ p) : B) * u at heq
  rw [pb_pow, Subring.coe_pow, Subring.coe_pow] at heq
  change supSeminorm C ((g.toRingHom ^ n) (X : B) - (y : B) ^ p) ≤ _
  rw [heq]
  exact (hB.supSeminorm_mul_le _ _).trans (mul_le_of_le_one_right (supSeminorm_nonneg _)
    (hB.isPowerBounded_iff_supSeminorm_le_one.mp (mem_powerBoundedSubring.mp u.property)))

end ScottishTwentyFive.Eventual.Geometric
end
