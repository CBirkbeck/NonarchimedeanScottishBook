module
public import LocalPerfectoid.Questions.Q25.Degree
public import TauCeti.RingTheory.Affinoid.Reduction
public import TauCeti.RingTheory.Affinoid.FunctionAlgebra

/-! # The generic-field test for distinguished affinoid algebras -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Affinoid
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Topology
open scoped NormedField Valued

variable {K A I : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K] [Fintype I]

local notation "R" => powerBoundedSubring A
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

include hA in
theorem divides (a : K) (ha : 0 < ‖a‖) (c : R) (he : (c : A) = algebraMap K A a)
    (x : R) (hx : supSeminorm K (x : A) ≤ ‖a‖) : c ∣ x := by
  have h : a⁻¹ • (x : A) ∈ powerBoundedSubring A := by
    rw [mem_powerBoundedSubring, hA.isPowerBounded_iff_supSeminorm_le_one, supSeminorm_smul,
      norm_inv, inv_mul_le_iff₀ ha, mul_one]
    exact hx
  refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
  change (x : A) = (c : A) * (a⁻¹ • (x : A))
  rw [he, ← Algebra.smul_def, smul_inv_smul₀ (norm_pos_iff.mp ha)]

include hA in
theorem scalar (e : I → R) (he : ∀ i, r (e i) = 0) :
    ∃ a : 𝒪[K], 0 < ‖(a : K)‖ ∧ ‖(a : K)‖ < 1 ∧ ‖(p : K)‖ ≤ ‖(a : K)‖ ^ p ∧
      ∀ i, supSeminorm K (e i : A) ≤ ‖(a : K)‖ ^ p := by
  let g : Option I → ℝ := fun o ↦ o.elim ‖(p : K)‖ fun i ↦ supSeminorm K (e i : A)
  let m := Finset.univ.sup' Finset.univ_nonempty g
  have hm : m < 1 := by
    refine (Finset.sup'_lt_iff _).mpr ?_
    rintro (_ | i) _
    · exact IsPerfectoidField.norm_natCast_lt_one p K
    · exact hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
        (Ideal.Quotient.eq_zero_iff_mem.mp (he i))
  obtain ⟨a, ha, hb, hc⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p) hm p
  have hu (o : Option I) : g o ≤ ‖a‖ ^ p :=
    (Finset.le_sup' g (Finset.mem_univ o)).trans hc.le
  exact ⟨⟨a, Valued.integer.mem_iff_norm_le_one.mpr hb.le⟩, ha, hb, hu none, fun i ↦ hu (some i)⟩

variable (q : ↥(Disc.Tate I K) →ₐ[K] A)
local notation "φ" => q.powerBoundedMap (isAffinoidAlgebra_tate (K := K) (σ := I)) hA

/-- A distinguished quotient lifts all power-bounded elements integrally. -/
theorem generate (hq : Surjective φ) (a : 𝒪[K]) (ha : 0 < ‖(a : K)‖) :
    Subring.closure (Set.range ((φ).comp (Disc.constant (I := I) (K := K))) ∪
      Set.range (fun i : I ↦ φ (Disc.coord (K := K) i)) ∪
      {x : R | φ (Disc.constant (I := I) a) ∣ x}) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := hq x
  suffices ⊤ ≤ (Subring.closure (Set.range ((φ).comp (Disc.constant (I := I) (K := K))) ∪
      Set.range (fun i : I ↦ φ (Disc.coord (K := K) i)) ∪
      {x : R | φ (Disc.constant (I := I) a) ∣ x})).comap φ from this (Subring.mem_top y)
  rw [← Disc.generate (I := I) a ha, Subring.closure_le]
  rintro z ((⟨c, rfl⟩ | ⟨i, rfl⟩) | hz)
  · exact Subring.subset_closure (Or.inl (Or.inl ⟨c, rfl⟩))
  · exact Subring.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact Subring.subset_closure (Or.inr (map_dvd φ (show Disc.constant a ∣ z from hz)))

variable [Nontrivial A] [IsTateRing A]

theorem data (hq : Surjective φ) : ReductionData p (f.powerBoundedMap hA hA) r
    (f.reductionMap hA hA).toRingHom (fun i : I ↦ φ (Disc.coord (K := K) i)) := by
  refine ⟨Ideal.Quotient.mk_surjective, fun x ↦ (f.reductionMap_mk hA hA x).symm, ?_⟩
  intro e he
  obtain ⟨a, ha, hb, hc, he'⟩ := scalar hA p e he
  let C := (φ).comp (Disc.constant (I := I) (K := K))
  have val (c : 𝒪[K]) : (C c : A) = algebraMap K A c.val := by
    simp only [C, RingHom.comp_apply, AlgHom.coe_powerBoundedMap, Disc.constant_coe,
      AlgHom.commutes]
  have fix (c : 𝒪[K]) : f.powerBoundedMap hA hA (C c) = C c :=
    Subtype.ext (by rw [AlgHom.coe_powerBoundedMap, val, AlgHom.commutes])
  have hu : IsPseudoUniformizer (C a : A) := by
    rw [val]
    exact (isPseudoUniformizer_iff_norm_lt_one.mpr ⟨norm_pos_iff.mp ha, hb⟩).map
      (continuous_algebraMap K A)
  have hz : r (C a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_topologicallyNilpotentIdeal.mpr
      hu.isTopologicallyNilpotent)
  have hpos : 0 < ‖((a ^ p : 𝒪[K]) : K)‖ := by
    rw [Subring.coe_pow, norm_pow]; exact pow_pos ha _
  have hdiv : (C a) ^ p ∣ (p : R) := by
    rw [← map_pow]
    apply divides hA _ hpos _ (val _)
    rw [Subring.coe_pow, norm_pow, Subring.coe_natCast, ← map_natCast (algebraMap K A),
      supSeminorm_algebraMap]
    exact hc
  refine ⟨C a, hu, fix a, hdiv, hz, ?_, Set.range C, ?_, ?_⟩
  · intro i
    rw [← map_pow]
    apply divides hA _ hpos _ (val _)
    rw [Subring.coe_pow, norm_pow]
    exact he' i
  · rw [← map_pow]
    exact generate hA q hq _ hpos
  · rintro _ ⟨c, rfl⟩
    obtain ⟨y, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p)
      (powerBoundedSubringEquivInteger.symm c)
    refine ⟨fix c, C (powerBoundedSubringEquivInteger y), hdiv.trans ?_⟩
    have h := map_dvd C (map_dvd powerBoundedSubringEquivInteger hy)
    simpa only [map_natCast, map_sub, map_pow, RingEquiv.apply_symm_apply] using h

end ScottishTwentyFive.Affinoid
end
