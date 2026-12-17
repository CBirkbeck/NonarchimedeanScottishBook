module

public import LocalPerfectoid.Questions.Q39.FixedTest
public import TauCeti.RingTheory.Huber.Pair

/-! # Bounded cohomology of a complete strongly noetherian Tate pair

One power of any chosen pseudouniformizer suffices in the entire finite
range. The criterion uses the special fibres of blowups of the plus-ring.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace
  Topology Filter

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  {R : Subring B} {π : R} (hπ : IsPseudoUniformizer (π : B))

include hπ in
theorem power_dvd (ho : IsOpen (R : Set B)) (u : R) (hu : IsUnit (u : B)) :
    ∃ n : ℕ, u ∣ π ^ n := by
  have he : Tendsto (fun n : ℕ ↦ (π : B) ^ n * ↑hu.unit⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using (show Tendsto (fun n : ℕ ↦ (π : B) ^ n) atTop (𝓝 0) from
      hπ.isTopologicallyNilpotent).mul_const (↑hu.unit⁻¹ : B)
  obtain ⟨n, hn⟩ := (he.eventually_mem (ho.mem_nhds R.zero_mem)).exists
  refine ⟨n, ⟨_, hn⟩, Subtype.ext ?_⟩
  change (↑(π ^ n : R) : B) = (u : B) * ((π : B) ^ n * ↑hu.unit⁻¹)
  rw [Subring.coe_pow, mul_left_comm, hu.mul_val_inv, mul_one]

include hπ in
theorem common_power (ho : IsOpen (R : Set B)) {j : ℕ}
    (M : Fin j → Type*) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] :
    (∀ k, ∃ u : R, IsPseudoUniformizer (u : B) ∧ ∀ z : M k, u • z = 0) ↔
      ∃ N : ℕ, ∀ k, ∀ z : M k, π ^ N • z = 0 := by
  constructor
  · intro h
    choose u hu hm using h
    choose m hd using fun k ↦ power_dvd hπ ho (u k) (hu k).isUnit
    refine ⟨Finset.univ.sup m, fun k z ↦ ?_⟩
    have hle : m k ≤ Finset.univ.sup m := Finset.le_sup (f := m) (Finset.mem_univ k)
    obtain ⟨v, hv⟩ := (hd k).trans (pow_dvd_pow π hle)
    rw [hv, mul_comm, mul_smul, hm, smul_zero]
  rintro ⟨N, hN⟩ k
  refine ⟨π ^ (N + 1), ?_, fun z ↦ ?_⟩
  · rw [Subring.coe_pow]
    exact isPseudoUniformizer_iff.mpr
      ⟨hπ.isUnit.pow _, hπ.isTopologicallyNilpotent.pow (Nat.succ_ne_zero N)⟩
  rw [pow_succ', mul_smul, hN, smul_zero]

section Pair
open scoped Integral

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsTateRing A]
  [IsStronglyNoetherian A] (S : Pair A) (P : PairOfDefinition A)
  (hP : P.ringOfDefinition ≤ S.plus)

abbrev cohomology (q : ℕ) := Integral.H S.isRingOfIntegralElements.isPowerBounded_of_mem hP
  (Integral.sheaf P hP S.isRingOfIntegralElements.isPowerBounded_of_mem) q

theorem bounded_iff {ϖ : S.plus} (hϖ : IsPseudoUniformizer (ϖ : A)) (j : ℕ) :
    (∀ k : Fin (j + 1), ∃ u : S.plus, IsPseudoUniformizer (u : A) ∧
      ∀ z : cohomology S P hP (k.val + 1), u • z = 0) ↔ ∃ N : ℕ, Test ϖ N j := by
  have h := S.isRingOfIntegralElements
  rw [common_power hϖ h.isOpen (fun k : Fin (j + 1) ↦ cohomology S P hP (k.val + 1))]
  exact exists_congr fun N ↦
    range_iff_test h.isPowerBounded_of_mem hP (Integral.sheaf _ hP h.isPowerBounded_of_mem)
      hϖ h.isOpen (fun _ hx ↦ Subring.isIntegrallyClosedIn_iff.mp h.isIntegrallyClosedIn hx) N j

end Pair
end ScottishThirtyNine.Charts.Center.Fibre
end
