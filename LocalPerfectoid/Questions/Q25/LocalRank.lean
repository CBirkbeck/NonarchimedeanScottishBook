module
public import LocalPerfectoid.Questions.Q25.RankGeneral
public import LocalPerfectoid.Questions.Q25.TwentyFivePoint
public import LocalPerfectoid.Questions.Q25.EventualPaths
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Specialization

/-! # A uniform relation on all fractions over generic reduction points -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A)

local notation "D" => CanonicalReduction A
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

section

open TauCeti.MvPowerSeries

variable {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [IsDomain B] (hB : IsAffinoidAlgebra K B)
    (b : A →ₐ[K] B) {n : ℕ} (g : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)
    (hi : Injective (b.comp g)) (hf : (b.comp g).Finite)

local notation "T" => Disc.Tate (Fin n) K
local notation "R" => Ideal.Quotient.mk (topologicallyNilpotentIdeal (Disc.Tate (Fin n) K))
local notation "ρ" => b.reductionMap hA hB

include hi hf in
theorem survives (q : minimalPrimes D) (hq : RingHom.ker (ρ).toRingHom ≤ q.val)
    (x : powerBoundedSubring (Disc.Tate (Fin n) K)) (hx : ‖(x : T)‖ = 1) :
    r (g.powerBoundedMap isAffinoidAlgebra_tate hA x) ∉ q.val := by
  have hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  have hn : R x ≠ 0 := fun h ↦ hx.ge.not_gt
    (by simpa only [supSeminorm_eq_norm] using
      hT.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
          (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hr := (isRegular_iff_mem_nonZeroDivisors.mpr
    (EqualChar.regular_image hB (b.comp g) hi hf hn)).left
  have := hA.isNagata_canonicalReduction
  obtain ⟨s, hs, hu⟩ := Ideal.exists_notMem_forall_mul_eq_zero_of_mem_minimalPrimes
    (minimalPrimes.finite_of_isNoetherianRing D) q.property
  intro h
  apply hs
  apply hq
  change ρ s = 0
  apply hr
  dsimp only
  rw [mul_zero, AlgHom.reductionMap_comp b g hT hA hB, AlgHom.comp_apply, AlgHom.reductionMap_mk g]
  have hh := congrArg (ρ) (hu _ h)
  rw [map_mul, map_zero, mul_comm] at hh
  exact hh

include hi hf in
theorem finite_relation : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∀ (q : minimalPrimes D), RingHom.ker (ρ).toRingHom ≤ q.val →
    ∀ t : Fin (m + 1) → A, ∃ c : Fin (m + 1) → powerBoundedSubring A,
      b (∑ j, (c j : A) * t j) = 0 ∧ ∃ j, r (c j) ∉ q.val := by
  let := (b.comp g).toRingHom.toAlgebra
  have : Module.Finite T B := hf
  refine ⟨Module.finrank T B, fun m hm q hq t ↦ ?_⟩
  have hn : ¬ LinearIndependent T (fun i ↦ b (t i)) := by
    intro h
    have hcard := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨a, ha, i, hi'⟩ := hn
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ ‖a j‖) ⟨i, Finset.mem_univ _⟩
  obtain ⟨d, hd⟩ := Disc.normalize_denominator (a j)
    (norm_pos_iff.mp ((norm_pos_iff.mpr hi').trans_le (hj i (Finset.mem_univ _))))
  have hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  let v (k) : powerBoundedSubring T := ⟨d * a k, mem_powerBoundedSubring.mpr
    (hT.isPowerBounded_iff_supSeminorm_le_one.mpr (by
      rw [supSeminorm_eq_norm, norm_mul]
      rw [norm_mul] at hd
      exact (mul_le_mul_of_nonneg_left (hj k (Finset.mem_univ _)) (norm_nonneg d)).trans_eq hd))⟩
  refine ⟨fun k ↦ g.powerBoundedMap hT hA (v k), ?_, j, survives hA hB b g hi hf q hq (v j) hd⟩
  change ∑ k, b (g (a k)) * b (t k) = 0 at ha
  simp only [map_sum, map_mul, AlgHom.coe_powerBoundedMap, v, mul_assoc, ← Finset.mul_sum, ha,
    mul_zero]
end

theorem ker_le (P : Ideal A) [IsClosed (P : Set A)]
    (x : spa (powerBoundedSubring A)) (hP : P ≤ x.val.supp) :
    RingHom.ker (((Ideal.Quotient.mkₐ K P).reductionMap hA (hA.quotient P)).toRingHom) ≤
      (canonicalSpecialization x).asIdeal := by
  intro y hy
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  change (Ideal.Quotient.mkₐ K P).reductionMap hA (hA.quotient P) (r a) = 0 at hy
  rw [AlgHom.reductionMap_mk, Ideal.Quotient.eq_zero_iff_mem,
    mem_topologicallyNilpotentIdeal, AlgHom.coe_powerBoundedMap] at hy
  rw [mk_mem_canonicalSpecialization_asIdeal_iff, ← valuation_map_lt_one_iff
    (comap_quotientLift P hP)]
  exact ((isContinuous_def _).mp
    (((mem_spa_iff _ _).mp x.property).1.quotientLift P hP)).lt_one_of_isTopologicallyNilpotent hy

include hA in
theorem component_relation (P : minimalPrimes A) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ (x : spa (powerBoundedSubring A)), P.val ≤ x.val.supp →
      ∀ q : minimalPrimes D, (canonicalSpecialization x).asIdeal = q.val →
      ∀ t : Fin (m + 1) → A, ∃ c : Fin (m + 1) → powerBoundedSubring A,
        (∑ j, (c j : A) * t j) ∈ x.val.supp ∧ ∃ j, r (c j) ∉ q.val := by
  have : IsClosed (P.val : Set A) := hA.isClosed_ideal _
  have : P.val.IsPrime := P.property.1.1
  obtain ⟨d, u, hu⟩ := (isAffinoidAlgebra_iff _ _).mp hA
  let b := Ideal.Quotient.mkₐ K P.val
  obtain ⟨n, g, _, hi, hf⟩ := (b.comp u).exists_norm_eq_finite_injective_comp
    ((Ideal.Quotient.mkₐ_surjective K P.val).comp hu)
  obtain ⟨N, hN⟩ := finite_relation hA (hA.quotient P.val) b (u.comp g) hi hf
  refine ⟨N, fun m hm x hx q hq t ↦ ?_⟩
  obtain ⟨c, hc, hc'⟩ := hN m hm q (by rw [← hq]; exact ker_le hA _ _ hx) t
  exact ⟨c, hx (Ideal.Quotient.eq_zero_iff_mem.mp hc), hc'⟩

include hA in
/-- One bound works for every valuation over every generic point of the canonical reduction.
This uses neither normality nor a distinguished presentation. -/
theorem rank_bound :
    ∃ N : ℕ, ∀ (x : spa (powerBoundedSubring A)) (q : minimalPrimes D),
      (canonicalSpecialization x).asIdeal = q.val →
      ∀ t : Fin (N + 1) → A, ∃ c : Fin (N + 1) → powerBoundedSubring A,
        (∑ j, (c j : A) * t j) ∈ x.val.supp ∧ ∃ j, r (c j) ∉ q.val := by
  classical
  have := hA.isNoetherianRing
  let := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  choose n hn using component_relation hA
  refine ⟨Finset.univ.sup n, fun x q hq ↦ ?_⟩
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ x.val.supp)
  exact hn ⟨P, hP⟩ _ (Finset.le_sup (f := n) (Finset.mem_univ _)) x hPx q hq

end ScottishTwentyFive.Eventual.Local
end
