module
public import LocalPerfectoid.Questions.Q25.LocalFraction
public import LocalPerfectoid.Questions.Q25.PathPowers
public import LocalPerfectoid.Questions.Q25.GenericPath
public import LocalPerfectoid.Questions.Q25.GenericPaths

/-! # Pathwise fractional powers imply the bounded generic-field criterion -/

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
variable {A : Type} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]

theorem fraction_power (x : spa (powerBoundedSubring A))
    (a : powerBoundedSubring A) (u v : A) {m : ℕ} (hm : m ≠ 0)
    (h : x.val.valuation (a.val * v ^ m - u ^ m) < x.val.valuation (v ^ m)) :
    FractionPower x.val a m := by
  have ha := valuation_le_one_of_mem_spa x.property a.property
  rw [map_pow] at h
  refine ⟨u, v, ?_, ?_, by rwa [Valuation.map_sub_swap]⟩
  · intro e
    rw [e, zero_pow hm] at h
    exact h.not_ge zero_le
  by_contra! ht
  have ht' := pow_lt_pow_left₀ ht zero_le hm
  have hu : x.val.valuation (a.val * v ^ m) ≤ x.val.valuation v ^ m := by
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left zero_le ha
  rw [Valuation.map_sub_eq_of_lt_right _ (hu.trans_lt (by rwa [map_pow])), map_pow] at h
  exact ht'.not_ge h.le
end

variable [Nontrivial A] [IsReduced A] [IsTateRing A]
    (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "τ" => AlgHom.toRingHom (f.reductionMap hA hA)
local notation "σ" => f.powerBoundedMap hA hA

include hf hi in
/-- One path over each initial component suffices. -/
theorem of_generic_powers (H : ∀ q : minimalPrimes D, ∃ x : Isometric.compatible f.toRingHom,
    (canonicalSpecialization (x.val 0)).asIdeal = q.val ∧
    ∀ (a : powerBoundedSubring A) (m : ℕ), ∃ (n : ℕ) (u v : A),
      (x.val n).val.valuation ((f.toRingHom ^ n) a.val * v ^ (p ^ m) - u ^ (p ^ m)) <
        (x.val n).val.valuation (v ^ (p ^ m))) :
    Affinoid.Condition hA f p := by
  have := hA.isNagata_canonicalReduction
  have := Affinoid.reduction_nontrivial hA
  have := Affinoid.reduction_char hA p
  obtain ⟨N, hN⟩ := rank_bound hA
  rw [← Affinoid.reduction_criterion hA f hf hi p]
  apply eventual_generic
  intro q
  obtain ⟨x, hx, h⟩ := H q
  have hσ : RingHom.IsIntegral τ := f.isIntegral_reductionMap hA hA hf.to_isIntegral
  have hgen (n : ℕ) : (canonicalSpecialization (x.val n)).asIdeal ∈ minimalPrimes D := by
    induction n with
    | zero => rw [hx]; exact q.property
    | succ n ih =>
      exact minimal_of_comap τ hσ _ (by rw [specialization_step]; exact ih)
  let v : ℕ → minimalPrimes D := fun n ↦ ⟨_, hgen n⟩
  have hvx (n : ℕ) : (canonicalSpecialization (x.val n)).asIdeal = (v n).val := rfl
  refine ⟨v, Subtype.ext hx, specialization_step hA f x, fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨n, u, w, huw⟩ := h b (N + 1)
  have hred : ∀ i : ℕ, r ((σ ^ i) b) = (τ ^ i) (r b) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ']
      exact (f.reductionMap_mk hA hA _).symm.trans (congrArg τ ih)
  have hpb : ∀ i : ℕ, ((σ ^ i) b : A) = (f.toRingHom ^ i) b.val := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ']
      exact (f.coe_powerBoundedMap hA hA _).trans (congrArg f.toRingHom ih)
  refine ⟨n, ?_⟩
  rw [← hred]
  apply fraction_root (x.val n) (v n) (hvx n) N (hN _ _ (hvx n))
  apply fraction_power _ _ u w (pow_ne_zero _ hp.out.ne_zero)
  rwa [hpb]

include hf hi in
theorem of_path_powers (H : PathPowers f.toRingHom p) :
    Affinoid.Condition hA f p := by
  apply of_generic_powers hA f hf hi p
  intro q
  obtain ⟨x, v, hv, _, hvx⟩ := generic_path hA f hf hi q
  exact ⟨x, by rw [hvx, hv], H x⟩

end ScottishTwentyFive.Eventual.Local
end
