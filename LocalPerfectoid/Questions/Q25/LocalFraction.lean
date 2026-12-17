module
public import LocalPerfectoid.Questions.Q25.LocalRank
public import LocalPerfectoid.Questions.Q25.LocalDeep
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Basic

/-! # Root extraction from a rational approximation at a generic point -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

section

open IsLocalRing

variable {A : Type} [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A]
    [ContinuousMul A] {p : ℕ} [hp : Fact p.Prime] [CharP (CanonicalReduction A) p]

local notation "D" => CanonicalReduction A
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

/-- One finite quotient estimate at a point suffices, even if the valuation has higher rank. -/
def FractionPower (x : Spv A) (a : A) (m : ℕ) : Prop :=
  ∃ u v : A, x.valuation v ≠ 0 ∧ x.valuation u ≤ x.valuation v ∧
    x.valuation (u ^ m - a * v ^ m) < (x.valuation v) ^ m

/-- A denominator-cleared relation in the kernel of the point gives a relation in
the residue field of its valuation ring. -/
theorem fraction_root (x : spa (powerBoundedSubring A)) (q : minimalPrimes D)
    (hq : (canonicalSpecialization x).asIdeal = q.val) (N : ℕ)
    (hd : ∀ t : Fin (N + 1) → A, ∃ c : Fin (N + 1) → powerBoundedSubring A,
      (∑ j, (c j : A) * t j) ∈ x.val.supp ∧ ∃ j, r (c j) ∉ q.val)
    (a : powerBoundedSubring A) (h : FractionPower x.val a (p ^ (N + 1))) :
    ∃ y : Generic.L q, algebraMap D (Generic.L q) (r a) = y ^ p := by
  classical
  let E := x.val.supp.ResidueField
  let ι := algebraMap A E
  let w := residueFieldValuation x.val
  let V := w.valuationSubring
  have he (a : A) : w (ι a) = x.val.valuation a :=
    DFunLike.congr_fun (residueFieldValuation_comap_algebraMap x.val) a
  have hle (a : powerBoundedSubring A) : w (ι a) ≤ 1 := by
    rw [he, ← map_one x.val.valuation, valuation_le_iff]
    exact ((mem_spa_iff _ _).mp x.property).2 _ a.property
  let f : powerBoundedSubring A →+* V :=
    (ι.comp (powerBoundedSubring A).subtype).codRestrict V.toSubring hle
  let k := ResidueField V
  let ψ₀ := (residue V).comp f
  have hker (a : powerBoundedSubring A) : ψ₀ a = 0 ↔ r a ∈ q.val := by
    rw [← hq, mk_mem_canonicalSpecialization_asIdeal_iff]
    change residue _ (f a) = 0 ↔ _
    rw [residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    change w (ι a) < 1 ↔ _
    rw [he]
  let ψ : D →+* k := Ideal.Quotient.lift _ ψ₀ (fun a ha ↦
    (hker a).mpr ((Ideal.Quotient.eq_zero_iff_mem.mpr ha).symm ▸ q.val.zero_mem))
  have hψ (a : D) : ψ a = 0 ↔ a ∈ q.val := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hker b
  obtain ⟨u, v, hv, hu, huv⟩ := h
  have hv' : ι v ≠ 0 := by
    intro h
    exact hv (by rw [← he, h, map_zero])
  let z : V := ⟨ι u / ι v, by
    change w (ι u / ι v) ≤ 1
    rw [map_div₀, he, he]
    exact div_le_one_of_le₀ hu zero_le⟩
  let m := p ^ (N + 1)
  have hz : (residue V z) ^ m = ψ (r a) := by
    change (residue V z) ^ m = residue V (f a)
    rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    change w ((ι u / ι v) ^ m - ι a) < 1
    rw [div_pow, div_sub' (pow_ne_zero _ hv'), mul_comm ((ι v) ^ m), ← map_pow, ← map_pow,
      ← map_mul, ← map_sub, map_div₀, he, he, map_pow]
    exact (div_lt_one₀ (pow_pos (pos_of_ne_zero hv) _)).mpr huv
  let t (i : Fin (N + 1)) := u ^ i.val * v ^ (N - i.val)
  obtain ⟨c, hc, hc'⟩ := hd t
  refine root_of_relation p q (r a) ψ hψ N (fun i ↦ r (c i)) hc' (residue V z) hz ?_
  have hs : ∑ i, f (c i) * z ^ i.val = 0 := by
    apply V.subtype_injective
    simp only [map_sum, map_mul, map_pow, map_zero]
    change ∑ i, ι (c i) * (ι u / ι v) ^ i.val = 0
    apply mul_right_cancel₀ (pow_ne_zero N hv')
    rw [Finset.sum_mul, zero_mul]
    have h0 : ι (∑ i, (c i : A) * t i) = 0 := by
      rw [← Valuation.zero_iff w, he]
      rwa [x.val.supp_eq_valuation_supp, Valuation.mem_supp_iff] at hc
    rw [map_sum] at h0
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h0
    simp only [t, map_mul, map_pow]
    rw [mul_assoc, div_pow, show (ι v) ^ N = (ι v) ^ i.val * (ι v) ^ (N - i.val) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)], ← mul_assoc ((ι u) ^ i.val / _),
      div_mul_cancel₀ _ (pow_ne_zero _ hv')]
  change ∑ i, residue V (f (c i)) * (residue V z) ^ i.val = 0
  simpa only [map_sum, map_mul, map_pow, map_zero] using congrArg (residue V) hs
end

end ScottishTwentyFive.Eventual.Local
end
