module

public import TauCeti.RingTheory.WittVector.GaussValuation
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Divisibility of a product bounds all pairs of Teichmüller digits -/

@[expose] public section
namespace ScottishFifteen
open WittVector TauCeti.WittVector Filter Topology
open scoped NNReal

private lemma remove_weights {a b c : ℝ≥0} (n m : ℕ)
    (h : ∀ ρ : ℝ≥0, ρ < 1 → a * ρ ^ n * (b * ρ ^ m) ≤ c) : a * b ≤ c := by
  have ht : Tendsto (fun ρ : ℝ≥0 ↦ ρ) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hlim := ((ht.pow n).const_mul a).mul ((ht.pow m).const_mul b)
  have hh : ∀ᶠ ρ : ℝ≥0 in 𝓝[<] 1, a * ρ ^ n * (b * ρ ^ m) ≤ c :=
    Filter.eventually_of_mem self_mem_nhdsWithin (fun ρ hρ ↦ h ρ hρ)
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  simpa using le_of_tendsto hlim hh

variable (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V]
    [CharP V p] [PerfectRing V p] (K : Type) [NormedField K] [IsUltrametricDist K]
    [Algebra V K] [IsFractionRing V K]
    (hv : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v, algebraMap V K v = x)

include hv in
/-- Pass to the limit in the product bounds at radii strictly below one. -/
theorem gauss_coeff_le (d : V) (g x : WittVector p V) (h : teichmuller p d ∣ g * x)
    (n m : ℕ) :
    ‖algebraMap V K (g.teichmullerCoeff n)‖ * ‖algebraMap V K (x.teichmullerCoeff m)‖ ≤
      ‖algebraMap V K d‖ := by
  let v := NormedField.valuation (K := K)
  have hV : v.Integers V :=
    ⟨IsFractionRing.injective V K, fun a ↦ (hv _).mpr ⟨a, rfl⟩, fun {_} hx ↦ (hv _).mp hx⟩
  change v (algebraMap V K (g.teichmullerCoeff n)) *
    v (algebraMap V K (x.teichmullerCoeff m)) ≤ v (algebraMap V K d)
  obtain ⟨y, hy⟩ := h
  apply remove_weights n m
  intro ρ hρ
  refine (mul_le_mul' (le_gaussValuation hV hρ g n) (le_gaussValuation hV hρ x m)).trans ?_
  rw [← map_mul, hy, map_mul, gaussValuation_teichmuller]
  exact mul_le_of_le_one_right' (gaussValuation_le_one hV hρ y)

include hv in
theorem gauss_le (d : V) (g x : WittVector p V) (h : teichmuller p d ∣ g * x) (n : ℕ) :
    ‖algebraMap V K (g.teichmullerCoeff n)‖ * ‖algebraMap V K (constantCoeff x)‖ ≤
      ‖algebraMap V K d‖ := by
  have h₀ := gauss_coeff_le p V K hv d g x h n 0
  rw [teichmullerCoeff_zero] at h₀
  exact h₀

end ScottishFifteen
