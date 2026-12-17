module

public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
public import TauCeti.RingTheory.Huber.OpenMapping
import TauCeti.RingTheory.MvPowerSeries.Expand
import TauCeti.Topology.LiftTendstoCofinite
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Finite Frobenius in Problem 37

Finite Frobenius ascends to the actual restricted series completion in
any finite number of variables and descends by evaluation at zero.
Neither uniformity nor noetherianity is needed. The open mapping theorem
over the base Tate ring gives null lifts of *all* coefficients.
-/

public section
namespace ScottishThirtySeven

open TauCeti.Huber Filter Topology MvPowerSeries

private theorem finite_of_sum {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι]
    (φ : A →+* B) (b : ι → B)
    (h : ∀ y, ∃ x : ι → A, ∑ i, φ (x i) * b i = y) : φ.Finite := by
  let := φ.toAlgebra
  apply Module.Finite.of_surjective (Fintype.linearCombination A b)
  intro y
  obtain ⟨x,hx⟩ := h y
  refine ⟨x, ?_⟩
  rw [Fintype.linearCombination_apply]
  exact hx

private theorem open_of_finite {A B : Type*} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [CompleteSpace A] [NonarchimedeanRing A] [IsTateRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B] [BaireSpace B]
    (φ : A →+* B) (hf : φ.Finite) (hc : Continuous φ) :
    ∃ (n : ℕ) (b : Fin n → B),
      Function.Surjective (fun x : Fin n → A ↦ ∑ i, φ (x i) * b i) ∧
      IsOpenMap (fun x : Fin n → A ↦ ∑ i, φ (x i) * b i) := by
  let := φ.toAlgebra
  let : Module.Finite A B := hf
  let : ContinuousSMul A B := continuousSMul_of_algebraMap A B hc
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := A) (M := B)
  refine ⟨n, b, ?_⟩
  have he : (fun x : Fin n → A ↦ ∑ i, φ (x i) * b i) = Fintype.linearCombination A b := by
    ext x
    rw [Fintype.linearCombination_apply]
    rfl
  rw [he]
  exact ⟨(span_range_eq_top_iff_surjective_fintypeLinearCombination A b).mp hb,
    IsTateRing.isOpenMap_linearCombination b hb⟩

variable {A : Type*} [CommRing A] {p k r : ℕ}

private noncomputable def exponent (ν : Fin k → Fin p) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)

private theorem reindex (hp : p ≠ 0) (ν : Fin k → Fin p) :
    Tendsto (fun μ : Fin k →₀ ℕ ↦ p • μ + exponent ν) cofinite cofinite := by
  apply Function.Injective.tendsto_cofinite
  intro a b h
  have h' : p • a = p • b := add_right_cancel h
  ext i
  have hi := DFunLike.congr_fun h' i
  simp only [Finsupp.smul_apply, smul_eq_mul] at hi
  exact mul_left_cancel₀ hp hi

private theorem grouping (hp : p ≠ 0) (f : MvPowerSeries (Fin k) A)
    (g : (Fin k → Fin p) → MvPowerSeries (Fin k) A)
    (hg : ∀ ν μ, coeff μ (g ν) = coeff (p • μ + exponent ν) f) :
    ∑ ν, monomial (exponent ν) 1 * expand p hp (g ν) = f := by
  ext α
  let μ : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ α i / p
  let ν (i : Fin k) : Fin p := ⟨α i % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩
  have hα : α = p • μ + exponent ν := by
    ext i
    simp [μ, ν, exponent, Nat.div_add_mod]
  rw [hα]
  exact (coeff_sum_monomial_mul_expand p hp g μ ν).trans (hg ν μ)

private theorem series_sum [Fact p.Prime] [CharP A p] (b : Fin r → A)
    (z : (Fin k →₀ ℕ) → Fin r → A)
    (f : MvPowerSeries (Fin k) A) (hz : ∀ μ, ∑ i, (z μ i)^p * b i = coeff μ f)
    (G : (Fin k → Fin p) → Fin r → MvPowerSeries (Fin k) A)
    (hG : ∀ ν i μ, coeff μ (G ν i) = z (p • μ + exponent ν) i) :
    (∑ ν, ∑ i, (G ν i)^p * (C (b i) * monomial (exponent ν) 1)) = f := by
  let hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let g (ν : Fin k → Fin p) := ∑ i, MvPowerSeries.map (frobenius A p) (G ν i) * C (b i)
  trans ∑ ν, monomial (exponent ν) 1 * expand p hp (g ν)
  · refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [g, map_sum, Finset.mul_sum, map_mul, expand_C]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_expand, map_frobenius_expand]
    ac_rfl
  · apply grouping hp f g
    intro ν μ
    simp only [g, map_sum, coeff_mul_C, coeff_map, frobenius_def, hG]
    exact hz _

variable [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [NonarchimedeanRing A] [T2Space A]

/-- The characteristic of the restricted completion equals that of its coefficients. -/
theorem charP_restricted (k : ℕ) (p : ℕ) [CharP A p] :
    CharP (restrictedMvPowerSeriesCompletion k A) p := by
  have hc : CharP (MvPowerSeries (Fin k) A) p :=
    (C.charP_iff C_injective p).mp inferInstance
  exact ((toMvPowerSeries k A).charP_iff toMvPowerSeries_injective p).mpr hc

private theorem exists_series {f : MvPowerSeries (Fin k) A}
    (hf : Tendsto (fun ν ↦ coeff ν f) cofinite (𝓝 0)) :
    ∃ x, toMvPowerSeries k A x = f := by
  let x : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight :=
    ⟨f, mem_weightedRestrictedSubring.mpr (isWeightedRestricted_one_weight_iff.mpr hf)⟩
  exact ⟨x, toMvPowerSeries_coe x⟩

private theorem exists_monomial (μ : Fin k →₀ ℕ) :
    ∃ x, toMvPowerSeries k A x = monomial μ 1 :=
  exists_series (isWeightedRestricted_one_weight_iff.mp (isWeightedRestricted_monomial _ _ _))

variable [IsTateRing A] [Fact p.Prime] [CharP A p]

/-- A single tuple of generators on the base lifts every null family with null coefficients. -/
private theorem null_lifts (hf : (frobenius A p).Finite) :
    ∃ (n : ℕ) (b : Fin n → A), ∀ f : restrictedMvPowerSeriesCompletion k A,
      ∃ z : (Fin k →₀ ℕ) → Fin n → A, Tendsto z cofinite (𝓝 0) ∧
      ∀ μ, ∑ i, (z μ i)^p * b i = coeff μ (toMvPowerSeries k A f) := by
  have : (uniformity A).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  obtain ⟨n, b, hs, ho⟩ := open_of_finite (frobenius A p) hf (continuous_id.pow p)
  refine ⟨n, b, fun f ↦ ?_⟩
  let u := fun x : Fin n → A ↦ ∑ i, (frobenius A p) (x i) * b i
  have hu : 𝓝 (0 : A) ≤ Filter.map u (𝓝 0) := by
    have h0 : u 0 = 0 := by simp [u]
    exact h0 ▸ (show 𝓝 (u 0) ≤ Filter.map u (𝓝 0) from ho.nhds_le 0)
  have ht : Tendsto (fun ν ↦ coeff ν (toMvPowerSeries k A f)) cofinite (𝓝 0) := by
    simp only [toMvPowerSeries_apply]
    exact isWeightedRestricted_one_weight_iff.mp
      (mem_weightedRestrictedSubring.mp (restrictedMvPowerSeriesCompletionEquiv k A f).property)
  obtain ⟨z, hz, ht'⟩ := TauCeti.exists_lift_tendsto_cofinite_nhds u hu _ (fun _ ↦ hs _) ht
  exact ⟨z, ht', hz⟩

/-- Frobenius on the restricted algebra is generated by products of coefficient
generators and the monomials with each exponent less than the characteristic. -/
theorem finite_frobenius (k : ℕ) (hf : (frobenius A p).Finite) :
    let := charP_restricted (A := A) k p
    (frobenius (restrictedMvPowerSeriesCompletion k A) p).Finite := by
  let := charP_restricted (A := A) k p
  obtain ⟨n, b, hb⟩ := null_lifts (k := k) hf
  choose m hm using fun ν : Fin k → Fin p ↦ exists_monomial (A := A) (exponent ν)
  let c := algebraMap A (restrictedMvPowerSeriesCompletion k A)
  refine finite_of_sum _ (fun v : (Fin k → Fin p) × Fin n ↦ c (b v.2) * m v.1) ?_
  intro f
  obtain ⟨z, ht, hz⟩ := hb f
  have lifts (ν : Fin k → Fin p) (i : Fin n) :
      ∃ x, ∀ μ, coeff μ (toMvPowerSeries k A x) = z (p • μ + exponent ν) i := by
    let g : MvPowerSeries (Fin k) A := fun μ ↦ z (p • μ + exponent ν) i
    have hg : Tendsto (fun μ ↦ coeff μ g) cofinite (𝓝 0) :=
      ((continuous_apply i).tendsto (0 : Fin n → A)).comp
        (ht.comp (reindex (Fact.out : p.Prime).ne_zero ν))
    obtain ⟨x, hx⟩ := exists_series hg
    refine ⟨x, fun μ ↦ ?_⟩
    rw [hx, coeff_apply]
  choose G hG using lifts
  refine ⟨fun v ↦ G v.1 v.2, toMvPowerSeries_injective ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [map_sum, map_mul, frobenius_def, map_pow, c, toMvPowerSeries_algebraMap, hm]
  exact series_sum b z _ hz (fun ν i ↦ toMvPowerSeries k A (G ν i)) hG

/-- Finite Frobenius is equivalent on a complete Hausdorff Tate ring and its
restricted series completion in any finite number of variables. -/
theorem finite_frobenius_iff (k : ℕ) :
    let := charP_restricted (A := A) k p
    (frobenius (restrictedMvPowerSeriesCompletion k A) p).Finite ↔
      (frobenius A p).Finite := by
  let := charP_restricted (A := A) k p
  refine ⟨fun h ↦ ?_, finite_frobenius k⟩
  let e := constantCoeff.comp (toMvPowerSeries k A)
  have he : Function.Surjective e := by
    intro a
    refine ⟨algebraMap A _ a, ?_⟩
    rw [show e _ = constantCoeff (toMvPowerSeries k A _) from rfl,
        toMvPowerSeries_algebraMap, constantCoeff_C]
  apply RingHom.Finite.of_comp_finite (f := e)
  have eq : (frobenius A p).comp e = e.comp (frobenius _ p) := by
    ext x : 1
    simp only [RingHom.comp_apply, frobenius_def, map_pow]
  rw [eq]
  exact (RingHom.Finite.of_surjective e he).comp h

end ScottishThirtySeven
