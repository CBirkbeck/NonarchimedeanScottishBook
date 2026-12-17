module

public import TauCeti.RingTheory.Huber.StronglyNoetherian
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PDeriv
import TauCeti.RingTheory.Huber.Restricted.Quotient
import TauCeti.RingTheory.Huber.ClosedSubmodule
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Horizontal primes and the derivative test in Problem 37

A characteristic-zero prime of a one-variable restricted algebra which is
stable under formal differentiation is extended from the coefficient ring.
This applies to strongly noetherian Tate rings, with no assumption on their
characteristic or on the existence of a noetherian ring of definition.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtySeven.Horizontal

open TauCeti.Huber Filter Topology MvPowerSeries

variable {A : Type*} [CommRing A] [UniformSpace A]
  [NonarchimedeanRing A]

/-- The unit-weight restricted series ring, identified with its completion
over complete Hausdorff coefficients by `restrictedMvPowerSeriesCompletionEquiv`. -/
abbrev Series (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] :=
  ↥(weightedRestrictedSubring (fun _ : Fin 1 ↦ ({1} : Set A)) isWeightFamily_one_weight)

/-- Formal differentiation on the one-variable restricted algebra. -/
def D (f : Series A) : Series A :=
  ⟨pderiv 0 f.val, mem_weightedRestrictedSubring.mpr
    ((mem_weightedRestrictedSubring.mp f.property).pderiv_one_weight 0)⟩

private abbrev d (n : ℕ) : Fin 1 →₀ ℕ := Finsupp.single (0 : Fin 1) n

private theorem idx (μ : Fin 1 →₀ ℕ) : d (μ 0) = μ := by
  apply Finsupp.ext
  intro i
  have : i = 0 := Subsingleton.elim _ _
  simp [d, this]

private theorem succ (n : ℕ) : d (n+1) = d n + d 1 := by
  rw [d, Finsupp.single_add]

private theorem seq_ext {x y : Series A}
    (h : ∀ n, coeff (d n) x.val = coeff (d n) y.val) : x = y := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro μ
  simpa only [idx] using h (μ 0)

private def factor (N : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 => (-1)^N * n.choose N

private theorem factor_rec (N n : ℕ) :
    ((N+1 : ℕ) : ℤ) * factor (N+1) (n+1) =
      ((N+1 : ℕ) : ℤ) * factor N (n+1) - ((n+1 : ℕ) : ℤ) * factor N (n+1) := by
  have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n N)
  rw [Nat.choose_succ_succ'] at e
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at e
  simp only [factor, pow_succ, Nat.cast_add, Nat.cast_one]
  linear_combination (-1 : ℤ)^N * e

/-- Truncate the Euler operator projector onto degree zero. -/
private def cut (N : ℕ) (f : Series A) : Series A :=
  ⟨fun μ ↦ factor N (μ 0) • coeff μ f.val, by
    apply mem_weightedRestrictedSubring.mpr
    apply isWeightedRestricted_iff.mpr
    intro U
    filter_upwards [isWeightedRestricted_iff.mp
      (mem_weightedRestrictedSubring.mp f.property) U] with μ hμ
    exact zsmul_mem hμ (factor N (μ 0))⟩

private theorem coeff_cut (N n : ℕ) (f : Series A) :
    coeff (d n) (cut N f).val = factor N n • coeff (d n) f.val := by
  change factor N (d n 0) • coeff (d n) f.val = _
  simp [d]

private theorem coeff_D (n : ℕ) (f : Series A) :
    coeff (d n) (D f).val = (n+1) • coeff (d (n+1)) f.val := by
  rw [succ]
  simp only [D, coeff_pderiv, d, Finsupp.single_eq_same, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_comm]

private theorem cut_rec (N : ℕ) (f : Series A) :
    (N+1) • cut (N+1) f =
      (N+1) • cut N f - D (cut N f) * weightedX _ isWeightFamily_one_weight 0 := by
  apply seq_ext
  intro n
  let e : Series A →+* MvPowerSeries (Fin 1) A := Subring.subtype _
  have cs (x y : Series A) : (x - y).val = x.val - y.val := map_sub e x y
  have cn (k : ℕ) (x : Series A) : (k • x).val = k • x.val := map_nsmul e k x
  simp only [cs, cn, Subring.coe_mul, coe_weightedX, map_nsmul, map_sub]
  cases n with
  | zero =>
    rw [coeff_cut, coeff_cut]
    simp [d, factor]
  | succ n =>
    rw [show coeff (d (n+1)) ((D (cut N f)).val * X 0) = coeff (d n) (D (cut N f)).val by
      rw [succ, X, coeff_add_mul_monomial, mul_one]]
    rw [coeff_D, coeff_cut, coeff_cut]
    simp only [← natCast_zsmul, smul_smul, factor_rec, sub_smul]

private theorem cut_lim (f : Series A) :
    Tendsto (fun N ↦ cut N f) atTop
      (𝓝 (weightedC _ isWeightFamily_one_weight (coeff 0 f.val) : Series A)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply (hasBasis_nhds_zero_weightedTopology isWeightFamily_one_weight).tendsto_right_iff.mpr
  intro U _
  have hlim := isWeightedRestricted_iff.mp (mem_weightedRestrictedSubring.mp f.property) U
  have hinj : Function.Injective d := by
    intro m n h
    simpa [d] using DFunLike.congr_fun h 0
  have hall := hinj.tendsto_cofinite.eventually hlim
  rw [Nat.cofinite_eq_atTop] at hall
  obtain ⟨k,hk⟩ := eventually_atTop.1 hall
  filter_upwards [eventually_ge_atTop k] with N hN
  apply mem_weightedNhd.mpr
  intro μ
  rw [← idx μ, weightMul_one_weight]
  generalize μ 0 = j
  have cs (x y : Series A) : (x - y).val = x.val - y.val := map_sub (Subring.subtype _) x y
  rw [cs, map_sub, coeff_cut, coe_weightedC, coeff_C]
  cases j with
  | zero => simp [d, factor]
  | succ j =>
    have hne : d (j+1) ≠ 0 := by simp [d]
    rw [ite_eq_right hne, sub_zero]
    by_cases h : j < N
    · simp [factor, Nat.choose_eq_zero_of_lt h]
    · have hμ := hk (j+1) (by omega)
      rw [weightMul_one_weight] at hμ
      exact zsmul_mem hμ _

variable [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsTateRing A]
  [IsStronglyNoetherian A]

private theorem constant_mem (P : Ideal (Series A)) [P.IsPrime]
    (hchar : ∀ n : ℕ, 0 < n → (n : Series A) ∉ P)
    (hD : ∀ f ∈ P, D f ∈ P) (f : Series A) (hf : f ∈ P) :
    weightedC _ isWeightFamily_one_weight (coeff 0 f.val) ∈ P := by
  apply P.isClosed_weightedRestrictedSubring_one_weight.mem_of_tendsto (cut_lim f)
  apply Eventually.of_forall
  intro N
  induction N with
  | zero =>
    have eq : cut 0 f = f := by
      apply seq_ext
      intro n
      rw [coeff_cut]
      cases n <;> simp [factor]
    rwa [eq]
  | succ N ih =>
    have hmem : (N+1) • cut (N+1) f ∈ P := by
      rw [cut_rec]
      exact P.sub_mem (nsmul_mem ih _) (P.mul_mem_right _ (hD _ ih))
    rw [nsmul_eq_mul] at hmem
    exact ((Ideal.IsPrime.mem_or_mem ‹P.IsPrime› hmem).resolve_left (hchar _ (Nat.succ_pos N)))

/-- In residual characteristic zero, a prime stable under formal differentiation
contains the constant series of each coefficient of each of its elements. -/
theorem coeff_mem (P : Ideal (Series A)) [P.IsPrime]
    (hchar : ∀ n : ℕ, 0 < n → (n : Series A) ∉ P)
    (hD : ∀ f ∈ P, D f ∈ P) (μ : Fin 1 →₀ ℕ) (f : Series A) (hf : f ∈ P) :
    weightedC _ isWeightFamily_one_weight (coeff μ f.val) ∈ P := by
  rw [← idx μ]
  generalize μ 0 = n
  induction n generalizing f with
  | zero =>
    rw [show d 0 = 0 from Finsupp.single_zero _]
    exact constant_mem P hchar hD f hf
  | succ n ih =>
    have h := ih _ (hD _ hf)
    rw [coeff_D, map_nsmul, nsmul_eq_mul] at h
    exact (Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h).resolve_left (hchar _ (Nat.succ_pos n))

/-- Characteristic-zero differential primes of the restricted algebra are extended. -/
theorem extended_of_stable (P : Ideal (Series A)) [P.IsPrime]
    (hchar : ∀ n : ℕ, 0 < n → (n : Series A) ∉ P)
    (hD : ∀ f ∈ P, D f ∈ P) :
    let c : A →+* Series A := weightedC _ isWeightFamily_one_weight
    (P.comap c).map c = P := by
  let c : A →+* Series A := weightedC _ isWeightFamily_one_weight
  have : IsNoetherianRing A := isNoetherianRing_of_isStronglyNoetherian <| by
    rwa [IsUniformAddGroup.rightUniformSpace_eq]
  have : (uniformity A).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  refine le_antisymm (Ideal.map_comap_le) ?_
  intro f hf
  apply (Ideal.mem_map_weightedC_iff (IsNoetherian.noetherian (P.comap c))
    (isClosed_of_isNoetherian (P.comap c))).mpr
  exact fun μ ↦ coeff_mem P hchar hD μ f hf

/-- Every nonextended prime with characteristic-zero residue field has a
defining equation whose formal derivative escapes that prime. -/
theorem exists_derivative (P : Ideal (Series A)) [P.IsPrime]
    (hchar : ∀ n : ℕ, 0 < n → (n : Series A) ∉ P)
    (hP : let c : A →+* Series A := weightedC _ isWeightFamily_one_weight
          (P.comap c).map c ≠ P) :
    ∃ f ∈ P, D f ∉ P := by
  by_contra! hD
  exact hP (extended_of_stable P hchar hD)

end ScottishThirtySeven.Horizontal
end
