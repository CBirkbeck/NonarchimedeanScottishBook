module

public import LocalPerfectoid.Questions.Q30.GraphStalk
public import LocalPerfectoid.Questions.Q30.Glue
public import LocalPerfectoid.Questions.Q30.Products

/-!
# Simultaneous evaluation of the germs in the full square-free algebra

Each nonempty coefficient of a p-th power vanishes. This gives the two
rational localization bounds without any assumption on the higher
coefficients. The resulting single evaluation detects products of germs.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph
open Filter Topology TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open scoped NNReal
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

namespace Ambient
local instance : TopologicalSpace (Finset ℕ) := ⊥
local instance : DiscreteTopology (Finset ℕ) := ⟨rfl⟩

def base : Ambient K →+* K where
  toFun x := coeff x ∅
  map_zero' := rfl
  map_one' := by simp
  map_mul' x y := by simp [coeff_mul]
  map_add' _ _ := rfl

def linear (i : ℕ) : Ambient K →+ K where
  toFun x := coeff x {i}
  map_zero' := rfl
  map_add' _ _ := rfl

theorem linear_mul (i : ℕ) (x y : Ambient K) :
    linear i (x * y) = base x * linear i y + base y * linear i x := by
  change coeff (x * y) {i} = coeff x ∅ * coeff y {i} + coeff y ∅ * coeff x {i}
  rw [coeff_mul]
  rw [show ({i} : Finset ℕ).powerset = {∅, {i}} by
    simpa using Finset.powerset_insert (∅ : Finset ℕ) i]
  simp [mul_comm, add_comm]

theorem continuous_coeff (s : Finset ℕ) : Continuous (fun x : Ambient K ↦ coeff x s) := by
  suffices LipschitzWith 1 (fun x : Ambient K ↦ coeff x s) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact coeff_le (x - y) s

variable (p : ℕ) [Fact p.Prime] [CharP K p]
include p

theorem unit_of_base (x : Ambient K) (hx : base x ≠ 0) : IsUnit x := by
  let y : Ambient K := show Family K from
    { toFun := fun s ↦ if s = ∅ then (base x ^ p)⁻¹ else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite]
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_cofinite_ne (∅ : Finset ℕ)] with s hs
        simp [hs] }
  apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
  refine IsUnit.of_mul_eq_one y ?_
  ext s
  rw [coeff_pow_mul, coeff_one]
  change base x ^ p * (if s = ∅ then (base x ^ p)⁻¹ else 0) = _
  split
  · exact mul_inv_cancel₀ (pow_ne_zero p hx)
  · exact mul_zero _

theorem bounded_of_base (x : Ambient K) (hx : ‖base x‖ ≤ 1) : IsPowerBounded x := by
  apply IsPowerBounded.of_pow (Fact.out : p.Prime).ne_zero
  apply IsPowerBounded.of_norm_le_one
  apply norm_le
  intro s
  rw [coeff_pow]
  split
  · rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  · simp

end Ambient

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] {G : Tests R}
variable (H : Inputs G K)
open Ambient

def Inputs.lift : RingOf G →+* Ambient K :=
  (Ambient.map H.ev (by
    suffices LipschitzWith 1 H.ev from this.continuous
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    exact H.norm _)).comp (ambientMap G)

theorem Inputs.cont_lift : Continuous H.lift := by
  suffices LipschitzWith 1 H.lift from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact Ambient.norm_le _ fun s ↦ (H.norm (atSet s (x - y))).trans (at_le s (x - y))

variable [IsTateRing (RingOf G)] {Ap : Subring (RingOf G)}
    (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)
variable (p : ℕ) [Fact p.Prime] [CharP K p]

def Inputs.evaluator : Evaluator (point hAp H.coordinates.ρ H.coordinates.continuous_scalar)
    (Ambient K) where
  f := H.lift
  cont := H.cont_lift
  unit a ha := unit_of_base p _ (point_ne hAp _ H.coordinates.continuous_scalar a ha)
  bounded := by
    intro t s hs h
    apply bounded_of_base p
    have hle := (point_le hAp _ H.coordinates.continuous_scalar t s).mp h
    rw [map_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans ?_
    change ‖base (H.lift s)‖ * _ ≤ _
    rw [← norm_mul, ← map_mul]
    simp

variable [CompleteSpace K] [NormOneClass R]
include p

theorem Inputs.germs (P : PairOfDefinition (RingOf G)) :
    let x := point hAp H.coordinates.ρ H.coordinates.continuous_scalar
    ∃ (f : Stalk P x →+* Ambient K) (z : ℕ → Stalk P x),
      (∀ i : Chart P x, ∀ a, f (germ hAp i a) = (H.evaluator hAp p).onSection i a) ∧
      (∀ i, coeff (f (z i)) ∅ = 0) ∧
      (∀ i j, coeff (f (z i)) {j} = if i = j then 1 else 0) := by
  let x := point hAp H.coordinates.ρ H.coordinates.continuous_scalar
  let v := H.evaluator hAp p
  let C := H.coordinates
  obtain ⟨f, hf⟩ := v.exists_stalk P hAp
  have hu (i : ℕ) : x.val.valuation (C.u i) ≤ 1 := by
    rw [← map_one x.val.valuation, point_le, map_one, norm_one]
    exact C.unitDisc i
  choose c hc hc' using fun i ↦ presentation_le_one P (hu i)
  choose a ha using fun i ↦ eval_limit (B := Ambient K) (c i) (hc i) (hc' i)
    (C.z i) (C.h i) (C.null i) (C.difference_chart i)
  refine ⟨f, fun i ↦ germ hAp (c i) (a i), hf, ?_, ?_⟩
  · intro i
    rw [hf]
    exact tendsto_nhds_unique (((continuous_coeff ∅).tendsto _).comp (ha i v)) (C.scalar_limit i)
  · intro i j
    rw [hf]
    apply tendsto_nhds_unique (((continuous_coeff {j}).tendsto _).comp (ha i v))
    change Tendsto (fun n ↦ C.d j (C.z i n)) atTop _
    simp only [C.d_z]
    exact tendsto_const_nhds

omit p [CompleteSpace K] in
theorem Ambient.products {S : Type} [CommRing S] [IsLocalRing S]
    (f : S →+* Ambient K) (z : ℕ → S) (hz : ∀ i, coeff (f (z i)) ∅ = 0)
    (hd : ∀ i j, coeff (f (z i)) {j} = if i = j then 1 else 0) :
    ¬ IsNilpotent (IsLocalRing.maximalIdeal S) := by
  have hm (i : ℕ) : z i ∈ IsLocalRing.maximalIdeal S := by
    intro hi
    exact ((hi.map f).map base).ne_zero (hz i)
  rintro ⟨n, hn⟩
  let s := Finset.range n
  have h := Ideal.prod_mem_prod (s := s) (I := fun _ ↦ IsLocalRing.maximalIdeal S)
    (x := z) (fun i _ ↦ hm i)
  rw [Finset.prod_const, Finset.card_range, hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h
  have ht := prod_top (fun i ↦ f (z i)) hz hd s
  rw [← map_prod, h, map_zero, coeff_zero] at ht
  exact zero_ne_one ht

end ScottishThirty.Graph
end
