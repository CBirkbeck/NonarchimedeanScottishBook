module

public import LocalPerfectoid.Questions.Q39.PairTest
public import TauCeti.RingTheory.Affinoid.TopologicallyFiniteType
public import TauCeti.RingTheory.Affinoid.Continuity
import TauCeti.RingTheory.Affinoid.PowerBounded
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UnitBall
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Groebner
public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm
public import TauCeti.RingTheory.Huber.TopologicallyFiniteType.Coherent
public import TauCeti.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.KrullDimension.LocalRing

/-! # The coherent ring of definition of an affinoid presentation

For any algebraic Tate presentation of a complete ultrametric affinoid,
the image of the Gauss unit ball is open and bounded. It is the image of
the completed restricted series over the valuation ring and has no
torsion by the pseudouniformizer. This gives coherence without a discrete
valuation, a reducedness assumption or a norm bound on the quotient map.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts.Affinoid
open TauCeti TauCeti.Huber IsLocalRing TauCeti.ValuationSpectrum
open scoped _root_.NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 55000

/-- The valuation ring of any complete nontrivially normed ultrametric
field satisfies the hypotheses of the finite presentation theorem. -/
theorem complete_base (ϖ : 𝒪[K]) (hϖ : IsPseudoUniformizer (ϖ : K)) :
    IsCompleteRankOneBase 𝒪[K] ϖ := by
  have hv : (_root_.NormedField.valuation (K := K)).Integers 𝒪[K] :=
    Valuation.integer.integers _
  obtain ⟨h0,h1⟩ := isPseudoUniformizer_iff_norm_lt_one.mp hϖ
  have hu : ¬IsUnit ϖ := hv.norm_algebraMap_lt_one_iff.mp h1
  have hn : ϖ ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have eq : (𝒪[K] : Set K) = Metric.closedBall 0 1 :=
    Set.ext fun x ↦ Valued.integer.mem_iff_norm_le_one.trans mem_closedBall_zero_iff.symm
  refine ⟨ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mpr ⟨?_,?_⟩,
    hn,hu,?_,hv.isAdicComplete_span_singleton h1⟩
  · intro h
    obtain ⟨a,ha⟩ := h.mul_inv_cancel hn
    exact hu (IsUnit.of_mul_eq_one a ha)
  · exact fun x hx _ hy ↦ hv.mem_radical_span_singleton_of_norm_lt_one
      (hv.norm_algebraMap_lt_one_iff.mpr ((mem_maximalIdeal _).mp hy)) hx
  exact (𝒪[K]).isAdic_span_singleton_of_isOpen_of_isBounded
    (by rw [eq]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero)
    (by rw [eq]; exact isBounded_closedBall_zero _) hϖ ϖ.property

abbrev Tate (K : Type) [NormedField K] [IsUltrametricDist K] (d : ℕ) :=
  _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin d ↦ 1)

variable {d : ℕ} (q : Tate K d →ₐ[K] B)

/-- The image of the integral Tate algebra in the given affinoid. -/
def model : Subring B :=
  (Subring.unitClosedBall (Tate K d)).map q.toRingHom

section Algebra
omit [IsUltrametricDist B] [CompleteSpace B]

omit [CompleteSpace K] in
theorem mem_model (b : B) : b ∈ model q ↔ ∃ a : Tate K d, ‖a‖ ≤ 1 ∧ q a = b := by
  simp only [model,Subring.mem_map,Subring.mem_unitClosedBall,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]

/-- The integral Gauss presentation via the completed restricted series. -/
def gaussIntegral (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (d : ℕ) :
    restrictedMvPowerSeriesCompletion d 𝒪[K] ≃+* Subring.unitClosedBall (Tate K d) :=
  restrictedMvPowerSeriesCompletionGaussAlgEquiv.toRingEquiv.trans
    TauCeti.MvPowerSeries.restrictedIntegerEquiv

theorem gaussIntegral_const (a : 𝒪[K]) :
    (gaussIntegral K d (algebraMap 𝒪[K] _ a)).val = algebraMap K (Tate K d) (a : K) := by
  let e := restrictedMvPowerSeriesCompletionGaussAlgEquiv (n := d) (R := 𝒪[K])
  change (TauCeti.MvPowerSeries.restrictedIntegerEquiv (e (algebraMap 𝒪[K] _ a))).val = _
  rw [e.commutes]
  apply Subtype.ext
  apply _root_.MvPowerSeries.ext
  intro t
  rw [TauCeti.MvPowerSeries.coeff_restrictedIntegerEquiv]
  simp [Tate,_root_.MvPowerSeries.coeff_C]
  split <;> rfl

def integralMap : restrictedMvPowerSeriesCompletion d 𝒪[K] →+* model q :=
  (q.toRingHom.comp ((Subring.unitClosedBall (Tate K d)).subtype.comp
    (gaussIntegral K d).toRingHom)).codRestrict _ fun z ↦
      ⟨_,(gaussIntegral K d z).property,rfl⟩

theorem integralMap_surjective : Function.Surjective (integralMap q) := by
  rintro ⟨b,hb⟩
  obtain ⟨a,ha,rfl⟩ := (mem_model q b).mp hb
  obtain ⟨z,hz⟩ := (gaussIntegral K d).surjective ⟨a,Subring.mem_unitClosedBall.mpr ha⟩
  refine ⟨z,Subtype.ext ?_⟩
  change q (gaussIntegral K d z).val = q a
  rw [hz]

def coeff : 𝒪[K] →+* model q := (integralMap q).comp (algebraMap 𝒪[K] _)

theorem coeff_apply (a : 𝒪[K]) :
    (coeff q a : B) = algebraMap K B (a : K) := by
  change q (gaussIntegral K d (algebraMap 𝒪[K] _ a)).val = _
  rw [gaussIntegral_const,q.commutes]

theorem pseudo {ϖ : 𝒪[K]} (hϖ : IsPseudoUniformizer (ϖ : K)) :
    IsPseudoUniformizer (coeff q ϖ : B) := by
  rw [coeff_apply]
  exact hϖ.map (continuous_algebraMap K B)

theorem coherent {ϖ : 𝒪[K]} (hϖ : IsPseudoUniformizer (ϖ : K)) :
    IsCoherentRing (model q) := by
  have := complete_base ϖ hϖ
  let := (coeff q).toAlgebra
  let p : restrictedMvPowerSeriesCompletion d 𝒪[K] →ₐ[𝒪[K]] model q :=
    { toRingHom := integralMap q
      commutes' := fun _ ↦ rfl }
  have ht : Submodule.torsionBy 𝒪[K] (model q) ϖ = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    rw [Submodule.mem_torsionBy_iff,Algebra.smul_def] at hz
    apply (Submodule.mem_bot _).mpr
    apply Subtype.ext
    apply (pseudo q hϖ).isUnit.mul_right_inj.mp
    rw [Subring.coe_zero,mul_zero]
    exact congrArg Subtype.val hz
  have ha := isAdmissibleAlgebra_of_torsionBy_eq_bot ϖ p (integralMap_surjective q) ht
  exact IsTopologicallyFinitePresentation.isCoherentRing ϖ ha.isTopologicallyFinitePresentation

end Algebra

variable (hq : Function.Surjective q)

omit [CompleteSpace K] [IsUltrametricDist B] [CompleteSpace B] in
include hq in
theorem affinoid : IsAffinoidAlgebra K B := (isAffinoidAlgebra_iff K B).mpr ⟨d,q,hq⟩

include hq in
theorem continuous : Continuous q := by
  have := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K)
    (c := fun _ : Fin d ↦ 1)
  exact (affinoid q hq).continuous_algHom q

def linear : Tate K d →L[K] B := ⟨q.toLinearMap,continuous q hq⟩

include hq in
theorem isOpen_model : IsOpen (model q : Set B) := by
  have ho := (linear q hq).isOpenMap hq
  have he : (model q : Set B) = linear q hq '' Metric.closedBall 0 1 := by
    ext b
    change b ∈ model q ↔ _
    rw [mem_model]
    simp only [Set.mem_image,mem_closedBall_zero_iff]
    rfl
  rw [he]
  exact ho _ (IsUltrametricDist.isOpen_closedBall _ one_ne_zero)

include hq in
theorem bounded_model : Huber.IsBounded (model q : Set B) := by
  refine (isBounded_closedBall_zero ‖linear q hq‖).subset ?_
  intro b hb
  obtain ⟨a,ha,rfl⟩ := (mem_model q b).mp hb
  exact mem_closedBall_zero_iff.mpr (((linear q hq).le_opNorm a).trans
    (mul_le_of_le_one_right (norm_nonneg _) ha))

variable {ϖ : 𝒪[K]} (hϖ : IsPseudoUniformizer (ϖ : K))

/-- The pair of definition with ring the image of the integral Gauss
algebra and principal ideal generated by the given pseudouniformizer. -/
def pair : PairOfDefinition B :=
  PairOfDefinition.ofIsPseudoUniformizer (model q) (isOpen_model q hq) (bounded_model q hq)
    (pseudo q hϖ) (coeff q ϖ).property

theorem pair_eq : (pair q hq hϖ).ringOfDefinition = model q := by
  rw [pair,PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition]

theorem pair_le : (pair q hq hϖ).ringOfDefinition ≤ model q := (pair_eq q hq hϖ).le

include hq in
theorem powerBounded : ∀ ⦃a : B⦄, a ∈ model q → IsPowerBounded a :=
  fun _ ha ↦ (bounded_model q hq).isPowerBounded_of_mem ha

theorem isSheaf : (Integral.sections (pair q hq hϖ) (model q)).IsSheaf := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := (affinoid q hq).isStronglyNoetherian
  exact Integral.sheaf _ (pair_le q hq hϖ) (powerBounded q hq)

abbrev H (k : ℕ) :=
  Integral.H (powerBounded q hq) (pair_le q hq hϖ) (isSheaf q hq hϖ) k

include hq in
/-- The integral closure of the chosen ring of definition is the canonical
plus ring, including when the affinoid has nilpotents. -/
theorem closure_model : (integralClosure (model q) B).toSubring = powerBoundedSubring B := by
  ext b
  change IsIntegral (model q) b ↔ _
  rw [mem_powerBoundedSubring, (affinoid q hq).isPowerBounded_iff_supSeminorm_le_one]
  exact q.isIntegral_map_unitClosedBall_iff_supSeminorm_le_one hq

include hq in
theorem spa_model : spa (model q) = spa (powerBoundedSubring B) := by
  rw [← closure_model q hq,spa_integralClosure]

/-- Starting only with an affinoid algebra, select a coherent open
bounded presentation ring for the canonical adic spectrum, with all the
hypotheses needed for integral comparison. -/
theorem exists_model (hB : IsAffinoidAlgebra K B) :
    IsTateRing B ∧ IsStronglyNoetherian B ∧
      ∃ (R : Subring B) (P : PairOfDefinition B) (π : R),
        IsCoherentRing R ∧ P.ringOfDefinition = R ∧
        (∀ ⦃a : B⦄, a ∈ R → IsPowerBounded a) ∧
        IsOpen (R : Set B) ∧ Huber.IsBounded (R : Set B) ∧
        IsPseudoUniformizer (π : B) ∧ (Integral.sections P R).IsSheaf ∧
        (integralClosure R B).toSubring = powerBoundedSubring B ∧
        spa R = spa (powerBoundedSubring B) := by
  obtain ⟨n,p,hp⟩ := (isAffinoidAlgebra_iff K B).mp hB
  obtain ⟨c,hc⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  let t : 𝒪[K] := ⟨c,Valued.integer.mem_iff_norm_le_one.mpr
    (isPseudoUniformizer_iff_norm_lt_one.mp hc).2.le⟩
  have ht : IsPseudoUniformizer (t : K) := hc
  exact ⟨IsTateRing.of_normedAlgebra K B,hB.isStronglyNoetherian,
    model p,pair p hp ht,coeff p t,coherent p ht,pair_eq p hp ht,powerBounded p hp,
    isOpen_model p hp,bounded_model p hp,pseudo p ht,isSheaf p hp ht,
    closure_model p hp,spa_model p hp⟩

end ScottishThirtyNine.Charts.Affinoid
end
