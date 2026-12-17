module

public import LocalPerfectoid.Questions.Q09.Strict
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition
public import TauCeti.RingTheory.Huber.QuotientMapping

/-! # Uniformity of the algebraic branch quotient

Image of the integral disc is an open bounded subring of the quotient.
A constant belongs to that image exactly when an integral polynomial
evaluates to it. In particular this test needs no a priori assertion that the
relation ideal is closed. The simple-root bound now controls every
power-bounded constant, and these are dense in the power-bounded subring.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open Polynomial TauCeti TauCeti.Huber Filter Topology Pointwise

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  (b : A)

abbrev relation : Ideal (Disc A) := Ideal.span {toDisc (X - C b)}
abbrev Cut := Disc A ⧸ relation b
abbrev quotient : Disc A →+* Cut b := Ideal.Quotient.mk _
abbrev scalar : A →+* Cut b := (quotient b).comp (weightedC _ isWeightFamily_one_weight)

theorem scalar_eq (x : A) : scalar b x = quotient b (toDisc (C x)) := by
  simp [scalar, toDisc]

theorem quotient_polynomial (f : A[X]) : quotient b (toDisc f) = scalar b (f.eval b) := by
  rw [scalar_eq]
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  apply Ideal.mem_span_singleton.mpr
  exact map_dvd toDisc X_sub_C_dvd_sub_C_eval

theorem scalar_dense : DenseRange (scalar b) := by
  have hc := (QuotientRing.isOpenQuotientMap_mk (relation b)).continuous
  have hd := Ideal.Quotient.mk_surjective (I := relation b)
  refine (hd.denseRange.comp (denseRange_eval₂RingHom_weightedX isWeightFamily_one_weight)
    hc).mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨f.eval b, (quotient_polynomial b f).symm⟩

variable [IsUniform A]
variable (P : PairOfDefinition A) (hP : P.ringOfDefinition = powerBoundedSubring A)

abbrev lattice (P : PairOfDefinition A) : Subring (Disc A) :=
  (P.weighted isWeightFamily_one_weight).ringOfDefinition

omit [IsUniform A] in
include hP in
theorem polynomial_lattice (f : A[X]) :
    toDisc f ∈ lattice P ↔ ∀ i, IsPowerBounded (f.coeff i) := by
  let U : OpenAddSubgroup A := ⟨P.ringOfDefinition.toAddSubgroup, P.isOpen_ringOfDefinition⟩
  rw [lattice, PairOfDefinition.weighted_ringOfDefinition,
    PairOfDefinition.mem_weightedRingOfDefinition]
  change toDisc f ∈ tube U ↔ _
  rw [toDisc_mem]
  change (∀ i, f.coeff i ∈ P.ringOfDefinition) ↔ _
  simp only [hP, mem_powerBoundedSubring]

omit [IsUniform A] in
include hP in
theorem scalar_lattice (x : A) :
    scalar b x ∈ (lattice P).map (quotient b) ↔
      ∃ H : A[X], (∀ i, IsPowerBounded (H.coeff i)) ∧ H.eval b = x := by
  constructor
  · rintro ⟨y, hy, hx⟩
    rw [scalar_eq] at hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hx.symm)
    let U := {w : Disc A | toDisc (C x) - toDisc (X - C b) * w ∈ lattice P}
    have ho : IsOpen U := (P.weighted isWeightFamily_one_weight).isOpen_ringOfDefinition.preimage
      (continuous_const.sub (continuous_const.mul continuous_id))
    have hu : z ∈ U := by
      change toDisc (C x) - toDisc (X - C b) * z ∈ lattice P
      rw [← hz, sub_sub_cancel]
      exact hy
    obtain ⟨q, hq⟩ := (denseRange_eval₂RingHom_weightedX isWeightFamily_one_weight).exists_mem_open
      ho ⟨z, hu⟩
    refine ⟨C x - (X - C b) * q, (polynomial_lattice P hP _).mp ?_, by simp⟩
    rw [map_sub, map_mul]
    exact hq
  rintro ⟨f, hf, rfl⟩
  exact ⟨toDisc f, (polynomial_lattice P hP _).mpr hf, quotient_polynomial b f⟩

/-- Uniformity for the literal algebraic quotient with the quotient topology.
The source can be incomplete. -/
theorem uniform_cut {k : ℕ} (F : A[X]) (hF : ∀ i, IsPowerBounded (F.coeff i))
    (hk : F.coeff k = 1) (hb : F.eval b = 0) (hd : IsUnit (F.derivative.eval b)) :
    IsUniform (Cut b) := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨P, hP⟩ := isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq.mp ‹IsUniform A›
  obtain ⟨m, hm⟩ := simple_root_bound hπ F hF hk b hb hd
  let D := (lattice P).map (quotient b)
  have hq := QuotientRing.isOpenQuotientMap_mk (relation b)
  have hD : IsOpen (D : Set (Cut b)) :=
    hq.isOpenMap _ (P.weighted _).isOpen_ringOfDefinition
  have hD' : Huber.IsBounded (D : Set (Cut b)) :=
    (P.weighted _).isBounded_ringOfDefinition.image_of_isOpenMap hq.continuous.continuousAt
      hq.isOpenMap
  have hc : Continuous (scalar b) := hq.continuous.comp (continuous_weightedC _)
  let u := scalar b (π ^ m * π)
  have hu : IsUnit u := ((hπ.isUnit.pow m).mul hπ.isUnit).map _
  have hconst (x : A) (hx : IsPowerBounded (scalar b x)) : u * scalar b x ∈ D := by
    have ht : IsTopologicallyNilpotent (scalar b (π * x)) := by
      rw [mul_comm, map_mul]
      exact hx.isTopologicallyNilpotent_mul (hπ.isTopologicallyNilpotent.map hc)
    obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
      (ht.eventually (hD.eventually_mem D.zero_mem))).exists
    rw [← map_pow] at he
    obtain ⟨f, hf, hv⟩ := (scalar_lattice b P hP _).mp he
    unfold u
    rw [← map_mul, mul_assoc]
    exact (scalar_lattice b P hP _).mpr (hm _ n hn f hf hv)
  apply isUniform_iff.mpr
  refine ((isBounded_singleton (↑hu.unit⁻¹ : Cut b)).mul hD').subset ?_
  intro z hz
  have ho : IsOpen {y : Cut b | IsPowerBounded y ∧ u * (z - y) ∈ D} := by
    have hp : IsOpen {y : Cut b | IsPowerBounded y} := by
      simp only [← mem_powerBoundedSubring]
      exact isOpen_powerBoundedSubring _
    exact hp.inter (hD.preimage (continuous_const.mul (continuous_const.sub continuous_id)))
  obtain ⟨x, hx, he⟩ := (scalar_dense b).exists_mem_open ho ⟨z, hz, by simp⟩
  have hmem : u * z ∈ D := by
    simpa only [mul_sub, sub_add_cancel] using D.add_mem he (hconst x hx)
  exact ⟨_, Set.mem_singleton _, _, hmem, by simp only [← mul_assoc, hu.val_inv_mul, one_mul]⟩

/-- For a complete Hausdorff uniform Tate ring, a simple root of a
primitive integral polynomial gives a strict linear relation with
uniform algebraic quotient. -/
theorem branch_cut {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [IsUniform B] [CompleteSpace B] [T0Space B]
    {k : ℕ} (F : B[X]) (hF : ∀ i, IsPowerBounded (F.coeff i)) (hk : F.coeff k = 1)
    (y : B) (hy : F.eval y = 0) (hd : IsUnit (F.derivative.eval y)) :
    IsClosedEmbedding (fun f : Disc B ↦ toDisc (X - C y) * f) ∧ IsUniform (Cut y) :=
  ⟨closed_linear F hF hk y hy, uniform_cut y F hF hk hy hd⟩

end ScottishNine.Branch
end
