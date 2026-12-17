module

public import LocalPerfectoid.Questions.Q21.TwentyOneCompletion
public import TauCeti.RingTheory.Affinoid.PowerBounded
import TauCeti.RingTheory.Affinoid.Integral.Basic
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RingTheory.Affinoid.QuotientNorm
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

/-! # Clopen cuts in Banach algebras with dense algebraic elements

Rational inequalities on such algebras can be tested after perturbing
to a finite-dimensional subalgebra. The complementary inverse is
topologically nilpotent in the original Banach topology. No uniform
bound on all the finite-dimensional idempotents is needed.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Clopen

open TauCeti TauCeti.Huber Filter Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {D : Type} [NormedCommRing D] [IsUltrametricDist D]

def Split {T : Type} [CommRing T] [TopologicalSpace T] (x : T) : Prop :=
  ∃ e y : T, IsIdempotentElem e ∧ IsPowerBounded e ∧ IsPowerBounded (e * x) ∧
    y * x = 1 - e ∧ e * y = 0 ∧ IsTopologicallyNilpotent y

section Finite

variable (K) [NormedAlgebra K D] [Module.Finite K D]

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist D] in
theorem cutoff (x : D) :
    ∃ e : D, IsIdempotentElem e ∧ ∀ z : MaximalSpectrum D,
      (pointNorm K z x ≤ 1 → 1 - e ∈ z.asIdeal) ∧ (1 < pointNorm K z x → e ∈ z.asIdeal) := by
  have : IsArtinianRing D := IsArtinianRing.of_finite K D
  let U := {p : PrimeSpectrum D |
    pointNorm K (⟨p.asIdeal, IsArtinianRing.isMaximal_of_isPrime _⟩ : MaximalSpectrum D) x ≤ 1}
  obtain ⟨e, he, hU⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (isClopen_discrete U)
  refine ⟨e, he, fun z ↦ ?_⟩
  have hz : pointNorm K z x ≤ 1 ↔ e ∉ z.asIdeal := by
    change z.toPrimeSpectrum ∈ U ↔ _
    rw [hU]
    exact PrimeSpectrum.mem_basicOpen e _
  constructor
  · intro h
    have hzero : e * (1 - e) ∈ z.asIdeal := by
      rw [mul_sub, he.eq, mul_one, sub_self]
      exact z.asIdeal.zero_mem
    exact (z.isMaximal.isPrime.mem_or_mem hzero).resolve_left (hz.mp h)
  exact fun h ↦ not_not.mp (fun h' ↦ h.not_ge (hz.mpr h'))

variable [CompleteSpace D]

include K in
theorem finite_split (x : D) : Split x := by
  have hD : IsAffinoidAlgebra K D := isAffinoidAlgebra_self.of_finite
  obtain ⟨e, he, hz⟩ := cutoff K x
  let q := e + (1 - e) * x
  have hu : IsUnit q := by
    rw [hD.isUnit_iff_forall_pointNorm_ne_zero]
    intro z
    rw [Ne, hD.pointNorm_eq_zero_iff]
    intro h
    rcases le_or_gt (pointNorm K z x) 1 with hx | hx
    · have hez : e ∈ z.asIdeal := by
        simpa only [q, add_sub_cancel_right] using
          z.asIdeal.sub_mem h (Ideal.mul_mem_right x _ ((hz z).1 hx))
      apply z.isMaximal.ne_top
      rw [Ideal.eq_top_iff_one]
      simpa using z.asIdeal.add_mem ((hz z).1 hx) hez
    · have hez := (hz z).2 hx
      have h' : x ∈ z.asIdeal := by
        have ht := z.asIdeal.sub_mem (z.asIdeal.add_mem h (Ideal.mul_mem_right x _ hez)) hez
        rwa [show q + e * x - e = x from by dsimp [q]; ring] at ht
      rw [hD.pointNorm_eq_zero_iff.mpr h'] at hx
      exact (zero_lt_one.trans hx).false
  let y := (↑hu.unit⁻¹ : D) * (1 - e)
  have ey : e * y = 0 := by
    dsimp [y]
    rw [mul_left_comm, mul_sub, he.eq, mul_one, sub_self, mul_zero]
  have yx : y * x = 1 - e := by
    have h : y * q = 1 - e := by
      dsimp [y]
      rw [mul_right_comm, hu.val_inv_mul, one_mul]
    unfold q at h
    rwa [mul_add, mul_comm y e, ey, zero_add, ← mul_assoc, mul_sub, mul_one, mul_comm y e, ey,
      sub_zero] at h
  have pe : IsPowerBounded e := by
    rw [hD.isPowerBounded_iff_forall_pointNorm_le_one]
    intro z
    rcases le_or_gt (pointNorm K z x) 1 with hx | hx
    · exact (pointNorm_eq_of_sub_mem ((hz z).1 hx)).symm.le.trans (pointNorm_one.le)
    rw [hD.pointNorm_eq_zero_iff.mpr ((hz z).2 hx)]
    exact zero_le_one
  refine ⟨e, y, he, pe, ?_, yx, ey, ?_⟩
  · rw [hD.isPowerBounded_iff_forall_pointNorm_le_one]
    intro z
    rw [hD.pointNorm_mul]
    rcases le_or_gt (pointNorm K z x) 1 with hx | hx
    · exact (mul_le_of_le_one_right (pointNorm_nonneg _) hx).trans
        (hD.isPowerBounded_iff_forall_pointNorm_le_one.mp pe z)
    rw [hD.pointNorm_eq_zero_iff.mpr ((hz z).2 hx), zero_mul]
    exact zero_le_one
  rw [hD.isTopologicallyNilpotent_iff_forall_pointNorm_lt_one]
  intro z
  rcases le_or_gt (pointNorm K z x) 1 with hx | hx
  · rw [hD.pointNorm_eq_zero_iff.mpr (Ideal.mul_mem_left _ _ ((hz z).1 hx) : y ∈ z.asIdeal)]
    exact zero_lt_one
  have ht : pointNorm K z y * pointNorm K z x = 1 := by
    rw [← hD.pointNorm_mul, yx, ← pointNorm_one (K := K) (x := z)]
    exact pointNorm_eq_of_sub_mem (by
      rw [sub_right_comm, sub_self, zero_sub]
      exact z.asIdeal.neg_mem ((hz z).2 hx))
  by_contra! h
  exact hx.not_ge ((le_mul_of_one_le_left (pointNorm_nonneg _) h).trans ht.le)

end Finite

theorem Split.map {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsTateRing D]
    {x : D}
    (hx : Split x) (ρ : D →+* E) (hρ : Continuous ρ) : Split (ρ x) := by
  obtain ⟨e, y, he, pe, px, hy, ey, py⟩ := hx
  obtain ⟨p, hp⟩ := IsTateRing.exists_isPseudoUniformizer (A := D)
  refine ⟨ρ e, ρ y, he.map ρ, pe.map_of_isPseudoUniformizer hp hρ.continuousAt, ?_, ?_, ?_,
    py.map hρ⟩
  · rw [← map_mul]
    exact px.map_of_isPseudoUniformizer hp hρ.continuousAt
  · rw [← map_mul, hy, map_sub, map_one]
  rw [← map_mul, ey, map_zero]

section General

variable {T : Type} [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    [Algebra K T] [ContinuousSMul K T]

theorem finite_image {F : Type} [CommRing F] [Algebra K F] [Module.Finite K F]
    (φ : F →ₐ[K] T) (a : F) : Split (φ a) := by
  have hF : IsAffinoidAlgebra K F := isAffinoidAlgebra_self.of_finite
  let := hF.residueNormedCommRing
  let := hF.residueNormedAlgebra
  have := hF.completeSpace_residueNormedCommRing
  have := hF.isUltrametricDist_residueNormedCommRing
  have : IsTateRing F := IsTateRing.of_normedAlgebra K F
  have hφ : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  exact (finite_split K a).map φ.toRingHom hφ

include K in
theorem of_integral {a : T} (ha : IsIntegral K a) : Split a := by
  let F := Algebra.adjoin K ({a} : Set T)
  have : Module.Finite K F := Algebra.finite_adjoin_simple_of_isIntegral ha
  exact finite_image F.val ⟨a, Algebra.self_mem_adjoin_singleton K a⟩

end General

section Perturb

variable {E : Type} [CommRing E] [UniformSpace E] [IsTopologicalRing E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] [IsHuberRing E]

theorem inverse {z : E} (hz : IsTopologicallyNilpotent z) :
    ∃ b, b * (1 - z) = 1 ∧ IsPowerBounded b := by
  refine ⟨_, hz.summable_pow.tsum_pow_mul_one_sub, ?_⟩
  apply mem_powerBoundedSubring.mp
  have h := (powerBoundedSubring E).toAddSubgroup.isClosed_of_isOpen (isOpen_powerBoundedSubring E)
  apply h.mem_of_tendsto hz.summable_pow.hasSum
  exact Eventually.of_forall fun s ↦ (powerBoundedSubring E).sum_mem
    (fun n _ ↦ (powerBoundedSubring E).pow_mem
      (mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent hz)) n)

/-- Perturbing by a small amount preserves a binary split. -/
theorem Split.perturb {a x : E} (ha : Split a) (hs : IsPowerBounded (a - x)) :
    Split x := by
  obtain ⟨e, y, he, pe, pa, hy, ey, py⟩ := ha
  obtain ⟨b, hb, pb⟩ := inverse (hs.isTopologicallyNilpotent_mul py)
  refine ⟨e, b * y, he, pe, ?_, ?_, ?_, pb.isTopologicallyNilpotent_mul py⟩
  · rw [show e * x = e * a - e * (a - x) from by ring]
    exact mem_powerBoundedSubring.mp ((powerBoundedSubring E).sub_mem
      (mem_powerBoundedSubring.mpr pa) (mem_powerBoundedSubring.mpr (pe.mul hs)))
  · have eq : y * x = (1 - (a - x) * y) * (1 - e) := by
      calc
        _ = y * a - (a - x) * y := by ring
        _ = _ := by
          rw [hy, sub_mul 1 _ (1 - e), one_mul, mul_sub ((a - x) * y), mul_one,
            mul_assoc (a - x) y e, mul_comm y e, ey, mul_zero, sub_zero]
    rw [mul_assoc, eq, ← mul_assoc, hb, one_mul]
  rw [mul_left_comm, ey, mul_zero]

/-- In a Banach K-algebra with dense algebraic elements, every binary
Laurent inequality splits by an idempotent. -/
theorem of_dense [Algebra K E] [ContinuousSMul K E]
    (hd : Dense (integralClosure K E : Set E)) (x : E) : Split x := by
  have ho := (isOpen_powerBoundedSubring E).preimage (continuous_id.sub (continuous_const (y := x)))
  obtain ⟨a, hax, ha⟩ := (hd.inter_open_nonempty _ ho
    ⟨x, show x - x ∈ powerBoundedSubring E by
      rw [sub_self]; exact (powerBoundedSubring E).zero_mem⟩)
  exact (of_integral (K := K) (T := E) ha).perturb (mem_powerBoundedSubring.mp hax)

end Perturb

end ScottishTwentyOne.Clopen

namespace ScottishTwentyOne.Gauss

open TauCeti TauCeti.Huber Filter Topology Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {p : ℕ} [hp : Fact p.Prime] {c : K} [hc : Fact (‖c‖ < 1)]
    {E : Type} [CommRing E] [UniformSpace E] [IsTopologicalRing E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] [IsHuberRing E]

omit [CompleteSpace K] [IsTopologicalRing E] [IsUniformAddGroup E] [CompleteSpace E]
  [T0Space E] [IsHuberRing E] in
theorem fibre_dense (ρ : B p c →+* E) (hρ : Continuous ρ) (hd : DenseRange ρ)
    (hz : ρ (Z p c 0) = 0) :
    letI := (ρ.comp (scalar p c)).toAlgebra
    Dense (integralClosure K E : Set E) := by
  let := (ρ.comp (scalar p c)).toAlgebra
  have hi : ∀ i, IsIntegral K (ρ (Z p c i)) := by
    intro i
    induction i with
    | zero => rw [hz]; exact isIntegral_zero
    | succ i ih =>
      let M := integralClosure K E
      let a : M := ⟨ρ (Z p c i), ih⟩
      let b : M := algebraMap K M c
      apply isIntegral_trans (A := integralClosure K E)
      refine ⟨X ^ p - (C b * X + C a), ?_, ?_⟩
      · apply monic_X_pow_sub
        refine (degree_add_le ..).trans_lt ((max_le (degree_C_mul_X_le _)
           (degree_C_le.trans zero_le_one)).trans_lt ?_)
        exact_mod_cast hp.out.one_lt
      · rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, eval₂_C]
        change ρ (Z p c (i + 1)) ^ p - (ρ (scalar p c c) * ρ (Z p c (i + 1)) + ρ (Z p c i)) = 0
        have h := congrArg ρ (transition_Z p c i)
        rw [map_sub, map_pow, map_mul] at h
        rw [← h]; ring
  have hs : Subring.closure (Set.range (scalar p c) ∪ Set.range (Z p c)) ≤
      (integralClosure K E).toSubring.comap ρ := by
    apply Subring.closure_le.mpr
    rintro _ (⟨t, rfl⟩ | ⟨i, rfl⟩)
    · exact isIntegral_algebraMap (R := K) (A := E) (x := t)
    exact hi i
  apply (hd.dense_image hρ (dense_Z p c)).mono
  rintro _ ⟨a, ha, rfl⟩
  exact hs ha

/-- Every complete Hausdorff dense image of the closed fibre of the Gauss
tower has split Laurent inequalities. This does not require any reducedness
or uniformity of the fibre. -/
theorem split_fibre (ρ : B p c →+* E) (hρ : Continuous ρ) (hd : DenseRange ρ)
    (hz : ρ (Z p c 0) = 0) (x : E) : Clopen.Split x := by
  let := (ρ.comp (scalar p c)).toAlgebra
  have ha : Continuous (algebraMap K E) := hρ.comp (scalar_continuous p c)
  have : ContinuousSMul K E := ⟨by
    change Continuous (fun q : K × E ↦ q.1 • q.2)
    simp only [Algebra.smul_def]
    exact (ha.comp continuous_fst).mul continuous_snd⟩
  apply Clopen.of_dense (K := K)
  exact fibre_dense ρ hρ hd hz

end ScottishTwentyOne.Gauss
end
