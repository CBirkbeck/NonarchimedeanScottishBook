module
public import LocalPerfectoid.Questions.Q40.GoodReduction
public import LocalPerfectoid.Questions.Q40.Smooth
public import LocalPerfectoid.Questions.Q20.IntegralRadical
public import TauCeti.RingTheory.Perfectoid.Away
public import Mathlib.RingTheory.Flat.TorsionFree

/-! # Perfectoid generic fibres of smooth integral towers

The geometric input to the application is factorization through relative
Frobenius on the special fibre. It is enough that this hold eventually
for each function. No choice of roots on finite levels is part of the data.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.GoodReduction
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped nonZeroDivisors

/-- The generic fibre uses the actual localization topology of the integral model. -/
def PerfectoidFibre (p : ℕ) [Fact p.Prime] (D : Type) [CommRing D] : Prop :=
  let A := Localization.Away (p : D)
  letI : UniformSpace A := awayUniformSpace (p : D) A
  letI : IsUniformAddGroup A := isUniformAddGroup_awayUniformSpace (π := (p : D))
  letI : IsTopologicalRing A := isTopologicalRing_awayTopology (π := (p : D))
  letI : IsTateRing A := isTateRing_of_hasBasis
    (hasBasis_nhds_zero_awayTopology (π := (p : D)) (A := A))
  ∃ (_ : CompleteSpace A) (_ : T2Space A), IsPerfectoidTateRing p A

theorem fibre (p : ℕ) [hp : Fact p.Prime] (D : Type) [CommRing D]
    [IsIntegralPerfectoid p D] (hr : (p : D) ∈ D⁰) : PerfectoidFibre p D := by
  let A := Localization.Away (p : D)
  let : UniformSpace A := awayUniformSpace (p : D) A
  let : IsUniformAddGroup A := isUniformAddGroup_awayUniformSpace (π := (p : D))
  let : IsTopologicalRing A := isTopologicalRing_awayTopology (π := (p : D))
  have h := hasBasis_nhds_zero_awayTopology (π := (p : D)) (A := A)
  let : IsTateRing A := isTateRing_of_hasBasis h
  have hcomplete := completeSpace_of_hasBasis h hr
  have hsep := t2Space_of_hasBasis h hr
  refine ⟨hcomplete, hsep, ?_⟩
  obtain ⟨v, hv⟩ := ScottishTwenty.IntegralGlue.root_parameter p D D 1
  rw [pow_one] at hv
  have hd := (dvd_pow_self v hp.out.ne_zero).trans hv.dvd
  have hreg : v ∈ D⁰ := by
    obtain ⟨c, hc⟩ := hd
    rw [hc] at hr
    exact (mul_mem_nonZeroDivisors.mp hr).1
  have : IsAdicComplete (Ideal.span {v} ^ p) D := by
    rw [Ideal.span_singleton_pow]
    exact IsAdicComplete.span_singleton_of_dvd hv.symm.dvd
  have : IsAdicComplete (Ideal.span {v}) D := IsAdicComplete.of_pow hp.out.ne_zero
  have : IsLocalization.Away v A :=
    IsLocalization.Away.of_dvd_pow_of_dvd_pow (m := 1) (by simpa using hd) hv.symm.dvd
  exact isPerfectoidTateRing_of_bijective_frobeniusModPow
    (hasBasis_awayNhd_of_pow_associated h hp.out.ne_zero hv.symm) hreg
    (IsIntegralPerfectoid.frobeniusModPow_bijective hv.dvd)

/-- An elementwise condition on the special fibres of smooth charts over a
p-torsion-free integral perfectoid base. In particular every transition may
be a relative Frobenius followed geometrically by an arbitrary map. -/
theorem smooth_tower (p : ℕ) [hp : Fact p.Prime] (R : Type) [CommRing R]
    [IsIntegralPerfectoid p R] (hr : (p : R) ∈ R⁰)
    (B : ℕ → Type) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] [∀ i, Algebra.Smooth R (B i)]
    (σ : ∀ i j : ℕ, i ≤ j → B i →+* B j) [DirectedSystem B (σ · · ·)]
    (hc : ∀ i j h r, σ i j h (algebraMap R (B i) r) = algebraMap R (B j) r)
    (hs : ∀ i (x : B i), ∃ (j : ℕ) (h : i ≤ j),
      Ideal.Quotient.mk (Ideal.span {(p : B j)}) (σ i j h x) ∈
        Algebra.adjoin R (Set.range fun z : B j ⧸ Ideal.span {(p : B j)} ↦ z ^ p)) :
    let D := AdicCompletion (Ideal.span {(p : DirectLimit B σ)}) (DirectLimit B σ)
    IsIntegralPerfectoid p D ∧ PerfectoidFibre p D := by
  have hb (i) : (p : B i) ∈ (B i)⁰ := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x hx
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B i) hr
    change (p : R) • x = (p : R) • (0 : B i)
    rw [smul_zero, Algebra.smul_def, map_natCast, mul_comm]
    exact hx
  obtain ⟨v, hv⟩ := ScottishTwenty.IntegralGlue.root_parameter p R R 1
  rw [pow_one] at hv
  have hD := perfectoid p R v hv B σ (fun i j h ↦ hc i j h v) hb
    (fun _ ↦ smooth_integral p v hv) (by
      intro i x
      obtain ⟨j, h, hj⟩ := hs i x
      exact ⟨j, h, (adjoin_mod p R _).mpr hj⟩)
  refine ⟨hD, fibre p _ ?_⟩
  rw [← map_natCast (algebraMap (DirectLimit B σ) (AdicCompletion _ _))]
  exact isRegular_iff_mem_nonZeroDivisors.mp
    (isRegular_iff_mem_nonZeroDivisors.mpr (regular σ p hb)).adicCompletion

end ScottishForty.GoodReduction
end
