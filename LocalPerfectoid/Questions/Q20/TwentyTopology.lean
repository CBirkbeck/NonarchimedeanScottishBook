module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Perfectoid.PerfectRing
public import Mathlib.RingTheory.Localization.Integral
public import LocalPerfectoid.Shared.PerfectPolyCompletion

/-!
# The uniform completion of an integral extension

For a pseudo-uniformizer w and an integral A-algebra B we give B its
Tate topology with ring of definition the integral closure of A° in B.
In particular the construction does not require a chosen finite set of
generators of a seminormalization.
-/

@[expose] public section
noncomputable section

namespace ScottishTwenty

open TauCeti.Huber TauCeti.Perfectoid UniformSpace Topology
open scoped nonZeroDivisors

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] (B : Type) [CommRing B] [Algebra A B]

abbrev plus (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] (B : Type) [CommRing B] [Algebra A B] :=
  integralClosure (powerBoundedSubring A) B

abbrev parameter (w : powerBoundedSubring A) : plus A B :=
  algebraMap (powerBoundedSubring A) (plus A B) w

theorem exists_parameter (A : Type) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] :
    ∃ w : powerBoundedSubring A, IsPseudoUniformizer (w : A) := by
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  exact ⟨⟨w, mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent
    hw.isTopologicallyNilpotent)⟩,hw⟩

variable [Algebra.IsIntegral A B] (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))

theorem localize (hw : IsPseudoUniformizer (w : A)) :
    IsLocalization.Away (parameter B w) B := by
  have : IsLocalization.Away w A :=
    (powerBoundedSubring A).isLocalizationAway_of_isOpen (isOpen_powerBoundedSubring A)
      w hw.isTopologicallyNilpotent hw.isUnit
  refine IsLocalization.Away.mk _ (hw.isUnit.map (algebraMap A B)) ?_ ?_
  · intro b
    obtain ⟨⟨_,n,rfl⟩, hn⟩ := (Algebra.IsIntegral.isIntegral (R := A) b
      ).exists_multiple_integral_of_isLocalization (Submonoid.powers w) b
    rw [Submonoid.smul_def,Algebra.smul_def,map_pow] at hn
    refine ⟨n,⟨_,hn⟩,?_⟩
    exact mul_comm _ _
  · intro a b h
    exact ⟨0, congrArg (_ * ·) (Subtype.ext h)⟩

/-- Uniformity before completion and perfectoidness of the separated
completion, using the actual localization topology on B. -/
def PerfectoidCompletion (p : ℕ) [Fact p.Prime] (hw : IsPseudoUniformizer (w : A)) : Prop :=
  letI := localize B w hw
  letI : UniformSpace B := awayUniformSpace (parameter B w) B
  letI : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  letI : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  letI : IsTateRing B := isTateRing_of_hasBasis (hasBasis_nhds_zero_awayTopology
    (π := parameter B w) (A := B))
  IsUniform B ∧ IsPerfectoidTateRing p (Completion B)

theorem perfectoidCompletion_of_perfect (p : ℕ) [hp : Fact p.Prime] [CharP A p]
    [PerfectRing (plus A B) p] (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have basis := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis basis
  let i := algebraMap (plus A B) B
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  have hu := isPseudoUniformizer_algebraMap_of_hasBasis basis
  have reg : parameter B w ∈ (plus A B)⁰ :=
    mem_nonZeroDivisors_of_injective hi hu.isUnit.mem_nonZeroDivisors
  have hpf : Function.Bijective (fun x : plus A B => x ^ p) :=
    PerfectRing.bijective_frobenius
  have root (x : plus A B) (h : parameter B w ^ p ∣ x ^ p) : parameter B w ∣ x := by
    obtain ⟨t, ht⟩ := h
    obtain ⟨r, rfl⟩ := hpf.surjective t
    exact ⟨r,hpf.injective (by rw [mul_pow]; exact ht)⟩
  refine ⟨isUniform_of_dvd_of_pow_dvd_pow basis hp.out.one_lt reg root,
    LocalPerfectoid.PerfectPoly.completion_perfectoid i hi
      (isOpen_range_algebraMap_of_hasBasis basis) (isBounded_range_algebraMap_of_hasBasis basis)
      hu ?_ ?_ root⟩
  · have hz : (p : plus A B) = 0 := by
      apply hi
      rw [map_natCast,map_zero,← map_natCast (algebraMap A B),CharP.cast_eq_zero,map_zero]
    exact hz.symm ▸ dvd_zero _
  · intro x
    obtain ⟨r, hr⟩ := hpf.surjective x
    rw [show x = r ^ p from hr.symm]
    exact ⟨r,by rw [sub_self]; exact dvd_zero _⟩

end ScottishTwenty
