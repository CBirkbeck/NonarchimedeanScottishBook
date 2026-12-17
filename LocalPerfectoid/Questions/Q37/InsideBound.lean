module

public import LocalPerfectoid.Questions.Q20.LaurentUniversal
public import TauCeti.RingTheory.Huber.NoetherianType.Quotient
public import TauCeti.RingTheory.Huber.NoetherianType.Tate
public import TauCeti.RingTheory.Huber.StableUniform

/-! A divisibility test forced by stable uniformity. -/

@[expose] public section
noncomputable section
namespace ScottishThirtySeven.Ramified

open TauCeti TauCeti.Huber Filter Topology UniformSpace ScottishTwenty.Shell
open scoped Uniformity

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [T2Space A] [CompleteSpace A]
  [IsStronglyNoetherian A]

/-- If the inside chart is uniform, passing to the quotient by the numerator
kills every element approximable by its multiples in this power sense. -/
theorem dvd_of_inside {B : Type} [CommRing B] [TopologicalSpace B]
    [NonarchimedeanRing B] [IsUniform B] (u : Aˣ)
    (hu : IsTopologicallyNilpotent (u : A)) (x y : A)
    (j : A →+* B) (hj : Inside (x * ↑u⁻¹) j)
    (m : ℕ) (hm : m ≠ 0)
    (h : ∀ n : ℕ, ∃ a b : A, IsPowerBounded b ∧ (y - x * a) ^ m = (x ^ n) ^ m * b) :
    x ∣ y := by
  let I : Ideal A := Ideal.span {x}
  have : IsNoetherianType A := isNoetherianType_iff_isStronglyNoetherian.mpr inferInstance
  let _ : UniformSpace (A ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (A ⧸ I) := isUniformAddGroup_of_addCommGroup
  obtain ⟨hc, ht⟩ := IsNoetherianType.completeSpace_quotient I
  have hx : Ideal.Quotient.mk I x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨k, ⟨hk, he⟩, _⟩ := hj.2.2 (A ⧸ I) (Ideal.Quotient.mk I)
    (QuotientRing.isOpenQuotientMap_mk I).continuous (by
      rw [map_mul, hx, zero_mul]; exact isPowerBounded_zero)
  choose a b hb hpow using h
  let z (n : ℕ) := j ((y - x * a n) * (↑u⁻¹ : A) ^ n)
  have hz (n : ℕ) : IsPowerBounded (z n) := by
    apply (isPowerBounded_pow_iff hm).mp
    have heq : z n ^ m = ((j (x * ↑u⁻¹)) ^ n) ^ m * j (b n) := by
      simp only [z, ← map_pow, ← map_mul]
      rw [mul_pow, hpow, mul_pow (x : A), mul_pow, mul_right_comm]
    rw [heq]
    exact ((hj.2.1.pow n).pow m).mul ((hb n).map_of_isTateRing hj.1.continuousAt)
  have hlim : Tendsto (fun n : ℕ ↦ j u ^ n * z n) atTop (𝓝 0) :=
    IsUniform.isBounded_powerBoundedSubring.tendsto_mul (hu.map hj.1)
      (Eventually.of_forall fun n ↦ mem_powerBoundedSubring.mpr (hz n))
  have hzero : Tendsto (fun _ : ℕ ↦ Ideal.Quotient.mk I y) atTop (𝓝 0) := by
    have hv := (hk.tendsto _).comp hlim
    rw [map_zero] at hv
    apply hv.congr
    intro n
    simp only [Function.comp_apply, z, ← map_pow, ← map_mul]
    rw [mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one,
      ← RingHom.comp_apply, he, map_sub, map_mul, hx, zero_mul, sub_zero]
  exact Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (tendsto_nhds_unique tendsto_const_nhds hzero))

/-- A necessary condition for stable uniformity of a strongly noetherian Tate ring. -/
theorem dvd_of_stable [IsStablyUniform A] (x y : A) (m : ℕ) (hm : m ≠ 0)
    (h : ∀ n : ℕ, ∃ a b : A, IsPowerBounded b ∧ (y - x * a) ^ m = (x ^ n) ^ m * b) :
    x ∣ y := by
  classical
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let u := hπ.isUnit.unit
  let f : A := x * ↑u⁻¹
  let T : Finset A := {f, 1}
  have hT : IsOpen (Ideal.span (T : Set A) : Set A) := by
    rw [(Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (show (1 : A) ∈ (T : Set A) by simp [T]))]
    exact isOpen_univ
  let S := Localization.Away (1 : A)
  let hden := P.hasDenominatorPower_of_isOpen_span T 1 S hT
  let _ := P.locUniformSpace T 1 S hden
  have _ := P.isUniformAddGroup_locUniformSpace T 1 S hden
  have _ := P.isTopologicalRing_locUniformSpace T 1 S hden
  have _ := P.isHuberRing_locUniformSpace T 1 S hden
  have _ : IsUniform (Completion S) := IsStablyUniform.isUniform_rationalLocalization P T 1 hT
  exact dvd_of_inside u hπ.isTopologicallyNilpotent x y _
    (canonical_inside f P S hden) m hm h

end ScottishThirtySeven.Ramified
