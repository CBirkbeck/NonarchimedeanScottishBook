module

public import LocalPerfectoid.Nonunit
public import LocalPerfectoid.Kill
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Perfect
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Nonarchimedean Scottish Book Problems 28 and 24

Multiplication by z in a perfectoid Tate domain can be isometric even though
z dies on a nonempty rational open. In particular, the underlying ring
homomorphism to the completed rational localisation need not be flat.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook
open LocalPerfectoid.Sparse TauCeti TauCeti.Huber TauCeti.Perfectoid
open TauCeti.ValuationSpectrum

/-- A joint witness for the perfectoid cases of Problems 28 and 24. -/
def StrictVanishing (p : ℕ) : Prop :=
  ∃ (A : Type) (_r : NormedCommRing A) (_d : IsDomain A) (_ch : CharP A p)
    (_u : IsUltrametricDist A) (_c : CompleteSpace A) (_t : IsTateRing A),
    IsPerfectoidTateRing p A ∧ IsStablyUniform A ∧ IsSheafyRing A ∧
    ∃ (z : A) (T : Finset A) (s : A),
      z ≠ 0 ∧ Isometry (fun a : A ↦ z * a) ∧
      IsClosed (Ideal.span ({z} : Set A) : Set A) ∧
      Ideal.span (T : Set A) = ⊤ ∧ IsUnit s ∧
      (rationalSubset (powerBoundedSubring A) T s).Nonempty ∧
      ∀ P : PairOfDefinition A,
        ∃ h : P.HasDenominatorPower T s (Localization.Away s),
          Nontrivial (ratLoc P T s h) ∧
          IsPerfectoidTateRing p (ratLoc P T s h) ∧
          algebraMap A (ratLoc P T s h) z = 0 ∧
          ¬ Module.Flat A (ratLoc P T s h)

private theorem nonzero_localisation
    {A : Type} [NormedCommRing A] [IsTateRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (h : P.HasDenominatorPower T s (Localization.Away s))
    (hne : (rationalSubset (powerBoundedSubring A) T s).Nonempty) :
    Nontrivial (ratLoc P T s h) := by
  let C := powerBoundedSubring A
  let S := Localization.Away s
  let D : Subring (ratLoc P T s h) := P.completedPlusSubring C T s S h
  have hd : IsRingOfIntegralElements D :=
    P.isRingOfIntegralElements_completedPlusSubring C (fun j _ ↦ P.le_powerBoundedSubring j.property)
      (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem T s S h
  obtain ⟨v, hv⟩ := hne
  have he := spaCompletedLocalizationHomeomorph P C P.le_powerBoundedSubring T s S h
  have hne' : (spa D).Nonempty :=
    ⟨_, (he.symm ⟨⟨v, (mem_rationalSubset_iff _ _ _ _).mp hv |>.1⟩, hv⟩).property⟩
  exact not_subsingleton_iff_nontrivial.mp
    (fun hz ↦ hne'.ne_empty ((spa_eq_empty_iff_subsingleton D hd).mpr hz))

private theorem not_flat_of_kill {A B : Type} [CommRing A] [IsDomain A]
    [CommRing B] [Nontrivial B] [Algebra A B] {z : A}
    (hz : z ≠ 0) (he : algebraMap A B z = 0) : ¬ Module.Flat A B := by
  intro h
  exact (smul_ne_zero hz (one_ne_zero : (1 : B) ≠ 0)) (by rw [Algebra.smul_def, he, zero_mul])

/-- The strict multiplier argument is independent of the characteristic and
of the perfectoidness of the input. -/
theorem strict_data (A : Type) [NormedCommRing A] [IsDomain A]
    [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    (x z : A) (hx : ¬ IsUnit x) (hz : z ≠ 0) (hi : Isometry fun a : A ↦ z * a)
    (hd : ∀ n : ℕ, ∃ y : A, ‖y‖ ≤ 1 ∧ z = x ^ n * y) :
    ∃ (T : Finset A) (s : A),
      IsClosed (Ideal.span ({z} : Set A) : Set A) ∧
      Ideal.span (T : Set A) = ⊤ ∧ IsUnit s ∧
      (rationalSubset (powerBoundedSubring A) T s).Nonempty ∧
      ∀ P : PairOfDefinition A,
        ∃ h : P.HasDenominatorPower T s (Localization.Away s),
          Nontrivial (ratLoc P T s h) ∧ algebraMap A (ratLoc P T s h) z = 0 ∧
          ¬ Module.Flat A (ratLoc P T s h) := by
  classical
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let u := hw.isUnit.unit
  let T : Finset A := {(u : A), x}
  have ht : Ideal.span (T : Set A) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp [T])) u.isUnit
  have hc : IsClosed (Ideal.span ({z} : Set A) : Set A) := by
    have eq : (Ideal.span ({z} : Set A) : Set A) = Set.range (fun a : A ↦ z * a) := by
      ext b
      simp only [SetLike.mem_coe, Ideal.mem_span_singleton, dvd_def, Set.mem_range, eq_comm]
    exact eq.symm ▸ hi.isClosedEmbedding.isClosed_range
  have hne : (rationalSubset (powerBoundedSubring A) T (u : A)).Nonempty := by
    rw [isUnit_iff_forall_mem_spa_notMem_supp _ (isRingOfIntegralElements_powerBoundedSubring A)] at hx
    push Not at hx
    obtain ⟨v, hv, he⟩ := hx
    refine ⟨v, (mem_rationalSubset_iff _ _ _ _).mpr ⟨hv, ?_, ?_⟩⟩
    · intro t ht'
      apply (valuation_le_iff _ _ _).mp
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl
      · exact le_rfl
      · rw [(mem_supp_iff_valuation_eq_zero v _).mp he]
        exact zero_le
    · exact (mem_supp_iff v _).not.mp
        ((isUnit_iff_forall_mem_spa_notMem_supp _ (isRingOfIntegralElements_powerBoundedSubring A)
          (u : A)).mp u.isUnit v hv)
  refine ⟨T,u,hc,ht,u.isUnit,hne,fun P ↦ ?_⟩
  have h := P.hasDenominatorPower_of_isOpen_span T (u : A) (Localization.Away (u : A))
    (by simp [ht])
  have hn := nonzero_localisation P T (u : A) h hne
  have hv := kill_on_small u hw.isTopologicallyNilpotent x z hd P h
  exact ⟨h,hn,hv,not_flat_of_kill hz hv⟩

theorem of_divisibility (p : ℕ) [Fact p.Prime] (A : Type)
    [NormedCommRing A] [IsDomain A] [CharP A p] [IsUltrametricDist A] [CompleteSpace A]
    [IsTateRing A] [PerfectRing A p]
    (x z : A) (hx : ¬ IsUnit x) (hz : z ≠ 0) (hi : Isometry fun a : A ↦ z * a)
    (hd : ∀ n : ℕ, ∃ y : A, ‖y‖ ≤ 1 ∧ z = x ^ n * y) :
    StrictVanishing p := by
  obtain ⟨T,s,hc,ht,hu,hne,hl⟩ := strict_data A x z hx hz hi hd
  have hp0 := CharP.cast_eq_zero A p
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsPerfectoidTateRing.of_perfectRing, isStablyUniform_of_perfectRing hp0,
    isSheafyRing_of_perfectRing hp0, z, T, s, hz, hi, hc, ht, hu, hne, ?_⟩
  intro P
  obtain ⟨h,hn,hv,hf⟩ := hl P
  have : PerfectRing (ratLoc P T s h) p :=
    P.perfectRing_completion_locTopology T s _ h hp0
  have : CharP (ratLoc P T s h) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
      simpa only [map_natCast, map_zero] using
        congrArg (algebraMap A (ratLoc P T s h)) hp0)
  exact ⟨h, hn, IsPerfectoidTateRing.of_perfectRing, hv, hf⟩

end LocalPerfectoid.ScottishBook

namespace LocalPerfectoid.ScottishBook

open LocalPerfectoid.Sparse TauCeti.Huber TauCeti.Perfectoid

/-- In the outer comparison algebra, all the P^{-n} Z have norm one. -/
theorem bounded_quotient {p : ℕ} [Fact p.Prime] {F : Type}
    [NontriviallyNormedField F] {A : Coords F p} (M : A.UnitNorms) (n : ℕ) :
    ∃ y : (A.extended true).topologicalClosure,
      ‖y‖ ≤ 1 ∧ A.Z.val 1 = (A.P.val 1)^n * (y : F) := by
  have h0 : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have h1 : InGrid p 1 := by simpa using InGrid.of_nat p 1
  have hd : Degree p 1 := ⟨0,1,by simp⟩
  have hn := InGrid.of_nat p n
  let t : Term F := ⟨1,-(n:ℚ),0,0,0,1⟩
  have hg : A.grid t := ⟨A.K.one_mem, hn.neg, h0, h0, h0, hd⟩
  have ht : A.good true t := ⟨hg, Or.inr rfl, fun e ↦ absurd e one_ne_zero⟩
  have hem : A.value t ∈ A.extended true := A.expansion_term _ ht
  refine ⟨⟨A.value t, (A.extended true).le_topologicalClosure hem⟩, ?_, ?_⟩
  · exact (M.norm_value t hg).le.trans (norm_one.le)
  · have hp : A.P.val (n:ℚ) = A.P.val 1 ^ n := by simpa using (A.P.pow h1 n).2
    change A.Z.val 1 = _ * A.value t
    simp only [t, Coords.value, Coords.coeff, Powers.zero, one_mul, mul_one]
    rw [← hp, ← mul_assoc, ← A.P.add hn hn.neg, add_neg_cancel, A.P.zero, one_mul]

set_option maxHeartbeats 1800000 in
/-- For every prime the perfectoid case of Problem 28 holds, with
multiplication an isometry and a nonflat localisation as in Problem 24. -/
theorem problem28 (p : ℕ) (hp : p.Prime) : StrictVanishing p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, _, _, _, _⟩ := exists_scalar_field p
  obtain ⟨F, _, _, _, _, A, ⟨M⟩⟩ := exists_model p K
  let B := (A.extended true).topologicalClosure
  have hle : A.ring ≤ B := Subring.topologicalClosure_mono A.le_outer
  have : CompleteSpace B := (A.extended true).isClosed_topologicalClosure.completeSpace_coe
  have : CharP B p := (B.subtype.charP_iff B.subtype_injective p).mpr inferInstance
  have : IsTateRing A.ring := A.tate M.param
  have : IsTateRing B := tate_of_map B (Subring.inclusion hle)
    (show Isometry (Subring.inclusion hle) from Isometry.of_dist_eq fun _ _ ↦ rfl).continuous
  have := Coords.perfect_extended M true
  have : PerfectRing B p := perfectRing_closure (A.extended true) p
  let x : B := ⟨A.P.val 1, hle A.elP.property⟩
  let z : B := ⟨A.Z.val 1, hle A.z_mem⟩
  have h1 : InGrid p 1 := by simpa using InGrid.of_nat p 1
  have hz : ‖(z : F)‖ = 1 := M.norms.Z _ h1
  refine of_divisibility p B x z ?_ ?_ ?_ ?_
  · intro h
    have he : A.P.val 1 * ((↑h.unit⁻¹ : B) : F) = 1 :=
      congrArg B.subtype h.unit.val_inv
    apply Coords.invP_not_mem M
    rw [inv_eq_of_mul_eq_one_right he]
    exact (↑h.unit⁻¹ : B).property
  · exact norm_pos_iff.mp (show 0 < ‖z‖ from hz.symm ▸ zero_lt_one)
  · apply Isometry.of_dist_eq
    intro a b
    change dist ((z : F) * (a : F)) ((z : F) * (b : F)) = dist (a : F) (b : F)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hz, one_mul]
  · intro n
    obtain ⟨y,hy,he⟩ := bounded_quotient M.norms n
    exact ⟨y,hy,Subtype.ext he⟩

theorem problem28_two : StrictVanishing 2 := problem28 2 Nat.prime_two

end LocalPerfectoid.ScottishBook
