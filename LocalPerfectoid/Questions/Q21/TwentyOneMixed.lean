module

public import LocalPerfectoid.Questions.Q21.TwentyOneAdvance
public import TauCeti.RingTheory.Etale.AdjoinRoot
public import TauCeti.RingTheory.Huber.Pair.Complete
public import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.Ring

/-!
# The pullback construction of Problem 21 in mixed characteristic

For base coordinates zᵢ with zᵢ₊₁^p = zᵢ + s^p zᵢ₊₁ the ring before the
ramified pullback is perfectoid under the integral generation hypothesis.
The transitions after pullback are finite étale if p / s^p is topologically
nilpotent. No characteristic assumption on the Tate rings is needed.
-/

@[expose] public section
namespace ScottishTwentyOne
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Polynomial

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] [IsUniform A]
  {p : ℕ} [hp : Fact p.Prime]

private theorem root_monic {R : Type*} [CommRing R] (s t : R) : (stepPoly p 0 s t).Monic := by
  apply monic_X_pow_sub
  refine (degree_add_le ..).trans_lt ((max_le (degree_C_mul_X_le _)
    (degree_C_le.trans zero_le_one)).trans_lt ?_)
  exact_mod_cast hp.out.one_lt

private theorem unit_at_integral {D : Type*} [CommRing D] [Algebra A D]
    (u : powerBoundedSubring A) (hu : IsTopologicallyNilpotent (u : A))
    (y : D) (hy : IsIntegral (powerBoundedSubring A) y) :
    IsUnit (algebraMap A D (u : A) * y + 1) := by
  let R := powerBoundedSubring A
  have hpb := isRingOfIntegralElements_powerBoundedSubring A
  have := hpb.isAdicComplete_span_singleton_of_isTopologicallyNilpotent (a := u) hu
  have hj : u ∈ Ring.jacobson R :=
    IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self u)
  let S := integralClosure R D
  have hS : algebraMap R S u ∈ Ring.jacobson S := by
    rw [← Ideal.jacobson_bot]
    apply Ideal.mem_sInf.mpr
    intro I hI
    have : I.IsMaximal := hI.2
    exact Ring.jacobson_le_of_isMaximal (I.under R) hj
  have h := (Ring.mem_jacobson_iff.mp hS ⟨y, hy⟩).map S.val
  rw [map_add, map_mul, map_one] at h
  exact h

/-- Degree p finite étaleness over a finite level of the pullback tower, in either
characteristic. Here u is the ratio p / s^p. -/
theorem pullback_finite_etale [Nontrivial A] {s t u : powerBoundedSubring A}
    (hs : IsUnit (s : A)) (hu : IsTopologicallyNilpotent (u : A))
    (he : (p : A) = (s : A) ^ p * (u : A)) :
    let D := AdjoinRoot (stepPoly p 0 (s : A) (t : A))
    Module.Finite A D ∧ Module.Free A D ∧ Module.finrank A D = p ∧ Algebra.Etale A D := by
  let f := stepPoly p 0 (s : A) (t : A)
  have hm : f.Monic := root_monic _ _
  let b := AdjoinRoot.powerBasis' hm
  refine ⟨Module.Finite.of_basis b.basis, Module.Free.of_basis b.basis, ?_, ?_⟩
  · rw [b.finrank, AdjoinRoot.powerBasis'_dim]
    unfold f
    apply natDegree_eq_of_degree_eq_some
    rw [stepPoly, degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_pow]
    refine (degree_add_le ..).trans_lt ((max_le (degree_C_mul_X_le _)
      (degree_C_le.trans zero_le_one)).trans_lt ?_)
    exact_mod_cast hp.out.one_lt
  let z := AdjoinRoot.root f
  let g := AdjoinRoot.of f
  have hz : IsIntegral (powerBoundedSubring A) z := by
    refine ⟨stepPoly p 0 s t, root_monic _ _, ?_⟩
    rw [stepPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C,
      eval₂_X, eval₂_C, sub_eq_zero]
    exact sub_eq_iff_eq_add'.mp (root_relation (p := p) 0 (s : A) (t : A))
  have h := unit_at_integral u hu (-(z ^ (p - 1))) ((hz.pow _).neg)
  apply hm.etale_adjoinRoot_iff.mpr
  apply separable_iff_isUnit_mk_derivative.mpr
  have hc : coeff p 0 (s : A) = (s : A) ^ p := by simp [coeff]
  unfold f
  rw [stepPoly, derivative_sub, derivative_X_pow, derivative_add,
    derivative_mul, derivative_C, derivative_X, derivative_C, zero_mul, mul_one, zero_add,
    add_zero, map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C,
    map_pow (AdjoinRoot.mk _), AdjoinRoot.mk_X]
  change IsUnit (g p * z ^ (p - 1) - g (coeff p 0 (s : A)))
  rw [hc, he, map_mul]
  have h' : IsUnit (g (u : A) * -(z ^ (p - 1)) + 1) := h
  convert ((hs.pow p).map g).neg.mul h' using 1
  ring

/-- The base before ramified pullback. The integral coordinates need
only satisfy the recurrence modulo s^p, so this includes the scaled Kummer
polynomials. A dense generating family of the integral ring suffices. -/
theorem base_perfectoid {K : Type*} [CommRing K] [UniformSpace K] [IsUniformAddGroup K]
    [IsTopologicalRing K] [IsTateRing K] [CompleteSpace K] [T2Space K] [IsPerfectoidTateRing p K]
    (f : powerBoundedSubring K →+* powerBoundedSubring A)
    (s : powerBoundedSubring A) (hs : IsPseudoUniformizer (s : A))
    (hd : s ^ p ∣ (p : powerBoundedSubring A)) (z : ℕ → powerBoundedSubring A)
    (hz : ∀ n, s ^ p ∣ z n - z (n + 1) ^ p)
    (hg : Dense (Subring.closure (Set.range f ∪ Set.range z) : Set (powerBoundedSubring A))) :
    IsPerfectoidTateRing p A := by
  let R := powerBoundedSubring A
  let I := Ideal.span ({s ^ p} : Set R)
  let q := Ideal.Quotient.mk I
  have congruence (a b : R) : q a = q b ↔ s ^ p ∣ a - b :=
    Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  apply IsPerfectoidTateRing.of_surjective s hs hd
  intro a
  rcases subsingleton_or_nontrivial (R ⧸ I) with h | h
  · exact ⟨0, (congruence _ _).mp (Subsingleton.elim _ _)⟩
  have : CharP (R ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd))
  let L := (frobenius (R ⧸ I) p).range.comap q
  have hl : Subring.closure (Set.range f ∪ Set.range z) ≤ L := by
    apply Subring.closure_le.mpr
    rintro _ (⟨b, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨c, d, hc⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) b
      have he : q (f b) = q ((f c) ^ p) := (congruence _ _).mpr (hd.trans ⟨f d, by
        simpa only [map_sub, map_pow, map_mul, map_natCast] using congrArg f hc⟩)
      exact ⟨q (f c), by rw [frobenius_def, ← map_pow]; exact he.symm⟩
    · exact ⟨q (z (i + 1)), by
        rw [frobenius_def, ← map_pow]; exact ((congruence _ _).mpr (hz i)).symm⟩
  have hw : IsUnit ((s ^ p : R) : A) := hs.isUnit.pow p
  have ho : IsOpen {x : R | (x : A) - (a : A) ∈
      (fun t : A ↦ ((s ^ p : R) : A) * t) '' (R : Set A)} :=
    (hw.isOpenMap_smul _ (isOpen_powerBoundedSubring A)).preimage
      (continuous_subtypeVal.sub continuous_const)
  obtain ⟨b, hb, k, hk, he⟩ := hg.exists_mem_open ho
    ⟨a, 0, R.zero_mem, by simp⟩
  have hba : q b = q a := (congruence _ _).mpr ⟨⟨k, hk⟩, Subtype.ext he.symm⟩
  obtain ⟨y, hy⟩ := hl hb
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨w, (congruence _ _).mp ?_⟩
  rw [map_pow, ← hba]
  exact hy.symm

end ScottishTwentyOne
