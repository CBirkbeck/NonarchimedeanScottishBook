module
public import LocalPerfectoid.Questions.Q18.EighteenTower

/-! # A trace congruence modulo any integral divisor of p invertible in the base ring -/

@[expose] public section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter
noncomputable section
section Algebra

variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C] [IsReduced A]
    (p : ℕ) [hp : Fact p.Prime] (R : Subring A)

/-- After writing p = d e with e integral, only d needs to be a unit
in the ambient ring. In particular p may be a nonzero zero divisor. -/
theorem trace_frob_mod [Module.Free A C] [Module.Finite A C]
    (hR : ∀ x : A, IsIntegral R x → x ∈ R) {d e : A} (hd : IsUnit d) (he : e ∈ R)
    (hp' : (p : A) = d * e) (x : C) (hx : IsIntegral R x) :
    ∃ u ∈ R, (Algebra.trace A C x) ^ p - Algebra.trace A C (x ^ p) = d * u := by
  obtain ⟨t, ht⟩ := integral_roots R x hx
  have h := ht 1
  simp only [pow_one] at h
  obtain ⟨v, hv, hv'⟩ := difference_dvd p R t h (ht p)
  let f := algebraMap A (Points A)
  obtain ⟨u, hu⟩ := (hd.dvd :
    d ∣ (Algebra.trace A C x) ^ p - Algebra.trace A C (x ^ p))
  have hu' : f u = f e * v := by
    apply (hd.map f).mul_left_cancel
    rw [← map_mul, ← hu, ← mul_assoc, ← map_mul, ← hp', map_natCast]
    exact hv'
  refine ⟨u, hR u (IsIntegral.tower_bot (points_injective A) ?_), hu⟩
  change IsIntegral R (f u)
  rw [hu']
  exact (show IsIntegral R e from isIntegral_algebraMap (x := (⟨e, he⟩ : R))).algebraMap.mul hv

theorem trace_to_root_mod
    (hR : ∀ x : A, IsIntegral R x → x ∈ R)
    {π a e : A} (hπ : π ∈ R) (hu : IsUnit π) (he : e ∈ R)
    (hpπ : (p : A) = π ^ (2 * p + 2) * e) (ha : a ∈ R) (ht : HasTrace p R π a) :
    ∃ b ∈ R, ∃ c ∈ R, a - b ^ p = π ^ p * c := by
  obtain ⟨x, hx, htr⟩ := ht
  let D := testRing p π a
  let z : D := AdjoinRoot.root (testPoly p π a)
  let T := Algebra.trace A D
  have hz := test_integral p R hπ ha
  have hmod : (p : A) = π ^ (2 * p) * (π ^ 2 * e) := by rw [hpπ, pow_add, mul_assoc]
  have hdiv : π ^ 2 * e ∈ R := R.mul_mem (R.pow_mem hπ _) he
  obtain ⟨u, hru, hu'⟩ := trace_frob_mod p R hR (hu.pow _) hdiv hmod x hx
  obtain ⟨v, hrv, hv⟩ := trace_frob_mod p R hR (hu.pow _) hdiv hmod (x * z) (hx.mul hz)
  have hw := trace_integral R hR (x ^ p * z) ((hx.pow p).mul hz)
  let c := a * u - v - T (x ^ p * z)
  have hc : c ∈ R := R.sub_mem
    (R.sub_mem (R.mul_mem ha hru) hrv) hw
  obtain ⟨b, hb⟩ := (hu.dvd : π ∣ T (x * z))
  have heq : a - b ^ p = π ^ p * c := by
    apply (hu.pow p).mul_left_cancel
    have ht : T (x ^ p) = π ^ p - π ^ (2 * p) * u := by
      rw [htr] at hu'
      rw [← hu', sub_sub_cancel]
    change T (x * z) ^ p - T ((x * z) ^ p) = _ at hv
    have hz' : z ^ p = algebraMap A D (π ^ (2 * p)) * z + algebraMap A D a := test_relation p π a
    rw [hb, mul_pow, mul_pow, hz', mul_add, mul_left_comm (x ^ p), mul_comm (x ^ p)
      (algebraMap A D a),
      map_add, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, ht, two_mul, pow_add] at hv
    unfold c
    linear_combination -hv
  have hbr : b ∈ R := hR _ (IsIntegral.of_pow hp.out.pos (by
    have he' : b ^ p = a - π ^ p * c := by rw [← heq, sub_sub_cancel]
    rw [he']
    exact isIntegral_algebraMap (R := R) (x := (⟨_, R.sub_mem ha
      (R.mul_mem (R.pow_mem hπ p) hc)⟩ : R))))
  exact ⟨b, hbr, c, hc, heq⟩

end Algebra

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [T2Space B] [CompleteSpace B] [IsUniform B]
variable (p : ℕ) [hp : Fact p.Prime] (L : ℕ → Subring B)

variable (hL : Monotone L) (hc : ∀ n, IsClosed (L n : Set B))
  (hd : Dense (⋃ n, (L n : Set B)))

include hL in
omit [CompleteSpace B] [IsUniformAddGroup B] in
theorem roots_of_traces_mod {n : ℕ} {π : B} (h : Small p (L n) π)
    (ht : LevelTraces p L n π) : LevelRoots p L n π p := by
  intro i hi a ha hba
  obtain ⟨j, hij, t, z, htπ, hza, htr⟩ := ht i hi a ha hba
  have h' := h.mono (hL (hi.trans hij))
  obtain ⟨v, hv, hve⟩ := h'.2.2.1
  obtain ⟨e, he, hbe, hpe⟩ := h'.2.2.2
  have : IsReduced B := IsUniform.isReduced
  have : IsReduced (L j) := isReduced_of_injective (L j).subtype Subtype.val_injective
  have hbt : t ∈ integers (L j) := by
    change (t : B) ∈ powerBoundedSubring B
    rw [htπ]
    exact h'.mem_pb
  have hub : IsUnit t := IsUnit.of_mul_eq_one ⟨v, hv⟩ (Subtype.ext (by
    change (t : B) * v = 1
    rw [htπ, hve]))
  have hp' : (p : L j) = t ^ (2 * p + 2) * ⟨e, he⟩ := Subtype.ext (by
    change (p : B) = (t : B) ^ (2 * p + 2) * e
    rw [htπ, hpe])
  have hbz : z ∈ integers (L j) := by
    change (z : B) ∈ powerBoundedSubring B
    rwa [hza]
  obtain ⟨b, hb, c, hc', heq⟩ := trace_to_root_mod p (integers (L j))
    (integers_integrallyClosed _)
    hbt hub hbe hp' hbz htr
  refine ⟨j, hij, b, b.property, hb, c, c.property, hc', ?_⟩
  rw [← htπ, ← hza]
  exact congrArg Subtype.val heq

include hL hc hd in
/-- A finite-level trace test for the spectral completion of an affinoid tower.
No hypothesis on monodromy, the Sen operator or smoothness is required. -/
theorem perfectoid_iff_traces_any :
    IsPerfectoidTateRing p B ↔ ∃ n π, Small p (L n) π ∧ LevelTraces p L n π := by
  constructor
  · intro _
    obtain ⟨n, π, h⟩ := exists_small p L hL hc hd
    exact ⟨n, π, h, traces_of_perfectoid p L hL hc hd h⟩
  · rintro ⟨n, π, h, htr⟩
    exact perfectoid_of_levelRoots p L hL hd h (roots_of_traces_mod p L hL h htr)

end
end ScottishEighteen
