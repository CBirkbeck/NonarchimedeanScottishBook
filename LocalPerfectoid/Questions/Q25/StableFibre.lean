module

public import LocalPerfectoid.Questions.Q25.Precision

/-! # A bounded criterion on the original canonical reduction

Stabilise on the special fibre itself, where the map on coordinate
rings may fail to be injective. This does not require that analytic
quotient and canonical reduction commute.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

section Algebra

variable {k D : Type} [Field k] [CommRing D] [Algebra k D]
    (u : D →ₐ[k] D) (p : ℕ)

/-- Passing to a reduced iterate image preserves surjectivity of powers
on the stationary colimit of a reduced ring. -/
theorem colimit_pow [IsReduced D] (n : ℕ) :
    Surjective (fun x : Tower u.toRingHom ↦ x ^ p) ↔
      Surjective (fun x : Tower (next u n).toRingHom ↦ x ^ p) := by
  let q := Ideal.Quotient.mk (equations u n)
  let τ := (next u n).toRingHom
  have hc (m : ℕ) (x : D) : q ((u.toRingHom ^ m) x) = (τ ^ m) (q x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ' τ]
      exact congrArg τ ih
  have hr (x : D) (hx : q 0 ∣ q x) : (0 : D) ∣ (u.toRingHom ^ n) x := by
    rw [map_zero, zero_dvd_iff] at hx
    rw [zero_dvd_iff, pow_apply]
    exact ((mem u n x).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)).eq_zero
  rw [surjective_power_iff, surjective_power_iff]
  simpa only [map_zero, zero_dvd_iff, sub_eq_zero] using
    (transfer u.toRingHom τ q 0 n p (map_zero _) hc
      (fun y ↦ Ideal.Quotient.mk_surjective ((τ ^ n) y)) hr)

variable [hp : Fact p.Prime] [CharP k p] [Nontrivial D] [Ring.IsNagata D]

omit hp [Ring.IsNagata D] in
theorem char (n : ℕ) : CharP (Q u n) p := by
  have := nontrivial u n
  exact charP_of_injective_ringHom (algebraMap k (Q u n)).injective p

/-- Generic fields are taken after the kernels of the reduction map's
iterates stabilise. -/
def TestAt (n : ℕ) : Prop :=
  letI := char u p n
  Generic.Test p (next u n).toRingHom

def Test : Prop := TestAt u p (stabilizes u).choose

variable [Algebra.FiniteType k D] [IsReduced D] [PerfectRing k p]

theorem testAt_iff (n : ℕ) (hn : equations u n = equations u (n + 1)) :
    TestAt u p n ↔ Surjective (fun x : Tower u.toRingHom ↦ x ^ p) := by
  have := nontrivial u n
  have := reduced u n
  have := char u p n
  exact ((colimit_pow u p n).trans
    (Generic.criterion p k (next u n).toRingHom (injective u n hn))).symm

theorem test_iff :
    Test u p ↔ Surjective (fun x : Tower u.toRingHom ↦ x ^ p) :=
  testAt_iff u p _ (stabilizes u).choose_spec

end Algebra

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Nontrivial A] (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "τ" => AlgHom.toRingHom (f.reductionMap hA hA)
local notation "onPB" => f.powerBoundedMap hA hA
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)

/-- The test uses only the original reduction and its endomorphism. -/
def Condition : Prop :=
  letI := hA.isNagata_canonicalReduction
  letI := Affinoid.reduction_nontrivial hA
  letI : CharP 𝓀[K] p := Disc.residue_char p
  Test (f.reductionMap hA hA) p

theorem condition_iff :
    Condition hA f p ↔ Surjective (fun x : Tower τ ↦ x ^ p) := by
  have := hA.isNagata_canonicalReduction
  have := hA.finiteType_canonicalReduction
  have := Affinoid.reduction_nontrivial hA
  have : CharP 𝓀[K] p := Disc.residue_char p
  have : PerfectRing 𝓀[K] p := Disc.residue_perfect p
  exact test_iff (f.reductionMap hA hA) p

omit [Nontrivial A] in
theorem reduction_pow (n : ℕ) (x : powerBoundedSubring A) :
    r ((onPB ^ n) x) = (τ ^ n) (r x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' τ]
    exact (f.reductionMap_mk hA hA _).symm.trans (congrArg τ ih)

variable (hf : f.Finite)

include hf in
/-- Necessity for arbitrary finite endomorphisms of strict affinoids. -/
theorem necessary (H : AffinoidLimit f.toRingHom p) : Condition hA f p := by
  obtain ⟨v, hv, hd, _, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := K) (p := p)
  let C := (Algebra.ofId K A).powerBoundedMap isAffinoidAlgebra_self hA
  let w := C v
  have hw : IsPseudoUniformizer (w : A) := by
    rw [show (w : A) = algebraMap K A v.val from
      (Algebra.ofId K A).coe_powerBoundedMap isAffinoidAlgebra_self hA v]
    exact hv.map (continuous_algebraMap K A)
  have he : f (w : A) = (w : A) := by
    simp only [w, C, AlgHom.coe_powerBoundedMap, Algebra.ofId_apply, AlgHom.commutes]
  have hdiv : w ^ p ∣ (p : powerBoundedSubring A) := by
    simpa only [map_pow, map_natCast] using map_dvd C hd
  have hz : r w = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_topologicallyNilpotentIdeal.mpr hw.isTopologicallyNilpotent)
  rw [condition_iff, surjective_power_iff]
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨n, y, b, hb⟩ := (affinoid_iff_precision hA f hf p w hw he hdiv).mp H a
  refine ⟨n, r y, sub_eq_zero.mp ?_⟩
  have h := congrArg r hb
  rw [map_sub, reduction_pow, map_pow, map_mul, map_pow, hz, zero_pow hp.out.ne_zero,
    zero_mul] at h
  exact h

variable {I : Type} [Fintype I] (q : ↥(Disc.Tate I K) →ₐ[K] A)
    (hq : Surjective (q.powerBoundedMap (isAffinoidAlgebra_tate (K := K) (σ := I)) hA))

include hq in
/-- A distinguished presentation on the original ring suffices, even if
its reduced iterate image has no given distinguished presentation. A single
iterate works for every integral element at a suitable precision. -/
theorem simultaneous (H : Condition hA f p) :
    ∃ w : powerBoundedSubring A, IsPseudoUniformizer (w : A) ∧ f (w : A) = w ∧
      w ^ p ∣ (p : powerBoundedSubring A) ∧
      ∃ n : ℕ, ∀ x, ∃ y, w ^ p ∣ (onPB ^ n) x - y ^ p := by
  have := IsTateRing.of_normedAlgebra K A
  have D := Affinoid.data hA f p q hq
  let t (i : I) := q.powerBoundedMap (isAffinoidAlgebra_tate (K := K) (σ := I)) hA
    (Disc.coord (K := K) i)
  rw [condition_iff, surjective_power_iff] at H
  choose m y hy using fun i ↦ H (r (t i))
  let n := Finset.univ.sup m
  have hn (i : I) : m i ≤ n := Finset.le_sup (f := m) (Finset.mem_univ i)
  choose b hb using fun i ↦ D.surj ((τ ^ (n - m i)) (y i))
  let e := fun i ↦ (onPB ^ n) (t i) - (b i) ^ p
  have hzero (i : I) : r (e i) = 0 := by
    unfold e
    rw [map_sub, reduction_pow, map_pow, hb, ← map_pow, ← hy]
    apply sub_eq_zero.mpr
    change (τ ^ n) (r (t i)) = ((τ ^ (n - m i)) * (τ ^ m i)) (r (t i))
    rw [← pow_add, Nat.sub_add_cancel (hn i)]
  obtain ⟨w, hu, hw, hp', _, hd, S, hg, hc⟩ := D.precision e hzero
  refine ⟨w, hu, ?_, hp', n, generators onPB p hp' hw S t hg hc n fun i ↦ ⟨b i, hd i⟩⟩
  exact (f.coe_powerBoundedMap hA hA w).symm.trans (congrArg Subtype.val hw)

include hf hq in
/-- The finite generic-field test for an arbitrary finite self-map of
a distinguished strict affinoid. -/
theorem affinoid_iff :
    AffinoidLimit f.toRingHom p ↔ Condition hA f p := by
  refine ⟨necessary hA f p hf, fun H ↦ ?_⟩
  obtain ⟨w, hw, he, hd, n, hn⟩ := simultaneous hA f p q hq H
  exact (affinoid_iff_precision hA f hf p w hw he hd).mpr fun x ↦ ⟨n, hn x⟩

end ScottishTwentyFive.Eventual
end
