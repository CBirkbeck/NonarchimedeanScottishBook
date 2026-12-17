module
public import LocalPerfectoid.Questions.Q20.TubeInject
public import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-! # Frobenius on directed unions and p-power towers -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

variable {M K : Type} [CommRing M] [CommRing K] [Algebra M K]
    {p : ℕ} [hp : Fact p.Prime] {π : M} (hd : π ^ p ∣ (p : M))
    (hf : Bijective (frobeniusModPow p hd))

variable (S : ℕ → Subalgebra M K) (hs : Monotone S)

include hs in
lemma witnessed {z : K} (hz : z ∈ ⨆ i, S i) : ∃ i, z ∈ S i := by
  exact Set.mem_iUnion.mp (by
    rw [← Subalgebra.coe_iSup_of_directed hs.directed_le]
    exact hz)

include hs in
lemma together (a b : ↥(⨆ i, S i)) : ∃ i, a.val ∈ S i ∧ b.val ∈ S i := by
  obtain ⟨i, hi⟩ := witnessed S hs a.property
  obtain ⟨j, hj⟩ := witnessed S hs b.property
  exact ⟨max i j, hs (le_max_left _ _) hi, hs (le_max_right _ _) hj⟩

include hd in
omit [Fact p.Prime] in
theorem base_dvd (S : Subalgebra M K) : algebraMap M S π ^ p ∣ (p : S) := by
  simpa only [map_pow, map_natCast] using map_dvd (algebraMap M S) hd

include hs in
theorem union_bijective (h : ∀ i, Bijective (frobeniusModPow p (base_dvd hd (S i)))) :
    Bijective (frobeniusModPow p (base_dvd hd (⨆ i, S i))) := by
  constructor
  · apply (frobeniusModPow_injective_iff _).mpr
    rintro a ⟨b, hb⟩
    obtain ⟨i, ha, hb'⟩ := together S hs a b
    have hi := (frobeniusModPow_injective_iff _).mp (h i).1 ⟨a.val, ha⟩
      ⟨⟨b.val, hb'⟩, Subtype.ext (congrArg (fun z : ↥(⨆ i, S i) ↦ z.val) hb)⟩
    exact map_dvd (Subalgebra.inclusion (le_iSup S i)) hi
  · apply (frobeniusModPow_surjective_iff _).mpr
    intro a
    obtain ⟨i, ha⟩ := witnessed S hs a.property
    obtain ⟨b, hb⟩ := (frobeniusModPow_surjective_iff _).mp (h i).2 ⟨a.val, ha⟩
    let f := Subalgebra.inclusion (le_iSup S i)
    have h' := map_dvd f hb
    rw [map_pow, map_sub, map_pow] at h'
    exact ⟨f b, h'⟩

abbrev chain (M : Type) [CommRing M] [Algebra M K] (x : ℕ → K) := ⨆ i, part M (x i)

variable (x : ℕ → K) (hx : ∀ n, x (n + 1) ^ p = x n)

include hx in
omit [Fact p.Prime] in
theorem increasing : Monotone (fun i ↦ part M (x i)) := by
  apply monotone_nat_of_le_succ
  intro i
  apply part_le
  rw [← hx i]
  exact pow_mem (in_part M _) _

lemma here (M : Type) [CommRing M] [Algebra M K] (i : ℕ) : x i ∈ chain M x :=
  (le_iSup (fun j ↦ part M (x j)) i : _ ≤ chain M x) (in_part M _)

include hx hf in
theorem chain_surjective : Surjective (frobeniusModPow p (base_dvd hd (chain M x))) := by
  let L := chain M x
  let f := frobeniusModPow p (base_dvd hd L)
  let m := Ideal.Quotient.mk (Ideal.span {algebraMap M L π ^ p})
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨i, hi⟩ := witnessed _ (increasing (M := M) x hx) a.property
  obtain ⟨g, hg⟩ := hi
  let t : L := ⟨x i, here x M i⟩
  have ht : m t ∈ f.range := by
    refine ⟨Ideal.Quotient.mk _ (⟨x (i + 1), here x M _⟩ : L), ?_⟩
    exact (frobeniusModPow_mk _ _).trans (congrArg m (Subtype.ext (hx i)))
  have he : a = aeval t g := by
    apply Subtype.ext
    exact hg.symm.trans (Polynomial.aeval_algHom_apply L.val t g)
  rw [he]
  change m (aeval t g) ∈ f.range
  clear he hg
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, map_add]
    exact add_mem ha hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem ht _)
    obtain ⟨b, hb⟩ := (frobeniusModPow_surjective_iff _).mp hf.2 a
    refine ⟨Ideal.Quotient.mk _ (algebraMap M L b), ?_⟩
    rw [show f _ = _ from frobeniusModPow_mk _ _, ← map_pow (algebraMap M L) b]
    symm
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub, Ideal.mem_span_singleton, ← map_pow]
    exact map_dvd _ hb

include hx hf in
theorem chain_bijective (hi : Injective (algebraMap M K))
    (h : ∀ i, ∃ u q : M, u ^ p ∈ M⁰ ∧ (∀ a, u ^ p ∣ q ^ p * a → u ^ p ∣ a) ∧
      algebraMap M K u * x (i + 1) = algebraMap M K q) :
    Bijective (frobeniusModPow p (base_dvd hd (chain M x))) := by
  refine ⟨(frobeniusModPow_injective_iff _).mpr ?_, chain_surjective hd hf x hx⟩
  rintro a ⟨b, hb⟩
  obtain ⟨i, ha, hb'⟩ := together _ (increasing (M := M) x hx) a b
  obtain ⟨u, q, hr, hq, hu⟩ := h i
  rw [← hx i] at ha hb'
  apply divide_root hd hf _ hr hq hi hu (here x M (i + 1)) ⟨a.val, ha⟩ ⟨b.val, hb'⟩
  rw [map_pow]
  exact Subtype.ext (congrArg (fun z : chain M x ↦ z.val) hb)

end ScottishTwenty.Purity.Tube
end
