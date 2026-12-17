module
public import LocalPerfectoid.Questions.Q20.CriticalOrder

/-! # A uniform adjustment precision in the scalar lattice -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function

variable {S ι R : Type} [CommRing S] [Fintype ι] [CommRing R] [Algebra S R]

open TauCeti TauCeti.Huber TauCeti.Perfectoid Collision
variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A]

def Adjust (p : ℕ) (A : Type) [CommRing A] [Algebra S A] (v : S) : Prop :=
  ∀ (I : Ideal A), I.IsRadical → ∀ x : S,
    x ^ p ∈ I.comap (algebraMap S A) ⊔ Ideal.span {v ^ (p * p)} →
    ∃ a : S, algebraMap S A (x - v ^ p * a) ∈ I

local notation "O" => powerBoundedSubring A

include hp in
theorem adjustment :
    ∃ v : O, IsPseudoUniformizer (v : A) ∧ v ^ (p * p) ∣ (p : O) ∧ Adjust p A v := by
  obtain ⟨D, hS, hu, _, hf⟩ := rootLattice_of_power_approximation (perfectoid_approximation p A)
  let v : O := ⟨D.t, hS ▸ D.ht⟩
  obtain ⟨z, hz, hp'⟩ := D.div
  refine ⟨v, hu, ⟨⟨z, hS ▸ hz⟩, Subtype.ext ?_⟩, ?_⟩
  · exact (show ((p : O) : A) = p from map_natCast (O).subtype p).trans hp'
  intro I hI x hx
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb
  have hx' : D.E (p * p) (x.val ^ p - a.val) := by
    refine ⟨c.val, hS.symm ▸ c.property, ?_⟩
    change (x ^ p - a : O).val = (v ^ (p * p) * c : O).val
    rw [← he, ← hc, add_sub_cancel_left]
  obtain ⟨y, hy, hi, hd⟩ := hf.lifts hI a.val (hS.symm ▸ a.property) ha
  obtain ⟨r, hr, hr'⟩ := RootLattice.close_roots (D := D) (hS.symm ▸ x.property) hy (hx'.trans hd)
  refine ⟨⟨r, hS ▸ hr⟩, ?_⟩
  change x.val - D.t ^ p * r ∈ I
  rwa [← hr', sub_sub_cancel]

omit hp in
lemma Adjust.polynomial {A : Type} [CommRing A] [Algebra S A] {v : S}
    (h : Adjust p A v) {P : S[X]} (I : Ideal A) (hI : I.IsRadical)
    (hc : ∀ i : ℕ, i ≠ 0 → P.coeff i ^ p ∈
      I.comap (algebraMap S A) ⊔ Ideal.span {v ^ (p * p)}) :
    ∃ Q : S[X], vanishes (I.comap (algebraMap S A)) (P - C (v ^ p) * Q) := by
  classical
  choose! a ha using fun i (hi : i ≠ 0) ↦ h I hI _ (hc i hi)
  refine ⟨∑ i ∈ P.support, C (a i) * X ^ i, ?_⟩
  intro i hi
  rw [coeff_sub, coeff_C_mul, finsetSum_coeff]
  by_cases hin : i ∈ P.support
  · simp [coeff_C_mul, coeff_X_pow, hin]
    simpa using ha i hi
  simp [coeff_C_mul, coeff_X_pow, hin, notMem_support_iff.mp hin]

end ScottishTwenty.Critical
end
