module
public import LocalPerfectoid.Questions.Q20.MonicNormal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Finite free algebras from monic equations with lower total-degree tails -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open MvPolynomial Monic Function

namespace Monic
variable {A ι : Type} [CommRing A] (F : ι → MvPolynomial ι A) {d : ℕ}
    (hF : ∀ i, (F i - X i ^ d).totalDegree < d)

abbrev Box (ι : Type) (d : ℕ) := {m : ι →₀ ℕ // ∀ i, m i < d}

lemma finite_box [Finite ι] : Finite (Box ι d) :=
  Finite.of_injective (fun m : Box ι d ↦ fun i ↦ (⟨m.val i, m.property i⟩ : Fin d))
    fun _ _ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))

local notation "V" => MvPolynomial ι A
local notation "I" => Ideal.span (Set.range F)
local notation "D" => (V) ⧸ (I)

def proj : (V) →ₗ[A] (D) := (Ideal.Quotient.mkₐ A (I)).toLinearMap

def basisVec (m : Box ι d) : (D) := proj F (M m.val)

include hF in
theorem independent [Finite ι] :
    LinearIndependent A (basisVec F (d := d)) := by
  have := finite_box (ι := ι) (d := d)
  let := Fintype.ofFinite (Box ι d)
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hm : LinearIndependent A (fun m : Box ι d ↦ M (A := A) m.val) :=
    (basisMonomials ι A).linearIndependent.comp Subtype.val Subtype.val_injective
  apply Fintype.linearIndependent_iff.mp hm f
  simp only [basisVec, ← map_smul, ← map_sum] at hf
  obtain ⟨g, hfix, hp⟩ := separate F hF _ (Ideal.Quotient.eq_zero_iff_mem.mp hf)
  rw [map_sum] at hp
  refine Eq.trans (Finset.sum_congr rfl ?_) hp
  intro m _
  rw [map_smul, hfix _ m.property]

include hF in
theorem monomial_span (z : ι →₀ ℕ) :
    proj F (M z) ∈ Submodule.span A (Set.range (basisVec F (d := d))) := by
  let L := Submodule.span A (Set.range (basisVec F (d := d)))
  change proj F (M z) ∈ L
  induction z using (measure wt).wf.induction with
  | h z ih =>
    by_cases h : ∀ i, z i < d
    · exact Submodule.subset_span ⟨⟨z, h⟩, rfl⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨m, hm⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
    rw [add_comm] at hm
    subst z
    let p : (V) := M m * (F i - X i ^ d)
    have hl : p.totalDegree < wt (m + Finsupp.single i d) := by
      rw [wt_add]
      exact M_mul_lt _ (hF i) m
    have hw : proj F p ∈ L := by
      rw [expand p, map_sum]
      refine L.sum_mem fun x hx ↦ ?_
      rw [map_smul]
      exact L.smul_mem _ (ih x ((le_totalDegree hx).trans_lt hl))
    have hv : proj F (M m * F i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i)))
    unfold p at hw
    rw [mul_sub, map_sub, hv, zero_sub] at hw
    rw [M_add]
    exact L.neg_mem_iff.mp hw

include hF in
theorem spans : ⊤ ≤ Submodule.span A (Set.range (basisVec F (d := d))) := by
  intro x _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change proj F p ∈ _
  rw [expand p, map_sum]
  apply Submodule.sum_mem
  intro m _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (monomial_span F hF m)

end Monic

theorem groebner {A ι : Type} [CommRing A] [Finite ι] (F : ι → MvPolynomial ι A)
    (d : ℕ) (_hd : 0 < d) (hF : ∀ i, (F i - X i ^ d).totalDegree < d) :
    Module.Free A (MvPolynomial ι A ⧸ Ideal.span (Set.range F)) ∧
    Module.Finite A (MvPolynomial ι A ⧸ Ideal.span (Set.range F)) := by
  have := finite_box (ι := ι) (d := d)
  let := Fintype.ofFinite (Box ι d)
  let b := Module.Basis.mk (independent F hF) (spans F hF)
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b⟩

end ScottishTwenty.Ordinary
end
