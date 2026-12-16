module
public import LocalPerfectoid.Questions.Q20.CriticalLift
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Presentation and degree-finiteness of the critical point model -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function

set_option maxHeartbeats 1000000

variable {S ι R : Type} [CommRing S] [Fintype ι] [CommRing R] [Algebra S R]

namespace Data

variable (D : Data S ι)
local notation "P" => MvPolynomial (Option ι) S
local notation "x₀" => (MvPolynomial.X none : P)
local notation "y₀" => (fun i : ι ↦ (MvPolynomial.X (some i) : P))

def ideal : Ideal P := Ideal.span
  (insert (aeval (x₀) D.F) (Set.range (D.e (x₀) (y₀)) ∪ Set.range (D.h (x₀) (y₀))))

abbrev Model := (P) ⧸ D.ideal

def x : D.Model := Ideal.Quotient.mk D.ideal (x₀)
def y (i : ι) : D.Model := Ideal.Quotient.mk D.ideal (y₀ i)

theorem ideal_iff (f : (P) →ₐ[S] R) :
    D.ideal ≤ RingHom.ker f.toRingHom ↔ D.Solution (f (x₀)) (fun i ↦ f (y₀ i)) := by
  simp only [ideal,Ideal.span_le,Set.insert_subset_iff,Set.union_subset_iff,Set.range_subset_iff,
    SetLike.mem_coe,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Solution,e,h,b,map_sub,map_mul,
    map_pow,AlgHom.commutes,← aeval_algHom_apply]

theorem exists_xy : D.Solution D.x D.y :=
  (D.ideal_iff (Ideal.Quotient.mkₐ S D.ideal)).mp
    (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx)

def lift (x : R) (y : ι → R) (h : D.Solution x y) : D.Model →ₐ[S] R :=
  Ideal.Quotient.liftₐ D.ideal (MvPolynomial.aeval (fun i ↦ i.elim x y))
    (by apply (D.ideal_iff _).mpr; simpa only [MvPolynomial.aeval_X,Option.elim_none,
      Option.elim_some] using h)

@[simp]
lemma lift_x (x : R) (y : ι → R) (h : D.Solution x y) : D.lift x y h D.x = x :=
  MvPolynomial.aeval_X (fun i : Option ι ↦ i.elim x y) none

@[simp]
lemma lift_y (x : R) (y : ι → R) (h : D.Solution x y) (i : ι) : D.lift x y h (D.y i) = y i :=
  MvPolynomial.aeval_X (fun i : Option ι ↦ i.elim x y) (some i)

theorem ext {f g : D.Model →ₐ[S] R} (hx : f D.x = g D.x)
    (hy : ∀ i, f (D.y i) = g (D.y i)) : f=g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  rintro (_|i)
  · exact hx
  · exact hy i

lemma solution_hom (f : D.Model →ₐ[S] R) : D.Solution (f D.x) (fun i ↦ f (D.y i)) := by
  apply (D.ideal_iff (f.comp (Ideal.Quotient.mkₐ S D.ideal))).mp
  intro z hz
  change f (Ideal.Quotient.mk D.ideal z) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz,map_zero]

instance fp : Algebra.FinitePresentation S D.Model :=
  .quotient (Submodule.fg_span (((Set.finite_range _).union (Set.finite_range _)).insert _))

end Data
end ScottishTwenty.Critical
end
