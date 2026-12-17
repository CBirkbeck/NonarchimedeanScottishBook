module

public import LocalPerfectoid.Questions.Q40.Node
public import LocalPerfectoid.Questions.Q40.Smooth
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The relative Frobenius test at a node

We allow a smooth change of the base, followed by a node with completely
arbitrary parameter, then another smooth morphism. A faithfully flat
cover by such charts suffices. There is no assumption on the transition
maps of a tower in this calculation.
-/

@[expose] public section
namespace ScottishForty
open TauCeti TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]

namespace Node

private theorem laurent_relative (v : R) (hv : Associated (v ^ p) (p : R))
    (hR : ∀ x : R, v ^ p ∣ x ^ p → v ∣ x)
    (x : LaurentPolynomial R) (hx : algebraMap R (LaurentPolynomial R) v ^ p ∣ x ^ p) :
    algebraMap R (LaurentPolynomial R) v ∣ x := by
  let : Algebra.Smooth R (Polynomial R) := {}
  let : Algebra.Smooth (Polynomial R) (LaurentPolynomial R) :=
    Algebra.Smooth.of_isLocalization_Away Polynomial.X
  let : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (Polynomial.toLaurent_C r).symm
  let : Algebra.Smooth R (LaurentPolynomial R) :=
    Algebra.Smooth.comp R (Polynomial R) (LaurentPolynomial R)
  exact smooth_relative p v hv hR x hx

theorem relative (t v : R) (hv : Associated (v ^ p) (p : R))
    (hR : ∀ x : R, v ^ p ∣ x ^ p → v ∣ x)
    (z : Ring t) (hz : algebraMap R (Ring t) v ^ p ∣ z ^ p) :
    algebraMap R (Ring t) v ∣ z := by
  have h (f : Ring t →ₐ[R] LaurentPolynomial R) :
      algebraMap R (LaurentPolynomial R) v ∣ f z := by
    exact laurent_relative p v hv hR _ (by simpa only [map_pow, AlgHom.commutes] using map_dvd f hz)
  exact dvd_of_branches t v z (h (left t)) (h (right t))

end Node

/-- Smooth algebras and smooth algebras over a node after smooth base change. -/
def SmoothOrNode (R D : Type) [CommRing R] [CommRing D] [Algebra R D] : Prop :=
  Algebra.Smooth R D ∨
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Smooth R A)
      (t : A) (_ : Algebra (Node.Ring t) D) (_ : Algebra A D),
      IsScalarTower R A D ∧ IsScalarTower A (Node.Ring t) D ∧ Algebra.Smooth (Node.Ring t) D

/-- A faithfully flat cover admitting ordinary or nodal coordinates locally.
A finite disjoint union of étale neighbourhoods may serve as the cover. -/
def NodalCharts (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : Algebra B D) (_ : Module.FaithfullyFlat B D)
      (_ : Algebra R D) (_ : IsScalarTower R B D),
    ∀ m : Ideal D, m.IsMaximal → ∃ f ∉ m, SmoothOrNode R (Localization.Away f)

theorem SmoothOrNode.relative {D : Type} [CommRing D] [Algebra R D]
    (h : SmoothOrNode R D) (v : R) (hv : Associated (v ^ p) (p : R))
    (hR : ∀ x : R, v ^ p ∣ x ^ p → v ∣ x)
    (x : D) (hx : algebraMap R D v ^ p ∣ x ^ p) : algebraMap R D v ∣ x := by
  rcases h with hs | ⟨A,_,_,_,t,_,_,_,_,_⟩
  · exact smooth_relative p v hv hR x hx
  let u := algebraMap R A v
  have hu : Associated (u ^ p) (p : A) := by
    simpa only [u, map_pow, map_natCast] using hv.map (algebraMap R A)
  have ht : Associated (algebraMap A (Node.Ring t) u ^ p) (p : Node.Ring t) := by
    simpa only [map_pow, map_natCast] using hu.map (algebraMap A (Node.Ring t))
  rw [IsScalarTower.algebraMap_apply R A D, IsScalarTower.algebraMap_apply A (Node.Ring t) D]
    at hx ⊢
  exact smooth_relative p _ ht (Node.relative p t u hu (smooth_relative p v hv hR)) x hx

theorem NodalCharts.relative {B : Type} [CommRing B] [Algebra R B]
    (h : NodalCharts R B) (v : R) (hv : Associated (v ^ p) (p : R))
    (hR : ∀ x : R, v ^ p ∣ x ^ p → v ∣ x)
    (x : B) (hx : algebraMap R B v ^ p ∣ x ^ p) : algebraMap R B v ∣ x := by
  obtain ⟨D,_,_,_,_,_,h⟩ := h
  rw [← Ideal.mem_span_singleton, ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := D)
    (Ideal.span {algebraMap R B v}),
    Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  apply dvd_of_away
  intro m hm
  obtain ⟨f,hf,hs⟩ := h m hm
  refine ⟨f,hf,?_⟩
  let L := Localization.Away f
  have hd := map_dvd (algebraMap D L) (map_dvd (algebraMap B D) hx)
  simp only [map_pow] at hd
  rw [← IsScalarTower.algebraMap_apply R B D,
    ← IsScalarTower.algebraMap_apply R D L] at hd
  rw [← IsScalarTower.algebraMap_apply R B D, ← IsScalarTower.algebraMap_apply R D L]
  exact hs.relative p v hv hR _ hd

end ScottishForty
