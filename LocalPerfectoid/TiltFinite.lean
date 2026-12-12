module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.CharP
public import TauCeti.RingTheory.Perfectoid.PerfectRing
public import Mathlib.RingTheory.RingHom.Finite

/-!
# Finiteness of a morphism and finiteness of its tilt

The naturality of the characteristic-p identification gives the equivalence
for arbitrary continuous morphisms in equal characteristic. The statement
uses the actual map on the Tau Ceti uniform tilts.
-/

public section
namespace LocalPerfectoid.ScottishBook
open TauCeti.Huber TauCeti.Perfectoid

/-- A commutative square with vertical equivalences preserves and reflects
module finiteness of its horizontal arrows. -/
theorem finite_iff_of_square {A B R S : Type*}
    [CommRing A] [CommRing B] [CommRing R] [CommRing S]
    (f : A →+* B) (g : R →+* S) (e : R ≃+* A) (d : S ≃+* B)
    (comm : ∀ r, d (g r) = f (e r)) :
    f.Finite ↔ g.Finite := by
  constructor
  · intro hf
    have h : g = d.symm.toRingHom.comp (f.comp e.toRingHom) := by
      ext r
      exact (d.symm_apply_eq.mpr (comm r).symm).symm
    rw [h]
    exact (RingHom.Finite.of_surjective _ d.symm.surjective).comp
      (hf.comp (RingHom.Finite.of_surjective _ e.surjective))
  · intro hg
    have h : f = d.toRingHom.comp (g.comp e.symm.toRingHom) := by
      ext a
      change f a = d (g (e.symm a))
      rw [comm, e.apply_symm_apply]
    rw [h]
    exact (RingHom.Finite.of_surjective _ d.surjective).comp
      (hg.comp (RingHom.Finite.of_surjective _ e.symm.surjective))

/-- Problem 22 for perfectoid Tate rings of characteristic p.
No assumption on a common coefficient field or on flatness is needed. -/
theorem problem22_charP (p : ℕ) [Fact p.Prime]
    {A B : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CharP A p] [IsPerfectoidTateRing p A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [CharP B p] [IsPerfectoidTateRing p B]
    (f : A →+* B) (hf : Continuous f) :
    letI := IsPerfectoidTateRing.isUniform p (R := A)
    letI := IsPerfectoidTateRing.isUniform p (R := B)
    letI : Fact (IsTopologicallyNilpotent (p : A)) :=
      ⟨by rw [CharP.cast_eq_zero A p]; exact IsTopologicallyNilpotent.zero⟩
    letI : Fact (IsTopologicallyNilpotent (p : B)) :=
      ⟨by rw [CharP.cast_eq_zero B p]; exact IsTopologicallyNilpotent.zero⟩
    f.Finite ↔ (uniformTilt.map (p := p) f hf).Finite := by
  have := IsPerfectoidTateRing.isUniform p (R := A)
  have := IsPerfectoidTateRing.isUniform p (R := B)
  have : Fact (IsTopologicallyNilpotent (p : A)) :=
    ⟨by rw [CharP.cast_eq_zero A p]; exact IsTopologicallyNilpotent.zero⟩
  have : Fact (IsTopologicallyNilpotent (p : B)) :=
    ⟨by rw [CharP.cast_eq_zero B p]; exact IsTopologicallyNilpotent.zero⟩
  have : PerfectRing A p := IsPerfectoidTateRing.perfectRing
  have : PerfectRing B p := IsPerfectoidTateRing.perfectRing
  refine finite_iff_of_square f _ (uniformTilt.equivOfCharP p A)
    (uniformTilt.equivOfCharP p B) ?_
  intro r
  simp only [uniformTilt.equivOfCharP_apply, uniformTilt.coeff_map]

end LocalPerfectoid.ScottishBook
