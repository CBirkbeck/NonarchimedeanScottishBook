module
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# The reduction of the tower in Problem 21

The initial coordinate still has a nonzero tangent at the origin after
passing to the limit. In particular it is not a p-th power, even modulo
the maximal ideal of the coefficient valuation ring.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne
open MvPolynomial TrivSqZeroExt TauCeti.Huber TauCeti.Perfectoid

variable (k : Type*) [Field k] (p : ℕ)

/-- The reduction of the equations, with all levels present at once. -/
def equations : Ideal (MvPolynomial ℕ k) :=
  Ideal.span (Set.range fun n : ℕ ↦ X (n + 1) ^ p - X n ^ (p + 1))

abbrev SpecialFibre := MvPolynomial ℕ k ⧸ equations k p

def coord (n : ℕ) : SpecialFibre k p :=
  Ideal.Quotient.mk _ (X n)

def tangent (n : ℕ) : TrivSqZeroExt k k :=
  if n = 0 then inr 1 else 0

variable [hp : Fact p.Prime]

theorem tangent_vanishes :
    equations k p ≤ RingHom.ker (eval₂Hom (inlHom k k) (tangent k)) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, map_pow, eval₂Hom_X', eval₂Hom_X']
  have hz : tangent k n ^ 2 = 0 := by
    unfold tangent
    split
    · exact (sq _).trans (inr_mul_inr k _ _)
    · simp
  have h := hp.out.pos
  rw [pow_eq_zero_of_le (show 2 ≤ p + 1 by omega) hz]
  simp [tangent, h.ne']

/-- Evaluation at (ε, 0, 0, …) over the dual numbers. -/
def firstTangent : SpecialFibre k p →+* TrivSqZeroExt k k :=
  Ideal.Quotient.lift _ (eval₂Hom (inlHom k k) (tangent k))
    (fun _ h ↦ RingHom.mem_ker.mp (tangent_vanishes k p h))

theorem firstTangent_coord : firstTangent k p (coord k p 0) = inr 1 := by
  change (eval₂Hom (inlHom k k) (tangent k)) (X 0) = _
  rw [eval₂Hom_X']
  simp [tangent]

variable [CharP k p]

theorem coord_not_pow (b : SpecialFibre k p) : coord k p 0 ≠ b ^ p := by
  intro he
  have h := congrArg (firstTangent k p) he
  rw [firstTangent_coord, map_pow] at h
  have hs := congrArg snd h
  rw [snd_inr, snd_pow, nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul] at hs
  exact one_ne_zero hs

/-- Any lift of the first coordinate along a reduction map obstructs perfectoidness.
The ambient Tate ring can have mixed characteristic. -/
theorem not_perfectoid_of_reduction
    {B : Type*} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (red : powerBoundedSubring B →+* SpecialFibre k p)
    (x : powerBoundedSubring B) (hx : red x = coord k p 0) :
    ¬ IsPerfectoidTateRing p B := by
  intro h
  obtain ⟨y, z, hz⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) x
  apply coord_not_pow k p (red y)
  have h' := congrArg red hz
  let f := (Ideal.Quotient.mk (equations k p)).comp (C : k →+* MvPolynomial ℕ k)
  have hp0 : (p : SpecialFibre k p) = 0 := by
    rw [← map_natCast f, CharP.cast_eq_zero k p, map_zero]
  rw [map_sub, hx, map_pow, map_mul, map_natCast, hp0, zero_mul] at h'
  exact sub_eq_zero.mp h'

end ScottishTwentyOne
