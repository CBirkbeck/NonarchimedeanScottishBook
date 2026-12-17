module
public import LocalPerfectoid.Questions.Q09.SplittingCover
public import TauCeti.RingTheory.Perfect.Basic
public import TauCeti.RingTheory.Smooth.GeometricallyReduced
public import TauCeti.RingTheory.Huber.ModuleTopology.NaturallyComplete
public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.Algebra.Algebra.Epi

/-! # Stable uniformity for nonsplit finite étale covers in characteristic p

Over the subalgebra of p-th powers, Frobenius on the tensor square
factors through multiplication. It fixes the separability idempotent.
This gives surjectivity without any hypothesis on the rank. -/

@[expose] public section
noncomputable section
namespace ScottishNine
open TauCeti TauCeti.Huber TensorProduct Algebra.FormallyUnramified
open LocalPerfectoid.IntegralChoice

variable {A B : Type*} [CommRing A] [CommRing B]

theorem epi_pow (p : ℕ) [hp : Fact p.Prime] [CharP B p] [Algebra A B]
    [Algebra.FormallyUnramified A B] [Module.Finite A B]
    (h : ∀ b : B, ∃ a : A, algebraMap A B a = b ^ p) :
    Function.Surjective (algebraMap A B) := by
  rw [← Algebra.isEpi_iff_surjective_algebraMap_of_finite, Algebra.isEpi_iff_forall_one_tmul_eq]
  intro b
  rcases subsingleton_or_nontrivial (B ⊗[A] B) with h₀ | h₀
  · exact Subsingleton.elim _ _
  have : CharP (B ⊗[A] B) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (algebraMap B (B ⊗[A] B)), CharP.cast_eq_zero, map_zero])
  have eq (x : B ⊗[A] B) : x ^ p = ((Algebra.TensorProduct.lmul' A x) ^ p) ⊗ₜ[A] (1 : B) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [add_pow_expChar, map_add, add_pow_expChar, add_tmul, hx, hy]
    | tmul x y =>
      obtain ⟨a, ha⟩ := h y
      rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.lmul'_apply_tmul, mul_pow, ← ha,
        Algebra.algebraMap_eq_smul_one, ← smul_tmul, Algebra.smul_def, mul_comm, Algebra.smul_def,
        mul_one]
  have he : elem A B = 1 := by
    have hpow : (elem A B) ^ p = elem A B := by
      simpa [Nat.sub_add_cancel hp.out.pos] using
        (isIdempotentElem_elem A B).pow_succ_eq (p - 1)
    rw [← hpow, eq, lmul_elem, one_pow, Algebra.TensorProduct.one_def]
  simpa only [he, mul_one] using one_tmul_mul_elem (R := A) b

theorem perfect_etale (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] [Module.Finite A B] (p : ℕ) [hp : Fact p.Prime]
    [CharP A p] [PerfectRing A p] : PerfectRing B p := by
  rcases subsingleton_or_nontrivial B with h | h
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨b, Subsingleton.elim _ _⟩⟩
  have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by rw [← map_natCast (algebraMap A B), CharP.cast_eq_zero, map_zero])
  have : IsReduced A := TauCeti.isReduced_of_perfectRing A p
  have : IsReduced B := TauCeti.isReduced_of_smooth A B
  constructor
  constructor
  · intro x y he
    exact sub_eq_zero.mp (IsNilpotent.eq_zero (show IsNilpotent (x - y) from
      ⟨p, by rw [sub_pow_expChar, show x ^ p = y ^ p from he, sub_self]⟩))
  let S : Subalgebra A B :=
    { (frobenius B p).range with
      algebraMap_mem' := fun a ↦ by
        obtain ⟨b, hb⟩ := surjective_frobenius A p a
        exact ⟨algebraMap A B b, by rw [frobenius_def, ← map_pow, show b ^ p = a from hb]⟩ }
  have : Algebra.FormallyUnramified S B := of_restrictScalars A S B
  have : Module.Finite S B := Module.Finite.of_restrictScalars_finite A S B
  intro b
  obtain ⟨s, hs⟩ := epi_pow (A := S) (B := B) p (fun x ↦ ⟨⟨x ^ p, x, rfl⟩, rfl⟩) b
  exact hs ▸ (show ∃ x : B, x ^ p = algebraMap S B s from s.property)

theorem problem9_perfect_ascent [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [T2Space A] [CompleteSpace A]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]
    {S : Pair A} {T : Pair B} {φ : S.Hom T} (hf : φ.IsFiniteEtale)
    (Q : PairOfDefinition B) : RationalSectionsUniform Q T.plus := by
  let := φ.toRingHom.toAlgebra
  have : IsModuleTopology A B := hf.isModuleTopology
  have : Module.Finite A B := hf.finite
  have : Algebra.Etale A B := hf.etale
  have : Module.FinitePresentation A B :=
    Module.FinitePresentation.of_finite_of_finitePresentation A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  obtain ⟨hc, ht⟩ := (isNaturallyComplete_iff (A := A) (M := B)).mp
    IsNaturallyComplete.of_projective
  have := perfect_etale A B p
  have h : IsStablyUniform B := isStablyUniform_of_perfectRing (p := p) (by
    rw [← map_natCast φ.toRingHom, CharP.cast_eq_zero, map_zero])
  exact (uniform_iff Q T.isRingOfIntegralElements).mpr
    ((isStablyUniform_iff_forall_isUniform_completionLocObj Q).mp h)

end ScottishNine
end
