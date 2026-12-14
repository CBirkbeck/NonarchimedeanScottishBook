module

public import LocalPerfectoid.Questions.Q34.FiniteFibres
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A reduced-fibre test for finite extensions

Over a perfect base the iterated Frobenius images form a descending
chain of submodules. When it stabilizes, reducedness implies perfection.
We apply this in the finite-dimensional fibres at maximal supports.
-/
public section
namespace LocalPerfectoid.ScottishBook

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem perfect_of_artinian_module (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    [CharP A p] [PerfectRing A p] [CharP B p] [IsReduced B]
    [Algebra A B] [IsArtinian A B] : PerfectRing B p := by
  have surj (n : ℕ) : Function.Surjective (iterateFrobenius A p n) := by
    induction n with
    | zero => exact fun a ↦ ⟨a, by simp⟩
    | succ n ih =>
      rw [iterateFrobenius_add, iterateFrobenius_one]
      exact ih.comp (surjective_frobenius A p)
  let M (n : ℕ) : Submodule A B :=
    { carrier := Set.range (iterateFrobenius B p n)
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add _ _ _⟩
      smul_mem' := by
        rintro a _ ⟨x, rfl⟩
        obtain ⟨y, rfl⟩ := surj n a
        refine ⟨y • x, ?_⟩
        simp only [Algebra.smul_def, iterateFrobenius_def, mul_pow, map_pow] }
  have hle : Antitone M := by
    refine antitone_nat_of_succ_le ?_
    rintro n _ ⟨x,rfl⟩
    exact ⟨frobenius B p x, by rw [iterateFrobenius_add, iterateFrobenius_one]; rfl⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
    (R := A) (M := B) ⟨fun m ↦ OrderDual.toDual (M m), hle⟩
  have heq : M n = M (n+1) := hn (n+1) (Nat.le_succ _)
  apply PerfectRing.ofSurjective
  intro b
  have hb : iterateFrobenius B p n b ∈ M (n+1) := heq ▸ (show
    iterateFrobenius B p n b ∈ M n from ⟨b, rfl⟩)
  obtain ⟨x, hx⟩ := hb
  refine ⟨x, iterateFrobenius_inj B p n ?_⟩
  rw [iterateFrobenius_add, iterateFrobenius_one] at hx
  exact hx

theorem perfect_of_reduced_maximal_fibre (p : ℕ) [Fact p.Prime] [CharP A p]
    [PerfectRing A p] [CharP B p] [Module.Finite A B]
    (m : Ideal A) [m.IsMaximal] [IsReduced (B ⧸ m.map (algebraMap A B))] :
    PerfectRing (B ⧸ m.map (algebraMap A B)) p := by
  let J := m.map (algebraMap A B)
  rcases subsingleton_or_nontrivial (B ⧸ J) with h | h
  · exact ⟨Function.bijective_of_subsingleton _⟩
  let : Field (A ⧸ m) := Ideal.Quotient.field _
  have : CharP (A ⧸ m) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by simpa only [map_natCast, map_zero] using congrArg (Ideal.Quotient.mk m) (CharP.cast_eq_zero A p))
  have : CharP (B ⧸ J) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr
    (by simpa only [map_natCast, map_zero] using congrArg (Ideal.Quotient.mk J) (CharP.cast_eq_zero B p))
  have : PerfectRing (A ⧸ m) p := by
    apply PerfectRing.ofSurjective
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, hy⟩ := surjective_frobenius A p x
    exact ⟨Ideal.Quotient.mk m y, by rw [frobenius_def, ← map_pow, ← frobenius_def, hy]⟩
  let : Algebra (A ⧸ m) (B ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map : m ≤ Ideal.comap (algebraMap A B) J)
  have : Module.Finite (A ⧸ m) (B ⧸ J) := by
    apply RingHom.finite_algebraMap.mp
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk m)
    exact (RingHom.Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := J))).comp
      (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A B))
  exact perfect_of_artinian_module (A ⧸ m) p (B := B ⧸ J)

/-- The test only involves reducedness of the algebraic fibres at maximal
supports. No hypothesis on the other points or finite presentation is used. -/
theorem problem34_finite_reduced (p : ℕ) [Fact p.Prime]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [CharP A p] [IsPerfectoidTateRing p A]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [CharP B p] [IsUniform B]
    [Module.Finite A B] (Ap : Subring A) (hAp : IsRingOfIntegralElements Ap)
    (h : ∀ v ∈ spa Ap, v.supp.IsMaximal →
      IsReduced (B ⧸ v.supp.map (algebraMap A B))) :
    IsPerfectoidTateRing p B := by
  have : PerfectRing A p := IsPerfectoidTateRing.perfectRing
  apply problem34_finite_algebraic p Ap hAp
  intro v hv hm
  have := h v hv hm
  exact (perfect_of_reduced_maximal_fibre (B := B) p v.supp).bijective_frobenius.surjective

end LocalPerfectoid.ScottishBook
