module
public import LocalPerfectoid.Questions.Q20.HorizontalMonic
public import LocalPerfectoid.Questions.Q20.OpenOrder
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-! # Eliminating nilpotents after localization at a prime -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- At a prime of A, nilpotents in the fibre vanish if elements of the
radical of qB can be moved into qB by a multiplier outside q. -/
theorem fiber_reduced_of_mul (q : Ideal A) [q.IsPrime]
    (h : ∀ b : B, b ∈ (q.map (algebraMap A B)).radical →
      ∃ s : A, s ∉ q ∧ algebraMap A B s * b ∈ q.map (algebraMap A B)) :
    IsReduced (q.Fiber B) := by
  let M := Algebra.algebraMapSubmonoid B q.primeCompl
  let L := Localization M
  let I := q.map (algebraMap A B)
  have hi : (I.map (algebraMap B L)).IsRadical := by
    change (I.map (algebraMap B L)).radical ≤ I.map (algebraMap B L)
    rw [← IsLocalization.map_radical M, Ideal.map_le_iff_le_comap]
    intro b hb
    obtain ⟨s, hs, hb'⟩ := h b hb
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff M L I _).mpr
      ⟨_, ⟨s, hs, rfl⟩, hb'⟩
  have : IsReduced (L ⧸ I.map (algebraMap B L)) := (Ideal.isRadical_iff_quotient_reduced _).mp hi
  exact isReduced_of_injective (Ideal.Fiber.algEquivAux₁ q)
    (Ideal.Fiber.algEquivAux₁ (S := B) q).injective

/-- At a prime the monic equation applies without assuming a nonzero
base or that B is nonzero. -/
theorem horizontal_equation [Algebra.IsIntegral A B] (q : Ideal A) [hq : q.IsPrime]
    (b : B) (hb : b ∈ (q.map (algebraMap A B)).radical) :
    ∃ F : A[X], F.Monic ∧ 0 < F.natDegree ∧ aeval b F = 0 ∧
      ∀ (P : Type) [CommRing P] [Algebra A P] (x : P), aeval x F = 0 →
        x ∈ (q.map (algebraMap A P)).radical := by
  have : Nontrivial A := ⟨1, 0, fun he ↦ hq.one_notMem (he.symm ▸ q.zero_mem)⟩
  obtain ⟨_, hm⟩ := hb
  exact horizontal_monic q b hm

variable (p : ℕ) [Fact p.Prime] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A]

theorem horizontal_nat_notMem (q : Ideal A) [q.IsPrime] (hp : (p : A) ∉ q)
    {n : ℕ} (hn : 0 < n) : (n : A) ∉ q := by
  have hu := Shell.open_nat_unit p q.ResidueField (dvd_refl (p : A))
    (isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp hp)) hn
  rw [← map_natCast (algebraMap A q.ResidueField)] at hu
  exact mt Ideal.algebraMap_residueField_eq_zero.mpr hu.ne_zero

end ScottishTwenty.Ordinary
end
