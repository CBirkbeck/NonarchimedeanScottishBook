module
public import LocalPerfectoid.Questions.Q20.Kummer
public import LocalPerfectoid.Questions.Q20.SwanLimit
public import TauCeti.RingTheory.Perfectoid.Away

/-! # Seminormality by passage to the perfectoid generic fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] (A : Type) [CommRing A] [IsIntegralPerfectoid p A]

private lemma power_mem {C : Type} [CommRing C] [Algebra A C] {z : C}
    (h₂ : z ^ 2 ∈ (⊥ : Subalgebra A C)) (h₃ : z ^ 3 ∈ (⊥ : Subalgebra A C))
    (n : ℕ) (hn : 2 ≤ n) : z ^ n ∈ (⊥ : Subalgebra A C) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m using Nat.twoStepInduction with
  | zero => exact h₂
  | one => exact h₃
  | more m ih _ =>
    rw [← add_assoc, pow_add]
    exact mul_mem ih h₂

/-- It suffices to have a regular parameter defining the adic topology and
whose p-th power divides p. This includes parameters different from p. -/
theorem swan_regular {π : A} (hd : π ^ p ∣ (p : A))
    [IsAdicComplete (Ideal.span {π}) A] (hr : π ∈ A⁰) : SwanSeminormal A := by
  let B := Localization.Away π
  let : UniformSpace B := awayUniformSpace π B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := π)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := π)
  have hb := hasBasis_nhds_zero_awayTopology (π := π) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis hb
  let : CompleteSpace B := completeSpace_of_hasBasis hb hr
  let : T2Space B := t2Space_of_hasBasis hb hr
  have : IsPerfectoidTateRing p B :=
    isPerfectoidTateRing_of_bijective_frobeniusModPow hb hr
      (IsIntegralPerfectoid.frobeniusModPow_bijective hd)
  have hi : Function.Injective (algebraMap A B) :=
    IsLocalization.injective B (Submonoid.powers_le.mpr hr)
  intro x y he
  obtain ⟨z, hz, hz'⟩ := Laurent.perfectoid_swan (p := p) (algebraMap A B x)
    (algebraMap A B y) (by rw [← map_pow, ← map_pow, he])
  have ht : z ^ p ∈ (⊥ : Subalgebra A B) :=
    power_mem A (by rw [hz]; exact Subalgebra.algebraMap_mem _ _)
      (by rw [hz']; exact Subalgebra.algebraMap_mem _ _) p hp.out.two_le
  obtain ⟨a, ha⟩ := (IsIntegralPerfectoid.isPRootClosed_bot hd hr B).mem_of_pow_mem ht
  change algebraMap A B a = z at ha
  exact ⟨a, hi (by rw [map_pow, ha, hz]), hi (by rw [map_pow, ha, hz'])⟩

/-- A p-torsion-free integral perfectoid ring is Swan seminormal. -/
theorem swan_generic (hr : (p : A) ∈ A⁰) : SwanSeminormal A := by
  obtain ⟨D⟩ := Kummer.data_of_integral p A
  have he : (p : A) = (D.e : A) * D.t 1 ^ p := by rw [D.roots 0, D.base]
  have hd : D.t 1 ^ p ∣ (p : A) := ⟨D.e, he.trans (mul_comm _ _)⟩
  have ht : (p : A) ∣ D.t 1 ^ p := by rw [he]; exact (Units.mul_left_dvd).mpr (dvd_refl _)
  have hπ : D.t 1 ∈ A⁰ := by
    obtain ⟨w, hw⟩ := (dvd_pow_self (D.t 1) hp.out.ne_zero).trans hd
    rw [hw] at hr
    exact (mul_mem_nonZeroDivisors.mp hr).1
  have : IsAdicComplete (Ideal.span {D.t 1} ^ p) A := by
    rw [Ideal.span_singleton_pow]
    exact IsAdicComplete.span_singleton_of_dvd ht
  have : IsAdicComplete (Ideal.span {D.t 1}) A := IsAdicComplete.of_pow hp.out.ne_zero
  exact swan_regular A hd hπ

end ScottishTwenty.Content
end
