module
public import LocalPerfectoid.Questions.Q20.LaurentBounds
import Mathlib.Tactic.Ring

/-! # Openness on the Laurent overlap -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Laurent
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step
open Polynomial Filter Topology TauCeti.Huber.PairOfDefinition TauCeti.Localization UniformSpace
attribute [local instance] Classical.decEq
variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
    {p : ℕ} [hp : Fact p.Prime]
    {S : Type} [CommRing S] [Algebra A S] (u : A) [IsLocalization.Away (1 * u) S]
    (P : PairOfDefinition A) (hden : P.HasDenominatorPower ({u * u, u, 1} : Finset A) (1 * u) S)
    (f g : ℕ → powerBoundedSubring A)
    (hu : IsUnit (f 0 : A)) (he : u * (f 0 : A) = g 0)
    (hf : ∀ n, f (n + 1) ^ p = f n) (hg : ∀ n, g (n + 1) ^ p = g n)
local notation "O" => powerBoundedSubring A
local notation "j" => RingHom.comp (algebraMap A S) (Subring.subtype (powerBoundedSubring A))
local notation "V" => ({u * u, u, 1} : Finset A)

include hu he hf hg in
theorem family :
    ∃ x : ℕ → S, (∀ n, algebraMap A S (g n : A) * x n = algebraMap A S (f n : A)) ∧
    (∀ n, x (n + 1) ^ p = x n) ∧ (∀ n, IsUnit (x n)) ∧ algebraMap A S u * x 0 = 1 := by
  have hi : IsLocalization.Away (g 0 : A) S :=
    IsLocalization.Away.of_associated (r := 1 * u) ⟨hu.unit, by rw [one_mul]; exact he⟩
  have hgu (n : ℕ) : IsUnit (algebraMap A S (g n : A)) := by
    rw [← isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero), ← map_pow, ← Subring.coe_pow, at_zero g hg]
    exact IsLocalization.Away.algebraMap_isUnit _
  let x (n : ℕ) := (↑(hgu n).unit⁻¹ : S) * algebraMap A S (f n)
  have hx (n : ℕ) : algebraMap A S (g n) * x n = algebraMap A S (f n) :=
    Units.mul_inv_cancel_left (hgu n).unit _
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · intro n
    apply (hgu n).mul_left_cancel
    rw [hx, ← hg n, Subring.coe_pow, map_pow, ← mul_pow, hx, ← map_pow, ← Subring.coe_pow, hf]
  · intro n
    apply isUnit_of_mul_isUnit_right (x := algebraMap A S (g n))
    rw [hx, ← isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero), ← map_pow, ← Subring.coe_pow,
      at_zero f hf]
    exact hu.map _
  · apply (hu.map (algebraMap A S)).mul_left_cancel
    rw [← mul_assoc, ← map_mul, mul_comm _ u, he, hx, mul_one]

omit hp in
include hden in
theorem contains (x : ℕ → S) (hx : ∀ n, x (n + 1) ^ p = x n) (hx0 : algebraMap A S u * x 0 = 1) :
    letI := P.locUniformSpace V (1 * u) S hden
    (polys j x : Set S) ∈ 𝓝 0 := by
  let _ := P.locUniformSpace V (1 * u) S hden
  have h := P.isOpen_locSubring V (1 * u) S hden
  rw [← P.locUniformSpace_toTopologicalSpace V _ S hden] at h
  apply mem_of_superset (h.mem_nhds (zero_mem _))
  have he : (divBy 1 (1 * u) : S) = x 0 := by
    apply (IsLocalization.Away.algebraMap_isUnit (S := S) (1 * u)).mul_right_cancel
    rw [divBy_mul_algebraMap, mul_comm, map_mul, map_one, one_mul, hx0]
  intro z hz
  have hz' : z ∈ Algebra.adjoin P.ringOfDefinition
      {algebraMap A S u, (divBy 1 (1 * u) : S)} := by
    change z ∈ P.locSubring V (1 * u) S at hz
    rw [locSubring_eq_adjoin, Subalgebra.mem_toSubring] at hz
    exact Algebra.adjoin_le (by simp [Set.range_subset_iff, Algebra.mem_adjoin_of_mem]) hz
  refine Subring.closure_le.mpr ?_ (Algebra.mem_adjoin_iff.mp hz')
  rintro _ (⟨c, rfl⟩ | rfl | rfl)
  · exact coeff j x ⟨c, P.le_powerBoundedSubring c.property⟩
  · exact neg j x hx 0 ((mul_comm _ _).trans hx0)
  · rw [he]; exact pos j x hx 0

end ScottishTwenty.Laurent
end
