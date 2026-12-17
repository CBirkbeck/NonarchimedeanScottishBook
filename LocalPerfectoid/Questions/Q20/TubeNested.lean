module
public import LocalPerfectoid.Questions.Q20.TubeCompare

/-! # Integral division and nesting of all fractional generators -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open TauCeti TauCeti.Perfectoid TauCeti.Huber TauCeti.ValuationSpectrum Function Filter Topology
open scoped nonZeroDivisors

variable {M K : Type} [CommRing M] [CommRing K] [Algebra M K]
    {p : ℕ} [hp : Fact p.Prime] {π : M} (hd : π ^ p ∣ (p : M))
    (L : Subalgebra M K) [hK : IsLocalization.Away π K]
include hK

local notation "v" => (algebraMap M L π)
local notation "j" => (algebraMap M K)

omit hK in
theorem in_base {x : K} : x ∈ (⊥ : Subalgebra L K) ↔ x ∈ L := by
  rw [Algebra.mem_bot]
  exact ⟨fun ⟨a, h⟩ ↦ h ▸ a.property, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

theorem in_of_integral (hinj : Injective (frobeniusModPow p (base_dvd hd L)))
    {y : K} (hy : IsIntegral L y) : j π * y ∈ L := by
  have := away (π := π) L
  exact (in_base L).mp (mul_away (regular (π := π) L) _ hinj
    (integralClosure_le_awayCompleteIntegralClosure (show y ∈ integralClosure L K from hy)))

theorem in_of_pow (hinj : Injective (frobeniusModPow p (base_dvd hd L)))
    {y : K} {n : ℕ} (hy : y ^ (p ^ n) ∈ L) : y ∈ L := by
  have := away (π := π) L
  have hc := (frobeniusModPow_injective_iff_isPRootClosed _ K (regular L)).mp hinj
  exact (in_base L).mp (hc.mem_of_pow_pow_mem ((in_base L).mpr hy))

theorem in_of_comparison (hinj : Injective (frobeniusModPow p (base_dvd hd L)))
    {k : ℕ} {f g g' : M}
    (h : Approx p (k + 1) f g) (h' : Approx p (k + 2) f g')
    {t : K} (ht : t ∈ L) (hg : j π ^ (k + 1) * t = j g') {x : K}
    (hx : j π ^ k * x = j f ∨ j π ^ k * x = j g) : x ∈ L := by
  let y := IsLocalization.Away.invSelf π * x
  have he : j π * y = x := by
    unfold y
    rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  rw [← he]
  apply in_of_integral hd L hinj
  apply integral_pair hd L h h' ht hg
  rw [pow_succ, mul_assoc, he]
  exact hx

end ScottishTwenty.Purity.Tube
end
