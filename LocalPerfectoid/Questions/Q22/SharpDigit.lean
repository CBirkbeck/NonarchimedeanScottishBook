module

public import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Quotient

/-! # Recovering a digit from sharp modulo a parameter dividing p

The calculation uses additivity of sharp modulo p for integral elements,
without assuming that the parameter itself is power-bounded.
-/
public section
namespace LocalPerfectoid.ScottishBook

open TauCeti.Huber TauCeti.Perfectoid TauCeti.Perfectoid.uniformTilt

theorem sharpDigit {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B]
    [T2Space B] [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]
    [IsTateRing (uniformTilt p B)] (π : uniformTilt p B) (hπ : IsUnit (coeff p B 0 π))
    (hπp : ∃ u : powerBoundedSubring B, (p : B) = coeff p B 0 π * u)
    (x y : uniformTilt p B) (hx : x ∈ powerBoundedSubring (uniformTilt p B))
    (hy : y ∈ powerBoundedSubring (uniformTilt p B)) (e : B) (he : e ∈ powerBoundedSubring B)
    (h : coeff p B 0 x = coeff p B 0 y + coeff p B 0 π * e) :
    ∃ z : powerBoundedSubring (uniformTilt p B), x-y = π * z := by
  let H := isRingOfIntegralElements_powerBoundedSubring B
  have hx' : x - y ∈ plusSubring p H := powerBoundedSubring_le_plusSubring (sub_mem hx hy)
  have hy' : y ∈ plusSubring p H := powerBoundedSubring_le_plusSubring hy
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp
    (coeff_add_sub_mem_span H ⟨_,hx'⟩ ⟨_,hy'⟩ 0)
  have hr' := congrArg (powerBoundedSubring B).subtype hr
  simp only [map_natCast, map_sub, map_mul, Subring.subtype_apply,
    sub_add_cancel] at hr'
  have hu : IsUnit π := isUnit_iff_coeff_zero.mpr hπ
  let z : uniformTilt p B := ↑hu.unit⁻¹ * (x-y)
  have hz : π * z = x - y := by rw [show π * z = π * (↑hu.unit⁻¹ * (x-y)) from rfl,
    ← mul_assoc, hu.mul_val_inv, one_mul]
  obtain ⟨u,hu'⟩ := hπp
  have heq : coeff p B 0 z = e - u * (r : B) := by
    apply hπ.mul_left_cancel
    rw [← map_mul, hz, mul_sub, ← mul_assoc, ← hu']
    linear_combination h - hr'
  refine ⟨⟨z, plusSubring_le_powerBoundedSubring H
    (mem_plusSubring_iff_coeff_zero.mpr ?_)⟩, hz.symm⟩
  rw [heq]
  exact sub_mem he (mul_mem u.property r.property)

end LocalPerfectoid.ScottishBook
