module
public import LocalPerfectoid.Questions.Q20.LaurentCut
import all LocalPerfectoid.Shared.SharpApproximation
import all LocalPerfectoid.Shared.ChangeBound

/-! # Laurent inequalities for an arbitrary element via a ratio with compatible roots -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step
open LocalPerfectoid.ScottishBook.Step.Approximation

/-- The inequality |x| ≥ 1, including invertibility. -/
def Outside {R : Type} [CommRing R] [TopologicalSpace R] (x : R) : Prop :=
  ∃ y : R, x * y = 1 ∧ IsPowerBounded y

section
variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    {x y : R} {u b : Rˣ}

private theorem unit_side (h : Close u b (x * b) (y * b))
    (hu : IsTopologicallyNilpotent (u : R)) (hx : Outside x) : Outside y := by
  obtain ⟨a, ha, ha'⟩ := hx
  have h₀ : IsUnit (x * b) := (IsUnit.of_mul_eq_one _ ha).mul b.isUnit
  have h₁ : (b : R) * ↑h₀.unit⁻¹ = a := by
    apply (IsUnit.of_mul_eq_one _ ha).mul_left_cancel
    rw [← mul_assoc, h₀.mul_val_inv, ha]
  obtain ⟨h₂, h₃⟩ := h.unit hu h₀ (h₁.symm ▸ ha')
  refine ⟨(b : R) * ↑h₂.unit⁻¹, by rw [← mul_assoc, h₂.mul_val_inv], ?_⟩
  have h₄ := ha'.mul h₃
  rwa [← mul_assoc, ← mul_assoc, mul_comm a x, ha, one_mul] at h₄

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
private theorem bound_side (h : Close u b (x * b) (y * b))
    (hu : IsTopologicallyNilpotent (u : R)) (hx : IsPowerBounded x) : IsPowerBounded y := by
  have h₁ : IsPowerBounded ((x * b) * ↑b⁻¹) := by rw [mul_assoc, Units.mul_inv, mul_one]; exact hx
  have h₂ := h.bound hu b h₁ (by rw [Units.mul_inv]; exact isPowerBounded_one)
  rwa [mul_assoc, Units.mul_inv, mul_one] at h₂

end

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "O" => powerBoundedSubring A

/-- Relative approximation applied after clearing the denominator.
Both inequalities are preserved on every complete Tate target. -/
theorem sharp_ratio (f : A) (π : PseudoUniformizerRoots p A) :
    ∃ (y : A) (a b : ℕ → O), IsUnit (a 0 : A) ∧ y * (a 0 : A) = (b 0 : A) ∧
      (∀ i, a (i + 1) ^ p = a i) ∧ (∀ i, b (i + 1) ^ p = b i) ∧
      ∀ (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
        [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
        (ρ : A →+* R), Continuous ρ →
        (IsPowerBounded (ρ f) ↔ IsPowerBounded (ρ y)) ∧ (Outside (ρ f) ↔ Outside (ρ y)) := by
  have h := π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent.mul_const f
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually_mem
    ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  let g : O := ⟨π.root 0 ^ n * f, hn⟩
  obtain ⟨z, ⟨b, hb, hb'⟩, v, hv, he⟩ := approximate_integral g π n
  let d := π.unitRoot 0 ^ n
  let a := fun i ↦ π.rootPB i ^ n
  let y : A := (z : A) * ↑d⁻¹
  have ha : (a 0 : A) = d := by
    simp only [a, d, Subring.coe_pow, π.coe_rootPB, Units.val_pow_eq_pow_val, π.coe_unitRoot]
  have hx : y * (d : A) = (z : A) := by unfold y; rw [mul_assoc, Units.inv_mul, mul_one]
  refine ⟨y, a, b, ha.symm ▸ d.isUnit, by rw [ha, hx, hb], fun i ↦ ?_, hb', ?_⟩
  · unfold a
    rw [pow_right_comm, π.rootPB_succ_pow]
  intro R _ _ _ _ _ _ _ ρ hρ
  let u := Units.map ρ.toMonoidHom (π.unitRoot 0)
  let e := Units.map ρ.toMonoidHom d
  have hu : IsTopologicallyNilpotent (u : R) := by
    change IsTopologicallyNilpotent (ρ (π.unitRoot 0))
    rw [π.coe_unitRoot]
    exact π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent.map hρ
  have h₁ : ρ (g : A) = ρ f * e := by
    change ρ (π.root 0 ^ n * f) = ρ f * ρ (↑(π.unitRoot 0 ^ n))
    rw [Units.val_pow_eq_pow_val, π.coe_unitRoot, map_mul, mul_comm]
  have h₂ : ρ (z : A) = ρ y * e := by
    change ρ (z : A) = ρ y * ρ (d : A)
    rw [← map_mul, hx]
  have hc : Close u e (ρ f * e) (ρ y * e) := by
    intro t hft het
    have hvt := controlled_of_mem hv ρ hρ t (h₁.symm ▸ hft)
      (show IsPowerBounded (ρ (a 0 : A) * ↑t⁻¹) by rw [ha]; exact het)
    have hrel : ρ f * e - ρ y * e = (u : R) * ρ (v : A) := by
      rw [← h₁, ← h₂, he, Subring.coe_add, Subring.coe_mul, map_add, map_mul, add_sub_cancel_left]
      change ρ (π.rootPB 0 : A) * ρ (v : A) = ρ (π.unitRoot 0) * ρ (v : A)
      rw [π.coe_rootPB, π.coe_unitRoot]
    rw [hrel, mul_assoc (u : R), mul_comm (u : R), mul_assoc, Units.mul_inv, mul_one]
    exact hvt
  exact ⟨⟨bound_side hc hu, bound_side (hc.symm hu) hu⟩,
    ⟨unit_side hc hu, unit_side (hc.symm hu) hu⟩⟩

end ScottishTwenty.Shell
end
