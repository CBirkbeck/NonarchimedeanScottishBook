module

public import LocalPerfectoid.Questions.Q40.Monomial
import LocalPerfectoid.Questions.Q20.RegionValues

/-! # Bounded powers of sections that can vanish

Use relative sharp approximation on every annulus of the multiplier at
once. The estimate after multiplying is automatic on the zero locus. This
allows sections of a torus torsor in place of global torus coordinates.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Monomial
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step
open ScottishTwenty.Shell.Regions

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]

/-- Test a weighted estimate only where its multiplier is invertible. -/
theorem multiplier (x t : B)
    (h : ∀ {C : Type} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
      [IsTateRing C] (f : B →+* C), Continuous f → IsUnit (f t) →
        IsPowerBounded (f (x*t))) : IsPowerBounded (x*t) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  obtain ⟨v,hv⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  let π := hv.isUnit.unit
  refine ScottishTwenty.Shell.Regions.detect P π t hv.isTopologicallyNilpotent
    Filter.tendsto_id (x*t) ?_ (fun i ↦ h _ (sectionMap_continuous _)
      (annulus_unit P π t id i))
  have ht : t ∈ (Ideal.span {t}).radical.closure :=
    subset_closure (Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _)))
  rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ht, mul_zero]
  exact isPowerBounded_zero

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p R]
    (ρ : R →+* B) (hρ : Continuous ρ)

local notation "T" => powerBoundedSubring B

include hρ in
/-- Weighted Frobenius lifting with arbitrary multiplier, including zero divisors. -/
theorem root_of_weight (π : PseudoUniformizerRoots p R) (x : T) (a : R) (u : B)
    (hx : x.val = ρ a * u^p) : ∃ z : T, bounded ρ hρ (π.rootPB 0) ∣ x-z^p := by
  have h := (π.isPseudoUniformizer_root_zero.map hρ).isTopologicallyNilpotent.mul_const (u^p)
  rw [zero_mul] at h
  obtain ⟨k,hk⟩ := (h.eventually_mem ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  obtain ⟨y,hy,he⟩ := approximate p a π k
  apply root_of_error p ρ hρ π x u hy
  rw [hx, ← sub_mul, ← map_sub, mul_right_comm]
  apply multiplier
  intro C _ _ _ _ f hf hu
  have hb := he (f.comp ρ) (hf.comp hρ) hu.unit⁻¹
    (by rw [inv_inv,hu.unit_spec,RingHom.comp_apply,← map_mul,← hx]
        exact (mem_powerBoundedSubring.mp x.property).map_of_isTateRing hf.continuousAt)
    (by rw [inv_inv,hu.unit_spec,RingHom.comp_apply,← map_mul,map_pow ρ]
        exact (mem_powerBoundedSubring.mp hk).map_of_isTateRing hf.continuousAt)
  rw [inv_inv,hu.unit_spec,RingHom.comp_apply,RingHom.comp_apply,mul_right_comm,
    ← map_mul,← map_mul] at hb
  exact hb

end ScottishForty.Monomial
end
