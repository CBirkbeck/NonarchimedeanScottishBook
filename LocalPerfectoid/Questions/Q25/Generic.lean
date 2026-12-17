module
public import LocalPerfectoid.Questions.Q25.Permutation
public import TauCeti.RingTheory.Nagata
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.IntegralClosure.Pi

/-! # The canonical action on the generic fields of a reduced Nagata ring -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Generic
open TauCeti Function Module

variable {D : Type*} [CommRing D]

local instance prime (i : minimalPrimes D) : i.val.IsPrime := i.property.1.1

/-- The function field of one component. -/
abbrev L (i : minimalPrimes D) := FractionRing (D ⧸ i.val)

abbrev Total (D : Type*) [CommRing D] := ∀ i : minimalPrimes D, L i

theorem faithful [IsReduced D] : Injective (algebraMap D (Total D)) := by
  intro a b h
  apply Ideal.injective_pi_quotient_mk_minimalPrimes D
  funext i
  exact IsFractionRing.injective (D ⧸ i.val) (L i) (congrFun h i)

theorem fractions (i : minimalPrimes D) (x : L i) :
    ∃ a b, algebraMap D (Total D) a i / algebraMap D (Total D) b i = x := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (D ⧸ i.val) x
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨u, v, rfl⟩

theorem ess (i : minimalPrimes D) : Algebra.EssFiniteType D (L i) := by
  have : Algebra.EssFiniteType (D ⧸ i.val) (L i) :=
    .of_isLocalization (L i) (nonZeroDivisors (D ⧸ i.val))
  exact .comp D (D ⧸ i.val) (L i)

theorem finite_normalization [Ring.IsNagata D] :
    Module.Finite D (integralClosure D (Total D)) := by
  have : Finite (minimalPrimes D) := (minimalPrimes.finite_of_isNoetherianRing D).to_subtype
  have h (i : minimalPrimes D) : Module.Finite D (integralClosure D (L i)) := by
    have := ess i
    exact Ring.IsNagata.finite_integralClosure (L i)
  exact .equiv (integralClosurePiAlgEquiv D (L (D := D))).symm.toLinearEquiv

variable (σ : D →+* D) (hi : Injective σ)
include hi

theorem permutation [Finite (minimalPrimes D)] :
    ∃ τ : minimalPrimes D ≃ minimalPrimes D, ∀ i, (τ i).val = i.val.comap σ := by
  have h (i : minimalPrimes D) : ∃ j : minimalPrimes D, j.val.comap σ = i.val := by
    obtain ⟨q, hq, hqi⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hi _ i.property
    obtain ⟨r, hr, hrq⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ q)
    have hle : r.comap σ ≤ i.val := hqi ▸ Ideal.comap_mono hrq
    have : r.IsPrime := hr.1.1
    exact ⟨⟨r, hr⟩, le_antisymm hle (i.property.2 ⟨inferInstance, bot_le⟩ hle)⟩
  choose g hg using h
  have inj : Injective g := fun i j h ↦ Subtype.ext (by rw [← hg i, ← hg j, h])
  let e := Equiv.ofBijective g ⟨inj, Finite.injective_iff_surjective.mp inj⟩
  exact ⟨e.symm, fun i ↦ by
    have he : g (e.symm i) = i := e.apply_symm_apply i
    exact (hg (e.symm i)).symm.trans (by rw [he])⟩

omit hi in
theorem lift_factor {i j : minimalPrimes D} (he : j.val = i.val.comap σ) :
    ∃ f : L j →+* L i, ∀ a : D, f (algebraMap D (L j) a) = algebraMap D (L i) (σ a) := by
  let g := Ideal.quotientMap i.val σ he.le
  have hg : Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem, he]
    change σ x ∈ i.val
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show Ideal.Quotient.mk i.val (σ x) = 0 from ha)
  refine ⟨IsFractionRing.map (j := g) hg, fun a ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply D (D ⧸ j.val) (L j),
    IsScalarTower.algebraMap_apply D (D ⧸ i.val) (L i)]
  simp [IsFractionRing.map, g]

theorem action [Finite (minimalPrimes D)] :
    ∃ ρ : Total D →+* Total D, Injective ρ ∧
      ∀ a : D, algebraMap D (Total D) (σ a) = ρ (algebraMap D (Total D) a) := by
  obtain ⟨τ, hτ⟩ := permutation σ hi
  choose f hf using fun i ↦ lift_factor σ (hτ i)
  let ρ := RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom L (τ i))
  refine ⟨ρ, ?_, fun a ↦ funext fun i ↦ (hf i a).symm⟩
  intro x y h
  funext j
  obtain ⟨i, rfl⟩ := τ.surjective j
  exact (f i).injective (congrFun h i)

end ScottishTwentyFive.Generic
end
