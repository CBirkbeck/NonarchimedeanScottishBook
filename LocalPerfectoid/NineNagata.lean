module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.UniversallyJapanese

@[expose] public section
namespace ScottishNine

variable {R J : Type*} [CommRing R] [CommRing J] [Algebra R J]

/-- If the normalization of a Noetherian subalgebra in a domain is finite,
a single power of π clears the denominators of every element z for which
some power of π clears the denominators of all powers of z. -/
theorem finite_normalization_bound [IsDomain J] (D : Subalgebra R J)
    [IsNoetherianRing D] [Module.Finite D (integralClosure D J)]
    (π : J) (hπ : π ≠ 0) (hπD : π ∈ D) :
    ∃ n : ℕ, ∀ z : J, (∃ d : ℕ, ∀ m : ℕ, π ^ d * z ^ m ∈ D) → π ^ n * z ∈ D := by
  let F (n : ℕ) : Submodule D (integralClosure D J) :=
    { carrier := {x | π ^ n * (x : J) ∈ D}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change π ^ n * ((x : J) + (y : J)) ∈ D
        rw [mul_add]
        exact D.add_mem hx hy
      smul_mem' := by
        intro c x hx
        change π ^ n * ((c : J) * (x : J)) ∈ D
        rw [mul_left_comm]
        exact D.mul_mem c.property hx }
  have mono : Monotone F := monotone_nat_of_le_succ fun n x hx ↦ by
    change π ^ (n + 1) * (x : J) ∈ D
    rw [pow_succ', mul_assoc]
    exact D.mul_mem hπD hx
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian D (integralClosure D J)) ⟨F, mono⟩
  refine ⟨n, ?_⟩
  rintro z ⟨d, hz⟩
  have ha : IsAlmostIntegral D z := by
    refine ⟨⟨π ^ d, D.pow_mem hπD d⟩, mem_nonZeroDivisors_of_ne_zero ?_, fun m ↦
      ⟨⟨π ^ d * z ^ m, hz m⟩, rfl⟩⟩
    intro he
    exact pow_ne_zero d hπ (congrArg Subtype.val he)
  have : FaithfulSMul D J := (faithfulSMul_iff_algebraMap_injective D J).mpr Subtype.val_injective
  let y : integralClosure D J := ⟨z, ha.isIntegral⟩
  have hyd : y ∈ F d := by
    change π ^ d * z ∈ D
    simpa only [pow_one] using hz 1
  change y ∈ F n
  rw [show F n = F (max n d) from hn _ (le_max_left n d)]
  exact mono (le_max_right _ _) hyd

/-- A uniform denominator bound for elements whose powers have bounded
π-denominators in a finite-type chart over a field of arbitrary characteristic. -/
theorem nagata_bound (k : Type*) [Field k] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] (π g : R) (hπ : π ≠ 0) (hg : g ≠ 0) [IsLocalization.Away g J]
    (D : Subalgebra R J) (hD : D.FG) :
    ∃ n : ℕ, ∀ z : J, (∃ d : ℕ, ∀ m : ℕ, (algebraMap R J π) ^ d * z ^ m ∈ D) →
      (algebraMap R J π) ^ n * z ∈ D := by
  have : IsDomain J := IsLocalization.Away.isDomain J hg
  have hinj := IsLocalization.injective J (M := Submonoid.powers g)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg))
  have hπ' : algebraMap R J π ≠ 0 := fun h ↦ hπ (hinj (h.trans (map_zero _).symm))
  have : Algebra.FiniteType R D := D.fg_iff_finiteType.mp hD
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : TauCeti.Ring.IsUniversallyJapanese R :=
    TauCeti.Ring.IsUniversallyJapanese.of_finiteType k R
  have : TauCeti.Ring.IsNagata D :=
    TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType R D
  have : Algebra.EssFiniteType R J := Algebra.EssFiniteType.of_isLocalization J (Submonoid.powers g)
  have : Algebra.EssFiniteType D J := Algebra.EssFiniteType.of_comp R D J
  have : Module.Finite D (integralClosure D J) := TauCeti.Ring.IsNagata.finite_integralClosure J
  exact finite_normalization_bound D _ hπ' (D.algebraMap_mem π)

end ScottishNine
