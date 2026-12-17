module

public import LocalPerfectoid.Questions.Q39.DegreeZero
public import LocalPerfectoid.Questions.Q39.Transfer
public import LocalPerfectoid.Questions.Q39.Quotient

/-! # Detecting bounded torsion by one reduction map

Fix an exponent N. A bound by π^N in positive degree q+1 is equivalent
to lifting the reductions modulo π of all degree-q classes modulo π^(N+1)
to integral classes. For q = 0 the integral lifts already come from
denominator-one chart functions.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Integral
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory CategoryTheory.Limits
   TopologicalSpace Opposite

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (sections P R).IsSheaf) {π : R}

abbrev modSheaf (a : R) := cokernel (mult hR hP hs a)
abbrev reduce (a : R) := cokernel.π (mult hR hP hs a)

def sequence {a : R} (ha : IsUnit (a : B)) :
    Transfer.Reduction (H hR hP hs) (Sheaf.H (modSheaf hR hP hs a))
      (fun k ↦ smulAddHom R (H hR hP hs k) a) :=
  Transfer.sheaf _ _ (mult_shortExact hR hP hs ha)

theorem reduction_comm (π : R) (N : ℕ) :
    mult hR hP hs (π ^ (N + 1)) ≫ 𝟙 _ = mult hR hP hs (π ^ N) ≫ mult hR hP hs π := by
  rw [Category.comp_id, pow_succ', mult_mul]

/-- The canonical reduction modulo π from the (N+1)-st thickening. -/
def lower (π : R) (N : ℕ) :
    quotientSheaf hR hP hs π (N + 1) ⟶ modSheaf hR hP hs π :=
  cokernel.map _ _ _ _ (reduction_comm hR hP hs π N).symm

theorem lower_comm (π : R) (N : ℕ) :
    reduce hR hP hs (π ^ (N + 1)) ≫ lower hR hP hs π N = 𝟙 _ ≫ reduce hR hP hs π :=
  by simp [reduce, lower, cokernel.map]

variable (hπ : IsPseudoUniformizer (π : B))

theorem connects (N k : ℕ) (x : (quotientSheaf hR hP hs π (N + 1)).H k) :
    (sequence hR hP hs hπ.isUnit).connect k (Sheaf.H.map (lower hR hP hs π N) k x) =
      π ^ N • (sequence hR hP hs (a := π ^ (N + 1))
        (by rw [Subring.coe_pow]; exact hπ.isUnit.pow _)).connect k x := by
  have h : IsUnit (↑(π ^ (N + 1)) : B) := by rw [Subring.coe_pow]; exact hπ.isUnit.pow _
  let S := ShortComplex.mk _ _ (cokernel.condition (mult hR hP hs (π ^ (N + 1))))
  let T := ShortComplex.mk _ _ (cokernel.condition (mult hR hP hs π))
  let f : S ⟶ T := ShortComplex.homMk (mult hR hP hs (π ^ N)) (𝟙 _) (lower hR hP hs π N)
    (reduction_comm hR hP hs π N).symm (lower_comm hR hP hs π N).symm
  exact Sheaf.H.δ_naturality k (k + 1) rfl (mult_shortExact hR hP hs h)
    (mult_shortExact hR hP hs hπ.isUnit) f x

/-- For an elementwise torsion module it is enough to test the
submodule killed by one further power. -/
theorem power_bound {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (a : A)
    (ht : ∀ x : M, ∃ n : ℕ, a ^ n • x = 0) (N : ℕ) :
    (∀ x : M, a ^ N • x = 0) ↔ ∀ x : M, a ^ (N + 1) • x = 0 → a ^ N • x = 0 := by
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  obtain ⟨n, hn⟩ := ht x
  induction n generalizing x with
  | zero =>
    rw [pow_zero, one_smul] at hn
    rw [hn, smul_zero]
  | succ n ih =>
    rw [pow_succ, mul_smul] at hn
    apply h
    rw [pow_succ, mul_smul]
    exact ih _ hn

include hπ in
/-- An exact test at two moduli for the specified annihilator. -/
theorem bounded_iff_lift [IsTateRing B] (N k : ℕ) :
    (∀ z : H hR hP hs (k + 1), π ^ N • z = 0) ↔
      ∀ x : (quotientSheaf hR hP hs π (N + 1)).H k,
        ∃ y : H hR hP hs k,
          Sheaf.H.map (reduce hR hP hs π) k y =
            Sheaf.H.map (lower hR hP hs π N) k x := by
  have h : IsUnit (↑(π ^ (N + 1)) : B) := by rw [Subring.coe_pow]; exact hπ.isUnit.pow _
  rw [power_bound π (power_torsion hR hP hs hπ k) N]
  have key (x : (quotientSheaf hR hP hs π (N + 1)).H k) :
      π ^ N • (sequence hR hP hs h).connect k x = 0 ↔
        ∃ y : H hR hP hs k, Sheaf.H.map (reduce hR hP hs π) k y =
          Sheaf.H.map (lower hR hP hs π N) k x := by
    rw [← connects hR hP hs hπ N k x]
    exact (sequence hR hP hs hπ.isUnit).exactConnect k _
  constructor
  · intro hz x
    apply (key x).mp
    exact hz _ ((sequence hR hP hs h).exactMultiply k _ |>.mpr ⟨x, rfl⟩)
  intro hx z hz
  obtain ⟨x, rfl⟩ := ((sequence hR hP hs h).exactMultiply k z).mp hz
  exact (key x).mpr (hx x)

/-- The degree-one test needs integral lifts only from explicit
denominator-one chart cycles. The reduction is in the quotient sheaf. -/
theorem first_iff [IsTateRing B] (N : ℕ) :
    (∀ z : H hR hP hs 1, π ^ N • z = 0) ↔
      ∀ x : (quotientSheaf hR hP hs π (N + 1)).H 0,
        ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : ι → R) (hg : Admissible g π)
          (y : cycles g 1 1),
          Sheaf.H.map (reduce hR hP hs π) 0
            (toZero hR hP hs hπ g hg (realize g 1 1 y)) =
              Sheaf.H.map (lower hR hP hs π N) 0 x := by
  rw [bounded_iff_lift hR hP hs hπ N 0]
  constructor
  · intro hl x
    obtain ⟨z, hz⟩ := hl x
    obtain ⟨ι, hi, hn, g, hg, y, rfl⟩ := toZero_surjective hR hP hs hπ z
    exact ⟨ι, hi, hn, g, hg, y, hz⟩
  · intro hl x
    obtain ⟨ι, hi, hn, g, hg, y, h⟩ := hl x
    exact ⟨_, h⟩

end ScottishThirtyNine.Charts.Integral
end
