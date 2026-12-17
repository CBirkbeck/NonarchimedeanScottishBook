module
public import LocalPerfectoid.Questions.Q25.ChartLifts
public import LocalPerfectoid.Questions.Q25.ModelCone

/-! # The analytic sections of a locally approximable chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)
    (hs : IsSheafyForEveryPresentation S.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (θ : C →+* B) (hθ : Continuous θ) (hθp : ∀ a ∈ R.plus, θ a ∈ S.plus)

local notation "F" => spaComapTopHom θ hθ hθp
local notation "V⁻" => Functor.obj (Opens.map F)

open scoped TauCeti.TopCommRingCat

omit [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
private theorem fractions_preimage (T : Finset C) (s : C)
    (hT : IsOpen (Ideal.span (T : Set C) : Set C)) :
    let U := V⁻ (spaBasicOpen R.plus T s)
    Dense {x : LocalSections S Q U | ∃ n : ℕ, ∃ a, x * coeff S Q U (θ s) ^ n = coeff S Q U a} := by
  classical
  have ht : IsOpen (Ideal.span ((T.image θ) : Set B) : Set B) := by
    rw [Finset.coe_image, ← Ideal.map_span, (IsTateRing.isOpen_iff_eq_top _).mp hT, Ideal.map_top]
    exact (IsTateRing.isOpen_iff_eq_top _).mpr rfl
  rw [map_spaComapTopHom_obj_spaBasicOpen]
  exact (fraction_dense S Q (T.image θ) (θ s) ht).2

include hW in
/-- In a pullback of a rational open, the denominator already comes from
the base. Lifting scalars therefore suffices to lift all rational sections. -/
theorem sectionMap_rational [IsStablyUniform C]
    {V : Opens (spa R.plus)} (hV : V ∈ spaRationalOpens R.plus)
    (hsur : ∀ x ∈ V, ∃ y, F y = x)
    (hl : ∀ b, coeff S Q (V⁻ V) b ∈ Set.range (sectionMap R S hs W Q hQ θ hθ hθp V)) :
    IsClosedEmbedding (sectionMap R S hs W Q hQ θ hθ hθp V) ∧
      Surjective (sectionMap R S hs W Q hQ θ hθ hθp V) := by
  have hcl := sectionMap_closed_on R S hs W hW Q hQ θ hθ hθp hV hsur
  refine ⟨hcl, ?_⟩
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hV
  let V := spaBasicOpen R.plus T s
  let U := V⁻ V
  let g := sectionMap R S hs W Q hQ θ hθ hθp V
  have hd := fractions_preimage R S Q θ hθ hθp T s hT
  intro x
  apply closure_minimal _ hcl.isClosed_range (hd x)
  rintro d ⟨n, b, hb⟩
  obtain ⟨a, ha⟩ := hl b
  have hu : IsUnit (coeff R W V s ^ n) := (fraction_dense R W T s hT).1.pow n
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine ⟨a * w, ?_⟩
  change g (a * w) = d
  have he : g (coeff R W V s) = coeff S Q U (θ s) :=
    sectionMap_coeff R S hs W Q hQ θ hθ hθp V s
  rw [map_mul, ha, ← hb, ← he, ← map_pow, mul_assoc, ← map_mul, hw, map_one, mul_one]

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]
variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

include hW in
/-- Every rational open contained in the image has precisely the same
analytic sections, including their topology, as its preimage. -/
theorem chart_rational [IsStablyUniform C] (hr : IsSheafyForEveryPresentation R.plus)
    (u : ℕ → A →+* C) (huc : ∀ n, Continuous (u n))
    (hup : ∀ n a, a ∈ powerBoundedSubring A → u n a ∈ R.plus)
    (he : ∀ n, θ.comp (u n) = v n) (hi : IsInducing F)
    (hl : LocallyApproximable S hs Q hQ P v hc hp) {V : Opens (spa R.plus)}
    (hV : V ∈ spaRationalOpens R.plus) (hsur : ∀ x ∈ V, ∃ y, F y = x) :
    IsClosedEmbedding (sectionMap R S hs W Q hQ θ hθ hθp V) ∧
      Surjective (sectionMap R S hs W Q hQ θ hθ hθp V) :=
  sectionMap_rational R S hs W hW Q hQ θ hθ hθp hV hsur
    (lift_scalar_on R S hs W hW Q hQ θ hθ hθp P v hc hp hr u huc hup he hi hl hsur)

end ScottishTwentyFive.Eventual.Model
end
